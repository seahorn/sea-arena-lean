#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Runs arena-check.py's rule classes on the views of an elaborated log.

  check-view.py --checker arena-check.py LOG.elab [--max-fail 5]

The design check of docs/ElaboratedLog.md, "Class steps": every class step
of an elaborated log names the terms it is about only through its view, and
a class must decide it comparing nodes by identity. This script runs the
reference checker's classes (ac, lin, slice, bool, subst, cmp, eval; lin of f steps)
on exactly that: a checker object whose union-find is the view (find(n) is
the view's handle of n, else n), whose class constants are the literals of
the handles, whose current and d arguments of a handle are its d arguments
read through the view, and which has no signature table. It does not check
the facts the view cites (sea-arena-echeck does).

Prints `view.<class>: ok=<n> fail=<n>` per class and the first failures.
Exit 0 if every class step is decided, 1 otherwise.
"""

import argparse
import importlib.util
import json
import sys


def load(path):
    spec = importlib.util.spec_from_file_location("arena_check", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


class Args:
    """Arguments of a handle, read through the view."""

    def __init__(self, raw, view):
        self.raw, self.view = raw, view

    def __getitem__(self, n):
        v = self.view
        return [v.get(c, c) for c in self.raw[n]]

    def __contains__(self, n):
        return n in self.raw


class Const:
    def __init__(self, lit):
        self.lit = lit

    def __getitem__(self, n):
        return self.lit.get(n)

    def get(self, n, d=None):
        return self.lit.get(n, d)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("log")
    ap.add_argument("--checker", required=True)
    ap.add_argument("--max-fail", type=int, default=5)
    ap.add_argument("--input", help="the input term file of a log that refers to it")
    a = ap.parse_args()
    ac = load(a.checker)
    sys.setrecursionlimit(100000)

    chk = ac.Checker()
    raw = {}
    lit = {}
    view = {}
    chk.find = lambda n: view.get(n, n)
    chk.cur = Args(raw, view)
    chk.dargs = chk.cur
    chk.const = Const(lit)
    chk.sigtab = {}
    atoms = {}
    chk.atoms = atoms
    stats = {}
    fails = []

    def width_of(s):
        return ac.width(s)

    def define(o):
        n = o["id"]
        op = o["op"]
        if o.get("opaque"):
            op = "opaque:" + op
        chk.op[n], chk.sort[n] = op, o["sort"]
        prm = None
        if op == "atom":
            prm = o["text"]
        elif op == "num":
            prm = int(o["val"])
        elif op == "extract":
            prm = (o["hi"], o["lo"])
        elif op in ("zero_extend", "sign_extend"):
            prm = width_of(o["sort"])
        chk.param[n] = prm
        raw[n] = tuple(o["args"])
        chk.csort[n] = o["sort"] if ac.known(o["sort"]) else None
        if op == "num":
            lit[n] = prm % (1 << width_of(o["sort"]))
        elif op in ("true", "false"):
            lit[n] = op == "true"

    nfact = 0
    with open(a.log) as f:
        for lineno, line in enumerate(f, 1):
            o = json.loads(line)
            t = o["t"]
            fid = nfact
            if t in ("e", "c", "t", "f", "v"):
                nfact += 1  # fact ids are implicit, in order
            if t == "v":
                n, m = o["id"], o["of"]
                for col in (chk.op, chk.sort, chk.param, chk.csort):
                    col[n] = col[m]
                raw[n] = tuple(o["args"])
                if m in lit:
                    lit[n] = lit[m]
                continue
            if t == "arena-elab":
                if "input" in o:
                    if not a.input:
                        raise SystemExit("the log refers to %s: give it as --input" % o["input"])
                    with open(a.input, "rb") as tf:
                        isteps, _ = ac.read_terms(tf.read(), a.input)
                    for s in isteps:
                        d = {"id": s.id, "op": s.op, "sort": s.sort, "args": list(s.args),
                             "opaque": bool(s.opaque), "text": s.text, "val": s.val,
                             "hi": s.hi, "lo": s.lo}
                        define(d)
                continue
            if t == "d":
                define(o)
                continue
            if t not in ("e", "f"):
                continue
            v = o.get("view", [])
            view.clear()
            for j in range(0, len(v), 3):
                view[v[j]] = v[j + 1]
            chk.value_memo = {}
            s = ac.Step(t, lineno)
            s.id = fid
            s.rule = o.get("rule", "")
            s.cls = o.get("class")
            s.hints = tuple(o.get("hints", ()))
            s.adv = o.get("adv") or []
            s.premises = set()
            if t == "f":
                s.atom, s.args, s.ints = o["atom"], tuple(o["args"]), tuple(int(x) for x in o["ints"])
                atoms[s.id] = (s.atom, s.args, s.ints)
                cls = "fact." + (s.cls or "")
                check = ac.ATOM_CLASSES.get(s.cls)
                run = (lambda: check(chk, s)) if check else None
            else:
                s.a, s.b = view.get(o["a"], o["a"]), view.get(o["b"], o["b"])
                c, param = ac.rule_class(s)
                cls = c or "none"
                check = ac.RULE_CLASSES.get(c)
                run = (lambda: check(chk, s, param)) if check and c != "cong" else None
            st = stats.setdefault(cls, [0, 0])
            if run is None:
                continue
            chk.step = s
            try:
                why = run()
            except ac.Reject as r:
                why = ["[%s] %s" % (r.kind, r.args[0] if r.args else "")]
            except Exception as ex:  # a class reading outside the view
                why = ["exception %r" % (ex,)]
            if why:
                st[1] += 1
                if len(fails) < a.max_fail:
                    fails.append("line %d %s %s [%s] %s: %s" % (
                        lineno, t, fid, cls, s.rule, why[0]))
            else:
                st[0] += 1
    bad = 0
    for c in sorted(stats):
        ok, fl = stats[c]
        bad += fl
        print("view.%s: ok=%d fail=%d" % (c, ok, fl))
    for f in fails:
        print("fail: " + f)
    print("view: %s" % ("ok" if not bad else "fail=%d" % bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
