#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Reference run of arena-check.py for differential testing of sea-arena-lean.

Imports the Python checker (--checker PATH) and replays one log without the
SMT-LIB binding. --scope full runs every rule class; --scope m0 runs only
cong and eval and counts ac/lin/slice/bool/subst/cmp (and f-step lin) as unchecked,
the scope of the Lean M0 replay. Prints the checker's `key: value` lines
plus the agreement keys that the Lean replay prints too:

  qroots: <min id of the class of each q input root, then of each output root>
  classes: <number of classes over defined nodes> digest=<fnv1a64 hex>

The digest hashes, for every defined node id in increasing order, the pair
(id, min id of its class) as two little-endian u32 words.
"""

import argparse
import importlib.util
import sys
import time


def load(path):
    spec = importlib.util.spec_from_file_location("arena_check", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def digest(chk):
    ids = sorted(chk.op)
    mins = {}
    for n in ids:
        r = chk.find(n)
        if r not in mins:
            mins[r] = n  # ids ascend: the first member seen is the minimum
    h = 0xCBF29CE484222325
    for n in ids:
        m = mins[chk.find(n)]
        for w in (n, m):
            for k in range(4):
                h ^= (w >> (8 * k)) & 0xFF
                h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return mins, len(mins), "%016x" % h


def terms(ac, chk, a):
    """arena-check.py `check` with term files, up to the run of the log: the
    files are read and loaded, their trees fix the sorts of the log's
    foreign nodes and atoms; the roots are not bound (M0 does not bind)."""
    meta = {}
    with open(a.log) as f:
        for _ in ac.read_json_log(f, meta):
            break
    with open(a.input, "rb") as f:
        din = f.read()
    with open(a.output, "rb") as f:
        dout = f.read()
    if not (ac.is_terms(din) and ac.is_terms(dout)):
        raise ac.Reject("terms.format", "--input / --output: not term files")
    ichk = ac.Checker(closure=False)
    if "input" in meta:
        ac.check_input_hash(a, meta, din)
        ichk = chk
    isteps, _ = ac.read_terms(din, a.input)
    osteps, _ = ac.read_terms(dout, a.output)
    ac.load_terms(ichk, isteps)
    ochk = ac.Checker(closure=False)
    ac.load_terms(ochk, osteps)
    trees = ac.Trees()
    imemo = trees.add(ichk, [s.id for s in isteps])
    trees.add(ochk, [s.id for s in osteps])
    if ichk is chk:
        chk.tid = dict(imemo)
    chk.trees = trees


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("log")
    ap.add_argument("--checker", required=True)
    ap.add_argument("--scope", choices=("full", "m0"), default="m0")
    ap.add_argument("--allow-unchecked", action="append", default=[])
    ap.add_argument("--input", help="the input term file (terms binding: fixes sorts; not bound)")
    ap.add_argument("--output", help="the output term file")
    a = ap.parse_args()
    ac = load(a.checker)
    skipped = {}
    if a.scope == "m0":
        def skip(cls):
            def f(chk, s, *rest):
                skipped[cls] = skipped.get(cls, 0) + 1
                return None
            return f
        for c in ("ac", "lin", "slice", "bool", "subst", "cmp"):
            if c in ac.RULE_CLASSES:
                ac.RULE_CLASSES[c] = skip(c)
        ac.ATOM_CLASSES["lin"] = skip("fact.lin")
    t0 = time.monotonic()
    chk = ac.Checker(a.allow_unchecked, None, programs=False)
    rc = 0
    try:
        if a.input:
            terms(ac, chk, a)
        else:
            meta = {}
            with open(a.log) as f:
                for _ in ac.read_json_log(f, meta):
                    break
            if "input" in meta:
                raise ac.Reject("log.input-hash", "the log refers to the input term file "
                                "%s: give it as --input" % meta["input"])
        with open(a.log) as f:
            chk.run(ac.read_json_log(f))
    except ac.Reject as r:
        print("error: [%s] %s" % (r.kind, r.msg))
        print("verdict: rejected")
        rc = 1
    t1 = time.monotonic()
    if rc == 0:
        n = chk.n
        print("steps: d=%d e=%d x=%d merges=%d patches=%d f=%d"
              % (n["d"], n["e"], n["x"], n["merges"], n["patches"], n["f"]))
        for c in sorted(chk.by_class):
            print("rule.%s: %d" % (c, chk.by_class[c]))
        if skipped:
            print("unchecked.m0:%s" % "".join(" %s=%d" % kv for kv in sorted(skipped.items())))
        nun = sum(chk.unchecked.values())
        print("unchecked: %d%s" % (nun, "".join(" %s=%d" % kv for kv in sorted(chk.unchecked.items()))))
        mins, ncls, h = digest(chk)
        q = chk.query
        print("qroots: in=%s out=%s" % (
            ",".join(str(mins[chk.find(x)]) for x in q.ins),
            ",".join(str(mins[chk.find(x)]) for x in q.outs)))
        print("classes: %d digest=%s" % (ncls, h))
        print("verdict: partial")
    print("time.check: %.3f" % (t1 - t0))
    return rc


if __name__ == "__main__":
    sys.exit(main())
