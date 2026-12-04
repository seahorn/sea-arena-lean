#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Planted faults in elaborated logs: each mutant must be rejected by
sea-arena-echeck.

  mutate-elab.py make ELAB_LOG OUT_DIR --input IN.terms --output OUT.terms [--per 2] [--seed 1]
  mutate-elab.py check OUT_DIR [--exe .lake/build/bin/sea-arena-echeck]

Kinds (each a fact the checker must not accept):
  drop-cited   a c / t / v / e step whose fact a later step cites is removed
  cong-arg     an argument fact of a c or v step is replaced by another fact
  chain        an element of a t chain is removed
  view         the fact of a view entry is replaced by another fact
  q-by         q's fact for a root is replaced by another fact (or -1)
Node-level kinds (the terms change under the facts):
  d-sort       the sort of a d node that a fact equates with another node
               (not a version of it) changes: bv<w> to bv<w+1>, bool to bv1,
               other to bool
  d-val        the value of a numeral that is a side of an eval step (not
               in the view, not below the other side) changes: v + 1 mod 2^w
  c-node       a c step's a or b becomes another earlier node of the same
               operator and arity whose arguments the argument facts do not
               prove equal
  v-of         a v step's `of` becomes another such node
  eval-lit     a literal side of an eval step becomes a fresh literal of the
               same sort and another value (a d step inserted before it)
  q-root       one q input or output root becomes another earlier node
Binding kinds (every fact stays valid; only the binding to the term files,
M4, rejects them; a checker without the binding accepts them):
  q-swap       a q root becomes the other side of its pair, cited by -1:
               in[i] := out[i] (the claim out = out) or out[i] := in[i]
  q-empty      q has no roots (the claim of nothing)
  d-rename     an atom of the log that a q root reaches through d / v
               arguments and that is no side of a c step gets another
               name: the terms change, no fact does
Fact ids are implicit (one per e / c / t / f / v step, in order). The
claim's term files are required: `make` records their absolute paths in
OUT_DIR/<log>.files.json, and `check` passes them to the checker as
--input / --output (the header of a log by reference names the input file
by its absolute path too).
"""

import argparse
import json
import os
import random
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FACT = ("e", "c", "t", "f", "v")


def read(path):
    lines = [json.loads(l) for l in open(path)]
    fid = []  # per line: its fact id or None
    n = 0
    for o in lines:
        if o["t"] in FACT:
            fid.append(n)
            n += 1
        else:
            fid.append(None)
    return lines, fid


_TOK = re.compile(r'"(?:[^"\\]|\\.)*"|\S+')


def term_nodes(path):
    """node id -> {op, sort, args, opaque, val} of a term file (enough for
    choosing mutants; the checker reads the file itself)."""
    out = {}
    for line in open(path):
        t = _TOK.findall(line)
        k = next((j for j, x in enumerate(t) if x.startswith(";")), len(t))
        t = t[:k]
        if len(t) < 3 or not t[0].isdigit():
            continue
        n, op, srt, rest = int(t[0]), t[1], t[2], t[3:]
        d = {"op": op, "sort": srt, "opaque": False}
        if op in ("atom", "app"):
            d["text"] = rest[0]
            if op == "app":
                d["op"], d["opaque"] = rest[0], True
            rest = rest[1:]
        elif op == "num":
            d["val"], rest = rest[0], rest[1:]
        elif op == "extract":
            d["hi"], d["lo"], rest = int(rest[0]), int(rest[1]), rest[2:]
        d["args"] = [int(x) for x in rest]
        out[n] = d
    return out


def nodes_of(lines, inp):
    """node id -> (line index or None for the input file, head key, args,
    sort, root d node of a version)."""
    nodes = {}
    if inp:
        for n, d in term_nodes(inp).items():
            nodes[n] = dict(line=None, head=(d["op"], d["opaque"], d.get("val"), d.get("hi"), d.get("lo")),
                            args=d["args"], sort=d["sort"], root=n, op=d["op"], val=d.get("val"),
                            text=d.get("text"))
    for i, o in enumerate(lines):
        if o["t"] == "d":
            nodes[o["id"]] = dict(line=i, head=(o["op"], bool(o.get("opaque")), o.get("val"), o.get("hi"),
                                                o.get("lo")),
                                  args=list(o["args"]), sort=o["sort"], root=o["id"], op=o["op"],
                                  val=o.get("val"), text=o.get("text"))
        elif o["t"] == "v":
            m = nodes[o["of"]]
            nodes[o["id"]] = dict(m, line=i, args=list(o["args"]))
    return nodes


def other_sort(srt):
    if srt.startswith("bv"):
        return "bv%d" % (int(srt[2:]) + 1)
    return "bv1" if srt == "bool" else "bool"


def width(srt):
    return int(srt[2:]) if srt.startswith("bv") else None


def fact_sides(lines, fid):
    """fact id -> (a, b) of the equalities."""
    sides = {}
    for i, o in enumerate(lines):
        if fid[i] is None:
            continue
        if o["t"] in ("e", "c", "t"):
            sides[fid[i]] = (o["a"], o["b"])
        elif o["t"] == "v":
            sides[fid[i]] = (o["of"], o["id"])
    return sides


def proves(sides, f, x, y):
    if f == -1:
        return x == y
    return f in sides and set(sides[f]) == {x, y} or sides.get(f) == (x, y)


def tree_ids(nodes):
    """node id -> an id of its tree (operator, sort, parameters, argument
    trees): equal ids for equal trees, as the binding compares them."""
    table, memo = {}, {}
    for r in nodes:
        st = [r]
        while st:
            n = st[-1]
            if n in memo:
                st.pop()
                continue
            d = nodes[n]
            todo = [a for a in d["args"] if a not in memo]
            if todo:
                st.extend(todo)
                continue
            st.pop()
            val = d["val"]
            if d["op"] == "num" and not d["head"][1]:
                val = int(val) % (1 << width(d["sort"]))
            key = (d["head"][:2], val, d["head"][3:], d["text"], d["sort"],
                   tuple(memo[a] for a in d["args"]))
            memo[n] = table.setdefault(key, len(table))
    return memo


def cone(nodes, roots, view):
    seen, st = set(), list(roots)
    while st:
        n = st.pop()
        for m in (n, view.get(n, n)):
            if m not in seen and m in nodes:
                seen.add(m)
                st.extend(nodes[m]["args"])
    return seen


def node_mutants(a, lines, fid, rnd):
    """The node-level mutants: (kind, line index, mutated lines)."""
    inp = a.input if lines[0].get("input") else None
    nodes = nodes_of(lines, inp)
    sides = fact_sides(lines, fid)
    first = {}  # node id -> the line index from which it is defined (-1: the input file)
    for n, d in nodes.items():
        first[n] = -1 if d["line"] is None else d["line"]
    muts = []

    def copy():
        return [dict(o) for o in lines]

    # d-sort
    pairs = []
    for i, o in enumerate(lines):
        if o["t"] in ("e", "c", "t"):
            pairs.append((o["a"], o["b"]))
        if o["t"] == "q":
            pairs += list(zip(o["in"], o["out"]))
        v = o.get("view", [])
        pairs += [(v[j], v[j + 1]) for j in range(0, len(v), 3)]
    cands = sorted({(x, y) for x, y in pairs + [(y, x) for x, y in pairs]
                    if x != y and x in nodes and y in nodes and nodes[x]["line"] is not None
                    and lines[nodes[x]["line"]]["t"] == "d" and nodes[y]["root"] != x
                    and nodes[x]["root"] != nodes[y]["root"]})
    for x, _ in rnd.sample(cands, min(a.per, len(cands))):
        m = copy()
        i = nodes[x]["line"]
        m[i]["sort"] = other_sort(m[i]["sort"])
        muts.append(("d-sort", i, m))
    # d-val and eval-lit
    dval, elit = [], []
    for i, o in enumerate(lines):
        if o["t"] != "e" or o["class"] != "eval":
            continue
        v = o.get("view", [])
        view = {v[j]: v[j + 1] for j in range(0, len(v), 3)}
        for x, y in ((o["a"], o["b"]), (o["b"], o["a"])):
            if x in view or x not in nodes or nodes[x]["op"] not in ("num", "true", "false"):
                continue
            elit.append((i, x))
            if nodes[x]["op"] == "num" and nodes[x]["line"] is not None and \
                    lines[nodes[x]["line"]]["t"] == "d" and x not in cone(nodes, [y], view):
                dval.append((i, x))
    for i, x in rnd.sample(dval, min(a.per, len(dval))):
        m = copy()
        j = nodes[x]["line"]
        w = width(m[j]["sort"])
        m[j]["val"] = str((int(m[j]["val"]) + 1) % (1 << w))
        muts.append(("d-val", j, m))
    fresh = max(nodes) + 1 if nodes else 0
    for i, x in rnd.sample(elit, min(a.per, len(elit))):
        m = copy()
        d = nodes[x]
        if d["op"] == "num":
            w = width(d["sort"])
            new = {"t": "d", "id": fresh, "op": "num", "sort": d["sort"],
                   "val": str((int(d["val"]) + 1) % (1 << w)), "args": []}
        else:
            new = {"t": "d", "id": fresh, "op": "false" if d["op"] == "true" else "true",
                   "sort": "bool", "args": []}
        e = m[i]
        side = "a" if e["a"] == x else "b"
        e[side] = fresh
        muts.append(("eval-lit", i, m[:i] + [new] + m[i:]))

    # c-node and v-of: another earlier node of the same head and arity that
    # the argument facts do not prove
    def bad_args(fs, xs, ys):
        return any(not proves(sides, f, p, q) for f, p, q in zip(fs, xs, ys))

    for kind, tt in (("c-node", "c"), ("v-of", "v")):
        cands = []
        for i, o in enumerate(lines):
            if o["t"] != tt:
                continue
            roles = ("a", "b") if tt == "c" else ("of",)
            for r in roles:
                cur = o[r]
                for n, d in nodes.items():
                    if n == cur or first[n] >= i or d["head"][:2] != nodes[cur]["head"][:2] \
                            or len(d["args"]) != len(nodes[cur]["args"]):
                        continue
                    if tt == "c":
                        xs, ys = (d["args"], nodes[o["b"]]["args"]) if r == "a" else \
                            (nodes[o["a"]]["args"], d["args"])
                        if n != (o["b"] if r == "a" else o["a"]) and bad_args(o["args"], xs, ys):
                            cands.append((i, r, n))
                    elif n != o["id"] and bad_args(o["by"], d["args"], o["args"]):
                        cands.append((i, r, n))
        # one candidate per step, then a sample
        per = {}
        for c in cands:
            per.setdefault(c[0], []).append(c)
        steps = sorted(per)
        for i in rnd.sample(steps, min(a.per, len(steps))):
            _, r, n = rnd.choice(per[i])
            m = copy()
            m[i][r] = n
            muts.append((kind, i, m))
    # q-root
    qi = [i for i, o in enumerate(lines) if o["t"] == "q"]
    if qi and lines[qi[0]]["in"]:
        i = qi[0]
        q = lines[i]
        j = rnd.randrange(len(q["in"]))
        r = rnd.choice(("in", "out"))
        cur, oth = q[r][j], q["out" if r == "in" else "in"][j]
        cands = sorted(n for n in nodes if n not in (cur, oth) and nodes[n]["sort"] == nodes[cur]["sort"])
        if cands:
            m = copy()
            m[i][r] = list(q[r])
            m[i][r][j] = rnd.choice(cands)
            muts.append(("q-root", i, m))
    # binding kinds: q-swap, q-empty, d-rename
    if qi and lines[qi[0]]["in"]:
        i = qi[0]
        q = lines[i]
        tid = tree_ids(nodes)
        # a pair of equal trees is a true claim, not a fault
        js = [j for j in range(len(q["in"])) if tid[q["in"][j]] != tid[q["out"][j]]]
        for j in rnd.sample(js, min(a.per, len(js))):
            r = rnd.choice(("in", "out"))
            m = copy()
            m[i][r] = list(q[r])
            m[i][r][j] = q["out" if r == "in" else "in"][j]
            m[i]["by"] = list(q["by"])
            m[i]["by"][j] = -1
            muts.append(("q-swap", i, m))
        m = copy()
        m[i]["in"], m[i]["out"], m[i]["by"] = [], [], []
        muts.append(("q-empty", i, m))
        csides = {o[k] for o in lines if o["t"] == "c" for k in ("a", "b")}
        reach = cone(nodes, list(q["in"]) + list(q["out"]), {})
        names = {lines[d["line"]]["text"] for d in nodes.values()
                 if d["line"] is not None and d["op"] == "atom" and lines[d["line"]]["t"] == "d"}
        cands = sorted(n for n in reach if nodes[n]["line"] is not None and nodes[n]["op"] == "atom"
                       and lines[nodes[n]["line"]]["t"] == "d" and n not in csides)
        for n in rnd.sample(cands, min(a.per, len(cands))):
            m = copy()
            j = nodes[n]["line"]
            new = m[j]["text"] + "'"
            while new in names:
                new += "'"
            m[j]["text"] = new
            muts.append(("d-rename", j, m))
    return muts


def cited(o):
    out = []
    for k in ("args", "chain", "by", "hints") if o["t"] != "d" else ():
        if k == "args" and o["t"] not in ("c",):
            continue
        out += [x for x in o.get(k, []) if x >= 0]
    v = o.get("view", [])
    out += [v[j + 2] for j in range(0, len(v), 3) if v[j + 2] >= 0]
    return out


def other(f, n, rnd):
    """A fact id other than f, below n."""
    if n < 2:
        return -1 if f >= 0 else None
    g = rnd.randrange(n - 1)
    return g if g < f else g + 1


def make(a):
    rnd = random.Random(a.seed)
    lines, fid = read(a.log)
    if lines[0].get("input"):
        lines[0] = dict(lines[0], input=os.path.abspath(a.input))
    base = os.path.basename(a.log).rsplit(".", 1)[0]
    os.makedirs(a.out, exist_ok=True)
    with open(os.path.join(a.out, base + ".files.json"), "w") as w:
        json.dump({"input": os.path.abspath(a.input), "output": os.path.abspath(a.output)}, w)
    later = {}  # fact id -> some line citing it
    for i, o in enumerate(lines):
        for f in cited(o):
            later.setdefault(f, i)
    muts = []
    # drop-cited
    cands = [i for i, o in enumerate(lines) if fid[i] is not None and fid[i] in later]
    for i in rnd.sample(cands, min(a.per, len(cands))):
        m = lines[:i] + lines[i + 1:]
        muts.append(("drop-cited", i, m))
    # cong-arg
    cands = [(i, k, j) for i, o in enumerate(lines) if o["t"] in ("c", "v")
             for k in (("args",) if o["t"] == "c" else ("by",))
             for j, x in enumerate(o[k]) if x >= 0]
    for i, k, j in rnd.sample(cands, min(a.per, len(cands))):
        m = [dict(o) for o in lines]
        m[i][k] = list(m[i][k])
        m[i][k][j] = other(m[i][k][j], fid[i], rnd)
        muts.append(("cong-arg", i, m))
    # chain
    cands = [i for i, o in enumerate(lines) if o["t"] == "t" and len(o["chain"]) >= 2]
    for i in rnd.sample(cands, min(a.per, len(cands))):
        m = [dict(o) for o in lines]
        ch = list(m[i]["chain"])
        del ch[rnd.randrange(len(ch))]
        m[i]["chain"] = ch
        muts.append(("chain", i, m))
    # view
    cands = [(i, j) for i, o in enumerate(lines) if o.get("view")
             for j in range(2, len(o["view"]), 3) if o["view"][j] >= 0]
    for i, j in rnd.sample(cands, min(a.per, len(cands))):
        m = [dict(o) for o in lines]
        v = list(m[i]["view"])
        v[j] = other(v[j], fid[i], rnd)
        m[i]["view"] = v
        muts.append(("view", i, m))
    # q-by
    qi = [i for i, o in enumerate(lines) if o["t"] == "q"]
    if qi and lines[qi[0]]["by"]:
        i = qi[0]
        m = [dict(o) for o in lines]
        by = list(m[i]["by"])
        j = rnd.randrange(len(by))
        nf = sum(1 for x in fid if x is not None)
        by[j] = other(by[j], nf, rnd) if by[j] >= 0 else (nf - 1 if nf else 0)
        m[i]["by"] = by
        muts.append(("q-by", i, m))
    muts += node_mutants(a, lines, fid, rnd)
    for k, (kind, i, m) in enumerate(muts):
        if any(x is None for o in m for x in o.get("by", []) + o.get("args", []) if isinstance(x, (int, type(None)))):
            continue
        p = os.path.join(a.out, "%s.%s.%d.elab" % (base, kind, k))
        with open(p, "w") as w:
            for o in m:
                w.write(json.dumps(o, separators=(",", ":")) + "\n")
    print("mutants: %d" % len(muts))


def check(a):
    bad = 0
    n = 0
    kinds = {}
    for f in sorted(os.listdir(a.out)):
        if not f.endswith(".elab"):
            continue
        n += 1
        base, kind = f.rsplit(".", 3)[:2]
        p = os.path.join(a.out, f)
        with open(os.path.join(a.out, base + ".files.json")) as h:
            files = json.load(h)
        out = subprocess.run([a.exe, "--input", files["input"], "--output", files["output"], p],
                             capture_output=True, text=True).stdout
        ok = "verdict: rejected" in out
        kinds.setdefault(kind, [0, 0])[0 if ok else 1] += 1
        if not ok:
            bad += 1
            print("NOT REJECTED: " + f)
    for k in sorted(kinds):
        print("faults.%s: rejected=%d accepted=%d" % (k, kinds[k][0], kinds[k][1]))
    print("faults: %d  accepted: %d" % (n, bad))
    return 1 if bad or not n else 0


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("make")
    m.add_argument("log")
    m.add_argument("out")
    m.add_argument("--per", type=int, default=2)
    m.add_argument("--seed", type=int, default=1)
    m.add_argument("--input", required=True, help="the claim's input term file")
    m.add_argument("--output", required=True, help="the claim's output term file")
    c = sub.add_parser("check")
    c.add_argument("out")
    c.add_argument("--exe", default=os.path.join(ROOT, ".lake/build/bin/sea-arena-echeck"))
    a = ap.parse_args()
    return make(a) if a.cmd == "make" else check(a)


if __name__ == "__main__":
    sys.exit(main() or 0)
