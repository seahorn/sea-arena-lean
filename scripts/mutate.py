#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Planted faults: mutate arena logs so that a sound replay must reject them.

  mutate.py make CORPUS_DIR OUT_DIR [--per 5]   write OUT_DIR/<log>.<kind>.log
                                                 and OUT_DIR/<...>.expect
  mutate.py check OUT_DIR RUN_DIR...            every mutant rejected with
                                                 the expected kind and line

Kinds (expected rejection):
  merge     an `x n into v` names another live atom w as survivor (x.merge)
  dead      after a kill `x n`, a new d step uses n (d.dead-arg)
  eval      an eval step's b becomes a fresh numeral of another value (e.eval)
  qroot     q's first output root becomes a live atom (q.class)
  cycle     an `e a b` (class bool) whose b is a fresh `and a a` (e.cycle;
            the full Python checker may reject it earlier by its bool class)
Each mutant changes one step; the expected line is that step's line.
"""

import json
import os
import random
import re
import sys


def steps(path):
    with open(path) as f:
        return [l.rstrip("\n") for l in f]


def objs(lines):
    return [json.loads(l) if l.strip() else None for l in lines]


def max_id(os_):
    return max(o["id"] for o in os_ if o and o.get("t") == "d")


def live_atoms(os_, upto, sort=None):
    """Atom ids defined before index upto and not killed before it."""
    killed = {o["id"] for o in os_[:upto] if o and o.get("t") == "x"}
    return [o["id"] for o in os_[:upto] if o and o.get("t") == "d" and o["op"] == "atom"
            and o["id"] not in killed and (sort is None or o["sort"] == sort)]


def mutants(lines, rnd):
    os_ = objs(lines)
    sorts = {o["id"]: o["sort"] for o in os_ if o and o.get("t") == "d"}
    fresh = max_id(os_) + 1
    out = {}
    # merge
    xs = [i for i, o in enumerate(os_) if o and o.get("t") == "x" and "into" in o]
    if xs:
        i = rnd.choice(xs)
        o = dict(os_[i])
        cand = [a for a in live_atoms(os_, i) if a not in (o["id"], o["into"])]
        if cand:
            o["into"] = rnd.choice(cand)
            out["merge"] = (lines[:i] + [json.dumps(o, separators=(",", ":"))] + lines[i + 1:],
                            "x.merge", i + 1)
    # dead: a d step using a killed node, right after the kill
    ks = [i for i, o in enumerate(os_) if o and o.get("t") == "x" and "into" not in o]
    if ks:
        i = rnd.choice(ks)
        n = os_[i]["id"]
        d = {"t": "d", "id": fresh, "op": "not", "sort": "bool", "args": [n]}
        out["dead"] = (lines[:i + 1] + [json.dumps(d, separators=(",", ":"))] + lines[i + 1:],
                       "d.dead-arg", i + 2)
    # eval: b := a fresh numeral of another value, defined just before
    es = [i for i, o in enumerate(os_) if o and o.get("t") == "e" and o.get("class") == "eval"
          and re.fullmatch(r"bv\d+", sorts.get(o["b"], ""))]
    if es:
        i = rnd.choice(es)
        o = dict(os_[i])
        srt = sorts[o["b"]]
        bdef = next((p for p in os_ if p and p.get("t") == "d" and p["id"] == o["b"]), None)
        val = int(bdef["val"]) + 1 if bdef and bdef["op"] == "num" else 12345
        d = {"t": "d", "id": fresh, "op": "num", "sort": srt,
             "val": str(val % (1 << int(srt[2:]))), "args": []}
        o["b"] = fresh
        out["eval"] = (lines[:i] + [json.dumps(d, separators=(",", ":")),
                                    json.dumps(o, separators=(",", ":"))] + lines[i + 1:],
                       "e.eval", i + 2)
    # qroot
    qi = next(i for i, o in enumerate(os_) if o and o.get("t") == "q")
    q = dict(os_[qi])
    cand = [a for a in live_atoms(os_, qi, "bool") if a not in q["out"] and a not in q["in"]]
    if cand and q["out"]:
        q["out"] = [rnd.choice(cand)] + q["out"][1:]
        out["qroot"] = (lines[:qi] + [json.dumps(q, separators=(",", ":"))] + lines[qi + 1:],
                        "q.class", qi + 1)
    # cycle: right before q, a live bool atom a, d and(a, a), e a (and a a)
    cand = live_atoms(os_, qi, "bool")
    if cand:
        a = rnd.choice(cand)
        d = {"t": "d", "id": fresh, "op": "and", "sort": "bool", "args": [a, a]}
        fid = 1 + max([o["id"] for o in os_ if o and o.get("t") in ("e", "f")] or [0])
        e = {"t": "e", "id": fid, "a": a, "b": fresh, "rule": "bool.forged", "class": "bool",
             "hints": []}
        out["cycle"] = (lines[:qi] + [json.dumps(d, separators=(",", ":")),
                                      json.dumps(e, separators=(",", ":"))] + lines[qi:],
                        "e.cycle", qi + 2)
    return out


def make(corpus, outdir, per):
    os.makedirs(outdir, exist_ok=True)
    rnd = random.Random(20261201)
    logs = sorted(f for f in os.listdir(corpus) if f.endswith(".log"))
    # small and medium logs: the mutants are cheap to replay
    logs = [f for f in logs if os.path.getsize(os.path.join(corpus, f)) < 2_000_000]
    have = {}
    for f in rnd.sample(logs, len(logs)):
        lines = steps(os.path.join(corpus, f))
        for kind, (ls, exp, line) in mutants(lines, rnd).items():
            if have.get(kind, 0) >= per:
                continue
            have[kind] = have.get(kind, 0) + 1
            base = os.path.join(outdir, "%s.%s" % (f[:-4], kind))
            with open(base + ".log", "w") as w:
                w.write("\n".join(ls) + "\n")
            with open(base + ".expect", "w") as w:
                w.write("%s %d\n" % (exp, line))
        if all(have.get(k, 0) >= per for k in ("merge", "dead", "eval", "qroot", "cycle")):
            break
    print("mutants:", have)


def check(outdir, runs):
    bad = 0
    for f in sorted(os.listdir(outdir)):
        if not f.endswith(".expect"):
            continue
        exp_kind, exp_line = open(os.path.join(outdir, f)).read().split()
        for r in runs:
            out = open(os.path.join(r, f[:-7] + ".out")).read()
            m = re.search(r"^error: \[([^\]]+)\] line (\d+)", out, re.M)
            got = (m.group(1), m.group(2)) if m else None
            ok = "verdict: rejected" in out and got == (exp_kind, exp_line)
            print("%-4s %-60s %-8s expect %s line %s, got %s" % (
                "ok" if ok else "BAD", f[:-7], os.path.basename(r.rstrip("/")),
                exp_kind, exp_line, got))
            bad += not ok
    print("bad:", bad)
    return 1 if bad else 0


if __name__ == "__main__":
    if sys.argv[1] == "make":
        per = int(sys.argv[sys.argv.index("--per") + 1]) if "--per" in sys.argv else 5
        make(sys.argv[2], sys.argv[3], per)
    else:
        sys.exit(check(sys.argv[2], sys.argv[3:]))
