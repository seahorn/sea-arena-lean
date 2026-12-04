#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Compare a Lean sweep with a Python reference sweep (scripts/sweep.py).

  compare.py LEAN_DIR PY_DIR [--bound PY_BOUND_DIR]

Agreement keys: the verdict; on rejection the error kind and log line; on
acceptance steps, rule.* counts, unchecked.m0, unchecked, qroots (the class
of each q root, by its minimum node id) and classes (count and digest of
the whole final partition). --bound: the reference verdicts of the full
Python checker (every class and the SMT-LIB binding): an ok there must be a
partial here; a rejection there must be a rejection here unless its kind is
outside M0 (e.ac, e.lin, e.slice, e.bool, e.subst, e.cmp, f.lin, q.bind-*, programs).
Also prints wall time and peak RSS totals and the largest log's.
"""

import argparse
import os
import re

KEYS = ("verdict", "steps", "unchecked.m0", "unchecked", "qroots", "classes")
OUTSIDE_M0 = ("e.ac", "e.lin", "e.slice", "e.bool", "e.subst", "e.cmp", "f.lin", "q.bind-in", "q.bind-out",
              "q.not-bool", "e.program", "f.program", "e.rule-id", "f.rule-id", "rules.")


def parse(path):
    d = {}
    with open(path) as f:
        for line in f:
            k, _, v = line.rstrip("\n").partition(": ")
            if k == "error":
                m = re.match(r"\[([^\]]+)\] (?:line (\d+))?", v)
                d["error"] = (m.group(1), m.group(2)) if m else (v, None)
            elif k.startswith("rule.") or k in KEYS:
                d[k] = v
    return d


def times(dirpath):
    t = {}
    for f in os.listdir(dirpath):
        if f.endswith(".time"):
            rc, s, kb = open(os.path.join(dirpath, f)).read().split()
            t[f[:-5]] = (int(rc), float(s), int(kb))
    return t


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lean")
    ap.add_argument("py")
    ap.add_argument("--bound")
    a = ap.parse_args()
    lt, pt = times(a.lean), times(a.py)
    names = sorted(set(lt) | set(pt))
    bad = 0
    for n in names:
        if n not in lt or n not in pt:
            print("missing:", n)
            bad += 1
            continue
        L = parse(os.path.join(a.lean, n + ".out"))
        P = parse(os.path.join(a.py, n + ".out"))
        keys = ["verdict", "error"] if "error" in P or "error" in L else \
            sorted(k for k in set(L) | set(P) if k != "error")
        diff = [(k, L.get(k), P.get(k)) for k in keys if L.get(k) != P.get(k)]
        if diff:
            bad += 1
            print("DIFF %s: %s" % (n, diff))
        if a.bound:
            B = parse(os.path.join(a.bound, n + ".out"))
            if B.get("verdict") == "ok" and L.get("verdict") != "partial":
                bad += 1
                print("BOUND %s: reference ok, lean %s" % (n, L.get("verdict")))
            if B.get("verdict") == "rejected" and L.get("verdict") != "rejected" \
                    and not B["error"][0].startswith(OUTSIDE_M0):
                bad += 1
                print("BOUND %s: reference %s, lean %s" % (n, B["error"], L.get("verdict")))
    verd = {}
    for n in names:
        if n in lt:
            v = parse(os.path.join(a.lean, n + ".out")).get("verdict")
            verd[v] = verd.get(v, 0) + 1
    print("logs: %d  disagreements: %d  lean verdicts: %s" % (len(names), bad, verd))
    big = max(names, key=lambda n: lt.get(n, (0, 0, 0))[1])
    for lab, t in (("lean", lt), ("python", pt)):
        print("%-7s total %.1f s  max rss %d MB  largest-time log %s: %.2f s %d MB" % (
            lab, sum(v[1] for v in t.values()), max(v[2] for v in t.values()) // 1024,
            big, t[big][1], t[big][2] // 1024))
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
