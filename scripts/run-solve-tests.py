#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""sea-arena-solve on tests/solve (expected.txt: file, verdict and, when
given, the most CNF clauses, and the most under --no-expand), each again with --no-expand, with
--expand-depth 1, with --bool-share 0 (no Boolean expansion) and with --bool-share 1000000 (the same
verdict) and with --test-corrupt (a flipped model, a proof without its
last step): the checks must reject (verdict unknown, exit 1). An expected kind
instead of a verdict (bad-wide: limit.width) is a term file the reader refuses: exit 2.

The clause bound pins the encoding's use of constants and expansions
(unsat-mulconst: x * 1 and x * 4 against x and x << 2 at 64 bits, a few
dozen clauses; a multiplier over a variable is about 100,000), and of Boolean nodes
(unsat-sext, sat-sext: sign_extend as an expression; unsat-boolexp, sat-boolexp, sat-boolchain: every connective and comparison expanded into the
BoolExpr; with a variable and an equivalence per Boolean node they are about twice as large).
sat-boolchain is a chain of shared Boolean nodes that, expanded without the sharing bound, the
bit-blaster would walk 2^40 times: it must finish within the time limit."""
import re
import os
import subprocess
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
EXE = os.path.join(ROOT, ".lake", "build", "bin", "sea-arena-solve")
DIR = os.path.join(ROOT, "tests", "solve")


def verdict(f, extra):
    p = subprocess.run(["timeout", "60", EXE] + extra + [os.path.join(DIR, f)], capture_output=True, text=True)
    v = [l.split(": ", 1)[1] for l in p.stdout.splitlines() if l.startswith("verdict: ")]
    m = re.search(r"cnf-clauses=(\d+)", p.stdout)
    return (v[0] if v else "none"), p.returncode, (int(m.group(1)) if m else None)


bad = 0
n = 0
for l in open(os.path.join(DIR, "expected.txt")):
    w = l.split()
    if not w:
        continue
    f, exp = w[0], w[1]
    most = int(w[2]) if len(w) > 2 else None
    most_noexp = int(w[3]) if len(w) > 3 else None
    n += 1
    if exp not in ("sat", "unsat"):
        # a file the reader refuses: `error: [<kind>]`, exit 2, no verdict
        p = subprocess.run(["timeout", "60", EXE, os.path.join(DIR, f)], capture_output=True, text=True)
        good = p.returncode == 2 and p.stdout.startswith(f"error: [{exp}]") and "verdict: " not in p.stdout
        bad += 0 if good else 1
        print(f"{'ok ' if good else 'BAD'} {f}: refused with {exp} (rc {p.returncode})")
        continue
    v, rc, cl = verdict(f, [])
    ok = v == exp and rc == {"sat": 10, "unsat": 20}[exp] and (most is None or (cl is not None and cl <= most))
    vn, rcn, cln = verdict(f, ["--no-expand"])
    okn = vn == exp and rcn == rc and (most_noexp is None or (cln is not None and cln <= most_noexp))
    # expansions at most one deep: the same verdict
    p1 = subprocess.run(["timeout", "60", EXE, "--expand-depth", "1", os.path.join(DIR, f)],
                        capture_output=True, text=True).stdout
    m1 = re.search(r"expand-depth=(\d+)", p1)
    okn = okn and ("verdict: " + exp) in p1 and m1 is not None and int(m1.group(1)) <= 1
    for extra in (["--bool-share", "0"], ["--bool-share", "1000000"]):
        vb, rcb, _ = verdict(f, extra)
        okn = okn and vb == exp and rcb == rc
    vc, rcc, _ = verdict(f, ["--test-corrupt"])
    okc = vc == "unknown" and rcc == 1
    if not (ok and okn and okc):
        bad += 1
    print(f"{'ok ' if ok and okn and okc else 'BAD'} {f}: {v} (rc {rc}, {cl} clauses"
          f"{'' if most is None else f', at most {most}'}); --no-expand: {vn} ({cln} clauses{'' if most_noexp is None else f', at most {most_noexp}'}); "
          f"corrupted: {vc} (rc {rcc})")
# the CaDiCaL lookup: a SEA_ARENA_CADICAL that does not exist is an error (exit 2),
# a good one is used and reported
sat = os.path.join(DIR, "sat-bool.terms")
env = dict(os.environ, SEA_ARENA_CADICAL="/nonexistent/cadical")
p = subprocess.run(["timeout", "60", EXE, sat], capture_output=True, text=True, env=env)
good = p.returncode == 2 and "SEA_ARENA_CADICAL" in p.stderr and "does not exist" in p.stderr and "verdict: " not in p.stdout
n += 1
bad += 0 if good else 1
print(f"{'ok ' if good else 'BAD'} SEA_ARENA_CADICAL=/nonexistent: error (rc {p.returncode})")
print(f"solve tests: {n - bad}/{n} pass")
sys.exit(1 if bad else 0)
