#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Run the replay on tests/logs/*.log and compare with tests/logs/expected.txt
(`<name>: partial` or `<name>: <error kind> <line>`). With --py CHECKER the
Python reference (scripts/py-ref.py --scope m0) must agree too (CHECKER
defaults to $ARENA_CHECK, else $SEA_MLIR/utils/arena-check.py; without
either the differential is skipped), including
the qroots and classes keys. A log with term files next to it
(<name>.in.terms, <name>.out.terms) gets them as --input / --output, in
Lean and Python alike. --write rewrites expected.txt from the Lean
output (review the diff).
"""

import argparse
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LOGS = os.path.join(ROOT, "tests", "logs")


def reference_checker(arg, required=False):
    """The reference checker, sea-mlir's utils/arena-check.py: ARG, else
    $ARENA_CHECK, else $SEA_MLIR/utils/arena-check.py. None when none is
    set (an error if REQUIRED); a path that does not exist is an error."""
    sm = os.environ.get("SEA_MLIR")
    for src, p in (("argument", arg), ("ARENA_CHECK", os.environ.get("ARENA_CHECK")),
                   ("SEA_MLIR", sm and os.path.join(sm, "utils", "arena-check.py"))):
        if p:
            if not os.path.isfile(p):
                sys.exit("%s: %s does not exist (sea-mlir's utils/arena-check.py)" % (src, p))
            return p
    if required:
        sys.exit("the reference checker is needed: pass it as an argument or set ARENA_CHECK"
                 " (the path of sea-mlir's utils/arena-check.py) or SEA_MLIR (a sea-mlir checkout)")
    return None


def summary(out):
    m = re.search(r"^error: \[([^\]]+)\] (?:line (\d+))?", out, re.M)
    if m:
        return "%s %s" % (m.group(1), m.group(2) or "-")
    v = re.search(r"^verdict: (\w+)", out, re.M)
    return v.group(1) if v else "no-verdict"


def terms(log):
    """--input / --output of the term files next to the log, if any."""
    b = log[:-4]
    if os.path.exists(b + ".in.terms") and os.path.exists(b + ".out.terms"):
        return ["--input", b + ".in.terms", "--output", b + ".out.terms"]
    return []


def keys(out):
    return [l for l in out.splitlines() if l.split(":")[0] in ("steps", "qroots", "classes")
            or l.startswith("rule.")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", default=os.path.join(ROOT, ".lake/build/bin/sea-arena-replay"))
    ap.add_argument("--py", help="arena-check.py (default: $ARENA_CHECK, $SEA_MLIR/utils/arena-check.py)")
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    a.py = reference_checker(a.py)
    if a.py is None:
        print("skip: the differential against arena-check.py (set ARENA_CHECK or SEA_MLIR to run it)")
    exp = {}
    ef = os.path.join(LOGS, "expected.txt")
    if os.path.exists(ef):
        for l in open(ef):
            n, _, v = l.strip().partition(": ")
            exp[n] = v
    skip = set()
    sf = os.path.join(LOGS, "py-skip.txt")
    if os.path.exists(sf):
        skip = {l.strip() for l in open(sf) if l.strip() and not l.startswith("#")}
    bad = 0
    got_all = {}
    for f in sorted(os.listdir(LOGS)):
        if not f.endswith(".log"):
            continue
        n = f[:-4]
        log = os.path.join(LOGS, f)
        out = subprocess.run([a.exe] + terms(log) + [log], capture_output=True, text=True,
                             timeout=120).stdout
        got = summary(out)
        got_all[n] = got
        want = n.startswith("ok-") and "partial" or None
        msgs = []
        if not a.write and exp.get(n) != got:
            msgs.append("expected %s" % exp.get(n))
        if want and got != want or n.startswith("bad-") and not got.startswith(tuple("defqxlt")):
            msgs.append("name says %s" % n.split("-")[0])
        if a.py and n not in skip:
            pout = subprocess.run([sys.executable, "-I", os.path.join(HERE, "py-ref.py"), "--checker",
                                   a.py, "--scope", "m0"] + terms(log) + [log],
                                  capture_output=True, text=True).stdout
            if summary(pout) != got:
                msgs.append("python %s" % summary(pout))
            elif keys(pout) != keys(out):
                msgs.append("python keys differ: %s vs %s" % (keys(pout), keys(out)))
        print("%-4s %-28s %s%s" % ("BAD" if msgs else "ok", n, got,
                                   "  (" + "; ".join(msgs) + ")" if msgs else ""))
        bad += bool(msgs)
    if a.write:
        with open(ef, "w") as w:
            for n in sorted(got_all):
                w.write("%s: %s\n" % (n, got_all[n]))
    print("tests: %d  bad: %d" % (len(got_all), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
