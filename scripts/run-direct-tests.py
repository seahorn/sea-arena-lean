#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Tests of the direct path (`sea-arena-vcheck --arena`, docs/Proof.md,
"Direct checking") against tests/direct/expected.txt.

Logs: tests/direct/*.log and the logs of tests/logs that have term files.
Per log, the line is `<name>: direct <summary> | no-fallback <summary> |
elab <summary>`, then `| <flags> <summary>` when <name>.flags lists
extra flags of a further direct run, a summary being `checked`, or `<kind> <line>` for a
rejection, with `outside` before the kind of an exit-5 verdict (outside
the fast path). `elab` is the elaborated path (sea-arena-elab, then
sea-arena-vcheck) on the same log.

The property the runner pins besides the expected lines: whenever the
direct path accepts a log, the elaborated path accepts it too, and an exit
code is the one of its verdict. --write rewrites the expected file (review
the diff).
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DIRECT = os.path.join(ROOT, "tests", "direct")
LOGS = os.path.join(ROOT, "tests", "logs")
BIN = os.path.join(ROOT, ".lake", "build", "bin")
VCHECK = os.path.join(BIN, "sea-arena-vcheck")
TIMEOUT = 60
EXIT = {"checked": 0, "rejected": 1, "partial": 4, "outside-fast-path": 5}


def terms(log):
    b = log[:-4]
    return ["--input", b + ".in.terms", "--output", b + ".out.terms"]


def run(cmd):
    """The summary of a sea-arena-vcheck run."""
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "timeout"
    v = re.search(r"^verdict: ([\w-]+)", p.stdout, re.M)
    if not v or EXIT.get(v.group(1)) != p.returncode:
        return "bad-exit-%d" % p.returncode
    m = re.search(r"^error: \[([^\]]+)\] (?:line (\d+))?", p.stdout, re.M)
    s = "%s %s" % (m.group(1), m.group(2) or "-") if m else v.group(1)
    return ("outside " + s) if v.group(1) == "outside-fast-path" else s


def logs():
    out = []
    for d in (DIRECT, LOGS):
        for f in sorted(os.listdir(d)):
            if f.endswith(".log") and os.path.exists(os.path.join(d, f[:-4] + ".in.terms")):
                out.append(os.path.join(d, f))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    ef = os.path.join(DIRECT, "expected.txt")
    exp = {}
    if os.path.exists(ef):
        for l in open(ef):
            n, _, v = l.strip().partition(": ")
            exp[n] = v
    tmp = tempfile.mkdtemp(prefix="direct-tests.")
    got_all, bad = {}, 0
    for log in logs():
        n = os.path.basename(log)[:-4]
        if os.path.dirname(log) == LOGS:
            n = "logs/" + n
        d = run([VCHECK, "--arena", log] + terms(log))
        nf = run([VCHECK, "--no-fallback", "--arena", log] + terms(log))
        el = os.path.join(tmp, os.path.basename(log) + ".elab")
        p = subprocess.run([os.path.join(BIN, "sea-arena-elab")] + terms(log) + [log, "-o", el],
                           capture_output=True, text=True, timeout=TIMEOUT)
        e = run([VCHECK] + terms(log) + [el]) if p.returncode == 0 else "elab-rejected"
        got = "direct %s | no-fallback %s | elab %s" % (d, nf, e)
        ff = log[:-4] + ".flags"
        if os.path.exists(ff):
            fl = open(ff).read().split()
            got += " | %s %s" % (" ".join(fl), run([VCHECK] + fl + ["--arena", log] + terms(log)))
        got_all[n] = got
        msgs = []
        if d == "checked" and e != "checked":
            msgs.append("the direct path accepts a log the elaborated path does not")
        if not a.write and exp.get(n) != got:
            msgs.append("expected %s" % exp.get(n))
        if msgs:
            bad += 1
            print("FAIL %s: %s (%s)" % (n, got, "; ".join(msgs)))
    if a.write:
        with open(ef, "w") as fh:
            for n in sorted(got_all):
                fh.write("%s: %s\n" % (n, got_all[n]))
        print("wrote %s (%d logs)" % (ef, len(got_all)))
    missing = set(exp) - set(got_all)
    for n in sorted(missing):
        bad += 1
        print("FAIL %s: expected, not run" % n)
    print("direct tests: %d logs, %d failures" % (len(got_all), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
