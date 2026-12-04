#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The fallback's cost (a measurement, outside the theorems).

  fb-measure.py CORPUS_DIR ELAB_DIR [-j 2] [--every N] [--timeout S] -- VCHECK_ARGS...

Runs sea-arena-vcheck with VCHECK_ARGS (e.g. `--fast-off bool`,
`--bool-depth 1`) on the elaborated logs ELAB_DIR/<name>.elab (as
vcheck-sweep.py keeps them) of every N-th log of CORPUS_DIR (sorted by
name), with the log's term files. One line per log: verdict, the class
counts, the fallback's SAT calls (unsat = refuted), the calls stopped by
the conflict limit (limit-hit), the most conflicts of one call, the SAT
time and the check time; then the totals (max-conflicts: the most of any
log). A run over the timeout is `timeout`.

Each run is its own process group (sea-arena-vcheck and its CaDiCaL)
with a TMPDIR of its own: a run over the timeout is killed as a group
and its temporary files (the CNF, the LRAT proof) are removed.
"""

import argparse
import concurrent.futures as cf
import os
import re
import signal
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(os.path.dirname(HERE), ".lake", "build", "bin")


def one(name, a):
    src = os.path.join(a.corpus, name)
    cmd = [os.path.join(BIN, "sea-arena-vcheck")] + a.vargs + [
        "--input", src + ".in.terms", "--output", src + ".out.terms", os.path.join(a.elab, name + ".elab")]
    with tempfile.TemporaryDirectory(prefix="fb-measure-") as tmp:
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                             start_new_session=True, env=dict(os.environ, TMPDIR=tmp))
        try:
            out = p.communicate(timeout=a.timeout)[0]
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
            return name, "timeout", "", 0, 0, 0.0, 0.0, 0, 0
    v = re.search(r"^verdict: (\S+)", out, re.M)
    c = re.search(r"^classes:(.*)$", out, re.M)
    f = re.search(r"^fallback: sat-calls=(\d+) unsat=(\d+) limit-hit=(\d+) max-conflicts=(\d+) time=([\d.]+)",
                  out, re.M)
    t = re.search(r"^time.check: ([\d.]+)", out, re.M)
    return (name, v.group(1) if v else "-", c.group(1).strip() if c else "",
            int(f.group(1)) if f else 0, int(f.group(2)) if f else 0,
            float(f.group(5)) if f else 0.0, float(t.group(1)) if t else 0.0,
            int(f.group(3)) if f else 0, int(f.group(4)) if f else 0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("elab")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--every", type=int, default=1)
    ap.add_argument("--timeout", type=float, default=600)
    argv = sys.argv[1:]
    vargs = argv[argv.index("--") + 1:] if "--" in argv else []
    a = ap.parse_args(argv[:argv.index("--")] if "--" in argv else argv)
    a.vargs = vargs
    names = sorted(f[:-4] for f in os.listdir(a.corpus) if f.endswith(".log"))[::a.every]
    names = [n for n in names if os.path.exists(os.path.join(a.elab, n + ".elab"))]
    res = []
    with cf.ThreadPoolExecutor(a.j) as ex:
        for r in ex.map(lambda n: one(n, a), names):
            res.append(r)
            print("%s: verdict=%s sat-calls=%d unsat=%d limit-hit=%d max-conflicts=%d time.sat=%.3f time.check=%.3f classes:%s"
                  % (r[0], r[1], r[3], r[4], r[7], r[8], r[5], r[6], " " + r[2] if r[2] else ""), flush=True)
    acc = sum(1 for r in res if r[1] == "checked")
    print("logs: %d  checked: %d  timeout: %d  other: %d" % (
        len(res), acc, sum(1 for r in res if r[1] == "timeout"), len(res) - acc - sum(1 for r in res if r[1] == "timeout")))
    print("sat-calls: %d  unsat: %d  limit-hit: %d  max-conflicts: %d  time.sat: %.2f s  time.check: %.2f s" % (
        sum(r[3] for r in res), sum(r[4] for r in res), sum(r[7] for r in res), max([r[8] for r in res] or [0]),
        sum(r[5] for r in res), sum(r[6] for r in res)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
