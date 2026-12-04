#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The certified checker on a corpus, against sea-arena-echeck.

  vcheck-sweep.py CORPUS_DIR OUT_DIR [-j 2] [--only NAME ...]

Per log: sea-arena-elab (the term files next to the log) into
OUT/<name>.elab, kept (an existing one is reused), then sea-arena-echeck
and sea-arena-vcheck on it. Prints one line per log (verdicts, check
times, the fallback's SAT calls) and a summary: logs accepted by each, verdict disagreements, total
and largest check times, the fallback's SAT calls per class and the calls stopped by the conflict
limit.
"""

import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(os.path.dirname(HERE), ".lake", "build", "bin")


def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout


def field(out, key):
    m = re.search(r"^%s: (\S+)" % re.escape(key), out, re.M)
    return m.group(1) if m else "-"


def one(name, a):
    src = os.path.join(a.corpus, name)
    files = ["--input", src + ".in.terms", "--output", src + ".out.terms"]
    el = os.path.join(a.out, name + ".elab")
    if not os.path.exists(el):
        run([os.path.join(BIN, "sea-arena-elab")] + files + [src + ".log", "-o", el])
    if not os.path.exists(el):
        return name, "no-elab", "-", "-", "-", 0, {}
    e = run([os.path.join(BIN, "sea-arena-echeck")] + files + [el])
    v = run([os.path.join(BIN, "sea-arena-vcheck")] + files + [el])
    m = re.search(r"^fallback: sat-calls=(\d+).*$", v, re.M)
    # the counters of the fallback line: limit-hit=K ... by-class: ac=.. lin=..
    fb = {k: int(x) for k, x in re.findall(r"([\w.-]+)=(\d+)", m.group(0))} if m else {}
    return (name, field(e, "verdict"), field(v, "verdict"),
            field(e, "time.check"), field(v, "time.check"), int(m.group(1)) if m else 0, fb)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("out")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--only", nargs="*")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    names = sorted(f[:-4] for f in os.listdir(a.corpus) if f.endswith(".log"))
    if a.only:
        names = [n for n in names if n in a.only]
    res = []
    with cf.ThreadPoolExecutor(a.j) as ex:
        for r in ex.map(lambda n: one(n, a), names):
            res.append(r)
            print("%s: echeck=%s vcheck=%s time.echeck=%s time.vcheck=%s sat-calls=%d" % r[:6], flush=True)
    ok_e = sum(1 for r in res if r[1] == "partial")
    ok_v = sum(1 for r in res if r[2] in ("partial", "checked"))
    diff = [r[0] for r in res if (r[1] == "partial") != (r[2] in ("partial", "checked"))]
    te = sum(float(r[3]) for r in res if r[3] != "-")
    tv = sum(float(r[4]) for r in res if r[4] != "-")
    me = max((float(r[3]), r[0]) for r in res if r[3] != "-")
    mv = max((float(r[4]), r[0]) for r in res if r[4] != "-")
    print("logs: %d  echeck accepted: %d  vcheck accepted: %d  disagree: %d %s"
          % (len(res), ok_e, ok_v, len(diff), " ".join(diff[:10])))
    print("time.check total: echeck %.2f s  vcheck %.2f s" % (te, tv))
    print("fallback: sat-calls %d in %d logs" % (sum(r[5] for r in res), sum(1 for r in res if r[5])))
    keys = ("limit-hit", "ac", "lin", "slice", "bool", "subst", "cmp", "eval", "fact")
    print("fallback: " + " ".join("%s=%d" % (k, sum(r[6].get(k, 0) for r in res)) for k in keys))
    print("time.check largest: echeck %.3f s (%s)  vcheck %.3f s (%s)" % (me + mv))
    return 0 if not diff and ok_v == len(res) else 1


if __name__ == "__main__":
    sys.exit(main())
