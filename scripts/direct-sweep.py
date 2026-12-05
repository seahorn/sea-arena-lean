#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The direct path against the elaborated path on a corpus.

  direct-sweep.py CORPUS_DIR OUT_DIR [-j 2] [--only NAME ...]

Per log (with its term files next to it): `sea-arena-vcheck --arena`
(the direct path), then sea-arena-elab and sea-arena-vcheck on the
elaborated log (the elaborated path; OUT/<name>.elab, removed after the
run unless --keep). Each run under /usr/bin/time (wall seconds, peak RSS).
Writes OUT/direct-sweep.tsv (one line per log) and prints a summary:
verdicts of both paths, disagreements, the kinds of the direct path's
rejections, total and largest times, peak memory.
"""

import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(os.path.dirname(HERE), ".lake", "build", "bin")


def timed(cmd, out):
    """(stdout, wall seconds, peak RSS in KB) of cmd under /usr/bin/time."""
    tf = out + ".time"
    p = subprocess.run(["/usr/bin/time", "-f", "%e %M", "-o", tf] + cmd, capture_output=True, text=True)
    try:
        w, m = open(tf).read().split()[-2:]
        os.remove(tf)
        return p.stdout, float(w), int(m)
    except (OSError, ValueError):
        return p.stdout, 0.0, 0


def verdict(out):
    m = re.search(r"^verdict: ([\w-]+)", out, re.M)
    v = m.group(1) if m else "none"
    k = re.search(r"^error: \[([^\]]+)\]", out, re.M)
    return v + ("/" + k.group(1) if k else "")


def one(name, a):
    src = os.path.join(a.corpus, name)
    files = ["--input", src + ".in.terms", "--output", src + ".out.terms"]
    tag = os.path.join(a.out, name)
    d, dw, dm = timed([os.path.join(BIN, "sea-arena-vcheck"), "--arena", src + ".log"] + files, tag + ".d")
    el = tag + ".elab"
    _, ew, em = timed([os.path.join(BIN, "sea-arena-elab")] + files + [src + ".log", "-o", el], tag + ".e")
    if os.path.exists(el):
        v, vw, vm = timed([os.path.join(BIN, "sea-arena-vcheck")] + files + [el], tag + ".v")
        vv = verdict(v)
        if not a.keep:
            os.remove(el)
    else:
        vv, vw, vm = "no-elab", 0.0, 0
    return name, verdict(d), vv, dw, dm, ew, em, vw, vm


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("out")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--keep", action="store_true", help="keep the elaborated logs")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    names = sorted(f[:-4] for f in os.listdir(a.corpus)
                   if f.endswith(".log") and os.path.exists(os.path.join(a.corpus, f[:-4] + ".in.terms")))
    if a.only:
        names = [n for n in names if n in a.only]
    rows = []
    with cf.ThreadPoolExecutor(a.j) as ex:
        for r in ex.map(lambda n: one(n, a), names):
            rows.append(r)
    with open(os.path.join(a.out, "direct-sweep.tsv"), "w") as fh:
        fh.write("name\tdirect\telab\tdirect_s\tdirect_kb\telab_s\telab_kb\tvcheck_s\tvcheck_kb\n")
        for r in rows:
            fh.write("\t".join(str(x) for x in r) + "\n")
    n = len(rows)
    dch = sum(r[1] == "checked" for r in rows)
    ech = sum(r[2] == "checked" for r in rows)
    print("logs: %d" % n)
    print("direct checked: %d; elaborated checked: %d" % (dch, ech))
    kinds = {}
    for r in rows:
        if r[1] != "checked":
            kinds[r[1]] = kinds.get(r[1], 0) + 1
    print("direct not checked: %s" % (", ".join("%s=%d" % kv for kv in sorted(kinds.items())) or "none"))
    dis = [r for r in rows if (r[1] == "checked") != (r[2] == "checked")]
    print("disagreements: %d%s" % (len(dis), "".join("\n  %s: direct %s, elaborated %s" % (r[0], r[1], r[2]) for r in dis[:20])))
    td = sum(r[3] for r in rows)
    te = sum(r[5] + r[7] for r in rows)
    print("time: direct %.1f s, elaborated (elab + vcheck) %.1f s (%.1fx)" % (td, te, te / td if td else 0))
    big = max(rows, key=lambda r: r[5] + r[7]) if rows else None
    if big:
        print("largest elaborated: %s: direct %.2f s %d KB; elab %.2f s %d KB + vcheck %.2f s %d KB"
              % (big[0], big[3], big[4], big[5], big[6], big[7], big[8]))
    print("peak memory: direct %d KB; elab %d KB; vcheck %d KB" %
          (max((r[4] for r in rows), default=0), max((r[6] for r in rows), default=0), max((r[8] for r in rows), default=0)))
    return 1 if dis else 0


if __name__ == "__main__":
    sys.exit(main())
