#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Elaborates every log of a corpus and checks the elaborated logs.

  elab-sweep.py CORPUS_DIR OUT_DIR [-j 2] [--checker arena-check.py]
                [--view] [--keep] [--only NAME ...]

Per log: sea-arena-elab [--input <name>.in.terms --output <name>.out.terms]
LOG -o OUT/<name>.elab (the term files when they are next to the log), then sea-arena-echeck on
it, then with --view scripts/check-view.py (the reference classes on the
views). Writes OUT/<name>.{elab-out,echeck-out,view-out} and deletes the
.elab unless --keep. Then the summary (scripts/elab-report.py OUT CORPUS,
with the M0 replay's outputs in OUT/../lean if present).
"""

import argparse
import concurrent.futures as cf
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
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


def run(cmd, out):
    with open(out, "w") as f:
        p = subprocess.run(["/usr/bin/time", "-f", "time.wall: %e\nmem.rss-kb: %M"] + cmd,
                           stdout=f, stderr=subprocess.STDOUT)
    return p.returncode


def one(name, a):
    log = os.path.join(a.corpus, name + ".log")
    base = os.path.join(a.out, name)
    el = base + ".elab"
    src = os.path.join(a.corpus, name)
    files = []
    if os.path.exists(src + ".in.terms") and os.path.exists(src + ".out.terms"):
        files = ["--input", src + ".in.terms", "--output", src + ".out.terms"]
    rc = run([os.path.join(ROOT, ".lake/build/bin/sea-arena-elab")] + files + [log, "-o", el],
             base + ".elab-out")
    if rc == 0:
        # an elaborated log refers to the input term file when its source does
        ref = files[:2] if '"input"' in open(el).readline() else []
        # the claim's term files are required (--unbound: no claim)
        run([os.path.join(ROOT, ".lake/build/bin/sea-arena-echeck")] + (files or ["--unbound"]) + [el],
            base + ".echeck-out")
        if a.view:
            run([sys.executable, "-I", os.path.join(HERE, "check-view.py"), "--checker", a.checker]
                + ref + [el], base + ".view-out")
    if not a.keep and os.path.exists(el):
        os.remove(el)
    return name, rc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("out")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--checker", help="arena-check.py (default: $ARENA_CHECK, $SEA_MLIR/utils/arena-check.py)")
    ap.add_argument("--view", action="store_true")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--only", nargs="*")
    a = ap.parse_args()
    a.checker = reference_checker(a.checker, required=a.view)
    os.makedirs(a.out, exist_ok=True)
    names = sorted(f[:-4] for f in os.listdir(a.corpus) if f.endswith(".log"))
    if a.only:
        names = [n for n in names if n in a.only]
    # largest first, so the tail of the run is short
    names.sort(key=lambda n: -os.path.getsize(os.path.join(a.corpus, n + ".log")))
    with cf.ThreadPoolExecutor(a.j) as ex:
        for name, rc in ex.map(lambda n: one(n, a), names):
            if rc:
                print("elab rc=%d %s" % (rc, name))
    print("ran %d logs" % len(names))


if __name__ == "__main__":
    main()
