#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Run one checker configuration over a corpus of arena logs.

  sweep.py MODE CORPUS_DIR OUT_DIR [-j 2] [--only NAME ...]

MODE:
  lean       .lake/build/bin/sea-arena-replay LOG
  py-m0      scripts/py-ref.py --scope m0 (cong/eval only, no binding)
  py-full    scripts/py-ref.py --scope full (every class, no binding)
  py-bound   arena-check.py LOG --input --output --rules --no-programs
             (the reference verdict: every class and the SMT-LIB binding)

With term files next to a log (<name>.in.terms, <name>.out.terms) every
mode gets them as --input / --output (the terms binding: they fix the
sorts of the log's foreign nodes and atoms; py-bound also binds the roots).

Writes OUT_DIR/<name>.out (stdout+stderr), and OUT_DIR/<name>.time with
"<rc> <wall s> <max rss KB>" (GNU time). --checker: the Python checker.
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


def terms(base):
    """--input / --output of the term files next to the log, if any."""
    if os.path.exists(base + ".in.terms") and os.path.exists(base + ".out.terms"):
        return ["--input", base + ".in.terms", "--output", base + ".out.terms"]
    return []


def command(mode, base, checker, exe):
    log = base + ".log"
    if mode == "lean":
        return [exe] + terms(base) + [log]
    if mode in ("py-m0", "py-full"):
        return [sys.executable, "-I", os.path.join(HERE, "py-ref.py"), "--checker",
                checker, "--scope", mode[3:]] + terms(base) + [log]
    if mode == "py-bound":
        files = terms(base) or ["--input", base + ".in.smt2", "--output", base + ".out.smt2"]
        return [sys.executable, "-I", checker, log] + files + [
            "--rules", base + ".rules.json", "--no-programs"]
    raise SystemExit("unknown mode " + mode)


def run(mode, base, out, checker, exe):
    name = os.path.basename(base)
    tf = os.path.join(out, name + ".time")
    with open(os.path.join(out, name + ".out"), "w") as f:
        p = subprocess.run(["/usr/bin/time", "-f", "%e %M", "-o", tf + ".tmp"]
                           + command(mode, base, checker, exe),
                           stdout=f, stderr=subprocess.STDOUT)
    with open(tf + ".tmp") as f:
        t = f.read().strip().splitlines()[-1]
    os.remove(tf + ".tmp")
    with open(tf, "w") as f:
        f.write("%d %s\n" % (p.returncode, t))
    return name


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode")
    ap.add_argument("corpus")
    ap.add_argument("out")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--checker", help="arena-check.py (default: $ARENA_CHECK, $SEA_MLIR/utils/arena-check.py)")
    ap.add_argument("--exe", default=os.path.join(ROOT, ".lake/build/bin/sea-arena-replay"))
    a = ap.parse_args()
    a.checker = reference_checker(a.checker, required=a.mode.startswith("py"))
    os.makedirs(a.out, exist_ok=True)
    bases = sorted(os.path.join(a.corpus, f[:-4]) for f in os.listdir(a.corpus)
                   if f.endswith(".log"))
    if a.only:
        bases = [b for b in bases if os.path.basename(b) in a.only]
    # largest first, so the long runs do not end the sweep alone
    bases.sort(key=lambda b: -os.path.getsize(b + ".log"))
    with cf.ThreadPoolExecutor(a.j) as ex:
        for _ in ex.map(lambda b: run(a.mode, b, a.out, a.checker, a.exe), bases):
            pass
    print("ran %d logs" % len(bases))


if __name__ == "__main__":
    main()
