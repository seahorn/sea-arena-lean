#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The layer arrays (format version 2) on tests/arrays, against
tests/arrays/expected.txt.

Per arena log (*.log): sea-arena-elab, then sea-arena-vcheck on the
elaborated log; the line is `<name>: <elab summary> | <vcheck summary>`.
Per hand-written elaborated log (*.elab, attacks on the certified checker):
`<name>: - | <vcheck summary>`. Per elaborated log (of an arena log, or
hand-written): `nofb-<name>: - | <sea-arena-vcheck --no-fallback
summary>`, the class procedures alone (which array steps the class array
decides without the fallback). ECHECK logs: `echeck-<name>: <elab
summary> | <sea-arena-echeck --unbound summary>`. REPLAY logs:
`replay-<name>: <sea-arena-replay summary> | unchecked.m0: <kinds>`. A
summary is the verdict, or the rejection's kind and line. The logs come
from the tests of arrays of the sea-mlir arena checker
(utils/arena-check.py) and mutations of them (a wrong stored value, a
wrong index, a wrong sort, a missing or unsupported layer). Names: a log
the reference accepts is checked unless the expected file says why not;
`bad-`, `-wrongval`, `el-` logs are attacks and must be rejected.
--write rewrites the expected file (review the diff); --bin DIR runs
other binaries (e.g. a base build).
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DIR = os.path.join(ROOT, "tests", "arrays")
TIMEOUT = 60
# attacks: rejected whatever the checker supports
ATTACKS = re.compile(r"^(bad-|el-)|-wrongval$|^(self-other|squash-reorder|ite-wrongarm|consteq-true|"
                     r"uncited-skip|ptr-skip-noptr|class-noext|noext|file-layer|v1-ext|v3|layer-|terms-)")


# arena logs also run through the direct path (`sea-arena-vcheck --arena`)
DIRECT = ["ptr-skip"]
# arena logs whose elaborated log also runs through sea-arena-echeck
# --unbound (it counts ack steps; it does not read array sorts in term files)
ECHECK = ["ack-ok"]
# arena logs also run through sea-arena-replay (M0): its verdict and the
# kinds M0 leaves unchecked (`unchecked.m0`, none when it decides them all)
REPLAY = ["ack-ptr", "ack-ptr-offset", "ack-ptr-diff", "ack-ptr-neg-stride", "ack-ptr-hex-stride",
          "bad-ack-ptr-hex-k", "ack-ptr-noerasure",
          "bad-ack-mul-const"]


def run(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "verdict: timeout\n"
    return p.stdout


def summary(out):
    m = re.search(r"^error: \[([^\]]+)\] (?:line (\d+))?", out, re.M)
    if m:
        return "%s %s" % (m.group(1), m.group(2) or "-")
    v = re.search(r"^verdict: (\w+)", out, re.M)
    return v.group(1) if v else "no-verdict"


def terms(base):
    if os.path.exists(base + ".in.terms") and os.path.exists(base + ".out.terms"):
        return ["--input", base + ".in.terms", "--output", base + ".out.terms"]
    return ["--unbound"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--bin", default=os.path.join(ROOT, ".lake", "build", "bin"))
    a = ap.parse_args()
    exp = {}
    ef = os.path.join(DIR, "expected.txt")
    if os.path.exists(ef):
        for l in open(ef):
            n, _, v = l.strip().partition(": ")
            exp[n] = v
    got_all, bad = {}, 0
    tmp = tempfile.mkdtemp(prefix="array-tests.")
    for f in sorted(os.listdir(DIR)):
        if f.endswith(".log"):
            n = f[:-4]
            base = os.path.join(DIR, n)
            t = terms(base)
            el = os.path.join(tmp, n + ".elab")
            es = summary(run([os.path.join(a.bin, "sea-arena-elab")] + ([] if t == ["--unbound"] else t) +
                             [base + ".log", "-o", el]))
            vs = summary(run([os.path.join(a.bin, "sea-arena-vcheck")] + t + [el])) if es == "elaborated" else "-"
        elif f.endswith(".elab"):
            n = f[:-5]
            base = os.path.join(DIR, n)
            es = "-"
            vs = summary(run([os.path.join(a.bin, "sea-arena-vcheck")] + terms(base) + [base + ".elab"]))
        else:
            continue
        got = "%s | %s" % (es, vs)
        got_all[n] = got
        if es in ("elaborated", "-"):
            key = "nofb-" + n
            src = [el] if f.endswith(".log") else [base + ".elab"]
            nv = summary(run([os.path.join(a.bin, "sea-arena-vcheck"), "--no-fallback"] + terms(base) + src))
            ng = "- | %s" % nv
            got_all[key] = ng
            nmsgs = []
            if not a.write and exp.get(key) != ng:
                nmsgs.append("expected %s" % exp.get(key))
            if ATTACKS.search(n) and nv == "checked":
                nmsgs.append("an attack is checked")
            print("%-4s %-22s %s%s" % ("BAD" if nmsgs else "ok", key, ng,
                                       "  (" + "; ".join(nmsgs) + ")" if nmsgs else ""))
            bad += bool(nmsgs)
        msgs = []
        if not a.write and exp.get(n) != got:
            msgs.append("expected %s" % exp.get(n))
        if ATTACKS.search(n) and vs == "checked":
            msgs.append("an attack is checked")
        print("%-4s %-22s %s%s" % ("BAD" if msgs else "ok", n, got, "  (" + "; ".join(msgs) + ")" if msgs else ""))
        bad += bool(msgs)
    # the direct path (--arena) does not read the layers ptr-erasure and
    # arrays: an arena log with them is log.layer, not checked
    for n in DIRECT:
        base = os.path.join(DIR, n)
        vs = summary(run([os.path.join(a.bin, "sea-arena-vcheck"), "--arena", base + ".log"] + terms(base)))
        key = "direct-" + n
        got = "- | %s" % vs
        got_all[key] = got
        msgs = []
        if not a.write and exp.get(key) != got:
            msgs.append("expected %s" % exp.get(key))
        if vs == "checked":
            msgs.append("the direct path checks a layered log")
        print("%-4s %-22s %s%s" % ("BAD" if msgs else "ok", key, got, "  (" + "; ".join(msgs) + ")" if msgs else ""))
        bad += bool(msgs)
    for n in ECHECK:
        base = os.path.join(DIR, n)
        el = os.path.join(tmp, n + ".elab")
        es = summary(run([os.path.join(a.bin, "sea-arena-elab")] + terms(base) + [base + ".log", "-o", el]))
        cs = summary(run([os.path.join(a.bin, "sea-arena-echeck"), "--unbound", el])) if es == "elaborated" else "-"
        key = "echeck-" + n
        got = "%s | %s" % (es, cs)
        got_all[key] = got
        msgs = []
        if not a.write and exp.get(key) != got:
            msgs.append("expected %s" % exp.get(key))
        print("%-4s %-22s %s%s" % ("BAD" if msgs else "ok", key, got, "  (" + "; ".join(msgs) + ")" if msgs else ""))
        bad += bool(msgs)
    for n in REPLAY:
        base = os.path.join(DIR, n)
        tf = [] if terms(base) == ["--unbound"] else terms(base)  # replay has no --unbound
        out = run([os.path.join(a.bin, "sea-arena-replay")] + tf + [base + ".log"])
        m = re.search(r"^unchecked\.m0: (.*)$", out, re.M)
        key = "replay-" + n
        got = "%s | unchecked.m0: %s" % (summary(out), m.group(1) if m else "none")
        got_all[key] = got
        msgs = []
        if not a.write and exp.get(key) != got:
            msgs.append("expected %s" % exp.get(key))
        print("%-4s %-22s %s%s" % ("BAD" if msgs else "ok", key, got, "  (" + "; ".join(msgs) + ")" if msgs else ""))
        bad += bool(msgs)
    if a.write:
        with open(ef, "w") as o:
            for n in sorted(got_all):
                o.write("%s: %s\n" % (n, got_all[n]))
    print("array tests: %d  bad: %d" % (len(got_all), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
