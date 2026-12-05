#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Elaborator tests on tests/logs/*.log, against tests/logs/elab-expected.txt.

Per log: sea-arena-elab, then sea-arena-echeck on its output. The expected
line is `<name>: <elab summary> | <echeck summary> | kept <counts>`:
a log M0 rejects is rejected by the elaborator with the same kind and line
(checked against sea-arena-replay too); an elaborated log is accepted by
sea-arena-echeck. With --py CHECKER the views of a log that the
reference accepts with every class (py-ref.py --scope full) are run
through the reference classes (scripts/check-view.py). Then planted faults
(scripts/mutate-elab.py) of the elaborated logs listed in FAULT_LOGS must
all be rejected. --write rewrites the expected file (review the diff).
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LOGS = os.path.join(ROOT, "tests", "logs")
BIN = os.path.join(ROOT, ".lake", "build", "bin")
FAULT_LOGS = ("ok-trim", "ok-merge", "ok-cong", "ok-elab-cong")
# hand-written elaborated logs (tests/elab) that are fault sources too; one
# refers to its input file (ok-terms-fix and ok-terms-byref of tests/logs
# claim other terms than their files', so their mutants say nothing)
FAULT_ELABS = ("ok-explicit", "ok-input-ref", "ok-subst", "ok-cmp")
TIMEOUT = 60
# rej- logs with a true step before the false one that only the fallback
# decides: without the fallback they are rejected earlier, at that step
FB_EARLIER = ("rej-fb-e-by-range-ult255",)
# logs whose view has a cycle: the reference classes on the views do not
# end on them (sea-arena-vcheck rejects the cycle, el.cycle, and its
# fallback decides the step without the view)
VIEW_CYCLE = ("fb-eval-cycle",)


# sea-arena-vcheck's exit code per verdict (README, docs/Proof.md)
VCHECK_EXIT = {"checked": 0, "rejected": 1, "unbound": 3, "partial": 4}


def run(cmd):
    """stdout of cmd; a run over TIMEOUT seconds is the verdict `timeout`.
    For sea-arena-vcheck, an exit code that is not its verdict's is the
    verdict `bad-exit-<code>`."""
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "verdict: timeout\n"
    if os.path.basename(cmd[0]) == "sea-arena-vcheck":
        v = re.search(r"^verdict: (\w+)", p.stdout, re.M)
        if not v or VCHECK_EXIT.get(v.group(1)) != p.returncode:
            return "verdict: bad-exit-%d\n" % p.returncode
    return p.stdout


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

def terms(log):
    """--input / --output of the term files next to the log, if any."""
    b = log[:-4]
    if os.path.exists(b + ".in.terms") and os.path.exists(b + ".out.terms"):
        return ["--input", b + ".in.terms", "--output", b + ".out.terms"]
    return []


def summary(out):
    m = re.search(r"^error: \[([^\]]+)\] (?:line (\d+))?", out, re.M)
    if m:
        return "%s %s" % (m.group(1), m.group(2) or "-")
    v = re.search(r"^verdict: (\w+)", out, re.M)
    return v.group(1) if v else "no-verdict"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--py", help="arena-check.py (default: $ARENA_CHECK, $SEA_MLIR/utils/arena-check.py)")
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    a.py = reference_checker(a.py)
    if a.py is None:
        print("skip: the differential against arena-check.py (set ARENA_CHECK or SEA_MLIR to run it)")
    ef = os.path.join(LOGS, "elab-expected.txt")
    exp = {}
    if os.path.exists(ef):
        for l in open(ef):
            n, _, v = l.strip().partition(": ")
            exp[n] = v
    tmp = tempfile.mkdtemp(prefix="elab-tests.")
    got_all, bad = {}, 0
    try:
        for f in sorted(os.listdir(LOGS)):
            if not f.endswith(".log"):
                continue
            n = f[:-4]
            log = os.path.join(LOGS, f)
            el = os.path.join(tmp, n + ".elab")
            eo = run([os.path.join(BIN, "sea-arena-elab")] + terms(log) + [log, "-o", el])
            m0 = summary(run([os.path.join(BIN, "sea-arena-replay")] + terms(log) + [log]))
            es = summary(eo)
            msgs = []
            if es == "elaborated":
                ref = terms(log)[:2] if '"input"' in open(el).readline() else []
                co = run([os.path.join(BIN, "sea-arena-echeck")] + (terms(log) or ["--unbound"]) + [el])
                cs = summary(co)
                # the certified checker gives the same summary (kind and line)
                vs = summary(run([os.path.join(BIN, "sea-arena-vcheck")] + (terms(log) or ["--unbound"]) + [el]))
                if vs != cs and not (vs == "checked" and cs == "partial"):
                    msgs.append("vcheck %s" % vs)
                # an ok- log is decided by the class procedures alone (its
                # views carry what the classes read; ok-subst-lit-rep: a
                # literal leaf reads as itself, not as a structure of its class)
                if n.startswith("ok-"):
                    nofb = summary(run([os.path.join(BIN, "sea-arena-vcheck"), "--no-fallback"] +
                                       (terms(log) or ["--unbound"]) + [el]))
                    if nofb != vs:
                        msgs.append("vcheck --no-fallback %s" % nofb)
                kept = re.search(r"^elab.kept: (.*)$", eo, re.M).group(1)
                got = "%s | %s | kept %s" % (es, cs, kept)
                if m0 != "partial":
                    msgs.append("M0 %s" % m0)
                if cs.startswith("q.bind-"):
                    # the log's claim is not its term files' (a test of
                    # sort fixing; the kind is pinned by the expected
                    # file): the reference binding must say so too
                    pb = a.py and summary(run([sys.executable, a.py, log] + terms(log)))
                    if a.py and pb.split()[0] != cs.split()[0]:
                        msgs.append("echeck %s, arena-check.py %s" % (cs, pb))
                elif cs != ("partial" if terms(log) else "unbound"):
                    msgs.append("echeck %s" % cs)
                full = a.py and summary(subprocess.run(
                    [sys.executable, "-I", os.path.join(HERE, "py-ref.py"), "--checker", a.py,
                     "--scope", "full"] + terms(log) + [log], capture_output=True, text=True).stdout)
                if a.py and full == "partial":
                    # views must decide what the reference classes decide
                    vo = subprocess.run([sys.executable, "-I", os.path.join(HERE, "check-view.py"),
                                         "--checker", a.py] + ref + [el], capture_output=True,
                                        text=True).stdout
                    if "view: ok" not in vo:
                        msgs.append("views: " + vo.strip().splitlines()[-1])
            else:
                got = es
                if es != m0 and not es.startswith("elab.unsupported"):
                    msgs.append("M0 %s" % m0)
            got_all[n] = got
            if not a.write and exp.get(n) != got:
                msgs.append("expected %s" % exp.get(n))
            print("%-4s %-22s %s%s" % ("BAD" if msgs else "ok", n, got,
                                       "  (" + "; ".join(msgs) + ")" if msgs else ""))
            bad += bool(msgs)
        # hand-written elaborated logs (tests/elab) against tests/elab/expected.txt
        edir = os.path.join(ROOT, "tests", "elab")
        eexp = {}
        eef = os.path.join(edir, "expected.txt")
        if os.path.exists(eef):
            for l in open(eef):
                n, _, v = l.strip().partition(": ")
                eexp[n] = v
        egot = {}
        # sea-arena-vcheck (the certified checker) on the same logs: tests/elab/vcheck-expected.txt
        vexp, vgot = {}, {}
        vef = os.path.join(edir, "vcheck-expected.txt")
        if os.path.exists(vef):
            for l in open(vef):
                n, _, v = l.strip().partition(": ")
                vexp[n] = v
        for f in sorted(os.listdir(edir)):
            if not f.endswith(".elab"):
                continue
            n = f[:-5]
            ti = os.path.join(edir, n + ".in.terms")
            to = os.path.join(edir, n + ".out.terms")
            ref = ["--input", ti, "--output", to] if os.path.exists(to) else ["--unbound"]
            for exe, gd, ed in (("sea-arena-echeck", egot, eexp), ("sea-arena-vcheck", vgot, vexp)):
                got = summary(run([os.path.join(BIN, exe)] + ref + [os.path.join(edir, f)]))
                gd[n] = got
                msgs = []
                if not a.write and ed.get(n) != got:
                    msgs.append("expected %s" % ed.get(n))
                acc = got in ("partial", "checked", "unbound")
                if (n.startswith("ok-") and not acc) or (n.startswith("bad-") and acc) or \
                        (exe == "sea-arena-vcheck" and ((n.startswith("fb-") and not acc) or (n.startswith("rej-") and acc))):
                    msgs.append("name says %s" % n.split("-")[0])
                # an ok- log is decided by the class procedures alone
                if exe == "sea-arena-vcheck" and n.startswith("ok-"):
                    nofb = summary(run([os.path.join(BIN, exe), "--no-fallback"] + ref + [os.path.join(edir, f)]))
                    if nofb != got:
                        msgs.append("--no-fallback gives %s" % nofb)
                # the fallback (M5): an fb- log has a true step the class
                # procedures reject and the fallback accepts; a rej- log is
                # rejected alike with and without the fallback
                if exe == "sea-arena-vcheck" and n.startswith(("fb-", "rej-")):
                    nofb = summary(run([os.path.join(BIN, exe), "--no-fallback"] + ref + [os.path.join(edir, f)]))
                    # (an eval step: the evaluator's kind, e.eval or el.cycle)
                    if n.startswith("fb-") and not nofb.startswith(("e.class", "e.eval", "el.cycle")):
                        msgs.append("--no-fallback gives %s, expected e.class, e.eval or el.cycle" % nofb)
                    if n.startswith("rej-") and n not in FB_EARLIER and nofb != got:
                        msgs.append("--no-fallback gives %s" % nofb)
                    if n in FB_EARLIER:
                        m0 = re.fullmatch(r"e\.class (\d+)", nofb)
                        m1 = re.fullmatch(r"e\.class (\d+)", got)
                        if not (m0 and m1 and int(m0.group(1)) < int(m1.group(1))):
                            msgs.append("--no-fallback gives %s, expected e.class before %s" % (nofb, got))
                # every class of vcheck is verified: a plain run is never
                # partial (only --survey gives it)
                if exe == "sea-arena-vcheck" and got == "partial":
                    msgs.append("a plain run is never partial")
                print("%-4s %-22s %s%s" % ("BAD" if msgs else "ok", exe[10:] + " elab/" + n, got,
                                           "  (" + "; ".join(msgs) + ")" if msgs else ""))
                bad += bool(msgs)
            # the reference classes on the views decide as vcheck's verified
            # classes: an ok- log's class steps are all decided, a rej- log
            # (rejected by a class of vcheck) has a step they reject (every
            # class is verified: no log is left out)
            # (a rej- log rejected by a w step or at q, w.* or q.hidden, has
            # no class step to fail: skipped)
            if (a.py and n.startswith(("ok-", "rej-", "fb-")) and n not in VIEW_CYCLE
                    and not (n.startswith("rej-") and not vgot.get(n, "").startswith("e."))):
                vin = ["--input", ti] if '"input"' in open(os.path.join(edir, f)).readline() else []
                vo = subprocess.run([sys.executable, "-I", os.path.join(HERE, "check-view.py"),
                                     "--checker", a.py] + vin + [os.path.join(edir, f)],
                                    capture_output=True, text=True).stdout
                want_ok = n.startswith("ok-")
                ok = ("view: ok" in vo) == want_ok
                print("%-4s %-22s %s%s" % ("ok" if ok else "BAD", "views elab/" + n, vo.strip().splitlines()[-1] if vo.strip() else "-",
                                           "" if ok else "  (expected %s)" % ("view: ok" if want_ok else "a failure")))
                bad += not ok
            want = vexp.get(n) if not a.write else vgot.get(n)
            # --survey (outside the theorems): every class step is counted as
            # unchecked, so an ok log with term files and a class step is
            # partial (exit 4), the only way to that verdict now
            if n.startswith("ok-") and ref[0] == "--input" and want == "checked":
                body = open(os.path.join(edir, f)).read()
                cls = any('"class":"%s"' % c in body for c in ("bool", "lin", "slice", "subst", "cmp")) or '"class":"ac' in body
                got = summary(run([os.path.join(BIN, "sea-arena-vcheck"), "--survey"] + ref + [os.path.join(edir, f)]))
                ok = got == ("partial" if cls else "checked")
                print("%-4s %-22s %s%s" % ("ok" if ok else "BAD", "vcheck --survey elab/" + n, got,
                                           "" if ok else "  (expected %s)" % ("partial" if cls else "checked")))
                bad += not ok
        # the conflict limit (--sat-conflicts): a step the fallback decides
        # with more conflicts than the limit is rejected as e.limit (not
        # e.class: it is not shown false) and counted (limit-hit); 0 is no
        # limit. fb-mul-commute (x * y = y * x at 6 bits) needs about 2,700
        # conflicts.
        for args, want, hit in ((["--sat-conflicts", "100"], "e.limit 6", True),
                                (["--sat-conflicts", "0"], "unbound", False)):
            out = run([os.path.join(BIN, "sea-arena-vcheck")] + args + ["--unbound", os.path.join(edir, "fb-mul-commute.elab")])
            got = summary(out)
            lh = re.search(r"limit-hit=(\d+)", out)
            ok = got == want and lh is not None and (int(lh.group(1)) > 0) == hit and \
                ("conflict limit reached" in out) == hit
            print("%-4s %-22s %s%s" % ("ok" if ok else "BAD", "vcheck limit " + " ".join(args), got,
                                       "" if ok else "  (expected %s, limit-hit %s)" % (want, hit)))
            bad += not ok
        # the fallback's constants: fb-lin-nonlinear needs 67 conflicts with
        # them, 4,445 without (rejected as e.limit at 100)
        out = run([os.path.join(BIN, "sea-arena-vcheck"), "--sat-conflicts", "100", "--unbound",
                   os.path.join(edir, "fb-lin-nonlinear.elab")])
        got = summary(out)
        lh = re.search(r"limit-hit=(\d+)", out)
        ok = got == "unbound" and lh is not None and int(lh.group(1)) == 0
        print("%-4s %-22s %s%s" % ("ok" if ok else "BAD", "vcheck fb-lin-nonlinear", got,
                                   "" if ok else "  (expected unbound, limit-hit 0)"))
        bad += not ok
        # every operator's eval steps (tests/logs/ok-eval-ops.log) as an
        # elaborated log, and one wrong value: both checkers, --unbound
        for n, extra, want in (("ok-eval-ops", [], "unbound"), ("bad-eval-ops", ["--wrong"], "e.eval 25")):
            el = os.path.join(tmp, n + ".elab")
            subprocess.run([sys.executable, "-I", os.path.join(HERE, "eval-elab.py"),
                            os.path.join(LOGS, "ok-eval-ops.log"), el] + extra)
            for exe in ("sea-arena-echeck", "sea-arena-vcheck"):
                got = summary(run([os.path.join(BIN, exe), "--unbound", el]))
                ok = got == want
                print("%-4s %-22s %s%s" % ("ok" if ok else "BAD", exe[10:] + " " + n, got,
                                           "" if ok else "  (expected %s)" % want))
                bad += not ok
        if a.write:
            for fn, gd in ((eef, egot), (vef, vgot)):
                with open(fn, "w") as w:
                    for n in sorted(gd):
                        w.write("%s: %s\n" % (n, gd[n]))
        mut = os.path.join(tmp, "mut")
        for n in FAULT_LOGS:
            el = os.path.join(tmp, n + ".elab")
            if os.path.exists(el):
                subprocess.run([sys.executable, "-I", os.path.join(HERE, "mutate-elab.py"), "make",
                                el, mut, "--per", "2"]
                               + terms(os.path.join(LOGS, n + ".log")), capture_output=True)
        for n in FAULT_ELABS:
            b = os.path.join(edir, n)
            subprocess.run([sys.executable, "-I", os.path.join(HERE, "mutate-elab.py"), "make",
                            b + ".elab", mut, "--per", "2", "--input", b + ".in.terms",
                            "--output", b + ".out.terms"], capture_output=True)
        for exe in ("sea-arena-echeck", "sea-arena-vcheck"):
            fo = subprocess.run([sys.executable, "-I", os.path.join(HERE, "mutate-elab.py"), "check", mut,
                                 "--exe", os.path.join(BIN, exe)],
                                capture_output=True, text=True).stdout
            print(exe + ": " + fo.strip().replace("\n", "\n" + exe + ": "))
            if "accepted: 0" not in fo:
                bad += 1
    finally:
        shutil.rmtree(tmp)
    if a.write:
        with open(ef, "w") as w:
            for n in sorted(got_all):
                w.write("%s: %s\n" % (n, got_all[n]))
    print("elab tests: %d  bad: %d" % (len(got_all), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
