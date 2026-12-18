#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""sea-mlir-compat: the tools of this checkout against the certificate
logs of a sea-mlir release (docs/Release.md, "Testing against sea-mlir").

    scripts/sea-mlir-compat.py --sea-mlir ROOT [--out DIR] [--bin DIR]
    scripts/sea-mlir-compat.py --fixtures [--bin DIR]

With --sea-mlir, ROOT is an extracted sea-mlir binary tarball: its sea-vc
writes a log and the input and output term files for each program of
tests/sea-mlir/programs in each mode the program's header names and the
release supports (into DIR, default a temporary directory). With
--fixtures, the logs are those committed in tests/sea-mlir/logs
(`<program>.<mode>.log` with its term files), written by an earlier
release (tests/sea-mlir/README.md); no sea-mlir is needed.

The header of a program names its sea-vc flags per mode and its answer:

    // arena: --lower --seam            sea-vc --solver=arena --arena-log=P
    // rewrite-log: --lower             sea-vc --simplify --rewrite-log=P
    // rewrite-log-arrays: --lower ...  ... --simplify-arrays
                                        --simplify-ackermann --rewrite-log-arrays
    // expect: sat | unsat
    // expect-solve: VERDICT | MODE=VERDICT ...   (optional)

A mode runs only when `sea-vc --help-hidden` lists its options; otherwise
the script prints `skip <mode>: <reason>` once (and a GitHub notice when
GITHUB_ACTIONS is set), except for the modes of FIXTURE_MODES (arena),
whose logs are committed: a release without one of them fails. Nothing
is skipped silently, and a run in which no log is checked fails. With
--fixtures, a program that names a mode of FIXTURE_MODES must have its
committed log.

Per log, the checks are:

- sea-vc's `result:` is the expected answer (--sea-mlir only);
- mode arena (the log is on the direct path): `sea-arena-vcheck --arena`
  and `sea-arena-vcheck --no-fallback --arena` say checked: no step needs
  the SAT fallback;
- the other modes: `sea-arena-vcheck --arena` is printed, not required
  (logs with layers, or with equalities they do not state, are outside
  the direct path);
- every mode: `sea-arena-elab`, then `sea-arena-vcheck` on the
  elaborated log, says checked;
- `sea-arena-solve` on the output term file gives exactly the expected
  verdict, with its exit code (sat 10, uninterpreted-sat 11, unsat 20).
  The expected verdict is the program's answer unless `expect-solve`
  names another, for all modes or per mode: `uninterpreted-sat` when the
  output keeps foreign apps (`select` of a memory in the mode
  rewrite-log). A sea-arena-solve whose usage does not list
  uninterpreted-sat (older than that verdict) gives `sat` there; it is
  accepted with a notice.

Prints one line per log, `ok` or `FAIL` with the reason; exit 1 when one
failed.
"""

import argparse
import os
import re
import shlex
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PROGRAMS = os.path.join(ROOT, "tests", "sea-mlir", "programs")
FIXTURES = os.path.join(ROOT, "tests", "sea-mlir", "logs")
TIMEOUT = 120

# mode -> (options sea-vc must list, flags of the mode with the prefix P)
MODES = {
    "arena": (["--solver=arena", "--arena-log=<prefix>"],
              ["--solver=arena", "--arena-log=%s"]),
    "rewrite-log": (["--simplify", "--rewrite-log=<prefix>"],
                    ["--simplify", "--rewrite-log=%s"]),
    "rewrite-log-arrays": (["--simplify", "--rewrite-log=<prefix>", "--rewrite-log-arrays",
                            "--simplify-arrays", "--simplify-ackermann"],
                           ["--simplify", "--simplify-arrays", "--simplify-ackermann",
                            "--rewrite-log-arrays", "--rewrite-log=%s"]),
}


# The modes whose logs are committed in tests/sea-mlir/logs: every program
# that names one has its log there, and a release that cannot write it is
# a failure, not a skip (a release lost what an earlier one had).
FIXTURE_MODES = ("arena",)


def notice(msg):
    print(msg)
    if os.environ.get("GITHUB_ACTIONS") == "true":
        print("::notice::" + msg)


SOLVE_EXIT = {"sat": 10, "uninterpreted-sat": 11, "unsat": 20}


def header(path):
    """{mode: [flag]}, the expected answer of a program and {mode: the
    verdict of sea-arena-solve} where `expect-solve` names one."""
    modes, expect, solve = {}, None, {}
    for line in open(path):
        m = re.match(r"^// ([a-z-]+): ?(.*)$", line)
        if not m:
            if line.startswith("//"):
                continue
            break
        k, v = m.group(1), m.group(2).strip()
        if k == "expect":
            expect = v
        elif k == "expect-solve":
            for w in v.split():
                mode, _, verdict = w.rpartition("=")
                if verdict not in SOLVE_EXIT or (mode and mode not in MODES):
                    sys.exit("%s: bad expect-solve entry %r" % (path, w))
                for m in ([mode] if mode else MODES):
                    solve[m] = verdict
        elif k in MODES:
            modes[k] = shlex.split(v)
    if expect not in ("sat", "unsat"):
        sys.exit("%s: no `// expect: sat|unsat` line" % path)
    return modes, expect, solve


def solve_knows_uninterpreted(b):
    """Whether sea-arena-solve's usage lists the verdict uninterpreted-sat."""
    _, out = run([os.path.join(b, "sea-arena-solve")])
    return "uninterpreted-sat" in out


def lists(helptext, opt):
    """Whether the help text lists an option (`--x`, `--x=<v>`) or, for
    `--solver=v`, the value v of --solver."""
    name, _, val = opt.partition("=")
    if not re.search(r"^\s+%s[=\s]" % re.escape(name), helptext, re.M):
        return False
    if name == "--solver":
        return re.search(r"^\s+=%s\s" % re.escape(val), helptext, re.M) is not None
    return True


def run(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return 124, "timeout"
    return p.returncode, p.stdout + p.stderr


def verdict(out):
    m = re.search(r"^verdict: ([\w-]+)", out, re.M)
    return m.group(1) if m else "none"


def why(out):
    m = re.search(r"^error: .*$", out, re.M)
    return m.group(0) if m else out.strip().splitlines()[-1] if out.strip() else "no output"


def check_log(b, prefix, mode, expect, tmp, solve_expect, uninterp):
    """The failures of one log (prefix.log, .in.terms, .out.terms) and the
    direct path's verdict."""
    fails = []
    io = ["--input", prefix + ".in.terms", "--output", prefix + ".out.terms"]
    for f in (prefix + ".log", prefix + ".in.terms", prefix + ".out.terms"):
        if not os.path.exists(f):
            return ["missing %s" % os.path.basename(f)], "-"
    vc = os.path.join(b, "sea-arena-vcheck")
    _, out = run([vc, "--arena", prefix + ".log"] + io)
    direct = verdict(out)
    if direct != "checked":
        direct += " (%s)" % why(out)
    if mode == "arena":
        if verdict(out) != "checked":
            fails.append("vcheck --arena: %s" % direct)
        _, out = run([vc, "--no-fallback", "--arena", prefix + ".log"] + io)
        if verdict(out) != "checked":
            fails.append("vcheck --no-fallback --arena: %s (%s)" % (verdict(out), why(out)))
    elab = os.path.join(tmp, os.path.basename(prefix) + ".elab")
    code, out = run([os.path.join(b, "sea-arena-elab")] + io + [prefix + ".log", "-o", elab])
    if code != 0:
        fails.append("sea-arena-elab: exit %d (%s)" % (code, why(out)))
    else:
        _, out = run([vc] + io + [elab])
        if verdict(out) != "checked":
            fails.append("elab + vcheck: %s (%s)" % (verdict(out), why(out)))
    want = solve_expect.get(mode, expect)
    if want == "uninterpreted-sat" and not uninterp:
        print("note %s: sea-arena-solve does not know uninterpreted-sat; sat accepted"
              % os.path.basename(prefix))
        want = "sat"
    code, out = run([os.path.join(b, "sea-arena-solve"), prefix + ".out.terms"])
    if verdict(out) != want:
        fails.append("sea-arena-solve: %s, expected %s (%s)" % (verdict(out), want, why(out)))
    elif code != SOLVE_EXIT[want]:
        fails.append("sea-arena-solve: verdict %s with exit %d, expected %d"
                     % (want, code, SOLVE_EXIT[want]))
    return fails, direct


def report(name, fails, direct):
    if fails:
        print("FAIL %s: %s" % (name, "; ".join(fails)))
    else:
        print("ok %s (direct: %s)" % (name, direct))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--sea-mlir", metavar="ROOT", help="an extracted sea-mlir binary tarball")
    g.add_argument("--fixtures", action="store_true", help="the logs of tests/sea-mlir/logs")
    ap.add_argument("--bin", default=os.path.join(ROOT, ".lake", "build", "bin"))
    ap.add_argument("--out", help="directory of the generated logs (--sea-mlir)")
    a = ap.parse_args()
    b = os.path.abspath(a.bin)
    tmp = tempfile.mkdtemp(prefix="sea-mlir-compat.")
    progs = {f[:-5]: header(os.path.join(PROGRAMS, f))
             for f in sorted(os.listdir(PROGRAMS)) if f.endswith(".mlir")}
    checked = failed = 0
    uninterp = solve_knows_uninterpreted(b)
    if not uninterp and any("uninterpreted-sat" in sv.values() for _, _, sv in progs.values()):
        notice("sea-arena-solve does not list the verdict uninterpreted-sat: "
               "sat is accepted where a program expects it")

    if a.fixtures:
        for prog, (modes, _, _) in progs.items():
            for mode in FIXTURE_MODES:
                if mode in modes and not os.path.exists(os.path.join(FIXTURES, "%s.%s.log" % (prog, mode))):
                    print("FAIL %s.%s: no committed log in tests/sea-mlir/logs" % (prog, mode))
                    failed += 1
        for f in sorted(os.listdir(FIXTURES)):
            if not f.endswith(".log"):
                continue
            prog, _, mode = f[:-4].rpartition(".")
            if prog not in progs or mode not in MODES:
                sys.exit("%s: not <program>.<mode>.log of tests/sea-mlir/programs" % f)
            fails, direct = check_log(b, os.path.join(FIXTURES, f[:-4]), mode, progs[prog][1], tmp,
                                      progs[prog][2], uninterp)
            report(f[:-4], fails, direct)
            checked += 1
            failed += bool(fails)
    else:
        seavc = os.path.join(os.path.abspath(a.sea_mlir), "bin", "sea-vc")
        if not os.access(seavc, os.X_OK):
            sys.exit("no executable %s" % seavc)
        code, ver = run([seavc, "--version"])
        if code != 0:
            sys.exit("sea-vc --version: exit %d: %s" % (code, ver))
        print("sea-vc: " + ver.strip().splitlines()[0])
        code, helptext = run([seavc, "--help-hidden"])
        if code != 0:
            code, helptext = run([seavc, "--help"])
        avail = {}
        for mode, (need, _) in MODES.items():
            missing = [o for o in need if not lists(helptext, o)]
            avail[mode] = not missing
            if missing:
                n = sum(mode in m for m, _, _ in progs.values())
                if mode in FIXTURE_MODES:
                    print("FAIL %s (%d logs): this sea-vc does not list %s, which earlier releases "
                          "wrote (tests/sea-mlir/logs)" % (mode, n, ", ".join(missing)))
                    failed += 1
                else:
                    notice("skip %s (%d logs): this sea-vc does not list %s" % (mode, n, ", ".join(missing)))
        out = os.path.abspath(a.out) if a.out else tmp
        os.makedirs(out, exist_ok=True)
        for prog, (modes, expect, solve) in progs.items():
            for mode, flags in modes.items():
                if not avail[mode]:
                    continue
                name = "%s.%s" % (prog, mode)
                prefix = os.path.join(out, name)
                for ext in (".log", ".in.terms", ".out.terms", ".rules.json"):
                    if os.path.exists(prefix + ext):
                        os.remove(prefix + ext)
                cmd =[seavc, os.path.join(PROGRAMS, prog + ".mlir")] + flags + \
                    [x % prefix if "%s" in x else x for x in MODES[mode][1]]
                code, vout = run(cmd)
                with open(prefix + ".sea-vc.out", "w") as fh:
                    fh.write("$ %s\n%s" % (" ".join(cmd), vout))
                m = re.search(r"^result: (\w+)", vout, re.M)
                fails = []
                if not m:
                    fails.append("sea-vc: exit %d, no result line (%s)" % (code, why(vout)))
                elif m.group(1) != expect:
                    fails.append("sea-vc: result %s, expected %s" % (m.group(1), expect))
                more, direct = check_log(b, prefix, mode, expect, tmp, solve, uninterp)
                fails += more
                report(name, fails, direct)
                checked += 1
                failed += bool(fails)

    print("sea-mlir-compat: %d logs, %d failed" % (checked, failed))
    if checked == 0:
        print("sea-mlir-compat: no log was checked")
        return 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
