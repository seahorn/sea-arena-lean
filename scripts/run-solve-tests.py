#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""sea-arena-solve on tests/solve (expected.txt: file, verdict and, when
given, the most CNF clauses, and the most under --no-expand), each again with --no-expand, with
--expand-depth 1, with --bool-share 0 (no Boolean expansion), with --bool-share 1000000, with
--free-defs 0 (no free definitions dropped), with --no-equivs (units only) and with --no-units (no
simplification of the CNF; the same verdict) and with --test-corrupt (a flipped model, a proof without its
last step): the checks must reject (verdict unknown, exit 1). An expected kind
instead of a verdict (bad-wide: limit.width) is a term file the reader refuses: exit 2; its optional third field is a substring
the error line must contain (bad-ptr-arrays, bad-arrays-eq: `.terms:4:`, the node's line).

The pointer tests (sat-ptr, unsat-ptr, unsat-ptr-overlap, unsat-ptr-segment) run the layer
ptr-erasure: the pointer nodes are expanded, and the clause bounds (700, 10, 900) pin that a pointer
node has no variable or constraint of its own. sat-app-other (two selects of an atom of sort other
at two pointer indices, the strides atoms of sort other) and sat-app-nested (a foreign function of
sort other read by another one, at arguments that are expanded sums, and two distinct atoms of sort
other) pin the model of the foreign layer: the carrier of other is the bit-vectors of the variables'
width and a foreign function is read off the formula's foreign nodes; with one constant function and
one value of sort other the model check fails. Their formulas read foreign functions, so the verdict
is uninterpreted-sat (exit 11), as for row (select(store(a, i, v), i) != v: true with select and
store uninterpreted, unsat under the array axioms); so is a formula in which a node other than a
pointer operator reads an atom of sort other (sat-other-atoms: u != v; sat-ptr-otheruse: the stride
atoms "1" and "0" also compared), while sat-ptr-nofree (pointer indices whose atoms of sort other
only the pointer operators read, as integers) is plain sat. What counts is every node reachable from
the roots, free definitions included: sat-ptr-freedef-other ("1" = "0" over atoms of sort other, a
free definition) and sat-freedef-app (x = f(y), a free definition) are uninterpreted-sat with and
without --free-defs 0. The solve.uninterpreted lines are compared exactly (UNINTERP, with and
without --free-defs 0): one per function or atom, the name in the term format's quoting. Every other
sat test expects plain sat. The array refusals (bad-ptr-arrays, bad-arrays-eq) are refused at the
line of the node.

The clause bound pins the encoding's use of constants and expansions
(unsat-mulconst: x * 1 and x * 4 against x and x << 2 at 64 bits, a few
dozen clauses; a multiplier over a variable is about 100,000), and of Boolean nodes
(unsat-sext, sat-sext: sign_extend as an expression; unsat-boolexp, sat-boolexp, sat-boolchain: every connective and comparison expanded into the
BoolExpr; with a variable and an equivalence per Boolean node they are about twice as large).
unsat-freedef and sat-freedef pin the free definitions (a root `x = t` whose atom x has no
other use is not encoded; a sat model gets x := t): two 64-bit multipliers, one behind a chain of
two definitions, would be about 100,000 clauses (about 50,000 with one pass); sat-freedef's model
check needs the extended model (x, y, a Boolean atom, a negated one, an iff), and --test-corrupt
flips the extension too. unsat-notfree (x = x + 1) and unsat-shareddef (the root x = 5 also read
under a negation) are roots that must stay.
unsat-units and sat-units pin the CNF simplified by unit propagation and equivalent literals:
x < 4 and y < 1000 fix most bits of a 32-bit multiplier's operands (about 12,400 clauses without,
8,400 with units, 5,700 with units and equivalences); x = 5 and x + y = 100 fix x and y (3,400
clauses without, 146 with units, 64 with both), so the simplified CNF has neither, and the model
check needs the replaced variables' values. A conflict of unit propagation (unsat-shl, unsat-twoatoms, unsat-sext, unsat-shareddef) is
refuted by an LRAT proof built from the trail, without the SAT solver.
sat-boolchain is a chain of shared Boolean nodes that, expanded without the sharing bound, the
bit-blaster would walk 2^40 times: it must finish within the time limit.
unsat-sharedatom (`x = 5` and `x < 3` as separate roots over bv8) is refuted through an atom that
the free-definition search must keep because another root reads it. sat-extonly (`x = y` as the
only root) is a free definition whose model comes only from the extension, so --test-corrupt must
reject it. unsat-dupatom and unsat-dupatom-self repeat an atom line (one atom for the name and
sort), and sat-chainrev has definitions that are chained in the opposite order to the file.
Every run passes --self-check: the CNF the loop simplified must equal `V.simplify` of its steps
(the CNF of the theorem `solve_unsat_sound_units`), else the solver exits 2 with an internal error.

The last step runs tests/solve/edge/Edge.lean (`lake env lean`, from the repo root): the untrusted search
(`bcpTrail`, `findEquivs`) and `V.reduceBy`, `V.substBy` on edge CNFs (empty CNF or clause, duplicate
binaries, tautologies, repeated units, large variables, variable 0, an equivalence chain). Its stdout (the
trail, the conflict, the equivalences with their cited clause indices) must equal tests/solve/edge/expected.txt."""
import re
import os
import subprocess
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
EXE = os.path.join(ROOT, ".lake", "build", "bin", "sea-arena-solve")
DIR = os.path.join(ROOT, "tests", "solve")
# the verdicts and their exit codes
VERDICTS = {"sat": 10, "uninterpreted-sat": 11, "unsat": 20}


def verdict(f, extra):
    p = subprocess.run(["timeout", "60", EXE, "--self-check"] + extra + [os.path.join(DIR, f)], capture_output=True, text=True)
    v = [l.split(": ", 1)[1] for l in p.stdout.splitlines() if l.startswith("verdict: ")]
    m = re.search(r"cnf-clauses=(\d+)", p.stdout)
    return (v[0] if v else "none"), p.returncode, (int(m.group(1)) if m else None)


bad = 0
n = 0
for l in open(os.path.join(DIR, "expected.txt")):
    w = l.split()
    if not w:
        continue
    f, exp = w[0], w[1]
    refused = exp not in VERDICTS
    most = int(w[2]) if len(w) > 2 and not refused else None
    most_noexp = int(w[3]) if len(w) > 3 and not refused else None
    n += 1
    if refused:
        # a file the reader refuses: `error: [<kind>]`, exit 2, no verdict
        p = subprocess.run(["timeout", "60", EXE, "--self-check", os.path.join(DIR, f)], capture_output=True, text=True)
        good = p.returncode == 2 and p.stdout.startswith(f"error: [{exp}]") and "verdict: " not in p.stdout
        good = good and (len(w) < 3 or w[2] in p.stdout)
        bad += 0 if good else 1
        print(f"{'ok ' if good else 'BAD'} {f}: refused with {exp} (rc {p.returncode})")
        continue
    v, rc, cl = verdict(f, [])
    ok = v == exp and rc == VERDICTS[exp] and (most is None or (cl is not None and cl <= most))
    vn, rcn, cln = verdict(f, ["--no-expand"])
    okn = vn == exp and rcn == rc and (most_noexp is None or (cln is not None and cln <= most_noexp))
    # expansions at most one deep: the same verdict
    p1 = subprocess.run(["timeout", "60", EXE, "--self-check", "--expand-depth", "1", os.path.join(DIR, f)],
                        capture_output=True, text=True).stdout
    m1 = re.search(r"expand-depth=(\d+)", p1)
    okn = okn and ("verdict: " + exp) in p1.splitlines() and m1 is not None and int(m1.group(1)) <= 1
    for extra in (["--bool-share", "0"], ["--bool-share", "1000000"], ["--free-defs", "0"], ["--no-equivs"], ["--no-units"]):
        vb, rcb, _ = verdict(f, extra)
        okn = okn and vb == exp and rcb == rc
    vc, rcc, _ = verdict(f, ["--test-corrupt"])
    okc = vc == "unknown" and rcc == 1
    if not (ok and okn and okc):
        bad += 1
    print(f"{'ok ' if ok and okn and okc else 'BAD'} {f}: {v} (rc {rc}, {cl} clauses"
          f"{'' if most is None else f', at most {most}'}); --no-expand: {vn} ({cln} clauses{'' if most_noexp is None else f', at most {most_noexp}'}); "
          f"corrupted: {vc} (rc {rcc})")
# the lines that say what an uninterpreted-sat model relies on: exact, one per function or atom, the
# names in the term format's quoting (a comma, a space, a quote, a backslash, a non-ASCII byte)
UNINTERP = {
    "row.terms": ['function "select"', 'function "store"', 'atom other "a"'],
    "sat-other-atoms.terms": ['atom other "u,1"', 'atom other "v \\"q\\" \\\\ \\xc3\\xa9"'],
    "sat-ptr-otheruse.terms": ['atom other "0"', 'atom other "1"'],
    "sat-ptr-nofree.terms": [],
    "sat-ptr-freedef-other.terms": ['atom other "0"', 'atom other "1"'],
    "sat-freedef-app.terms": ['function "f"'],
}
for f, want in UNINTERP.items():
    # with and without the free definitions: the lines name what the roots reach, whatever is dropped
    runs = []
    for extra in ([], ["--free-defs", "0"]):
        p = subprocess.run(["timeout", "60", EXE] + extra + [os.path.join(DIR, f)], capture_output=True, text=True)
        runs.append((extra, [l.split(": ", 1)[1] for l in p.stdout.splitlines() if l.startswith("solve.uninterpreted: ")]))
    miss = [(extra, got) for extra, got in runs if got != want]
    good = not miss
    n += 1
    bad += 0 if good else 1
    if good:
        print(f"ok  {f}: solve.uninterpreted lines {want}")
    else:
        extra, got = miss[0]
        print(f"BAD {f}: solve.uninterpreted lines {got} with {extra or 'the defaults'}, expected {want}")
# the CaDiCaL lookup, when CaDiCaL is to run: a SEA_ARENA_CADICAL that does not exist is an error (exit 2),
# a good one is used and reported
sat = os.path.join(DIR, "sat-bool.terms")
env = dict(os.environ, SEA_ARENA_CADICAL="/nonexistent/cadical")
p = subprocess.run(["timeout", "60", EXE, "--self-check", sat], capture_output=True, text=True, env=env)
good = p.returncode == 2 and "SEA_ARENA_CADICAL" in p.stderr and "does not exist" in p.stderr and "verdict: " not in p.stdout
n += 1
bad += 0 if good else 1
print(f"{'ok ' if good else 'BAD'} SEA_ARENA_CADICAL=/nonexistent: error (rc {p.returncode})")
# the lookup is lazy: a query that unit propagation refutes needs no CaDiCaL, so it runs
# (and prints no `cadical:` line) even when SEA_ARENA_CADICAL names a missing file
p = subprocess.run(["timeout", "60", EXE, "--self-check", os.path.join(DIR, "unsat-shl.terms")],
                   capture_output=True, text=True, env=env)
good = p.returncode == 20 and "verdict: unsat" in p.stdout and "cadical:" not in p.stdout
n += 1
bad += 0 if good else 1
print(f"{'ok ' if good else 'BAD'} unsat-shl with SEA_ARENA_CADICAL=/nonexistent: no lookup (rc {p.returncode})")
# edge CNFs for the untrusted search: exact output
p = subprocess.run(["lake", "env", "lean", os.path.join("tests", "solve", "edge", "Edge.lean")],
                   capture_output=True, text=True, cwd=ROOT)
good = p.returncode == 0 and p.stdout == open(os.path.join(DIR, "edge", "expected.txt")).read()
n += 1
bad += 0 if good else 1
print(f"{'ok ' if good else 'BAD'} edge/Edge.lean: output equals edge/expected.txt (rc {p.returncode})")
print(f"solve tests: {n - bad}/{n} pass")
sys.exit(1 if bad else 0)
