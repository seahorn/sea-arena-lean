-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual.Fixture

open Verso.Genre Manual
open SeaArena.Manual

#doc (Manual) "Reference" =>
%%%
tag := "reference"
%%%

The executables are built by `lake build` at the root of the repository
and land in `.lake/build/bin`. Each prints `key: value` lines on standard
output and a usage message on standard error when its arguments are
wrong. The usage messages below are the tools' own.

# sea-arena-elab

Elaborates a certificate log, of version 1 or of version 2 with its
layers, which the elaborated log keeps. With the term files, they fix
the sorts of the log's foreign nodes; the elaborated log has no unknown
sort. It checks an {stepKind}`ack` step as the reference checker does and
writes it to the elaborated log.

```fixture "usage/sea-arena-elab.out"
$ sea-arena-elab
usage: sea-arena-elab [--allow-unchecked LABEL]... [--no-trim] [--input IN.terms --output OUT.terms] LOG -o OUT
       sea-arena-elab --version
```

* `--input IN.terms --output OUT.terms`: the claim's term files. Needed
  when the log refers to its input file, or has nodes of unknown sort.
* `-o OUT`: the elaborated log.
* `--no-trim`: keep every step, not only those the claim needs.
* `--allow-unchecked LABEL`: accepted for compatibility with the reference
  checker, but a step without a class cannot be elaborated
  (`elab.unsupported`).

Exit status: `0` elaborated, `1` rejected (the log is malformed, or a
step that the elaborator replays fails), `2` usage error or unreadable
file, `3` a log the elaborated format cannot express
(`elab.unsupported`).

# sea-arena-vcheck

The verified checker. With `--arena` it checks the arena log itself (the
main path); otherwise it checks an elaborated log (the general path, after
`sea-arena-elab`).

```fixture "usage/sea-arena-vcheck.out"
$ sea-arena-vcheck
usage: sea-arena-vcheck [--survey] --input IN.terms --output OUT.terms ELAB_LOG
       sea-arena-vcheck [--survey] --unbound ELAB_LOG   (the steps alone: no claim; verdict unbound, exit 3)
       sea-arena-vcheck [flags] --arena ARENA_LOG --input IN.terms --output OUT.terms   (the direct path: the arena log itself)
       --cycle-check (with --arena): reject an e step whose b reaches a through the current structure (e.cycle; a format rule the proof does not use)
       sea-arena-vcheck --version
       --no-fallback: the class procedures alone; --fast-off CLASS|all: the fallback alone for CLASS (ac, lin, slice, bool, subst, cmp, array, fact.lin); --bool-depth D: bool's tree to depth D (default 6); --sat-conflicts N: the fallback's SAT calls stop after N conflicts (default 100000; 0 or unlimited: no limit)
       --survey: report every step a verified class rejects (stderr) and go on; verdict partial
       exit code: 0 checked, 4 partial (--survey only), 1 rejected, 2 usage or unreadable file, 3 unbound, 5 outside the fast path (--arena: a step relies on an equality the log does not perform, or with --no-fallback a class step its class rejects; the elaborated path decides the log)
```

Exit status:

:::table +header
*
  * status
  * verdict
  * meaning
*
  * `0`
  * `checked`
  * the input file is equivalent to the output file, by the theorem named on the `claim` line
*
  * `1`
  * `rejected`
  * a step, the binding or the log's form failed; the `error` line names the kind and the line
*
  * `2`
  * none
  * usage error, or a file that cannot be read
*
  * `3`
  * `unbound`
  * `--unbound`: the steps are checked, but there are no term files and no claim
*
  * `4`
  * `partial`
  * `--survey` only: a measurement run, outside the theorem
*
  * `5`
  * `outside-fast-path`
  * `--arena` only: a step relies on an equality the log does not perform (`fast.merge`, `fast.cong`, `fast.q`), or, with `--no-fallback`, a class step its class rejects (`fast.class`); the elaborated path decides the log
:::

A gate that requires a checked certificate can test for exit status `0`.

The flags `--no-fallback`, `--fast-off`, `--bool-depth` and
`--sat-conflicts` change which procedures run. Every combination is
covered by the soundness theorem; they trade speed for completeness.

The output lines:

* `steps:` the steps by kind;
* `classes:` the class steps by class (`fact.lin` for {stepKind}`f` steps);
* `unchecked:` steps whose class is not verified; empty except with
  `--survey`;
* `paths:` (a log with array steps) the array steps the class
  procedure decided (`array.fast`) and those that went to the fallback
  (`array.fallback`);
* `binding:` the term files and the number of roots;
* `hidden:` (a log with drops or an Ackermann step) the atoms hidden on
  the input side, `name:sort`; `hidden-out:` (an Ackermann step) those
  hidden on the output side, the cells;
* `claim:` what the verdict means, and the theorem behind it: `IN is
  equivalent to OUT`, `OUT is equivalent to exists hidden . IN`
  (`ClaimUpTo`) or `exists hidden-out . OUT is equivalent to exists
  hidden . IN` (`ClaimUpTo2`);
* `verdict:` `checked`, `rejected`, `unbound` or `partial`;
* `error: [kind] line N step: ...` on rejection;
* `fallback:` the SAT calls: all, refuted (`unsat`), stopped by the
  conflict limit (`limit-hit`), the most conflicts of one call, their time,
  and the calls per class;
* `time.*`, `mem.peak-kb`: timings and peak memory.

Common rejection kinds: `e.class` (a class and the fallback reject a
step), `e.eval` (no constant value), `e.limit` (the fallback stopped at
the conflict limit), `el.cite` / `el.cong` / `el.trans` / `el.view` (a
citation, congruence, chain or view entry that does not hold), `el.sort`
(an equality between two sorts), `el.cycle` (a view that reads a node
inside itself), `d.sort` (a node that breaks its operator's sort rules),
`q.bind-in` / `q.bind-out` (a root that is not the term file's root),
`terms.format` (a malformed term file), `log.input-hash` (the input file
is not the one the log was written for), `terms.layer` (a term file that
uses a layer its header does not list, or lists one its log does not),
`log.layer` (`--arena` and a log with the layers `arrays` or
`ptr-erasure`: elaborate it), `w.walk`, the other `w.*` kinds and `q.hidden` (a drop that does
not hold), `ack.pair`, `ack.lemma` and the other `ack.*` kinds (an
Ackermann step that does not hold). `docs/Format.md` lists every kind.

# sea-arena-solve

The certified back end. It reads term files of version 1, and of version
2 with the layers `ptr-erasure` and `arrays`; a file that uses arrays is
refused (`terms.layer`, exit status `2`).

```fixture "usage/sea-arena-solve.out"
$ sea-arena-solve
usage: sea-arena-solve [--sat-limit SECONDS] [--no-trim] [--no-expand] [--expand-depth D] [--bool-share T] [--free-defs P] [--no-units] [--units-rounds R] [--no-equivs] [--keep-cnf PATH] [--test-corrupt] FILE.terms
       sea-arena-solve --version
  verdict unsat (exit 20), sat (exit 10), uninterpreted-sat (exit 11: true with foreign functions or values of sort other uninterpreted), unknown (exit 0: the SAT limit; exit 1: a check failed), usage or unreadable file (exit 2)
```

* `--sat-limit SECONDS`: CaDiCaL's time limit; `0` for none.
* `--no-expand`: no expansions; every node but the numerals gets a
  variable.
* `--expand-depth D`: at most `D` expansions nested in one expression
  (default 4096).
* `--bool-share T`: expand a Boolean node only if the bit-blaster would
  walk it at most `T` times (default 16, not tuned).
* `--free-defs P`: leave out the root conjuncts `x = t` whose atom `x`
  nothing else reads, searching at most `P` times (default 1000000, not tuned; `0`:
  none).
* `--no-units`: do not simplify the CNF (units and equivalent literals).
* `--units-rounds R`: at most `R` rounds of the simplification (default
  16, not tuned).
* `--no-equivs`: units only, no equivalent literals.
* `--no-trim`: check CaDiCaL's proof untrimmed.
* `--keep-cnf PATH`: keep the CNF in DIMACS.
* `--test-corrupt`: corrupt the model or the proof, to test that the
  checks reject them.

Exit status: `20` unsat (proof checked), `10` sat (model checked), `11`
uninterpreted-sat (model checked, the formula reads foreign functions or
atoms of sort `other` other than as pointer integers, which the model
interprets as any functions and values: sat under the format's
semantics, not necessarily under their SMT-LIB meaning), `0`
unknown (the time limit), `1` a failed proof or model check (a bug in an
untrusted part, never a wrong verdict), `2` usage error or unreadable
file. The status codes `10` and `20` are those of SAT solvers.

# Finding CaDiCaL

`sea-arena-vcheck` (for its fallback) and `sea-arena-solve` run CaDiCaL,
an untrusted SAT solver whose answers are checked. They look for it in
this order:

1. the file named by `SEA_ARENA_CADICAL` (`ARENA_CADICAL`, the name in
   release 0.1.0, is read when that is not set). When the variable is
   set, the file must exist; otherwise the tool stops with an error and
   exit status `2`;
2. `cadical` in the directory of the running executable;
3. the `cadical` of the Lean toolchain, under `$ELAN_HOME` or, when that
   is not set, `$HOME/.elan`;
4. `cadical` on `PATH`.

The tools print which one they used as a line `cadical: env`,
`cadical: exe-dir`, `cadical: toolchain` or `cadical: path`.

# Development tools

Two more executables check certificates without a proof of soundness.
They are kept for testing and, for developers with a sea-mlir checkout,
for comparison with the Python reference checker that comes with
sea-mlir's arena rewriter.

`sea-arena-replay` replays a certificate log directly, with a union-find
and congruence closure. It checks the step kinds and the classes `cong`
and `eval`, and counts the others.

```fixture "usage/sea-arena-replay.out"
$ sea-arena-replay
usage: sea-arena-replay [--allow-unchecked LABEL]... [--parse-only] [--input IN.terms --output OUT.terms] LOG
       sea-arena-replay --version
```

Exit status: `0` partial, `1` rejected, `2` usage error.

`sea-arena-echeck` checks an elaborated log in the shape of
`sea-arena-vcheck`, with the classes counted but not run.

```fixture "usage/sea-arena-echeck.out"
$ sea-arena-echeck
usage: sea-arena-echeck --input IN.terms --output OUT.terms ELAB_LOG
       sea-arena-echeck --unbound ELAB_LOG   (the steps alone: no claim; verdict unbound)
       sea-arena-echeck --version
       exit code: 0 partial, 1 rejected, 2 usage or unreadable file, 3 unbound (no claim)
```

# Building this manual

The manual is a Lake package of its own in `docs/verso`.
`python3 docs/verso/build.py` checks the examples against fresh runs of
the tools, builds the manual and renders it to
`docs/verso/_out/html-single/index.html`. The package's `README.md`
describes the steps, the pinned Verso version, and how to build against
a local Verso checkout without network access.
