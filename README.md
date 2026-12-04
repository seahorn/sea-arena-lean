# sea-arena-lean

Checkers, written and proved in Lean 4, for the certificate logs of the
arena rewriter of [sea-mlir](https://github.com/seahorn/sea-mlir). The
arena rewriter produces the term files and logs these tools read; it
will be in a later sea-mlir release. The formats are specified here, in
docs/Format.md, and the examples and tests use term files and logs that
are checked in.

The manual, with a worked example, is in `docs/verso`; `just docs` builds it (see `docs/verso/README.md`).

The arena rewriter simplifies a bit-vector query and writes a log of the
steps it took. A checker reads the log together with the query before and
after the rewrite (two term files) and either accepts the claim that the
two queries are equivalent or rejects the log with the first step it
cannot justify. This repository has:

- `sea-arena-vcheck`, the certified checker. It checks an elaborated log
  (below). Its code is the subject of a soundness theorem,
  `V.check_sound`: when it accepts, the input and output term files are
  equivalent under every interpretation. Every rule class of the
  rewriter is a verified decision procedure, with a complete fallback
  behind it: the step's terms are bit-blasted with Std's bit-blaster, an
  untrusted SAT solver (CaDiCaL) is asked for a refutation, and Std's
  verified LRAT checker checks it.
- `sea-arena-elab`, an untrusted elaborator from the arena's log to an
  elaborated log, which a checker can check without a union-find
  (docs/ElaboratedLog.md).
- `sea-arena-echeck`, an untrusted checker of elaborated logs, and
  `sea-arena-replay`, an untrusted compiled replay of the arena's log
  itself, both differential references for the certified checker.
- `sea-arena-solve`, a certified decision procedure for one term file:
  `unsat` is checked by Std's verified LRAT checker, `sat` by evaluating
  the file under the model (docs/Backend.md).

The project uses only Lean's standard library (Lean 4.35.0, see
`lean-toolchain`); it has no Mathlib dependency and no build dependency
on sea-mlir.

## Trust

The theorems are checked by Lean's kernel. `just axioms` prints the
axioms of every main theorem (`scripts/axioms.lean`) and fails unless
they are among `propext`, `Classical.choice` and `Quot.sound`: no
`sorryAx` and no `Lean.ofReduceBool` in the proofs. The executables run
the compiled code of the very functions the theorems are about
(`V.check`, Std's `LRAT.check`, the encoding), so the Lean compiler and
runtime are trusted, which is the same trust `Lean.ofReduceBool` and
`bv_decide` ask for. Also trusted: the semantics of the term language
(`ArenaReplay/Sem`, docs/Semantics.md), the term-file reader
`Terms.read`, which is not proved, and the executables' glue code
(reading files, printing verdicts). Not trusted: the log readers, the
elaborator, the SAT solver, the rewriter. docs/Proof.md, "Proved,
assumed, trusted", has the details.

## Formats

| input | header | specification |
|---|---|---|
| term file | `sea-terms 1` | docs/Format.md, section 1 |
| arena log | `{"t":"arena","version":1,...}` | docs/Format.md, section 2 |
| elaborated log | `{"t":"arena-elab","version":1}` | docs/Format.md, section 3 |

Format version 1: the term files and arena logs as produced by sea-mlir's
arena rewriter, the elaborated log as written by `sea-arena-elab`.

The tools reject any other version. `<tool> --version` prints the
release and these versions.

## Build

Install [elan](https://github.com/leanprover/elan); it fetches the
toolchain named in `lean-toolchain`. Then:

```sh
lake build        # or: just build
```

The executables are in `.lake/build/bin/`. The SAT solver of the
fallback and of `sea-arena-solve` is the CaDiCaL binary that ships with
the Lean toolchain; `ARENA_CADICAL` names another one.

## Run

A rewrite by sea-mlir's arena rewriter writes three files: the log
`run.log`, the input `run.in.terms` and the output `run.out.terms`.
To check them:

```sh
B=.lake/build/bin
$B/sea-arena-elab --input run.in.terms --output run.out.terms run.log -o run.elab
$B/sea-arena-vcheck --input run.in.terms --output run.out.terms run.elab
```

sea-arena-vcheck prints `key: value` lines ending in a verdict. Exit code
0 means `checked` (the theorem applies with no hypothesis), 1 rejected,
2 usage error or unreadable file, 3 unbound (`--unbound`: steps only, no
claim), 4 partial (`--survey` only). docs/Proof.md, "The executable",
lists the flags.

```sh
$B/sea-arena-solve run.out.terms   # exit 20 unsat, 10 sat, 0 unknown, 1 a failed check
```

docs/Replay.md describes sea-arena-replay, sea-arena-elab and
sea-arena-echeck, their output and their known deviations from the
Python reference.

## Test

```sh
just test
```

builds, runs `just axioms`, then the unit logs (`tests/logs`), the
elaborator and checker tests (`tests/elab`, including planted faults)
and the back end's tests (`tests/solve`). It needs only the Lean
toolchain, Python 3 and `just`.

For developers with a sea-mlir checkout: the tests can also compare
every unit log with sea-mlir's Python reference checker, `arena-check.py`,
which comes with the arena rewriter and is not in a sea-mlir release
yet. Set `ARENA_CHECK` to that file, or `SEA_MLIR` to the checkout:

```sh
SEA_MLIR=path/to/sea-mlir just test
python3 scripts/run-tests.py --py path/to/arena-check.py   # one script
```

Without either variable the tests print a `skip:` line for the
differential and run the rest; CI runs them so.

## Corpus runs

The `sweep`, `faults`, `elab-sweep`, `elab-faults` and `vcheck-sweep`
recipes run the tools over a directory of logs named by `ARENA_CORPUS`
(`ARENA_JOBS` parallel jobs, default 2; output under `ARENA_OUT`,
default `build/sweep`). A corpus is a directory of `NAME.log` files, each
with `NAME.in.terms` and `NAME.out.terms` next to it, as sea-mlir's arena
rewriter writes them, one rewrite per query; a log may refer to its input
file by hash (docs/Format.md, "The input by reference"). The `corpus/`
directory is ignored by git, for a local corpus. The recipes that compare
against the Python reference are for developers with a sea-mlir checkout;
they stop with a message when neither `ARENA_CHECK` nor `SEA_MLIR` is set.

## Relation to sea-mlir

sea-mlir (github.com/seahorn/sea-mlir) is the producer: its arena
rewriter (C++) writes the term files and the logs, and comes with the
Python reference checker `arena-check.py`. The arena rewriter will be in
a later sea-mlir release. This repository depends on none of it to build
or to run: it specifies the formats it reads (docs/Format.md), its tests
and examples use checked-in files, and the Python checker is an optional
differential reference for developers with a sea-mlir checkout.

## Documents

| document | content |
|---|---|
| docs/Format.md | the three formats: term files, arena logs, elaborated logs |
| docs/Proof.md | the certified checker, its theorem, the verified classes, the fallback |
| docs/Semantics.md | the term language and its meaning: the statement of the theorem |
| docs/ElaboratedLog.md | the elaborator and the design of the elaborated log |
| docs/Backend.md | sea-arena-solve: pipeline, encoding, theorems |
| docs/Replay.md | the untrusted tools, their output and data structures |

The documents name development milestones M0 to M5: M0 the replay, M1
the elaborator, M2 the certified checker, M3 its verified classes, M4
the binding of the claim to the term files, M5 the fallback.

## License

Apache License v2.0 with LLVM Exceptions (`LICENSE`). Each source file
carries an SPDX header; `REUSE.toml` covers the files that cannot.
