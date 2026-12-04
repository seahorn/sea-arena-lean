# Changelog

## 0.1.0

First public release.

- `sea-arena-vcheck`: the certified checker of elaborated arena logs,
  with its soundness theorem `V.check_sound`. The rule classes ac(op),
  slice, lin, bool and subst are verified decision procedures, and a
  complete SAT-based fallback (Std's bit-blaster and verified LRAT
  checker, CaDiCaL as an untrusted oracle) stands behind each of them.
- `sea-arena-solve`: a certified decision procedure for one term file,
  with `V.solve_unsat_sound` and `V.solve_sat_sound`.
- `sea-arena-elab`, `sea-arena-echeck` and `sea-arena-replay`: the
  untrusted elaborator, checker of elaborated logs and replay of arena
  logs.
- Formats read: arena logs version 1, term files `sea-terms 1`,
  elaborated logs version 1 (`--version` prints them), as produced by
  sea-mlir's arena rewriter, which will be in a later sea-mlir release.
  docs/Format.md specifies all three.
- The manual (`docs/verso`), built and checked in CI and uploaded as a
  workflow artifact.
- `just axioms` checks that the theorems use only `propext`,
  `Classical.choice` and `Quot.sound`.
