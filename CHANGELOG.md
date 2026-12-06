# Changelog

## Unreleased

- Class `lin` reads `bvnot` as `-x - 1` (two's complement), so
  `bvnot (bvnot x) = x` and other linear identities with `bvnot` are
  decided by the class without the fallback (`LForm.eval_not`, part of
  `lin_sound` and `linF_sound`; the elaborator's lin views read through
  `bvnot`). sea-mlir's `arena-check.py` reads it alike.
- Batch subst: class `subst` with `adv` [k_1 .. k_m], m >= 2, hypotheses
  read from b in witness order (`batch_sound`, part of `subst_sound`).
- drop-def: the `w` step (one definition, or a list in elaborated logs)
  replaces definitions by `true` at positive positions; the claim of a
  log with drops is `ClaimUpTo` (output <=> exists hidden . input), and
  `V.check_sound` now concludes `ClaimUpTo tin tout r.hidden` (`Claim`
  when nothing is hidden, `check_sound_claim`). New kinds `w.shape`,
  `w.def`, `w.occurs`, `w.polarity`, `w.used`, `w.phase`, `q.hidden`
  (arena log) and `w.walk` (`sea-arena-vcheck`); `hidden:` output line.
- The direct path (`sea-arena-vcheck --arena`) checks batch subst and `w`
  steps; `V.checkD_sound` concludes `ClaimUpTo tin tout r.hidden`
  (`checkD_sound_claim`: `Claim` when nothing is hidden).
- Class `slice` decides Boolean sides too: `true`, `false` or equations
  with a constant side, read bit by bit as literals on the other side's
  segments (e.g. `extract(63, 1, sign_extend(v)) = 0` to
  `extract(31, 1, v) = 0`, or to false); `slice_sound` covers them.
- `sea-arena-vcheck --arena LOG --input IN --output OUT`: the direct path,
  a verified check of the arena log itself without elaboration
  (`V.checkD_sound`, `V.checkD_sound_vcheckWith`); a log that relies on
  an equality it does not perform is `outside-fast-path`, exit code 5
  (a class step the class and the fallback reject is `e.class`, exit 1;
  `--cycle-check` adds the `e.cycle` format check).
  The abstract model with soundness and relative completeness is
  `ArenaReplay/DirectModel.lean`. Tests in tests/direct, `just
  direct-sweep` for corpora.
- `sea-arena-solve`: root conjuncts `x = t` whose atom `x` nothing else
  reads are not encoded, and a model gets `x` from `t` (`--free-defs`);
  the CNF is simplified by units and equivalent literals, each step
  checked against its clauses, before CaDiCaL (`--no-units`,
  `--units-rounds`, `--no-equivs`), with `V.solve_unsat_sound_units`.
- CaDiCaL lookup in one place (`ArenaReplay/Cadical.lean`), for
  `sea-arena-vcheck` and `sea-arena-solve`: `SEA_ARENA_CADICAL` (must
  exist when set; `ARENA_CADICAL` is still read), `cadical` next to the
  executable, the toolchain's (honouring `ELAN_HOME`), `PATH`. The tools
  print a `cadical: <how>` line.
- GitHub Pages: `.github/workflows/pages.yml` builds the manual and
  deploys it to https://seahorn.github.io/sea-arena-lean/.
- README rewritten and shortened; AUTHORS added; corpus runs and the
  differential tests moved to docs/Replay.md.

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
