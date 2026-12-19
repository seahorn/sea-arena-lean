# Changelog

## Unreleased

- Documentation: sea-mlir 0.12.0 ships the arena rewriter (`sea-terms`),
  the Python reference checker (`sea-arena-check`) and `sea-vc`'s
  simplifier logs (`--rewrite-log`, layers ptr-erasure and arrays); the
  docs said these were in a later sea-mlir release.
- CI against released sea-mlir uses 0.12.0: the committed logs in
  `tests/sea-mlir/logs` are those of 0.12.0 (18 logs, the modes `arena`,
  `rewrite-log` and `rewrite-log-arrays`), and a release that cannot
  write one of these modes fails the job (before, only `arena`).

## 0.2.0

- `sea-arena-solve`: a checked model of roots that reach a foreign
  function (`app`; the pointer operators of the layer `ptr-erasure` are
  not foreign) or an atom of sort `other` read other than as a pointer
  operator's integer argument (every node reachable from the roots,
  free definitions included, so the verdict does not depend on
  `--free-defs`) is the new verdict `uninterpreted-sat`,
  exit status 11, after one line `solve.uninterpreted: function "f"` or
  `solve.uninterpreted: atom other "u"` per name (the term format's
  quoting). Its claim is `V.solve_sat_sound` under the format's
  semantics, in which those are any functions and values:
  `select(store(a, i, v), i) != v` is `uninterpreted-sat`, unsat under
  the array axioms. A formula without them is `sat` (exit 10) as
  before; the other exit codes keep their meaning.
- `sea-arena-solve`: a `sat` model of a file with foreign functions
  (`app`) or values of sort `other` passes the model check. The model
  was `other` = `Unit` with every foreign function constant, so a
  satisfiable file that needs two values of sort `other` or two values
  of one function (two `select`s of one memory atom that differ, as
  sea-mlir writes before the Ackermann reduction of arrays) got
  `unknown` (`solve.model`). The carrier of `other` is now the
  bit-vectors of the width of its variables, and each foreign function
  is read off the formula's foreign nodes (`appTable`). Untrusted code
  only; `V.solve_sat_sound` holds for every interpretation.
- Binary releases: pushing a tag `v<version>` builds, tests and packages
  `sea-arena-lean-<version>-linux-x86_64.tar.gz` (the five tools,
  CaDiCaL from the toolchain, licenses and a manifest with the commit,
  the toolchain, the theorems and their axioms, and the files' hashes)
  on GitHub, attests its build provenance, uploads it with its `.sha256`
  file to a draft release, tests the draft's assets and then publishes
  the release; no asset is replaced without `overwrite` (`release.yml`,
  `docs/Release.md`). The binaries need the glibc of `glibc_required`
  in MANIFEST.json, measured per toolchain (2.27 with Lean v4.35.0).
- CI checks the certificate logs of the latest sea-mlir release: its
  `sea-vc` writes logs for the programs of `tests/sea-mlir/programs`, and
  the tools of the commit check them (`sea-mlir.yml`,
  `scripts/sea-mlir-compat.py`); options a release lacks are skipped with
  a notice, except those of the committed logs (`--arena-log`), whose
  loss fails. `just test` checks the logs of sea-mlir 0.11.1, committed
  in `tests/sea-mlir/logs`.
- `--version` states the formats the tools read: versions 1 and 2 of
  arena logs, term files and elaborated logs, and the layers `bv`,
  `ptr-erasure`, `arrays` (it said version 1 only).
- Documentation: the README shows how the tools fit, the certified
  chain with arrays and pointers, and the trust base, as diagrams; the
  manual has a chapter on arrays and pointers (layers, the class array,
  the Ackermann step with a checked example, the chain to a certified
  `unsat`) and covers format version 2, the `w` and `ack` steps, the
  three claims, the class cmp and the pointer readings of the classes.
- The class bool decides an order (bvult, bvule, bvugt, bvuge, bvslt,
  bvsle, bvsgt, bvsge) whose two arguments have one value, one node or
  two equal numerals: false when strict, true otherwise (`bevOrd`,
  `bevOrd_ok`); any other order stays an atom. The elaborator reads such
  an order in a bool view as a structure over its two arguments, read as
  leaves. Matches sea-mlir's arena-check.py `check_bool` (rules
  bv.cmp.refl).
- `sea-arena-solve` reads term files with the layers `ptr-erasure` and
  `arrays` (`sea-terms 2 bv ptr-erasure arrays`, as sea-mlir's rewriter
  writes its output after the Ackermann reduction of arrays). The
  pointer operators are read by their definitions (`Sem.ptrConv`, as in
  sea-arena-vcheck), encoded by the fallback's exact encodings
  (`ptrBvDef`, `ptrBoolDef`) and evaluated by `Sem.ptrOp` in the model
  check; those of sort bv are expanded into their readers (`ptrBvExpr`,
  `ptrBvExpr_eval`), so the CNF is about the size of the one for the
  same query with the pointers erased by the writer. `ptr-segment` stays
  a foreign operator. The soundness theorems
  are unchanged: they hold for every list of steps, the layer's included.
  A file that uses arrays (an array operator, or a node with an argument
  of array sort) is refused (`terms.layer`); an array atom that nothing
  reads is accepted.
- The classes lin and bool read the pointer operators natively. lin reads
  ptr-eq as an equation (`isEqOp`, `eqop_val`: ptr-eq is the equality of
  its two bit-vectors), as it reads the pointer operators of bit-vector
  value by their definitions. bool interprets ptr-eq as `=` in ite-push
  and in its tree, and decides a compare the cited facts and the
  assignment leave open by linear forms (`linDecideV`, moved to
  `V/Lin.lean`; `cmpv`, `pdec`); a compare they leave open is the atom of
  its normalized linear form (`BKey.lin`), so x + k = y + k and y = x are
  one atom; an ite under a linear operator (e.g. a pointer index) in such
  a compare is replaced by its chosen branch when its condition is known,
  else its condition is split (`iteSub`). The class lin as run is lin,
  else bool (`linOrBool`). slice reads the pointer markers (addr,
  ptr-to-int, ptr-from-int, ptr-to-bits, ptr-from-bits) as their
  argument. On 80 logs with the layers arrays and ptr-erasure the class
  steps left to the fallback go from 945 to 0.
- Class `array` has a decision procedure of its own (`V/Arr.lean`,
  `arrProc`, `arrProc_sound`): read over write (`row.store-hit`,
  `row.store-skip`, `row.store`, `row.ite`, a read of a const-array) and
  write over write (`wow.collapse`, `wow.squash`) on the nodes read
  through the view, the indices decided by linear forms (`linDecideV`).
  A step it rejects goes to the fallback, as before. `sea-arena-vcheck`
  prints `paths: array.fast=N array.fallback=M`; `--fast-off array` and
  `--survey` cover the class.
- Layers `arrays` and `ptr-erasure` in arena logs (header `layers`).
  Arrays are part of the trusted semantics (`select`, `store`,
  `const-array`, `=` on arrays). Pointer operations are defined as their
  BV erasure (`Sem.PtrOp`: `ptr-index`, `offset`, `overlap` and the other
  PTR_DEFS operators) and need no rewrite rules; a class `ptr(c)` is read
  as class `c`, except `ptr(cong)`, which is refused (`e.rule-unknown`).
  The layer reserves the operator names: a malformed pointer node (sort
  pattern, arity, an integer argument that is not an integer atom) is
  `d.sort`, in a log and in a term file; `ptr-segment` stays foreign.
  The direct path (`sea-arena-vcheck --arena`) refuses logs with either
  layer (`log.layer`); they go through the elaborator and
  `sea-arena-vcheck`.
- Term files declare the layer ptr-erasure (`sea-terms 2 bv ptr-erasure
  ...`, as sea-mlir's writers now do): a term file with a pointer
  operator (an `app` of a PTR_DEFS name or `ptr-segment`) and without the
  layer in its header is `terms.layer`, and a file's pointer operators
  are read by their definitions when its own header lists the layer, not
  its log's. A file may list fewer layers than its log.
- The ack step (the Ackermann reduction of base arrays, sea-mlir
  `--simplify-ackermann`): `sea-arena-elab` checks it as sea-mlir's
  `arena-check.py` does (index pairs by the classes and the linear
  difference, with ptr-erasure the pointer operators of bit-vector value
  read by their definitions, `Sem.ptrOp`, as `linDecide` reads them; a
  pair still undecided under ptr-erasure is counted `unchecked.m0:
  ack.pair`) and writes it to the elaborated log;
  `sea-arena-replay` prints `hidden-out:` and the claim with it;
  `sea-arena-echeck` counts the step without checking it;
  `sea-arena-vcheck` checks it (`ackCheck`, index pairs decided by linear
  forms, `linDecide`) and proves it (`ack_sound`). The theorem's claim is
  now `ClaimUpTo2 tin tout r.hidden r.hiddenOut`: exists hidden-out .
  output <=> exists hidden . input, the cell values hidden on the output
  side (`hidden-out:`); `check_sound_upTo` gives `ClaimUpTo` without ack
  steps. `check_sound` moved from `V/Drop.lean` to `V/Ack.lean`. The
  direct path refuses the step (`log.layer`).
- Array extensionality in the fallback: an equality of arrays is read
  through a read at a fresh index (`extC`); `formula_sound` covers it.
- Class `array` of e steps, decided by the fallback: sea-mlir's array
  steps `const-eq`, `ite-same`, `overwrite`, `squash`, `store-const` and
  `store-self` are now checked, with the read-over-write steps `hit` and
  `skip`. Tests in tests/arrays (`scripts/run-array-tests.py`).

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
