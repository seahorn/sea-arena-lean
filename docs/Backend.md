# The certified back end: `sea-arena-solve`

`sea-arena-solve` decides one term file (`sea-terms 1`,
docs/Format.md, section 1): is the conjunction of its
Boolean roots satisfiable? Its answer is checked: an `unsat` verdict by
Std's verified LRAT checker against the CNF of the encoded formula, a
`sat` verdict by evaluating every node of the file under the model. The
encoding is the one of the checker's fallback (docs/Proof.md, "The
fallback"), with constants folded and nodes expanded into their readers.

With a checked arena log (sea-arena-vcheck), it gives the
unsatisfiability of a query from the rewritten query: the log's claim
says the input and output are equivalent, and `V.unsat_of_claim`
transfers the output's unsatisfiability to the input.

A tactic `sea_bv_decide` that would use this back end inside Lean
proofs is planned; it does not exist. Its intended shape is at the end of
this document.

## The pipeline

`sea-arena-solve [--sat-limit S] FILE.terms` (`SolveMain.lean`, proofs
in `ArenaReplay/V/Solve.lean`):

1. read: `Terms.read`, `Sem.ofFile`, `loadSteps` (the store), roots of
   sort bool (`rootsBool`);
2. encode: `rootsFormula`: from the roots, the fallback's `gather`
   (through the nodes' own arguments, no view, nothing free): a node
   that is not expanded is a bit-vector variable with its operator over
   its arguments as a local constraint (`opDef`); the atoms of one name
   and sort are one variable; foreign nodes get Ackermann's constraints;
   the formula is the conjunction of the roots and the constraints;
3. bit-blast (`BVLogicalExpr.bitblast`), CNF (`relabelNat'`,
   `AIG.toCNF`), DIMACS;
4. SAT: CaDiCaL (looked up by `ArenaReplay/Cadical.lean`: the
   file named by `SEA_ARENA_CADICAL` (`ARENA_CADICAL` of v0.1.0 still
   works) if set, which must exist; else `cadical` next to the
   executable; else the Lean toolchain's, under `$ELAN_HOME` or
   `$HOME/.elan`; else `cadical` on `PATH`. The tool prints
   `cadical: env|exe-dir|toolchain|path`) with `bv_decide`'s flags (`--lrat
   --binary=true --quiet --shrink=0 --unsat`), `-t S` when a limit is
   given;
5. unsat: Std's `parseLRATProof`, Lean's `LRAT.trim` (untrusted, as in
   `bv_decide`), Std's `LRAT.check` against the CNF of step 3;
   sat: the model's bits of each atom's variable (DIMACS variable = AIG
   atom + AIG size + 1) give an interpretation (`other` = `Unit`), and
   `evalNodes` evaluates every node of the file (`Sem.evalOp` per node,
   memoized by id) and the roots.

Verdicts: `unsat` (exit 20), `sat` (10), `unknown` (0: the SAT limit;
1: a failed LRAT or model check, which is a bug in an untrusted part,
never a wrong verdict), usage error or unreadable file (2). Phase times
and sizes are printed as `time.*` and `solve.*` lines, flushed as they
come.

Options: `--no-expand` (constants only, no expansions), `--expand-depth
D`, `--bool-share T` (below), `--no-trim` (check the untrimmed proof),
`--keep-cnf PATH`, `--test-corrupt` (tests only: flips the model and
drops the proof's last step, so both checks must reject).

## Theorems

In `just axioms`; standard axioms only.

- `V.solve_unsat_sound`: if `ofFile steps roots = .ok tf`,
  `loadSteps {} steps.toList = .ok S`, `rootsBool S roots.toList`,
  `rootsFormula S roots.toList order D T = some (φ, g)` (any expansion
  order, depth bound D and sharing bound T) and
  `LRAT.check proof (AIG.toCNF φ.bitblast.relabelNat'.1) = true`, then
  `TermFile.wf tf` and `∀ I, meaning I tf = false`: the file's roots are
  unsatisfiable. The proof reuses the fallback's: every constraint holds
  under an assignment that agrees with an interpretation (`gather_ok`,
  `ackC_valid`, `agreeAll_exists`), a root that holds has its bit set,
  every expansion has its node's value (`MSound`), and Std's theorems
  turn the checked proof into the formula's unsatisfiability (as
  `refutes_ok`).
- `V.solve_sat_sound`: if `evalNodes I S steps.toList {} = some M` and
  the roots are true in M, then `meaning I tf = true` (every memo entry
  is its node's `Sem.denote`; `evalG` is `Sem.evalOp` with a guard on
  huge left shifts, `evalG_eq`).
- `V.unsat_of_claim`: `Claim tin tout` (a checked arena log,
  `check_sound`) and the output's unsatisfiability give the input's.

The executable passes the values the theorems are about (the same `φ`,
the same CNF); that glue (`SolveMain.lean`) is not verified, as
`VCheckMain.lean` is not.

## The encoding

The language is `bv_decide`'s: `BVExpr w` and `BVLogicalExpr`
(docs/Proof.md, "The formula"). Three refinements over one variable per
node make the CNF small.

### Constants

A constraint reads a numeral argument as its `BVExpr.const` and
`true`/`false` as `BoolExpr.const` (`Fallback.lean`, `axOf`; shared with
the checker's fallback). Std's bit-blaster then folds an operator over a
constant: its multiplier skips a constant operand's zero bits, and its
AIG folds gates over constants. The proofs of `opDef_iff` need only that
each argument is read as its value (`Ax`, `ArgOk`); the fallback's
completeness theorems keep their statements.

### Bit-vector expansions

A node of sort bv whose operator `BVExpr` expresses without a case split
is read as its expression over its arguments and has no variable or
constraint of its own (`Solve.lean`, `expand`, `bvExpr`). Those
operators are numerals, `bvnot`, `bvneg`, `bvadd`, `bvmul`, `bvand`,
`bvor`, `bvxor`, `bvsub`, `bvurem`, the shifts, `concat`, `extract`,
`zero_extend`, `sign_extend` (the mask of the argument's sign bit,
`replicate` of a 1-bit `extract`, appended to the argument) and `ite`,
which becomes `(d &&& m) ||| (e &&& ~~~m)` with m the mask of the
condition's bit. Expansions are built once per node in file order, so
they share their arguments' expressions, and Std's bit-blaster caches a
`BVExpr` by hash and structural equality, so a shared node is blasted
once.

Nodes that keep their variables: `bvudiv` and the signed divisions
(they have case splits), atoms, foreign nodes and the arguments of
foreign nodes, which Ackermann's constraints read.

`--expand-depth D` bounds how many expansions nest in one expression
(default 4096, not tuned). Std's bit-blaster recurses on an expression,
and the bound keeps that recursion off the stack limit. It counts nested
expansions, not the depth of an n-ary operator's fold. `solve.nodes`
prints `expanded=` and `expand-depth=`.

### Boolean expansions

A Boolean node whose operator `boolDef` expresses is read as its
expression over its arguments and has no variable or constraint. The
expressions are `BoolExpr` gates for `not`, `and`, `or`, `xor`, `=>`,
`iff`, Boolean `ite`, and Boolean `=`/`distinct`, and `BVPred` literals
for bit-vector `=`/`distinct` and the eight comparisons. The roots are
read the same way. An expansion map entry is a bit-vector or a Boolean
expression (`Ex`), and `axOf` reads both.

Std's bit-blaster in Lean 4.35.0 has no cache for the Boolean layer: it
walks a `BoolExpr` as a tree. Inlining a shared Boolean node adds no
gates, because the AIG hashes gates structurally, but the walk repeats
once per path, which is exponential on a chain of shared nodes.
`boolKeep` therefore counts, in reverse file order, how often each
Boolean node would be walked if expanded: once per reader that is not
expanded (a constraint or a root), and the reader's own count per reader
that is expanded. A node keeps its variable when the count exceeds T
(`--bool-share T`, default 16, not tuned). So no node is walked more
than T times, and the walk is at most T times the number of Boolean
edges. These Boolean nodes also keep their variables: conditions of a
bit-vector `ite` (the bitwise select reads the variable's bit), atoms,
foreign nodes, arguments of foreign nodes, and nodes beyond
`--expand-depth`.

### Soundness of the expansions

`MSound` says each expansion has its node's value wherever every
variable has its node's value (`Ex.Holds`). `expand_sound` proves the
bit-vector case by `bvExpr_eval` (with `signExtend_eq`, `eval_maskE` for
`sign_extend`) and the Boolean case by `boolDef_ok`, with the
injectivity of the encoding on the arguments for `=` over sort `other`
(`inj_of_kids`). `axOf_sound` reads both kinds. So soundness does not
depend on which nodes are expanded: `solve_unsat_sound` holds for every
expansion order, D and T.

The checker's fallback uses no expansions. Its completeness theorems
(`fallback_complete`, `fallbackF_complete`, `vcheckWith_complete`,
`step_e_complete`) are about the constants-only encoding. Expanding
there would need `node_agree` for expanded nodes (open).

## What is trusted

- The Lean kernel for the theorems, with the standard axioms.
- The compiler and runtime that run the compiled definitions
  (`LRAT.check`, `gather`, `bitblast`, `evalNodes`, and `V.check` in
  sea-arena-vcheck): the trust that `Lean.ofReduceBool` asks.
- The semantics `Sem` and the term reader `Terms.read` (not proved).
- The executables' glue (`SolveMain.lean`, `VCheckMain.lean`) and, for
  now, the composition of two runs by hand: sea-arena-vcheck's claim and
  sea-arena-solve's verdict, joined by `unsat_of_claim`.

Untrusted: CaDiCaL, `LRAT.trim`, the arena rewriter (C++, the producer of the term files),
sea-arena-elab, the model reading.

## Tests

`tests/solve` (`scripts/run-solve-tests.py`, part of `just test`): each
file's verdict, and again with `--no-expand`, `--expand-depth 1`,
`--bool-share 0` and `--bool-share 1000000` (the same verdict), and with
`--test-corrupt` (both checks must reject: verdict `unknown`, exit 1).
Clause bounds in `tests/solve/expected.txt` pin the encoding:

- unsat-mulconst: `x * 1` and `x * 4` against `x` and `x << 2` at 64
  bits fold to a few clauses; a multiplier over a variable would be about
  100,000.
- unsat-expand, sat-expand: every expanded bit-vector operator.
- unsat-boolexp, sat-boolexp: every connective and comparison expanded
  into the `BoolExpr`.
- sat-boolchain: a 40-deep chain of shared Boolean nodes. Expanded
  without the bound T it would be walked 2^40 times; it must finish
  within the test's time limit.
- unsat-sext, sat-sext: `sign_extend` as an expression.

## Planned: `sea_bv_decide`

A tactic of this name is planned, not implemented. The intended design:
reflect the goal into `Sem`'s `Term` (with sharing), run the arena
rewriter (external, its log checked by the compiled verified checker),
decide the rewritten query with this back end, and close the goal with
one theorem application whose side condition is evaluated natively
(`Lean.ofReduceBool`, the trust shape of `bv_decide`), with no
`bv_normalize` pass and no per-goal compilation of a reflected term. What
the kernel would check per goal (that the goal is the `meaning` of the
reflected term) is open.
