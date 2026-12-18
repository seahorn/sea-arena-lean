# The certified back end: `sea-arena-solve`

`sea-arena-solve` decides one term file (`sea-terms 1`, or
`sea-terms 2` with the layers `ptr-erasure` and `arrays`; docs/Format.md,
section 1 and "Versions and layers"): is the conjunction of its
Boolean roots satisfiable? Its answer is checked: an `unsat` verdict by
Std's verified LRAT checker against the CNF of the encoded formula, a
`sat` verdict by evaluating every node of the file under the model. The
encoding is the one of the checker's fallback (docs/Proof.md, "The
fallback"), with constants folded and nodes expanded into their readers.

With a checked arena log (sea-arena-vcheck), it gives the
unsatisfiability of a query from the rewritten query: the log's claim
says the input and output are equivalent (up to the hidden atoms), and
`V.unsat_of_claim`, `V.unsat_of_claimUpTo` and `V.unsat_of_claimUpTo2`
transfer the output's unsatisfiability to the input, one per claim.

A tactic `sea_bv_decide` that would use this back end inside Lean
proofs is planned; it does not exist. Its intended shape is at the end of
this document.

## The pipeline

`sea-arena-solve [--sat-limit S] FILE.terms` (`SolveMain.lean`, proofs
in `ArenaReplay/V/Solve.lean`):

1. read: `Terms.readL`, `Sem.ofFile`, `loadSteps` (the store), roots of
   sort bool (`rootsBool`); with the layer `ptr-erasure` in the header,
   the pointer operators are `Op.ptr` (`Sem.ptrConv`, as for
   sea-arena-vcheck), encoded by their definitions (`ptrBvDef`,
   `ptrBoolDef`) and evaluated by them in the model check (`Sem.ptrOp`);
   `ptr-segment` stays a foreign operator (Ackermann's constraints). A file
   that uses arrays (an array operator, or a node with an argument of
   array sort) is refused (`terms.layer`): the encoding has no
   constraints for them and the model check no array values. An array
   atom that nothing reads is accepted;
2. encode: `rootsFormula`: the roots' conjuncts but the free
   definitions (`freeDefs`, below); from them, the fallback's `gather`
   (through the nodes' own arguments, no view, nothing free): a node
   that is not expanded is a bit-vector variable with its operator over
   its arguments as a local constraint (`opDef`); the atoms of one name
   and sort are one variable; foreign nodes get Ackermann's constraints;
   the formula is the conjunction of the roots and the constraints;
3. bit-blast (`BVLogicalExpr.bitblast`), CNF (`relabelNat'`,
   `AIG.toCNF`); simplify: rounds of unit propagation and
   equivalent-literal substitution on the CNF (untrusted search, each
   step checked: `simplify`, below); a conflict of unit propagation is
   refuted by an LRAT proof built from its trail, without step 4;
   DIMACS;
4. SAT: CaDiCaL (looked up by `ArenaReplay/Cadical.lean`, only when it
   is run: the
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
   atom + AIG size + 1; a variable that a unit or an equivalence
   replaced gets its value from it) give an interpretation: the carrier
   of `other` is the bit-vectors of width `kOf S` (the width of the
   variables of the nodes of sort `other`), an atom is its variable's
   value, and a foreign function is read off the formula's foreign
   nodes, the value of the first node of the symbol at its arguments'
   values (`appTable` in `SolveMain.lean`, untrusted; Ackermann's
   constraints make the others agree), the default elsewhere. It is
   extended by the free definitions, and
   `evalNodes` evaluates every node of the file (`Sem.evalOp` per node,
   memoized by id) and the roots.

Verdicts: `unsat` (exit 20), `sat` (10), `uninterpreted-sat` (11,
below), `unknown` (0: the SAT limit;
1: a failed LRAT or model check, which is a bug in an untrusted part,
never a wrong verdict), usage error or unreadable file (2). Phase times
and sizes are printed as `time.*` and `solve.*` lines, flushed as they
come.

A model-checked `sat` is plain `sat` (exit 10) only when the roots
rely on nothing foreign. Otherwise it is the verdict
`uninterpreted-sat` (exit 11), when the nodes reachable from the roots
(through the arguments; the free definitions included, whatever
`--free-defs` drops, so the verdict does not depend on the options)
include

- a foreign function: an `app` node (the pointer operators of the layer
  `ptr-erasure` are not foreign; `ptr-segment` is), or
- an atom of sort `other` read by a node that is not a pointer
  operator. A pointer operator reads its `other` arguments (the strides,
  c and K of `ptr-index`, `offset`) only as integers, by their names
  (`Sem.ptrConv`), so an atom that only pointer operators read is
  interpreted; the same atom also read by `=`, `ite` or an `app` is not.

This is conservative: a free definition `x = f(y)` with x of sort bv
makes the answer `uninterpreted-sat`, though any f gives x a value
(`foreignUse` in `SolveMain.lean`).

Before the claim, one line per function and per atom, functions first,
each group sorted by name:

    solve.uninterpreted: function "select"
    solve.uninterpreted: atom other "u,1"

The name is always in the term format's quoting (docs/Format.md): `"`,
the name with `"` as `\"`, `\` as `\\` and each byte outside printable
ASCII as `\xHH` (lowercase hex), then `"`; the term reader reads it
back, so a name with a comma, a space or a quote stays one field. The
claim is the one of `sat`, `V.solve_sat_sound`: the roots are true under
the model, an interpretation of the format, in which a foreign function
is any function and U any nonempty set. It is not a model of the
SMT-LIB query: `select(store(a, i, v), i) != v` (tests/solve/row.terms)
is `uninterpreted-sat`, while it is unsat under the array axioms, and
`u != v` over two atoms of sort `other` (tests/solve/sat-other-atoms.terms)
needs a foreign sort with two values. A sat answer for the SMT-LIB query
needs more (that the functions and values read can be given their
meaning, as for `select` alone over distinct atoms).

Options: `--no-expand` (constants only, no expansions), `--expand-depth
D`, `--bool-share T`, `--free-defs P`, `--no-units`, `--units-rounds R`, `--no-equivs` (below), `--no-trim` (check the untrimmed proof),
`--keep-cnf PATH`, `--test-corrupt` (tests only: flips the model and
drops the proof's last step, so both checks must reject).

## Theorems

In `just axioms`; standard axioms only. They are about every list of
steps: a step marked with the layer `ptr-erasure` (`ptrLayer`) reads its
pointer operator by `ptrConv` in `ofFile` and in `loadSteps` alike, so
the layer adds no theorem and no hypothesis; the encoding of the pointer
operators is exact (`ptrBv_eq`, `ptrBool_ok`, docs/Proof.md, "Pointer
operators").

- `V.solve_unsat_sound`: if `ofFile steps roots = .ok tf`,
  `loadSteps {} steps.toList = .ok S`, `rootsBool S roots.toList`,
  `rootsFormula S roots.toList order D T sel = some (φ, g)` (any expansion
  order, depth bound D, sharing bound T and set of dropped root
  conjuncts `sel`) and
  `LRAT.check proof (AIG.toCNF φ.bitblast.relabelNat'.1) = true`, then
  `TermFile.wf tf` and `∀ I, meaning I tf = false`: the file's roots are
  unsatisfiable. The proof reuses the fallback's: every constraint holds
  under an assignment that agrees with an interpretation (`gather_ok`,
  `ackC_valid`, `agreeAll_exists`), a root that holds has its bit set,
  every expansion has its node's value (`MSound`), every kept root
  conjunct holds (`keptRoots_ok`: the arguments of a root `and` hold,
  and dropping conjuncts keeps the rest), and Std's theorems
  turn the checked proof into the formula's unsatisfiability (as
  `refutes_ok`).
- `V.solve_unsat_sound_units`: the same, with the LRAT proof checked
  against `simplify (AIG.toCNF φ.bitblast.relabelNat'.1) cs` for any
  list of steps `cs` (`unsat_of_simplify`: a refutation of the
  simplified CNF refutes the CNF). `sea-arena-solve` cites it when it
  simplified the CNF, and `solve_unsat_sound` when no step applied.
- `V.solve_sat_sound`: if `evalNodes I S steps.toList {} = some M` and
  the roots are true in M, then `meaning I tf = true` (every memo entry
  is its node's `Sem.denote`; `evalG` is `Sem.evalOp` with a guard on
  huge left shifts, `evalG_eq`).
- `V.unsat_of_claim`: `Claim tin tout` (a checked arena log,
  `check_sound_claim`) and the output's unsatisfiability give the input's;
  `V.unsat_of_claimUpTo` (a log with drops, `ClaimUpTo`) and
  `V.unsat_of_claimUpTo2` (a log with an ack step, `ClaimUpTo2`) the
  same.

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
condition's bit. With the layer `ptr-erasure`, the pointer operators of
sort bv are expanded too (`ptrBvExpr`, the right sides of `ptrBvDef`: a
pointer index or offset as its sum, `ptr-diff` as a subtraction, a
marker as its argument; `ptrBvExpr_eval`), and the Boolean ones (`ptr-eq`,
`overlap`) are Boolean expansions (`ptrBoolDef`). So a pointer
node has no variable and no constraint of its own, and the CNF is about
the size of the one for the same query with the pointers erased by the
writer.
Expansions are built once per node in file order, so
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

### Free definitions

A root conjunct `x = t` (`=` or `iff`, x on either side), where x is an
atom that no other node reachable from the roots uses and t does not
contain, is satisfied by giving x the value of t. The root `x` alone
(x := true) and `not x` (x := false) are the same with a constant. Root
elimination in the arena rewriter keeps such definitions on purpose (they
make its rewrite an equivalence); z3's solve-eqs removes them again.

`freeDefs` (`Solve.lean`) finds them: the roots' conjuncts (`rootConj`: a
root `and` is replaced by its arguments, recursively, each node once),
use counts per node and per atom key (name and sort; the atoms of one key
are one variable) over the nodes reachable from the conjuncts, and a
conjunct is dropped when it is used once (as a conjunct) and its atom
key once (by it). Dropping it removes its uses, recursively for the nodes
it alone reached; that can free the atom of another conjunct (`x = y`,
then `y = t`), so the search repeats over the conjuncts, at most P
passes (`--free-defs P`; 0: none dropped and no flattening, the encoding
of v0.1.0). `solve.nodes` prints `free-defs=` and `free-def-passes=`.

Soundness of `unsat` needs nothing of this: a refutation of any subset of
the root conjuncts refutes the roots (`keptRoots_ok`), so
`solve_unsat_sound` holds for every `sel`. A `sat` model is extended
before the model check: the dropped definitions, the last dropped first,
give their atom the value of t (or the constant) under the model
(`extendModel` in `SolveMain.lean`, untrusted, memoized). A definition's t
reads only atoms of definitions dropped after it, so one memo serves all.
The model check then evaluates every node of the file as before
(`solve_sat_sound`). `--test-corrupt` flips the extended values too.

### Units and equivalences

After `AIG.toCNF`, the CNF is simplified in rounds (`Units.lean`; the
search in `SolveMain.lean` is untrusted, each step is checked):

- units: unit propagation (`bcpTrail`) gives the literals fixed at level
  0, each with the index of its reason clause. `checkTrail` checks them
  in order: the reason contains the literal and every other literal of
  it is false under the literals before. `reduce` drops each clause with
  a true literal and removes the false literals from the others.
- equivalences: a pair of binary clauses `(x ∨ y)`, `(¬x ∨ ¬y)` makes x
  and ¬y equivalent; `findEquivs` joins them in a union-find, the larger
  variable under the smaller. `checkEquivs` checks the equivalences in
  order, each against its two clauses read through the earlier ones (so
  a chain is one step), and `subst` reads every variable through them; a
  clause that becomes a tautology is dropped and a repeated literal is
  kept once.

Every assignment that satisfies the CNF satisfies the checked units and
equivalences, and so the simplified CNF (`simplify_sat`); a step that
does not check leaves the CNF as it is. CaDiCaL and the LRAT check get
the simplified CNF. A round is units then equivalences; after the first
round, the next starts only if unit propagation finds new units (the
substitution's collapsed clauses), at most R rounds (`--units-rounds R`,
default 16, not tuned; on the corpus no query used more than 3).
A model of the simplified CNF lacks the replaced variables; the model
reading gives them their values, the last replaced first (a unit's
value, an equivalent literal's value), and the model check is unchanged.
When unit propagation reaches a conflict, the reasons in order and the
falsified clause are the hints of one LRAT step, the empty clause,
checked against the CNF of the steps so far. `--no-equivs` keeps the
units only, `--no-units` turns all of this off; `solve.size` prints
`cnf-clauses-blasted=` (before), `units=`, `equivs=` and `rounds=`.

The search keeps its indexes flat: `bcpTrail` puts the clauses of every
literal in one array (CSR), and builds it only when the CNF has a unit
clause (after the first round it usually has none, and the round stops
at once); `findEquivs` finds the partner of a binary clause in the binary
clauses of its literals, not in a map of all binary clauses. The checks
read the assignment and the substitution from arrays over the variables
(`PMap`), sized by the trail's and the replaced variables, so a clause
that none of them touches costs one array read per literal.

This is what z3's post-blast solve-eqs does on our output, bit = constant
and bit = bit, on clauses instead of on the bit-blasted formula. It does
not rebuild the AIG: a gate with one constant input becomes an
equivalence, which the next step removes, but two gates that become
equal after a substitution stay two (z3's `aig` pass after solve-eqs
merges them). Substituting the fixed atom bits into the formula and
blasting it again was measured on the largest queries (untrusted) and not
kept: on the largest queries of the development corpus it gave about the
same CNF size as the units (592k clauses against 597k, from 679k on the
largest), and its substitution unfolds the shared expressions into
trees (on one query it did not finish in 4 minutes).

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

## Measured: free definitions, units and equivalences

On the 311 rewritten queries of the development corpus (after the size
rules and root elimination), with a 60 s SAT limit and two jobs, against
v0.1.0. Ratios are of sums / geometric means of (b+1)/(a+1).

- Verdicts: the same on all 311 (156 unsat, 155 sat); every LRAT check
  and every model check passed.
- Free definitions: 6,415 dropped in 173 queries, 203 of them in `def`
  (with F2 on, few definitions are kept). No query has a chain: the first
  pass drops all of them, and the repeated search costs one more pass
  over the conjuncts. Alone they give CNF clauses 0.98 / 0.92 (`ss0`
  0.97 / 0.86).
- Units, then equivalences: units give 0.86 / 0.64 on top of the free
  definitions, and equivalences 0.91 / 0.73 on top of the units. Of the
  30.7M blasted clauses, 22% are removed; 31 queries are refuted by unit
  propagation alone (z3's psolve-aig reduces 34 to one clause). Most
  queries stop in the second round, whose unit propagation finds nothing
  new; one query used three rounds.
- All three together: CNF clauses 0.77 / 0.43, or 0.77 / 0.32 for the
  CNF the SAT solver gets (a query refuted by unit propagation counts 0);
  LRAT steps after trimming (unsat queries) 0.82 / 0.31. The
  simplification costs about as much as the bit-blast, 7% of the total
  time. SAT time 1.06 / 1.00 and total time 1.11 / 1.02. One sat query
  accounts for the SAT sum: CaDiCaL is about three times slower on its
  simplified CNF, under every seed, and slow on both CNFs when the
  variables are renumbered at random, so the blasted CNF's variable
  order is a lucky one there. Without that query: SAT time 0.97, total
  time 1.04 (sums).
- Against z3: our CNF over z3's naive-aig goes from 1.60 / 1.94 to
  1.23 / 0.63, over z3's psolve-aig (post-blast solve-eqs, then `aig`)
  from 2.07 / 6.04 to 1.59 / 1.95.

The simplification is on by default for its size (the CNF and the LRAT
proof that is checked), not for speed: total time was about 4% higher before the faster search and checks below.

The flat indexes and array maps above (measured later, on the same 311
queries with one job) made the simplification about 40% cheaper, with
the same steps, the same CNF and the same verdicts on every query; it is
now about 4% of the total time. On the largest queries it costs about
half of what it did. What remains is spread evenly: building the
occurrence lists for the first round's unit propagation (memory-bound
scattered writes), the binary lists of the equivalence search, and the
two checked passes over the whole CNF (`reduce`, `subst`), whose checks
of the steps themselves are cheap.

What remains against z3's psolve-aig: the base encoding (before any
simplification our CNF is 1.6 times z3's naive-aig: the bit-blaster,
not solve-eqs; not studied here), and the AIG rebuild after the
substitution (z3's `aig` merges gates that become equal; on the
outlier queries z3 reduces the formula to one clause where hundreds to
thousands of clauses remain here).

## What is trusted

- The Lean kernel for the theorems, with the standard axioms.
- The compiler and runtime that run the compiled definitions
  (`LRAT.check`, `gather`, `bitblast`, `evalNodes`, and `V.check` in
  sea-arena-vcheck): the trust that `Lean.ofReduceBool` asks.
- The semantics `Sem` and the term reader `Terms.readL` (not proved).
- The executables' glue (`SolveMain.lean`, `VCheckMain.lean`) and, for
  now, the composition of two runs by hand: sea-arena-vcheck's claim and
  sea-arena-solve's verdict, joined by `unsat_of_claim` (or its `UpTo`,
  `UpTo2` forms).

Untrusted: CaDiCaL, `LRAT.trim`, the search for units and equivalences
(`bcpTrail`, `findEquivs`; each step is checked), the model reading
(with the free definitions' extension), the arena rewriter (C++, the producer of the term files),
sea-arena-elab.

## Tests

`tests/solve` (`scripts/run-solve-tests.py`, part of `just test`): each
file's verdict, and again with `--no-expand`, `--expand-depth 1`,
`--bool-share 0`, `--bool-share 1000000`, `--free-defs 0`,
`--no-equivs` and `--no-units` (the same verdict), and with `--test-corrupt` (both checks must reject: verdict
`unknown`, exit 1).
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
- unsat-freedef, sat-freedef: free definitions, one behind a chain of
  two (two 64-bit multipliers dropped: about 1,700 clauses instead of
  about 100,000); the sat case needs the extended model (bv atoms, a
  Boolean atom, a negated one, an `iff`). unsat-notfree (`x = x + 1`) and
  unsat-shareddef (a root `x = 5` also read under a negation) must keep
  their roots.
- unsat-units, sat-units: the CNF simplified by units and equivalences
  (`x < 4` and `y < 1000` fix most operand bits of a 32-bit multiplier:
  about 5,700 clauses instead of 12,400, 8,400 with units only; `x = 5`
  and `x + y = 100` fix x and y: 64 clauses instead of 3,400, and the
  model check needs the replaced variables' values). unsat-shl,
  unsat-twoatoms, unsat-sext and unsat-shareddef are refuted by unit
  propagation alone.
- unsat-sharedatom (`x = 5` and `x < 3` as separate roots), sat-extonly
  (`x = y` as the only root: the model comes from the extension alone),
  unsat-dupatom, unsat-dupatom-self (a repeated atom line), sat-chainrev
  (definitions chained against the file order).
- sat-ptr, unsat-ptr, unsat-ptr-overlap, unsat-ptr-segment: the layer
  `ptr-erasure` (every pointer operator of the table, integer arguments
  in decimal and `0x` with a sign, an unused array atom; `ptr-segment`
  through Ackermann's constraints). sat-app-other (two `select`s of an
  atom of sort `other` at two pointer indices) and sat-app-nested (a
  foreign function of sort `other` read by another, at expanded
  arguments; two distinct atoms of sort `other`): the model of the
  foreign layer; with row (`select(store(a, i, v), i) != v`),
  sat-other-atoms (`u != v` over atoms of sort `other`, names with a
  comma, a space, quotes, a backslash and a non-ASCII byte) and
  sat-ptr-otheruse (the stride atoms also compared) they are
  `uninterpreted-sat`, with their `solve.uninterpreted` lines compared
  exactly, with and without `--free-defs 0`; so are
  sat-ptr-freedef-other (`"1" = "0"` over atoms of sort `other` as a
  free definition) and sat-freedef-app (`x = f(y)` as a free
  definition); sat-ptr-nofree (atoms of sort `other` that only pointer
  operators read) is `sat`. bad-ptr-arrays (a `select`) and
  bad-arrays-eq (`=` of two arrays) are refused (`terms.layer`).
- Every run passes `--self-check`: the simplified CNF must equal
  `V.simplify` of the recorded steps, the CNF that
  `solve_unsat_sound_units` is about.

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
