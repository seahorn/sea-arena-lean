-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual.Fixture
import ArenaReplay

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaArena.Manual
open ArenaReplay ArenaReplay.Sem ArenaReplay.V

set_option verso.code.warnLineLength 100

#doc (Manual) "Arrays and pointers" =>
%%%
tag := "layers"
%%%

The arena rewriter works on bit-vectors. sea-mlir's simplifier, the term
rewriter of its verifier, writes the same log format for queries with
pointers and arrays, and ends with Ackermann's reduction, which removes
the arrays. This chapter shows how the checker reads those logs and how
the result reaches a certified answer about the original query.

# Layers

Format version 2 adds _layers_ to the bit-vector core. A term file's
header lists them, `sea-terms 2 bv ptr-erasure arrays`, and a log's header
has `"version":2,"layers":[...]`. Version 1 is version 2 with the layer
`bv` alone. These tools read three layers:

* `bv`, the core of the previous chapters;
* `ptr-erasure`, the pointer operators of sea-mlir, with the meaning of
  their bit-vector erasure;
* `arrays`, the sort `array<bvI,bvE>` and the operators `select`, `store`
  and `const-array`, with SMT-LIB's meaning.

Both layers extend the trusted semantics: a term file that lists them
means what the Lean definitions of `Sem` say about the new operators.
The direct path (`sea-arena-vcheck --arena`) reads the layer `bv` alone
and rejects a log with another one (`log.layer`); such a log takes the
general path, through `sea-arena-elab`.

# Pointers by their erasure

Under `ptr-erasure` a pointer is a bit-vector, and each pointer operator
is defined by a bit-vector term:

:::table +header
*
  * operator
  * value
*
  * `ptr-index p, x₁, s₁, …, xₖ, sₖ, c, K`
  * `p + x₁·s₁ + … + xₖ·sₖ + (c + K)` modulo 2^w (also `-nusw`, `-nuw`)
*
  * `offset x₁, s₁, …, c, K`
  * `x₁·s₁ + … + (c + K)` modulo 2^w
*
  * `ptr-diff p, q`
  * `p - q`
*
  * `ptr-eq p, q`
  * `p = q`
*
  * `overlap p, n, q, m`
  * whether the ranges `[p, p + n)` and `[q, q + m)` intersect, modulo 2^w
*
  * `addr`, `ptr-to-int`, `ptr-from-int`, `ptr-to-bits`, `ptr-from-bits`
  * the argument itself
:::

The strides and constants are integer atoms. The promises of `-nusw` and
`-nuw` and the provenance of a pointer are not part of the value.
`docs/Format.md` ("Versions and layers") gives the exact table.

Because every pointer operator has a definition, no rewrite needs a
pointer rule of its own. A step of class `ptr(c)` is checked as class
`c`. The class `lin` reads the operators of bit-vector value through
their definitions and `ptr-eq` as an equation; `bool` reads `ptr-eq` as
`=` and decides a compare that the facts leave open by linear forms, so
that {term}`x + k = y + k` and {term}`x = y` are one atom; `slice` reads the
markers (`addr`, `ptr-to-int` and the others) as their argument. The SAT
fallback encodes each operator by its definition, and those encodings
are proved exact. None of this added a hypothesis: each reading is proved
inside the class's existing soundness theorem.

What is tested and not proved: that this meaning is the one sea-mlir's
verifier gives pointers when it erases them before solving.

# Arrays

Under `arrays` an array is a function from `bvI` to `bvE`. `select`
applies it, `store` updates it at one index, and `const-array` is a
constant function. The class `array` decides the steps sea-mlir's array
rules write, on the nodes read through the step's view:

* read over write: `select(store(M, k, v), j)` is `v` when `k = j` is
  decided, `select(M, j)` when `k ≠ j` is decided, and
  `ite(k = j, v, select(M, j))` otherwise; a read of a `const-array` is
  its value; a read of an `ite` of arrays is the `ite` of the reads;
* write over write: a store at an index already stored to replaces the
  older store.

Index pairs are decided by linear forms: equal when the difference is
`0`, distinct when the constant of the difference has a one bit below the
lowest one bit of every coefficient, so that it is never `0`. Soundness rests on the semantics alone: arrays are functions,
so two arrays equal at every index are equal.

```lean
example : ClassSound arrProc := arrProc_sound
```

A step that the class does not decide goes to the SAT fallback, which
reads arrays through their reads and adds extensionality for an equality
of two arrays. `sea-arena-vcheck` prints how many array steps each path
took (`paths: array.fast=N array.fallback=M`).

# The Ackermann step

`sea-arena-solve` does not decide arrays. sea-mlir's simplifier ends
instead with Ackermann's
reduction of the base arrays: each read `select(M, J)` becomes a fresh
_cell_ value, and for each pair of reads of one array whose indices are
not decided distinct, a lemma says that equal indices give equal cells.
The log states this as one `ack` step.

Here is a small query: two reads of `m` that differ, at indices that are
equal.

```fixture "arrays/q.in.terms"
sea-terms 2 bv arrays
0 atom array<bv8,bv8> "m"
1 atom bv8 "i"
2 atom bv8 "j"
3 select bv8 0 1
4 select bv8 0 2
5 = bool 3 4
6 not bool 5
7 = bool 1 2
8 and bool 6 7
assert 8
```

The reduction replaces `m[i]` by `v0` and `m[j]` by `v1`, and adds the
lemma {term}`not(i = j) ∨ v0 = v1`:

```fixture "arrays/q.out.terms"
sea-terms 2 bv arrays
10 atom bv8 "v0"
11 atom bv8 "v1"
12 = bool 10 11
13 not bool 12
1 atom bv8 "i"
2 atom bv8 "j"
7 = bool 1 2
14 and bool 13 7
15 not bool 7
16 or bool 15 12
17 and bool 14 16
assert 17
```

The log (written by hand for this manual, in the form sea-mlir writes)
defines the nodes and then states the reduction in one line: the input
root `a`, the output root `b`, the reduced body, the arrays, the reads
as triples (read, cell, index) and the lemmas.

```fixture "arrays/q.log" +excerpt
{"t":"ack","a":8,"b":17,"body":14,"arrays":[0],"reads":[[3,10,1],[4,11,2]],"lemmas":[16],"rule":"ackermann"}
{"t":"q","in":[8],"out":[17]}
```

The direct path does not read the layer:

```fixture "arrays/arena.out"
$ sea-arena-vcheck --arena q.log --input q.in.terms --output q.out.terms
error: [log.layer] the direct path (--arena) does not read the layers arrays and ptr-erasure: elaborate the log (sea-arena-elab) and check the elaborated log
verdict: rejected
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

The general path does:

```fixture "arrays/vcheck.out"
$ sea-arena-vcheck --input q.in.terms --output q.out.terms q.elab
steps: ack=1 d=17
classes:
unchecked:
binding: 1 roots; input q.in.terms, output q.out.terms
hidden: m:array<bv8,bv8>
hidden-out: v0:bv8 v1:bv8
claim: exists hidden-out . q.out.terms is equivalent to exists hidden . q.in.terms (V.check_sound_vcheckWith: every step checked, no hypothesis)
verdict: checked
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

The claim hides atoms on both sides. The array `m` is gone from the
output, and the cells `v0` and `v1` are not in the input. So the claim is
`ClaimUpTo2` (the certification chapter states it): the output holds for
some values of the cells exactly when the input holds for some value of
the array, with every other atom fixed.

The check of the {stepKind}`ack` step walks the body and the input root together
(each read must be replaced by its cell, everything else must match),
checks the form of each lemma, and requires a lemma for every pair of
cells of one array whose indices are not decided distinct. Its proof
builds the hidden atoms of one side from the other:

* input to output: give each cell the value of the array at its index.
  The lemmas then hold, so an unsatisfiable output means an
  unsatisfiable input;
* output to input: build the array from the cells, mapping each cell's
  index to the cell's value. That is a function because two cells with
  equal indices have equal values, by their lemma or because their
  indices were decided distinct. So a satisfiable output means a
  satisfiable input.

{docstring ArenaReplay.V.ack_sound}

A reduction that leaves out a lemma is rejected. Here is the same
elaborated log with the lemma removed, and the output without it:

```fixture "arrays/bad-vcheck.out"
$ sea-arena-vcheck --input q.in.terms --output bad.out.terms bad.elab
error: [ack.pair] line 19: ack 0: cells v0 and v1: no lemma and the indices 1, 2 are not decided distinct
verdict: rejected
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

That output is satisfiable, although the input is not: a solver run on
it would answer `sat` for an unsatisfiable query.

```fixture "arrays/solve-bad.out"
$ sea-arena-solve bad.out.terms
solve.nodes: file=8 roots=1 formula=4 constraints=0 expanded=0 expanded-bool=4 bool-share=16 expand-depth=3 atoms=2 apps=0 terms=1 free-defs=1 free-def-passes=1
solve.size: aig=48 cnf-vars=47 cnf-clauses=51 cnf-clauses-blasted=86 units=1 equivs=16 rounds=2
claim: the roots of bad.out.terms are true under the model (V.solve_sat_sound)
verdict: sat
```

# The certified chain

![The certified chain. sea-mlir's rewriter (untrusted) writes q.in.terms, q.log and q.out.terms with the layers bv, ptr-erasure and arrays. sea-arena-elab (untrusted) turns the log into q.elab; sea-arena-vcheck (verified) concludes that exists Y. out is equivalent to exists X. in. sea-arena-solve (verified) bit-blasts q.out.terms, which has no arrays left; CaDiCaL (untrusted) answers; the LRAT proof or the model is checked (verified): q.out.terms is unsat. The two compose: q.in.terms is unsat (unsat_of_claimUpTo2). Trusted: the term reader and ofFile, the semantics with arrays and the pointer meaning, the claims, Lean's kernel, compiler and runtime.](chain.svg)

`sea-arena-solve` reads term files with the layers `ptr-erasure` and
`arrays`, the pointer operators by their definitions, as the checker
does. It refuses a file that still uses arrays:

```fixture "arrays/solve-in.out"
$ sea-arena-solve q.in.terms
error: [terms.layer] q.in.terms:5: node 3 uses arrays, which this tool does not decide
```

After the reduction there are none left, and the output is decided, with
a one-step LRAT proof:

```fixture "arrays/solve-out.out"
$ sea-arena-solve q.out.terms
solve.nodes: file=11 roots=1 formula=9 constraints=0 expanded=0 expanded-bool=7 bool-share=16 expand-depth=4 atoms=4 apps=0 terms=1 free-defs=0 free-def-passes=0
solve.size: aig=96 cnf-clauses=2 cnf-clauses-blasted=2 units=1 equivs=0 rounds=1 units-conflict=1
solve.lrat: bytes=0 steps=1 trimmed=1
claim: the roots of q.out.terms are unsatisfiable (V.solve_unsat_sound)
verdict: unsat
```

The checked log and the checked answer compose into the unsatisfiability
of the input, with its array:

{docstring ArenaReplay.V.unsat_of_claimUpTo2}

What the chain leaves out:

* A `sat` answer is certified for the output file. That the input is then
  satisfiable follows from the claim, but no lemma composes the two and
  no model of the input is built.
* The index decision is by linear forms. A pair whose indices are
  distinct for a reason the linear test does not see must keep its lemma;
  a reduction that drops it is rejected. sea-mlir's reduction decides
  pairs by the same test.
* A lemma's indices must be the cells' indices or decided equal to them;
  the check does not use the equalities of the log for that (the Python
  reference does). Such a lemma is rejected.
* The tools run as separate programs, and the composition is applied by
  the reader of their outputs, as in the previous chapter.
