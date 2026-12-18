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

#doc (Manual) "A certified back end" =>
%%%
tag := "solve"
%%%

A checked rewrite says that the output query is equivalent to the input.
Someone still has to decide the output. `sea-arena-solve` decides a term
file and certifies its answer either way: an `unsat` answer comes with an
LRAT proof that a verified checker accepts, and a `sat` answer comes with
a model that the semantics evaluates to true.

# The pipeline

`sea-arena-solve q.terms`:

1. reads the file and converts it to terms, as the checker does. A file
   of version 2 may list the layers `ptr-erasure` and `arrays`: the
   pointer operators are read by their definitions, and a file that
   still uses arrays is refused (`terms.layer`; the chapter on arrays
   and pointers);
2. encodes "all roots hold" as one formula in the language of Lean's
   verified bit-blaster (`Std.Tactic.BVDecide`, the bit-blaster under the
   `bv_decide` tactic);
3. bit-blasts the formula to an and-inverter graph and then to CNF, and
   simplifies the CNF: what unit propagation fixes and equivalent
   literals;
4. runs CaDiCaL on the CNF (unless unit propagation already refuted it);
5. on `unsat`: trims CaDiCaL's LRAT proof and checks it with Lean's
   verified LRAT checker against the CNF of step 3;
6. on `sat`: reads the values of the atoms and of the foreign nodes
   from CaDiCaL's model and evaluates every node of the file with the
   semantics; every root must come out true. When the roots reach a
   foreign function or value, the verdict is `uninterpreted-sat` (below).

Where the trust lies, step by step:

:::table +header
*
  * step
  * code
  * trusted?
*
  * read, convert
  * the term reader, `Sem.ofFile`
  * yes: part of the statement, as for the checker
*
  * encode, bit-blast, CNF
  * `rootsFormula`, Std's bit-blaster and CNF conversion
  * no: covered by the soundness theorem (compiled code)
*
  * simplify the CNF
  * `bcpTrail`, `findEquivs` (untrusted); `simplify`
  * no: each unit and equivalence is checked against its clauses (compiled code)
*
  * solve
  * CaDiCaL
  * no: its answer is checked
*
  * trim the proof
  * Lean's LRAT trimmer
  * no: the trimmed proof is checked
*
  * check the proof
  * Std's `LRAT.check`
  * no: covered by the soundness theorem (compiled code)
*
  * check the model
  * `evalNodes`, the semantics' operators
  * no: covered by the soundness theorem (compiled code)
:::

"Compiled code" means the trust of the previous chapter: the executable
runs the compiled form of the functions the theorems are about.

# The encoding

The formula language of the bit-blaster has bit-vector expressions
(constants, variables, the arithmetic and bitwise operators, `extract`,
append, shifts) and Boolean structure over equalities, unsigned
comparisons and single bits. The encoding maps a term file into it in
three ways.

_Variables and constraints._ The general case gives a node its own
variable and a constraint that ties it to its operator and arguments:
{term}`v₈ = v₁ + v₃`. Atoms of one name and sort share a variable. Uninterpreted
functions get Ackermann constraints: equal arguments imply equal results.
The SAT fallback of the checker uses this encoding alone.

_Constants._ A numeral argument is read as a constant expression, not as a
variable. The bit-blaster then simplifies around it: a multiplier skips
the zero bits of a constant operand, and gates over constant inputs fold
away. A product with a constant then costs far less than a full
multiplier.

_Expansions._ A bit-vector node whose operator the expression language
has directly, such as `bvadd`, `concat` or `extract`, gets no variable and
no constraint. Its readers read its expression over its arguments instead.
An `ite` becomes a bitwise select: {term}`(d & m) | (e & ~m)`, where `m` is the
condition's bit repeated. Boolean nodes become Boolean gates the same way.
A pointer operator of bit-vector value is expanded into its definition
(a pointer index into its sum), and `ptr-eq` and `overlap` into Boolean
gates, so the CNF is about the size of the one for the same query with
the pointers erased before it was written.

Expansions have one cost. The bit-blaster in Lean 4.35 caches bit-vector
expressions but walks Boolean expressions as trees, so a Boolean node
read through many paths would be walked once per path. A Boolean node
keeps its variable when it would be walked more than 16 times
(`--bool-share`); this bound is not tuned.

The soundness proof does not depend on which nodes are expanded. Each
expansion is proved to have its node's value wherever the variables have
their nodes' values, and that is all the proof needs.

# A satisfiable query

The walk-through's output, {term}`x = 5 ∧ y = 2`:

```fixture "walk/q.out.terms"
sea-terms 1
0 atom bv8 "x"
1 num bv8 5
2 = bool 0 1
3 atom bv8 "y"
12 num bv8 2
13 = bool 3 12
10 and bool 2 13
assert 10
```

```fixture "walk/solve-sat.out"
$ sea-arena-solve q.out.terms
solve.nodes: file=7 roots=1 formula=0 constraints=0 expanded=2 expanded-bool=3 bool-share=16 expand-depth=3 atoms=0 apps=0 terms=1 free-defs=2 free-def-passes=1
solve.size: aig=1 cnf-vars=1 cnf-clauses=0 cnf-clauses-blasted=2 units=1 equivs=0 rounds=1
claim: the roots of q.out.terms are true under the model (V.solve_sat_sound)
verdict: sat
```

The exit status is `10`. Both roots are free definitions: `x = 5` and
`y = 2`, where nothing else reads `x` or `y`. Any value of the right side
satisfies such a root, so it is not encoded (`free-defs=2`); the formula
is empty, and the model gets `x = 5` and `y = 2` by evaluating the right
sides. The model check then evaluates every node as always. The claim
names the theorem that the verdict rests on.

# Foreign functions

A foreign function (an `app`, such as `select` and `store` before the
Ackermann reduction of arrays, or `ptr-segment`) has no meaning in the
format beyond congruence. A model gives it some function: the values
the formula's nodes of that function take. A value of sort `other`
(an atom, such as an array before the Ackermann reduction) is likewise
any value. When a node reachable from the roots (free definitions
included, whether or not they are encoded) is a foreign function, or
reads an atom of sort `other` other than as a pointer operator's integer
argument, a checked model is the verdict `uninterpreted-sat`, exit status `11`. A
line `solve.uninterpreted` names each function and atom, in the term
format's quoting:

```fixture "foreign/row.terms"
sea-terms 1
; select(store(a, i, v), i) != v: unsat under the array axioms,
; satisfiable with select and store uninterpreted
0 atom other "a"
1 atom bv8 "i"
2 atom bv8 "v"
3 app other "store" 0 1 2
4 app bv8 "select" 3 1
5 = bool 4 2
6 not bool 5
assert 6
```

```fixture "foreign/solve-row.out"
$ sea-arena-solve row.terms
solve.nodes: file=7 roots=1 formula=7 constraints=0 expanded=0 expanded-bool=2 bool-share=16 expand-depth=2 atoms=3 apps=2 terms=1 free-defs=0 free-def-passes=0
solve.size: aig=48 cnf-vars=47 cnf-clauses=51 cnf-clauses-blasted=86 units=1 equivs=16 rounds=2
solve.uninterpreted: function "select"
solve.uninterpreted: function "store"
solve.uninterpreted: atom other "a"
claim: the roots of row.terms are true under the model, the foreign functions and values uninterpreted (V.solve_sat_sound, the format's semantics)
verdict: uninterpreted-sat
```

The claim is the one of `sat`, `V.solve_sat_sound`: the roots are true
under an interpretation of the format. It is not a model of the SMT-LIB
query: under the array axioms this query is unsat. A formula without
foreign functions and values (the pointer operators of the layer
`ptr-erasure` are not foreign, nor are the atoms they read as integers)
gets `sat`, exit status `10`.

# An unsatisfiable query

Add {term}`y = 3` to the walk-through's query:

```fixture "contra/q.terms"
sea-terms 1
; and(x = 5, x + y = 7, y = 3) over 8-bit vectors: no solution
0 atom bv8 "x"
1 num bv8 5
2 = bool 0 1
3 atom bv8 "y"
4 bvadd bv8 0 3
5 num bv8 7
6 = bool 4 5
7 num bv8 3
8 = bool 3 7
9 and bool 2 6 8
assert 9
```

`sea-arena-solve` decides it directly. Here `x` and `y` have other
readers, so the roots stay. Unit propagation on the CNF fixes the bits of
`x` and `y` and reaches a conflict at `x + y = 7`; its trail is a
one-step LRAT proof, which Lean's checker accepts without a call to
CaDiCaL. The exit status is `20`.

```fixture "contra/solve-in.out"
$ sea-arena-solve q.in.terms
solve.nodes: file=10 roots=1 formula=9 constraints=0 expanded=4 expanded-bool=4 bool-share=16 expand-depth=3 atoms=2 apps=0 terms=1 free-defs=0 free-def-passes=0
solve.size: aig=92 cnf-clauses=219 cnf-clauses-blasted=219 units=83 equivs=0 rounds=1 units-conflict=1
solve.lrat: bytes=0 steps=1 trimmed=1
claim: the roots of q.in.terms are unsatisfiable (V.solve_unsat_sound)
verdict: unsat
```

The rewriter gets there too. It substitutes {term}`x = 5` and {term}`y = 3`, folds
{term}`5 + 3` to `8`, sees that {term}`8 = 7` is false, and the whole conjunction
becomes `false`:

```fixture "contra/q.out.terms"
sea-terms 1
17 false bool
assert 17
```

The certificate checks:

```fixture "contra/vcheck.out"
$ sea-arena-vcheck --input q.in.terms --output q.out.terms q.elab
steps: d=18 e=5 t=1 v=2
classes: ac(and)=1 ac(bvadd)=1 lin=1 subst=2
unchecked:
binding: 1 roots; input q.in.terms, output q.out.terms
claim: q.in.terms is equivalent to q.out.terms (V.check_sound_vcheckWith: every step checked, no hypothesis)
verdict: checked
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

and the output is trivially unsatisfiable, with a one-step proof:

```fixture "contra/solve-out.out"
$ sea-arena-solve q.out.terms
solve.nodes: file=1 roots=1 formula=1 constraints=0 expanded=0 expanded-bool=1 bool-share=16 expand-depth=1 atoms=0 apps=0 terms=1 free-defs=0 free-def-passes=0
solve.size: aig=1 cnf-clauses=2 cnf-clauses-blasted=2 units=1 equivs=0 rounds=1 units-conflict=1
solve.lrat: bytes=0 steps=1 trimmed=1
claim: the roots of q.out.terms are unsatisfiable (V.solve_unsat_sound)
verdict: unsat
```

# The theorems

{docstring ArenaReplay.V.solve_unsat_sound}

{docstring ArenaReplay.V.solve_sat_sound}

The two halves compose. A checked rewrite and an unsatisfiable output
give an unsatisfiable input:

{docstring ArenaReplay.V.unsat_of_claim}

A log with drops claims `ClaimUpTo`, and one with an Ackermann step
`ClaimUpTo2`; `unsat_of_claimUpTo` and `unsat_of_claimUpTo2` compose
those the same way (the chapter on arrays and pointers shows the second).

Today this composition is done by hand: one run of `sea-arena-vcheck`,
one run of `sea-arena-solve`, and the theorem above applied by the reader.
The planned `sea_bv_decide` tactic would do it inside Lean, for a goal: it
would reflect the goal into a term file, run the arena, check the
certificate and decide the output, and close the goal by one theorem
whose side condition is evaluated by compiled code, the trust that
`bv_decide` asks for. The tactic does not exist yet.
