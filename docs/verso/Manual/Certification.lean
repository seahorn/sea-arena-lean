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

#doc (Manual) "Certification" =>
%%%
tag := "certification"
%%%

This chapter says what a `checked` verdict guarantees and why. The
statements below are rendered from the Lean sources when the manual is
built: a box with a declaration is the library's own statement, and a
`lean` block is elaborated against the library, so a renamed or changed
definition fails the build.

# The theorem

`sea-arena-vcheck --arena` runs the Lean function `V.checkD` on the arena
log, with the class procedures and the SAT fallback. Its theorem:

{docstring ArenaReplay.V.checkD_sound_vcheckWith}

Read it from the bottom. `checkD` accepted the log (`h`), and the two term
files convert to terms `tin` and `tout` (`hin`, `hout`). Then both files
are well-sorted, and `ClaimUpTo tin tout r.hidden` holds: the files are
equivalent up to the atoms that the log's drops (`w` steps) hide, and
`Claim tin tout` when none is hidden. The theorem holds for every
SAT oracle `sat`, since every answer of the oracle is checked, for every
configuration `cfg` of the command-line flags, and with or without the
cycle check (`cycle`).

The claim is the statement of the certificate format: the files have one
truth value under every interpretation.

```lean
example (input output : TermFile) :
    Claim input output ↔
      ∀ I : Interp, meaning I input = true ↔ meaning I output = true :=
  Iff.rfl
```

When the log has drops (`w` steps), the claim is `ClaimUpTo` with the
atoms the drops hide: the output holds under an interpretation iff the
input holds under one that agrees with it outside those atoms.

```lean
example (input output : TermFile) (X : List (String × Srt)) :
    ClaimUpTo input output X ↔
      ∀ I : Interp, (meaning I output = true ↔ ∃ atom, (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧
        meaning { I with atom := atom } input = true) :=
  Iff.rfl
```

An interpretation `I` gives a set for the sort `other`, a value to every
atom and a function to every `app` symbol. `meaning I f` is the
conjunction of the roots of `f` under `I`.

The theorem quantifies over every `log`. The reader that turns the log's
JSON into steps is therefore not trusted.

The proof keeps one invariant over the checker's state: each node's
definition and its current arguments give the same value. The checker
holds the current structure as _version nodes_: when a node's arguments
move, it gets a version over its current arguments, and a _view_ maps
the node to its version, an equality the proof carries. A class reads
the current structure through the view, by node identity. A move is
justified by the fact that caused it; a merge or a `cong` step by one
operator over current arguments that are the same nodes or joined by
logged replacements (forward edges); the claim by forward edges from
each input root to its output root; the output file by the current
structure of the output roots. Nothing here assumes hash-consing:
duplicates in the input are fine, and a step that relies on two of them
being equal needs their merge in the log first.

`docs/Proof.md`, section "Direct checking", also proves the argument for
an abstract model of the arena, and that every log such an arena writes
is accepted when the classes accept the arena's rule steps.

# The general path

A log that relies on an equality it never logs (exit status 5,
`outside-fast-path`) goes through the elaborator, and `sea-arena-vcheck`
runs the Lean function `V.check` on the elaborated log. Its theorem
concludes `ClaimUpTo2 tin tout r.hidden r.hiddenOut`:

{docstring ArenaReplay.V.check_sound_vcheckWith}

An elaborated log may also have Ackermann steps (`ack`), which
hide atoms on both sides: the arrays they reduce on the input side
(`r.hidden`, with the atoms of the drops) and the cell values that
replace the arrays' reads on the output side (`r.hiddenOut`). The
output holds under some interpretation that agrees with `I` outside the
output-side atoms iff the input holds under one that agrees with `I`
outside the input-side atoms. With no output-side atom it is
`ClaimUpTo`, and with none hidden at all it is `Claim`.

```lean
example (input output : TermFile) (X Y : List (String × Srt)) :
    ClaimUpTo2 input output X Y ↔
      ∀ I : Interp,
        (∃ atom, (∀ n s, (n, s) ∉ Y → atom n s = I.atom n s) ∧
          meaning { I with atom := atom } output = true) ↔
        ∃ atom, (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧
          meaning { I with atom := atom } input = true :=
  Iff.rfl
```

The elaborator is not trusted: the theorem quantifies over every
elaborated log.

# Trusted and proved

![Trusted: the semantics of the term format (terms, operators, arrays, the pointer operators by their erasure), the claims Claim, ClaimUpTo and ClaimUpTo2, the reader of term files and ofFile, Lean's kernel and three axioms, Lean's compiler and runtime, the executables' plumbing, the composition of the two runs by hand (that the file sea-arena-solve decided is the checked output file). Proved in Lean: V.checkD and V.check, the classes, the checks of drops and of the Ackermann step, the SAT fallback, the binding to the term files, sea-arena-solve's encoding, LRAT check and model check. Not trusted: sea-mlir's rewriters, the elaborator, the log readers, CaDiCaL and its proof parser, the LRAT trimmer and the CNF simplification search. Tested, not proved: that the pointer meaning is sea-mlir's pointer erasure. Not covered: that q.in.terms is the query you meant to ask.](trust.svg)

Proved, with no hypothesis: every step kind of the arena log ({stepKind}`d`,
{stepKind}`e`, {stepKind}`x`, {stepKind}`f`, {stepKind}`w`, {stepKind}`q`) on the direct path and of the elaborated log
({stepKind}`d`, {stepKind}`v`, {stepKind}`c`, {stepKind}`t`, {stepKind}`e`, {stepKind}`f`, {stepKind}`w`, {stepKind}`ack`, {stepKind}`q`) on the general path, every
certificate class, the fallback, and the binding of the log's roots to
the term files.

Trusted:

* The statement. That is the semantics of the term format (`Sem`: terms,
  their meaning, arrays as functions, the pointer operators by their
  bit-vector erasure, `Claim`, `ClaimUpTo`, `ClaimUpTo2`), the reader of
  term files with its version 2 headers, and the conversion of a file to
  terms. These are the definitions a reader must agree with.
* Lean's kernel and its three standard axioms (below, "The axiom check").
* Lean's compiler and runtime. The executable runs the compiled code of
  `V.checkD` and `V.check`, as `bv_decide` and `native_decide` run compiled code through
  `Lean.ofReduceBool`. The theorems themselves do not use native
  evaluation.
* The executable's plumbing: reading the files from disk, passing them to
  `V.checkD` or `V.check`, printing the verdict and the hidden atoms.
* The composition of a checked log and a `sea-arena-solve` answer, which
  is applied by hand: that the file `sea-arena-solve` decided is the
  checked output file.

Not trusted: sea-mlir's rewriters and their rule names, the elaborator,
the readers of arena logs and elaborated logs, the SAT solver (CaDiCaL)
and the parser of its proofs.

Tested, not proved: that the meaning of the pointer operators is the
erasure sea-mlir's verifier performs (the chapter on arrays and
pointers). Not covered: that the input file is the query its user meant.

# The class interface

A class is a Lean function that reads the step and answers `true` or
`false`. Its soundness is one property, `ClassSound`:

```lean
example (p : ClassIn → Bool) :
    ClassSound p ↔
      ∀ x : ClassIn,
        StoreOk x.store → FactsOk x.store x.facts → ViewOk x.store x.view →
        (∀ h ∈ x.hints, h < x.facts.size) →
        (∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧
          ea.term.srt = eb.term.srt) →
        p x = true → EqN x.store x.a x.b :=
  Iff.rfl
```

In words: give the procedure a well-formed store of nodes, a table of
facts that hold, a view whose entries are proved equalities, hints that
cite earlier facts, and two defined sides of one sort. If it accepts, the
two sides denote the same value under every interpretation (`EqN`).

The interface hides where the view comes from. On the direct path it is
the current structure (each patched node mapped to its version); on the
general path the elaborator writes one per step. A class proof uses only
that each view entry is a true equality, so one proof covers both.

Each section below gives a class's job, most of them a few lines of a
real elaborated log, and its theorem. The class `array` is in the
chapter on arrays and pointers.

# cong: congruence

_What it decides._ Equal operators over equal arguments give equal
results, and equality is transitive. On the direct path a `cong` step is
checked like a merge: one operator over current arguments that are the
same nodes or joined by logged replacements. In the elaborated log it is
spelled out as {stepKind}`c` and {stepKind}`t` steps, which the checker itself decides.

_Example._ After {term}`x * 1 = x` (fact 0), {term}`y + x * 1` (node 4) equals
{term}`y + x` (node 5) by congruence; then a {stepKind}`t` step chains fact 2 (the {stepKind}`c`
step) and fact 1 to reach node 7.

```fixture "classes/cong.elab" +excerpt
{"t":"c","a":4,"b":5,"args":[-1,0]}
{"t":"t","a":4,"b":7,"chain":[2,1]}
```

_Theorem._ Part of the checker's own proof; its core is

{docstring ArenaReplay.V.EqT.cong}

# eval: constant folding

_What it decides._ Both sides evaluate to one constant. A node's value is
its operator applied to its arguments' values, read through the view. An
`ite` evaluates only the branch its condition picks.

_Example._ The low byte of `772` (`0x0304`) is `4`.

```fixture "classes/eval.elab" +excerpt
{"t":"d","id":1,"op":"num","sort":"bv16","val":"772","args":[]}
{"t":"d","id":2,"op":"extract","sort":"bv8","hi":7,"lo":0,"args":[1]}
…
{"t":"d","id":4,"op":"num","sort":"bv8","val":"4","args":[]}
{"t":"e","a":2,"b":4,"class":"eval","rule":"bv.extract.num","rid":50}
```

_Theorem._ Part of the checker's own proof (the lemma `ev_ok`). The
evaluator computes with the semantics' own operators. For division, the
semantics is checked against SMT-LIB 2.7's definitions:

{docstring ArenaReplay.V.SmtLib.bvOp_div}

# ac(op): associativity and commutativity

_What it decides._ Two terms over one associative and commutative
operator are equal up to the order and grouping of their arguments. The
operator is one of `and`, `or`, `xor`, `bvadd`, `bvmul`, `bvand`, `bvor`
and `bvxor`. The procedure flattens both sides, folds the literals into one
constant, and compares normal forms. It knows units ({term}`x + 0`), zeros
({term}`x & 0`), idempotence ({term}`x | x`), cancellation ({term}`x ^ x`) and complements
(`p ∧ ¬p`).

_Example._ From the walk-through: {term}`5 + y` (node 8) equals {term}`y + 5`
(node 11).

```fixture "walk/q.elab" +excerpt
{"t":"d","id":8,"op":"bvadd","sort":"bv8","args":[1,3]}
…
{"t":"d","id":11,"op":"bvadd","sort":"bv8","args":[3,1]}
{"t":"e","a":8,"b":11,"class":"ac(bvadd)","rule":"add.normalize","rid":47,"adv":[1]}
```

_Theorem._

{docstring ArenaReplay.V.ac_sound}

# lin: linear arithmetic modulo 2^w

_What it decides._ The procedure reads each side as a linear form,
`c₁·x₁ + … + cₙ·xₙ + c`, modulo 2^w, through `bvadd`, `bvsub`, `bvneg`,
`bvnot` (two's complement: `bvnot x` is `-x - 1`, so `bvnot (bvnot x)` is
`x`), multiplication by constants and, with the layer `ptr-erasure`, the
pointer operators of bit-vector value by their definitions (`ptr-index`
is a sum). Two terms are equal when their forms are. An equation {term}`l = r` equals another equation with the
same form of {term}`l - r` (up to sign), equals `true` when that form is zero, and equals `false` when
the low bits rule out a solution; `ptr-eq` is such an equation. A step
that `lin` rejects is tried by `bool` before the fallback. For {stepKind}`f` steps it decides the atoms
`diff` (the difference of two terms is a constant) and `ne`.

_Example._ From the walk-through: {term}`5 + y = 7` (node 9), read as
{term}`y + 5 = 7` (node 14) through the view, equals {term}`y = 2` (node 13). Both
have the form {term}`y - 2`.

```fixture "walk/q.elab" +excerpt
{"t":"d","id":9,"op":"=","sort":"bool","args":[8,5]}
…
{"t":"d","id":12,"op":"num","sort":"bv8","val":"2","args":[]}
{"t":"d","id":13,"op":"=","sort":"bool","args":[3,12]}
{"t":"v","id":14,"of":9,"args":[11,5],"by":[1,-1]}
{"t":"e","a":9,"b":13,"class":"lin","rule":"bv.eq.linear","rid":33,"view":[9,14,2]}
```

The two {stepKind}`f` steps of the formats chapter, elaborated:

```fixture "facts/q.elab" +excerpt
{"t":"f","atom":"diff","args":[3,7],"ints":[252],"class":"lin","rule":"cmp.cancel"}
{"t":"f","atom":"ne","args":[3,7],"ints":[],"class":"lin","rule":"ne.diff","hints":[0]}
```

_Theorems._

{docstring ArenaReplay.V.lin_sound}

{docstring ArenaReplay.V.linF_sound}

# slice: bit slices

_What it decides._ The procedure reads each side as a list of segments,
most significant first: constants, and bit ranges `n[hi:lo]` of other
nodes. It reads through `concat`, `extract`, `zero_extend` and
`sign_extend`, and the pointer markers (`addr`, `ptr-to-int`,
`ptr-from-int`, `ptr-to-bits`, `ptr-from-bits`) as their argument,
merges adjacent pieces, and compares the lists. Boolean
sides are `true`, `false` or equations with a constant side; an equation is
read bit by bit through the other side's segments as literals "bit j of
node n is v" (or false, at a constant bit that differs or a bit required
both 0 and 1), and the two sides must both be false or have one set of
literals: {term}`extract(63, 1, sign_extend(v)) = 0` becomes
{term}`extract(31, 1, v) = 0`.

_Example._ The low byte of {term}`concat(x, y)` is `y`.

```fixture "classes/slice.elab" +excerpt
{"t":"d","id":2,"op":"concat","sort":"bv16","args":[0,1]}
{"t":"d","id":3,"op":"extract","sort":"bv8","hi":7,"lo":0,"args":[2]}
…
{"t":"e","a":3,"b":1,"class":"slice","rule":"bv.extract.concat","rid":53}
```

_Theorem._

{docstring ArenaReplay.V.slice_sound}

# bool: Boolean structure and ite

_What it decides._ Two procedures, tried in turn. The first checks an
_ite-push_: an equation over `ite`s equals the `ite` of the equations of
the branches. The second is a decision tree of small depth: it splits on
the Boolean atoms near the two sides and evaluates both under each
assignment. An equation of two bit-vector terms (`ptr-eq` included) is
decided by the cited `ne` and `diff` facts and the assignment so far, and
else by linear forms; one it leaves open is the atom of its normalized
linear form, so {term}`x + k = y + k` and {term}`x = y` are one atom. An
`ite` under a linear operator in such a compare is replaced by its
branch when its condition is known, and its condition is split
otherwise. An order (`bvult`, `bvsle` and the other six) whose two
arguments read as one value (one node, or two equal numerals) is false
when strict and true otherwise; any other order is an atom. A subterm
that both sides share, such as a wide condition, is first kept as one
atom; the tree opens it only when the step needs its structure.

_Example._ {term}`ite(c, 1, 2) = 1` is `c`.

```fixture "classes/bool.elab" +excerpt
{"t":"d","id":3,"op":"ite","sort":"bv8","args":[0,1,2]}
{"t":"d","id":4,"op":"=","sort":"bool","args":[3,1]}
{"t":"e","a":4,"b":0,"class":"bool","rule":"bv.eq.ite-const","rid":27}
```

_Theorem._

{docstring ArenaReplay.V.bool_sound}

# subst: substitution of a defining conjunct

_What it decides._ The sides are conjunctions of one length. The advice
`[k]` names the defining conjunct `d`, such as {term}`x = 5`. Every other
conjunct of the right side must equal the left side's conjunct at the same
index, given `d`: under the hypothesis {term}`x = 5`, {term}`x + y = 7` and {term}`5 + y = 7`
are equal. When `d` is false, both conjunctions are false; when it is true,
the hypothesis holds and the conjuncts agree. So the two sides are equal
under every interpretation, with no assumption left over.

_Example._ From the walk-through: node 7 is {term}`and(x = 5, x + y = 7)`, node
10 is {term}`and(x = 5, 5 + y = 7)`, and `adv` says the defining conjunct has
index 0.

```fixture "walk/q.elab" +excerpt
{"t":"d","id":7,"op":"and","sort":"bool","args":[2,6]}
…
{"t":"d","id":10,"op":"and","sort":"bool","args":[2,9]}
{"t":"e","a":7,"b":10,"class":"subst","rule":"root-elim.const","adv":[0]}
```

_Theorem._

{docstring ArenaReplay.V.subst_sound}

# cmp: comparisons with constants, bit by bit

_What it decides._ Two Boolean combinations (`not`, `and`, `or`) of
comparisons of one base term with numerals: orders, `=` and `distinct`,
where the compared side may be a slice of the base (`extract`) or the
base plus a constant. An automaton reads the base's bits from the least
significant up, tracking the carries and the result of each comparison,
and visits every reachable state; the two sides must agree in each final
state. So {term}`bvult(x + 1, 4)` and {term}`bvult(x, 3) ∨ x = 255` are
decided without a SAT call.

_Theorem._

{docstring ArenaReplay.V.cmp_sound}

# The fallback

The class procedures are fast and incomplete by design: each decides the
steps the rewriter's rules produce. Behind every class sits a complete
procedure, the fallback. When a class rejects a step, or the evaluator
cannot fold one, the fallback:

1. encodes the step as a bit-vector formula: one variable per node, one
  constraint per operator (a pointer operator by its definition),
  Ackermann constraints for uninterpreted functions, read-over-write
  instances and extensionality for arrays, the cited facts, and the
  negated equality;
2. bit-blasts it with Lean's verified bit-blaster (the one under
  `bv_decide`);
3. runs CaDiCaL on the CNF, with a limit of 100,000 conflicts per call;
4. checks CaDiCaL's LRAT proof with Lean's verified LRAT checker.

It tries three encodings, cheapest first, and accepts the step when one
proof checks. A satisfiable answer, a missing proof or a proof that fails
the check all mean _rejected_.

Turning off every class procedure sends every step to the fallback. The
walk-through's log is still `checked`, with four SAT calls for its three
class steps; three calls refuted their formula (`unsat=3`), and one first
encoding did not, so the fallback tried the next.


```fixture "walk/vcheck-fallback.out"
$ sea-arena-vcheck --fast-off all --input q.in.terms --output q.out.terms q.elab
steps: d=14 e=3 t=1 v=2
classes: ac(bvadd)=1 lin=1 subst=1
unchecked:
binding: 1 roots; input q.in.terms, output q.out.terms
claim: q.in.terms is equivalent to q.out.terms (V.check_sound_vcheckWith: every step checked, no hypothesis)
verdict: checked
fallback: sat-calls=4 unsat=3 limit-hit=0 max-conflicts=16 time=0.036 by-class: ac=1 lin=1 slice=0 bool=0 subst=2 cmp=0 eval=0 array=0 fact=0
```

_Theorem._ Soundness holds for every oracle, whatever it answers:

{docstring ArenaReplay.V.fallback_sound}

Completeness holds relative to a complete oracle: if a step is true, and
the bit-blaster, CaDiCaL and the LRAT checker together refute every
unsatisfiable formula, the fallback accepts. The executable's conflict
limit breaks that assumption on purpose. A step stopped by the limit is
rejected with the kind `e.limit`, never accepted.

{docstring ArenaReplay.V.fallback_complete}

# The axiom check

A Lean proof can depend on axioms. Every theorem of the checker depends
only on Lean's three standard axioms: propositional extensionality, the
axiom of choice, and the soundness of quotients. No `sorry`, and no
`Lean.ofReduceBool`.

```lean (name := axioms)
#print axioms check_sound_vcheckWith
```

```leanOutput axioms
'ArenaReplay.V.check_sound_vcheckWith' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The manual's build checks this output. In the repository, `just axioms`
prints the axioms of every theorem of the checker and of the back end, and
fails on any other axiom; `just test` runs it.
