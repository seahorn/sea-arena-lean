# The term language and its meaning

`ArenaReplay/Sem/` defines, in Lean, what a certificate claims: the terms
of the arena term format (docs/Format.md, section 1, format versions
1 and 2 with the layers `arrays` and `ptr-erasure`), their meaning, the meaning of a term file and the claim that two files
are equivalent. These definitions are trusted: they are the
statement of the certified checker's theorem (docs/Proof.md, `V.check_sound`),
so they follow docs/Format.md
line by line and nothing else. Every definition
is total (no `partial def`), so proofs can unfold them.

| file | content |
|---|---|
| `Sem/Term.lean` | `Srt`, `Op`, `Term`, the sort rules `opOk` and the typing judgment `Term.wf` |
| `Sem/Denote.lean` | values, interpretations, `evalOp`, `ptrOp`, `denote`, `meaning`, `TermFile.wf`, `Claim`, `ClaimUpTo`, `ClaimUpTo2` |
| `Sem/OfFile.lean` | the conversion of a parsed term file (`Terms.read`) to its roots' terms |
| `Sem/Examples.lean` | pinned cases, decided by evaluation in the build |

## Sorts

`Srt` is `bool`, `bv w`, `other` or, with the layer `arrays`, `array i e`
(`Sort` is a Lean keyword). `bv 0` is
a value of the Lean type but not a sort of the format: `Srt.ok` excludes
it, and the sort rules require it. The values of a sort (`Srt.Val U`) are
`Bool`, `BitVec w` and the carrier `U` of `other`.

## Terms

`Op` has one constructor per operator of the format's tables, with the
operator's parameters: `num v` (the value), `extract hi lo`, `atom name`,
`app name`. The extensions have no parameter, as in the format: the
node's sort is the target width. `iff` and `=`, `distinct` and `not (=)`
stay separate operators, as in the format. `Op.byWord` is the table of
the parameterless operators' words.

`Term.node op srt args` is a node line read as a tree: its operator, its
sort (every node carries it, as every line does) and the terms of its
arguments. Ids and sharing are not part of a term; two lines with one
tree are one term (docs/Format.md, "Semantics": "Terms are equal when they
are the same tree").

### Term or node table

A term is an inductive tree, not a node table (id -> line), because:

- the claim is about trees: the format says so, the binding compares
  trees, and a tree has one meaning without an environment. A node table
  needs an environment from ids to values and a proof that the order of
  lines defines it (arguments before users); a theorem about a table must
  also say that two tables with other ids but equal trees mean the same.
- the checker's facts are about nodes of its own store (d and v steps),
  which is a node table of another file with other ids. M2 relates the
  store to terms once (`termOf store n`, by recursion on the ids, which
  are defined before use) and then reasons on terms: the binding is
  "the store's term of q.in[i] is the file's i-th root", and a fact a = b
  is "denote (termOf a) = denote (termOf b)".
- structural recursion on `Term` (a nested inductive with `List Term`) is
  available to proofs directly: `denote` unfolds by `rfl`.

The cost of trees is that a shared DAG is a tree only as a mathematical
object. The conversion builds each id's term once and shares it (a Lean
value is a pointer), so it is linear; functions that walk a term (`wf`,
`denote`) are exponential on a DAG with much sharing if they are run,
which the checker never does: they are definitions for statements and
proofs, and the checker's own code works on its node store.

### Typing

The terms are untyped (any operator over any arguments); `Term.wf` is the
typing judgment, a `Bool`: every node satisfies `opOk op srt (argument
sorts)`, the tables of docs/Format.md (the replay's `checkSort`)
for every sort known: `true`/`false` no arguments; `not` one Boolean;
`and`/`or`/`xor` one or more Booleans; `=>`/`iff` two; `ite` a Boolean
and two arguments of the node's sort; `=`/`distinct` two arguments of one
sort; `num v` no arguments and v < 2^w; the bit-vector operators one or
more (n-ary), one (`bvnot`, `bvneg`) or two arguments of the node's width;
`concat` one or more bit-vectors whose widths sum to the node's; `extract
hi lo` one argument of width v with lo <= hi < v and the node's width hi -
lo + 1; the extensions one argument of width at most the node's; the
comparisons two bit-vectors of one width, result `bool`; `atom` no
arguments, any sort; `app` one or more arguments, any sort. Every sort is
`Srt.ok`.

The alternative, terms indexed by their sort (well-sorted by
construction), does not fit the format: n-ary operators take lists of
terms of one sort and `concat` a list of several widths, which needs
nested inductive families over heterogeneous lists, and the conversion
from a file would have to prove each line's sort on the way. With a
judgment, the conversion is direct and the check is a separate `Bool`,
which M2 proves the checker's d checks imply.

## Interpretations and values

`Interp` (docs/Format.md, "Semantics"):

- `U : Type`, nonempty (`elem`), with a decidable equality `deq` so that
  `=` on `other` is a Boolean. Every type has one classically, and
  `Decidable` is a subsingleton, so this restricts nothing.
- `atom name s : s.Val U`: an atom is the pair (name, sort).
- `fn name r : List (Arg U) -> r.Val U`, `Arg U = (s : Srt) × s.Val U`:
  the function of every symbol (name, argument sorts, r) at once. It
  takes the arguments with their sorts, so symbols of one name and result
  sort and other argument sorts are applied to disjoint sets of lists and
  are independent. This is the format's "a total function per function
  symbol (name, argument sorts, result sort)": from such a family f, `fn
  name r args = f(name, sorts of args, r)(values of args)`, and every `fn`
  gives such a family, so both range over the same meanings. Results are
  well-sorted by construction (`r.Val U`).

There is no `app` with no arguments: a constant is the atom of its name
and sort. The format forbids a nullary `app` (the reader rejects it with
`terms.format`), and `opOk`
requires an `app` to have at least one argument, so the semantics has no
function symbol applied to no arguments that could differ from an atom.

## Meaning of the operators

`evalOp atom fn op s args : s.Val U` is the operator table; `denote I t :
t.srt.Val I.U` applies it to the values of the arguments (`denoteArgs`,
each with its sort). An argument of another sort than the rules say reads
as the default of the expected sort (`Arg.as`): this makes `denote` total;
it matters only for terms that are not `wf`, which the claim excludes.

| operators | meaning |
|---|---|
| `true`, `false`, `not`, `=>`, `iff` | Bool |
| `and`, `or` | left fold of `&&`, `\|\|` (one argument: itself) |
| `xor` | left fold of `Bool.xor`: parity |
| `ite c a b` | `if c then a else b`, at the node's sort |
| `=`, `distinct` | equality of two values of one sort (Bool, BitVec, U by `deq`), its negation |
| `num v` | `BitVec.ofNat w v` (v < 2^w in a well-sorted term) |
| `bvnot`, `bvneg`, `bvsub` | `~~~x`, `-x`, `x - y` |
| `bvadd`, `bvmul`, `bvand`, `bvor`, `bvxor` | left fold of `+`, `*`, `&&&`, `\|\|\|`, `^^^` |
| `bvudiv` | `BitVec.smtUDiv`: x / 0 = all ones |
| `bvurem` | `BitVec.umod`: x rem 0 = x (`Nat` % 0) |
| `bvsdiv`, `bvsrem`, `bvsmod` | `BitVec.smtSDiv`, `BitVec.srem`, `BitVec.smod` |
| `bvshl`, `bvlshr`, `bvashr` | `x <<< y`, `x >>> y`, `x.sshiftRight' y`: by `y.toNat`; by w or more, 0 or the sign |
| `concat` | left fold of `++` over the arguments at their own widths (`concatAll`): the first argument most significant; the sum width, cast to the node's |
| `extract hi lo` | `x.extractLsb' lo w`, w = hi - lo + 1 the node's width: bits hi down to lo |
| `zero_extend`, `sign_extend` | `x.zeroExtend w`, `x.signExtend w`, w the node's width |
| `bvult` .. `bvsge` | `BitVec.ult`, `ule`, `slt`, `sle`, the `gt` / `ge` ones with the arguments swapped |
| `atom n` | `I.atom n s` |
| `app n` | `I.fn n s (the arguments with their sorts)` |
| `select`, `store`, `const-array` (layer `arrays`) | `arrOp`: an array of sort `array i e` is a function `BitVec i → BitVec e`; read, update at one index, constant function |
| pointer operators (layer `ptr-erasure`) | `ptrOp`: the bit-vector erasure of docs/Format.md, "Versions and layers" (`Op.ptr p ints`, the integer arguments' values) |

Division: SMT-LIB 2.7's (hardware
semantics: bvudiv x 0 = all ones, bvurem x 0 = x, the signed ones through
them as SMT-LIB defines them). Lean's `BitVec.udiv` (x / 0 = 0) is not
used. Lean's `smtSDiv`, `srem` and `smod` are, case by case on the two
sign bits, SMT-LIB's definitions of `bvsdiv`, `bvsrem` and `bvsmod` with
`bvudiv = smtUDiv` and `bvurem = umod` (compared with the SMT-LIB
theory's text; the pinned cases below check the zero divisor, the signs
and width 1). `V/Div.lean` proves them equal to SMT-LIB's
let-expressions over bvudiv / bvurem (`SmtLib.bvOp_div`).

## Files and the claim

- `TermFile` is the list of a file's asserted roots, in order (as terms).
- `holds I t`: t is of sort bool and denotes true.
- `meaning I f`: all roots hold (the conjunction; true for no roots).
- `TermFile.wf f`: every root is `wf` and of sort bool.
- `Claim input output := ∀ I : Interp, meaning I input = true ↔ meaning
  I output = true`.
- `ClaimUpTo input output X` (X a list of atoms, name and sort): `∀ I :
  Interp, meaning I output = true ↔ ∃ atom, (∀ n s, (n, s) ∉ X → atom n
  s = I.atom n s) ∧ meaning { I with atom } input = true`, output <=>
  exists X . input; the interpretation that the input needs has the
  carrier and functions of I and differs from it only on X. With X empty
  it is `Claim` (`V.claim_of_claimUpTo`). It is the claim of a log with
  drops (`w` steps, docs/Format.md).

The conversion `ofFile steps roots` (Sem/OfFile.lean) is the trusted
conversion of M4: the reader `Terms.read` (tokens, header, lines, sort
words, numerals below 2^w) gives the node lines as d steps; `ofFile`
makes each line a node of its operator (`opOfStep?`: `app` and `atom`
by their name, `num`, `extract` with their parameters, the rest by
`Op.byWord`), its sort (`Srt.ofWord?`) and the terms of its arguments,
which must be defined by earlier lines; an id defined twice, an unknown
operator or sort word, an undefined argument or root is an error. It
does not check sorts: that is `TermFile.wf`.

## What M2 proves about it

The theorem, its proof and what is assumed are
in docs/Proof.md (`V.check_sound`). Its outline:

The theorem of the certified checker, for term files `fin`, `fout` read
by `Terms.read` and converted by `ofFile` to `tin`, `tout`, and an
elaborated log that the checker accepts:

    TermFile.wf tin ∧ TermFile.wf tout ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut

where `r.hidden` are the atoms the log's drops hide at q and
`r.hiddenOut` the cell values of its ack steps; without ack steps
`r.hiddenOut` is empty and the claim is `ClaimUpTo tin tout r.hidden`
(`V.check_sound_upTo`), and for a log without drops or ack steps both
are empty and the claim is `Claim tin tout` (`V.check_sound_claim`). The steps:

1. The store: `termOf store n` (the d / v structure of node n) is `wf`
   for every node the d checks accepted (d checks imply `opOk`).
2. Facts: every fact a = b the checker states satisfies `∀ I, denote I
   (termOf a) = denote I (termOf b)`, as values of one sort: c steps by
   congruence of `evalOp`, t steps by transitivity, v steps as c steps,
   e steps by the class's soundness theorem over terms read through a
   proved view (the verified classes), f steps as atoms over
   values.
3. The binding: tree equality of the store's term of q.in[i] and the
   file's root i (by reference: the store's node is the file's line, so
   the terms are equal by construction), and of q.out[i] and the output
   root i. Then `meaning I tin = meaning I tout` from the q facts.
4. Lemmas on the semantics used above: `denote` of equal trees is equal
   (trivial), `Claim` is an equivalence, `iff` = `=` on Booleans,
   `smtSDiv` / `srem` / `smod` are SMT-LIB's definitions.

## Pinned cases

`Sem/Examples.lean` decides, in the build, the meaning of small terms
under one interpretation: bvudiv / bvurem / bvsdiv / bvsrem / bvsmod by
zero and with signs, signed comparisons and division at width 1 (the one
bit is the sign; 1 is -1, and -1 sdiv -1 = 1 = -1), extract bits hi..lo,
concat order with two and three arguments, extensions, shifts by w or
more, one-argument and three-argument folds, xor parity, `=`, `distinct`,
`ite`, the sort rules on a few terms, and the conversion of a small term
file (by `native_decide`, since the reader is compiled code).
