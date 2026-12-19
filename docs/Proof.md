# The certified checker and its theorem (M2, M3)

`ArenaReplay/V/` is the checker of elaborated logs (docs/ElaboratedLog.md)
and its soundness proof. The function the theorem is about, `V.check`,
is the function the executable `sea-arena-vcheck` runs: there is one
implementation and no separate model. The classes ac, lin, slice, bool
subst and cmp are parameters of the checker; their soundness is a hypothesis
of the theorem, stated as an interface (`ClassSound`). The class eval is
part of the checker and is proved. M3 discharges the interface per class:
ac(op), slice, lin (e steps and f steps), bool, subst and cmp are verified
procedures (`ac_sound`, `slice_sound`, `lin_sound`, `linF_sound`,
`bool_sound`, `subst_sound`, `cmp_sound`, below, "The verified classes"), so the
executable's checker needs no hypothesis (`check_sound_vcheck_all`).

| file | content |
|---|---|
| `V/Check.lean` | the checker: node store, fact table, steps, views, eval, binding, `check` |
| `V/Basic.lean` | lemmas on the semantics: `EqT`, congruence, `iff` as `=`, `evalOp` at carrier `Unit` |
| `V/Sound.lean` | the invariants, the class interface, the proof, `check_sound` |
| `V/Div.lean` | `smtUDiv`, `umod`, `smtSDiv`, `srem`, `smod` are SMT-LIB 2.7's definitions |
| `V/Checked.lean` | `Procs.restrict`, the verdict `checked` (`check_sound_checked`) |
| `V/AC.lean` | the class ac(op) and `ac_sound` |
| `V/Slice.lean` | the class slice and `slice_sound` |
| `V/Lin.lean` | the class lin of e and f steps, `lin_sound` and `linF_sound`; the decision of a compare by linear forms `linDecideV`, `linDecideV_sound` |
| `V/Bool.lean` | the class bool (ite-push and the decision tree), `bool_sound` |
| `V/Subst.lean` | the class subst (substitution of a defining conjunct), `subst_sound` |
| `V/Cmp.lean` | the class cmp (comparisons of one base term with numerals), `cmp_sound` |
| `V/Drop.lean` | the w step (drop-def): `pw_ok`, `drop_sound` |
| `V/Ack.lean` | the ack step (Ackermann): `ack_sound`, the index decision `linDecide` (`linDecideV` without a view), `linDecide_sound`; the theorem `check_sound` |
| `V/Arr.lean` | the class array (read over write, write over write), `arrProc_sound` |
| `V/BVEnc.lean` | the fallback's encoding: a node as a `bv_decide` variable (sort `other` a bit-vector of width K), its operator as a constraint (`opDef`), `opDef_iff`, the encoding of an interpretation (`agreeAll_exists`) |
| `V/Fallback.lean` | the fallback (M5): constraints, Ackermann's constraints of foreign nodes, formula, Std's bit-blaster and LRAT checker, `fallback_sound`, `fallbackF_sound` |
| `V/Complete.lean` | the fallback's completeness, `formula_complete`, `fallback_complete`, `fallbackF_complete`, `vcheckWith_complete`, `step_e_complete` |
| `V/Procs.lean` | the class lin as run (`linOrBool`: lin, else bool), `Procs.vcheck` (the class procedures alone), `Procs.vcheckWith` (with the fallback; what the executable runs), `check_sound_vcheckWith`, `check_sound_vcheck_all` |
| `V/Log.lean` | the reader of elaborated logs into `V.EStep` (untrusted) |
| `DirectModel.lean` | direct checking, the abstract model: `run_sound`, `curVal_eq`, `arena_complete` (no dependency on `V/`) |
| `V/Direct.lean` | the direct checker of arena logs, `checkD` ("Direct checking") |
| `V/DirectSound.lean` | its invariant and `checkD_sound`, `checkD_sound_vcheckWith` |
| `VCheckMain.lean` | `sea-arena-vcheck` |
| `scripts/axioms.lean` | `#print axioms` of the theorems (`just axioms`, part of `just test`) |

## The theorem

```lean
theorem check_sound (P : Procs) (hP : P.Sound) (F : Terms.Files) (byRef : Bool)
    (log : Array (Nat × EStep)) (r : Result) (h : check P F byRef log = .ok r)
    (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut
```

`ClaimUpTo2 tin tout X Y` (`Sem/Denote.lean`) is the claim of a log with
drops and ack steps, exists Y . output <=> exists X . input: under every
interpretation I, the output holds under an interpretation that agrees
with I outside Y iff the input holds under one that agrees with I outside
X. `r.hiddenOut` is the list of the ack steps' cell values (empty
without ack steps); with Y empty the claim is `ClaimUpTo tin tout X`
(`claimUpTo_of_claimUpTo2`; `check_sound_upTo` states it).
`ClaimUpTo tin tout X` (`Sem/Denote.lean`) is the claim of a log with
drops, output <=> exists X . input: under every interpretation I, the
output holds iff the input holds under an interpretation that agrees
with I outside the atoms X (name and sort; the same carrier and
functions).
`r.hidden` is the list of atoms the roots' weak facts hide at q; it is
empty for a log without `w` steps, and `ClaimUpTo tin tout []` is `Claim
tin tout` (`claim_of_claimUpTo`; `check_sound_claim` states it).
`check_sound` is `check_sound_of` (`V/Sound.lean`, with the soundness of
the w step's check, `DropSound`, and of the ack step's check, `AckSound`,
as hypotheses) applied to `drop_sound` and `ack_sound`.

`F` is the claim's two term files as `Terms.read` reads them (node lines
as d steps, asserted roots), `ofFile` the trusted conversion to terms,
`TermFile.wf`, `Claim` and `ClaimUpTo` the definitions of
`Sem/Denote.lean` (docs/Semantics.md): both files are well-sorted, and the
input file is equivalent to the output file up to the hidden atoms. `byRef`
says the log refers to its input file (the header's `input`); `log` is
any list of steps with their lines: the reader that produces it is not
trusted. `check` also runs `ofFile` on both files and rejects a file it
cannot convert (`terms.format`), so an accepted log always has `tin` and
`tout`.

`check_sound_none` is the same theorem for `Procs.none` (every class step
rejected), without a hypothesis.

A `Procs` value names the classes whose procedure it calls verified
(`verified`, `verifiedF`); a step of another class is counted as
`unchecked`. `P.restrict` is P with the procedures of the other classes
replaced by rejection. `check_sound_checked P (hP : P.restrict.Sound)`
(`V/Checked.lean`) is the claim for a run of P whose counter `unchecked`
is empty: no step used an unverified procedure, so `check P.restrict`
accepts the same log with the same result (`check_restrict`). The
executable's procedures are `Procs.vcheck` (`V/Procs.lean`; ac(op),
slice, lin, lin of f steps and bool, all verified, so the counter
`unchecked` stays empty), and `Procs.vcheck_restrict_sound` proves the
hypothesis, so

```lean
theorem check_sound_vcheck (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep)) (r : Result)
    (h : check Procs.vcheck F byRef log = .ok r) (he : r.cs.stats.unchecked.isEmpty = true)
    (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut
```

has no hypothesis (the verdict `checked`). Since every class of
`Procs.vcheck` is verified, `Procs.vcheck_sound`
(`Procs.vcheck.Sound`) holds too, and `check_sound_vcheck_all` is
`check_sound` for `Procs.vcheck` without the condition on the counter:
every log `sea-arena-vcheck` accepts is `checked`, and its claim holds.
The machinery of `restrict` and the counter stays (a class added later
starts unverified); `--survey` is the only run that counts class steps
as unchecked now.

`#print axioms` of `check_sound`, `check_sound_none`,
`check_sound_checked`, `SmtLib.bvOp_div`, `ac_sound`, `slice_sound`,
`lin_sound`, `linF_sound`, `bool_sound`, `subst_sound`, `cmp_sound`, `arrProc_sound`,
`linDecideV_sound`, `crun_final`,
`cexplore_covers`, `cAtom_ok`, `eqh_ok`, `hyp_ok`,
`pushTop_ok` (ite-push), `explore_ok` (the decision tree),
`Procs.vcheck_restrict_sound`, `check_sound_vcheck`, `Procs.vcheck_sound`,
`check_sound_vcheck_all` and, for the fallback (M5), `refutes_ok`,
`fallback_sound`, `fallbackF_sound`, `Procs.vcheckWith_sound`,
`check_sound_vcheckWith`, `opDef_iff`, `agreeAll_exists`, `ackC_valid`,
`formula_complete`, `formula_some`, `fallback_complete`,
`factFormula_complete`, `fallbackF_complete`, `vcheckWith_complete`,
`step_e_complete`, `batch_sound`, `batchDefs_ok`, `substOne_sound`,
`drop_sound`, `pw_ok`, `check_sound_of`, `check_sound_claim`,
`roots_claim`, `claimW_cons`, `claimUpTo_of_claimW`, `claim_of_claimUpTo`,
`unsat_of_claimUpTo`: `propext`, `Classical.choice`,
`Quot.sound`. Std's theorems they use (`LRAT.check_sound`,
`unsat_of_bitblast`, ...) add none. No
`sorry`, no `Lean.ofReduceBool`: the theorems are about the definitions,
not about a run.

## The checker

State (`CS`): a node store `Store := HashMap Nat Node`, where a `Node` is
the node's term (`Sem.Term`, its arguments' terms shared) and its argument
ids; the fact table `Array Fact` (fact id = index; `eq a b` or an f atom);
the eval memo; q's root pairs. `check`:

1. `ofFile` of both files; `loadSteps` of both files into stores `FI`,
   `FO` (each node line as a d step); every root of sort bool.
2. The steps from the store `FI` (input by reference: the file's lines
   are the log's first d steps) or the empty store (inline input), in
   order (`steps`, `step`).
3. q present; the binding: by reference, q's input roots are the file's
   root ids, in order; inline, q's input roots and the input file's roots
   are pairwise one tree (`teqList` against `FI`); q's output roots and
   the output file's roots likewise (against `FO`).

Steps (as docs/Format.md, section 3; kinds of rejection in parentheses):

- d (`addNode`): fresh id (`d.id`), arguments defined (`d.arg`), and the
  node fits the format's sort rules: `Sem.opOk` itself is the d check
  (`d.sort`). The node's term is the operator over its arguments' terms.
- v: a d step with the head (operator with parameters, sort) of `of`,
  then `by[j]` proves argument j of `of` equal to argument j of the
  version; states `of = id`.
- c: one head (`headEq`: operator, `iff` as `=`, sort), and `args[j]`
  proves the argument pairs (one fact per argument, so also one arity;
  `-1` cites `x = x` for an identical argument).
- t: one sort; `walk` follows the chain from a; it must end at b.
- e: one sort, hints cite earlier facts, the view is read (`readView`:
  node and handle defined, of one sort, node once, entry proved), then the
  class: eval below (a step the evaluator rejects goes to `P.eval`, the
  fallback in M5); ac(op), lin, slice, bool, subst, cmp through the `Procs`.
- f: the atom's shape, bit-vectors of one width, hints, view, `P.linF`.
- q: as many in, out and by; in defined; `by[i]` proves `in[i] = out[i]`
  or is a weak fact `in[i]` -> `out[i]` (its atoms are root i's hidden
  atoms).
- w (`dropCheck`): the definitions, their distinct atom symbols, no
  dropped atom in a definition's term, and the positive walk (`pw`) from
  a and b ("Drops"); states the weak fact a -> b hiding the atoms.
- t through weak facts (`walkW`): an equality either way, a weak fact
  forward only; states a weak fact hiding the atoms of the weak facts it
  cites. A chain of equalities alone is checked as before (`walk`).

eval (`ev`, `evList`): the value of a node is `Sem.evalOp` of its
operator over the values of its arguments read through the view (`rd`:
the handle, else the node), at carrier `Unit` (values `Arg Unit`); an ite
reads its condition and the chosen branch only; atoms, foreign operators
and sort `other` have no value (`e.eval`; with `Procs.vcheckWith` such a
step, a cycle or two values go to the fallback, "The fallback (M5)"). Values are memoized per node
across steps. A node met again while it is being read is `el.cycle`; the
recursion is bounded by fuel (the store's size + 1; an acyclic reading
has fewer levels), so `ev` is total.

The binding (`teq`, `teqList`): node n of the log and node f of a file
are one tree when operator and sort are equal and the arguments are
pairwise one tree; pairs found equal are memoized (a `HashSet`), so the
comparison is linear in the pairs met, not in the trees. Fuel: the file
store's size + 1.

Every loop is a structural recursion over a list or a fuel-bounded
recursion (`ev` / `evList` and `teq` / `teqList` are mutual, well-founded
on (fuel, list length)); every check is a `Bool`. Fuel can only reject
(completeness), never accept.

## The invariant

- `StoreOk S`: every node's term is well-sorted (`Term.wf`) and its
  arguments' terms are the terms of its argument ids (`termsOf`).
- `FactsOk S fs` (the facts table invariant): every fact id maps to an
  equality `EqN S a b` (a and b defined, `EqT` of their terms: one sort
  and one value under every interpretation), to an f atom that holds
  under every interpretation (`AtomHolds`, below), or to a weak fact
  `WeakN S a b X` (`WeakT` of their terms: a implies b, and every
  interpretation of b extends to one of a agreeing outside X).
- `ViewOk S V`: every view entry n -> h is `EqN S n h`.
- `MemoOk S memo`: a memoized value is the node's value under every
  interpretation (`ValOk`: `val I t = up v`).
- `Inv c`: the four above for the state, and `WeakN` for q's pairs with
  their hidden atoms (an equality is the case of no hidden atom,
  `WeakN.ofEq`).

`step_ok`: a step keeps `Inv` and only extends the store (`Sub`; nodes
are never redefined, so every fact about old nodes stays true).

Per step: d by `Sem.opOk` and the arguments' `wf` (`addNode_ok`); v and c
by congruence (`EqT.cong`; `EqT.iff_eq` for `iff` against `=`, which
reads the two Boolean arguments from the node's `wf`); t by transitivity
and symmetry (`walk_ok`); views by the cited facts (`readView_ok`, `rd_ok`);
eval by `ev_ok` (below); the other classes by the hypothesis; q by the
cited facts.

eval: `Sem.denote` of a node is `Sem.evalOp` over its arguments' values,
and the checker runs `evalU`, which is `Sem.evalOp` except that it
computes a left shift by w or more as 0 (a huge shift amount would
otherwise build a huge `Nat`), proved equal by `evalU_eq`. The other
lemma is that `evalOp` does not depend on the carrier for every operator
but `atom` and `app` on arguments not of sort `other` (`evalOp_up`): `up : Arg Unit -> Arg U`
carries bool and bit-vector values unchanged. The division operators are
therefore exactly `Sem`'s, and `V/Div.lean` proves `Sem`'s division equal
to SMT-LIB 2.7's let-definitions (`bvOp_div`): `bvudiv`, `bvurem` by the
theory's naturals (x / 0 all ones, x rem 0 = x), `bvsdiv`, `bvsrem`,
`bvsmod` with `extract` for the sign bit and the `ite` chains as the
theory writes them.

The binding: `ofFile_rel` proves that when `ofFile` and `loadSteps` both
accept a file, the term of every root is the same (both read the lines in
order; the store's term of an id is `ofFile`'s environment entry). `teq_ok`:
a memoized pair is one term (`SameT`). The claim then chains, per root:
`tin[i]` is the store's term of `q.in[i]` (by reference: the same id in
an extension of `FI`; inline: `teq`), `EqT` of the q pair, and `tout[i]`
is the store's term of `q.out[i]`. `meaning_eq`: pairwise `EqT` roots have
one meaning. `file_wf`: the roots' terms are `wf` (`StoreOk`) and of sort
bool (checked).

## The class interface

```lean
structure ClassIn where
  store : Store; facts : Array Fact; view : View
  a : Nat; b : Nat; rule : String; hints : Array Nat; adv : Array Int

def ClassSound (p : ClassIn → Bool) : Prop :=
  ∀ x : ClassIn, StoreOk x.store → FactsOk x.store x.facts → ViewOk x.store x.view →
    (∀ h ∈ x.hints, h < x.facts.size) →
    (∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧ ea.term.srt = eb.term.srt) →
    p x = true → EqN x.store x.a x.b
```

A class procedure gets the store (each node's term and argument ids),
the fact table (to read the f atoms its hints cite), the step's view as a
map node -> handle, the sides, the rule name, the hints and the advice. If
it accepts on a well-formed state (store well-formed, every fact true,
every view entry a proved equality, hints earlier facts, sides defined and
of one sort), the sides' terms are equal under every interpretation. The
procedure reads terms as docs/Format.md, "Views", says (`rd` the handle,
arguments of the read node read again, literals as constants); its proof
uses `ViewOk` to replace a node's term by its handle's (`rd_ok`). How the
elaborator chose the view does not matter.

f steps (`FactIn`: the same with the atom's kind, nodes and integers in
place of the sides): `FactSound p` says that an accepted atom of the right
shape (`atomShape`) over bit-vectors of one width holds:

| atom | `atomMeaning I` over the nodes' terms |
|---|---|
| `ne [a, b]` | `val I a ≠ val I b` |
| `diff [a, b] [c]` | `a`, `b` of sort `bv w`, `a - b = BitVec.ofInt w c` |
| `range [a] [lo, hi]` | `a` of sort `bv w`, `lo ≤ a.toNat ≤ hi` (as integers) |

(docs/Format.md, the `f` step: mod 2^w, unsigned). `Procs.Sound P` is
`ClassSound` for `P.ac o` (every o), `P.lin`, `P.slice`, `P.bool`,
`FactSound P.linF` and `ClassSound P.eval` (the procedure of the eval
steps the evaluator rejects; none before M5).

## The verified classes (M3)

Each verified class is a Lean function over `ClassIn` with a
`ClassSound` theorem. A procedure reads terms as the elaborated log
says: a side or an argument is read through the view (`rd`), the read
node's operator, literal and arguments come from the store, nodes are
compared by identity. The proofs use the store's and the view's
invariants only (`rd_ok`: the read node's term equals the node's under
every interpretation), so how the elaborator chose the view does not
matter.

Each section names the function of sea-mlir's Python reference checker,
`arena-check.py`, that the procedure follows. The reference is part of
sea-mlir's arena rewriter; sea-mlir 0.12.0 installs it as
`sea-arena-check`. The procedures are stated here in full and do not
depend on it.

### ac(op) (`V/AC.lean`, `ac_sound : ∀ o, ClassSound (acProc o)`)

As arena-check.py's `check_ac` on the view: a (read) must be an op node;
both sides are flattened through op nodes (`flat`: an op node's
arguments, read, recursively; another node is an item); the items that
are literals (`num`, `true`, `false`) fold into a constant, the others
are node ids. The normal form (`nf`) is the constant when it is the zero
(and, bvand, bvmul: false / 0; or, bvor: true / all ones), the zero when
an item `not x` has x read among the items (and, or: the complement
law), else the sorted ids (as a set for and, or, bvand, bvor; by parity
for xor, bvxor: pairs cancel) and the constant (none for the unit). The
sides are equal when their normal forms are. The witness `adv` is not
read: it only narrows what the reference accepts.

The procedure is generic in the operator's algebra (`ACAlg`: the
operation on the sort's values, unit, zero, which laws apply, literals,
the projection of a value). `ACAlg.Lawful o s` states the laws
(associativity, commutativity, unit, zero, idempotence, x op x = unit,
complement) and the operator's meaning (`sem`: an op node is the fold of
its arguments, from `Sem.evalOp`'s left fold `fold1`). `acWith_sound`
proves the procedure once for a lawful algebra: `flat_ok` (the items'
fold is the side's value), `nf_ok` (the normal form stands for the
items' fold: `splitLit_ok`, `isum_perm` by `List.Perm` from
`mergeSort_perm`, `isum_dedupAdj`, `isum_cancelAdj`, `hasCmpl_ok`), and
the projection is injective at the sort. Eight lawful algebras
(`andAlg_lawful`, ..., `bvxorAlg_lawful`) instantiate it; their laws are
core's `Bool` and `BitVec` lemmas. Flattening carries the path of op
nodes (a node met again is a cycle of the view, rejected) and fuel (the
store's size + 1).

### slice (`V/Slice.lean`, `slice_sound : ClassSound sliceProc`)

Bit-vector sides (`sliceSeg`): as arena-check.py's `check_slice` / `segments` / `seg_cut` / `seg_norm`
on the view: a node read is a list of segments, most significant first:
`k w v` (a constant, `v : BitVec w`) or `t n hi lo` (bits hi..lo of node
n). A numeral is a constant; concat is its arguments' lists in order;
extract hi..lo cuts its argument's list (`cut`); zero_extend puts a zero
constant in front; sign_extend puts w - wx copies of the argument's top
bit in front; a pointer marker of the layer ptr-erasure (addr,
ptr-to-int, ptr-from-int, ptr-to-bits, ptr-from-bits: its value is its
argument's, `Sem.ptrOp`) is its argument's list (`isMarker`,
`ptrOp_marker'`); any other node of sort bv w is `t n (w-1) 0`. Lists are
normalized (`norm`: a constant of width 0, from an extension by 0, is
dropped; adjacent constants merge by `++`, adjacent slices of one node
with contiguous bits merge). The sides are equal when their
lists are.

Boolean sides (`sliceEq`, arena-check.py `check_slice` on sides of sort
bool). Each side is read (`eqSide`) as false or as a set of literals
(n, j, v), "bit j of node n is v" (the reference names the class of n):

- `true` (in the reference: a node whose class has the constant true) is
  the empty set; `false` is false;
- `=` of two bit-vectors x and y of width w (read through the view): T is
  y when the segment list of y has only constants, else x when that of x
  has; S is the other side. Neither: the class rejects the step. For each
  bit i < w, with t the bit i of T: a constant bit of S other than t
  makes the side false; bit j of a slice of node n in S gives the literal
  (n, j, t). When the literals include (n, j, false) and (n, j, true) (a
  sign_extend copies a bit), the side is false; else it is the set of
  its literals;
- any other node: the class rejects the step.

The step holds when both sides are false or both have the same set of
literals (repeats do not matter). Examples: `extract(63, 1,
sign_extend(v)) = 0`, v of width 32, has the literals (v, j, 0), j =
1..31, as `extract(31, 1, v) = 0`; `zero_extend(v) = 256`, v of width 8,
is false (bit 8 of the extension is 0); `sign_extend(v) = 128`, v of width
8 and the result of width 16, is false (bit 7 of v is required 1, its
copies 0).

The bits come from the segment lists (`bitAt`: a constant bit, or bit j of
node n; `bitAt_ev`: its value is `bits`), so by `segs_ok` an equation
holds iff every bit of S equals T's (`bv_eq_iff`), iff every literal
holds (`eqLits_ok`), and a constant mismatch or two opposite literals
make it false (`conflict_ok`, `eqRes_ok`). `bitAt` walks the segment
list per bit and `conflict` and `EqV.same` compare literal lists pairwise:
quadratic in the width, which matters only for very wide extensions. `eqSide_ok`: the reading is
the side's meaning; `EqV.same_ok`: two false sides, or two sides with one
set of literals, have one truth value (`sliceEq_sound`). `slice_sound`
is the disjunction of `sliceSeg_sound` (bit-vector sides) and
`sliceEq_sound`.

The meaning of a list is its bit function (`bits`, from the low end);
`segs_ok` proves that a node's list has the node's width and, under
every interpretation, the node's bits (`cut_ok`, `norm_ok`, `concat_fold`
with `concatAll_ok`, `rep_ok`, and core's `getLsbD` lemmas of `extractLsb'`,
`setWidth`, `signExtend`, `++`). Equal lists give equal bits, so equal
bit-vectors (`BitVec.eq_of_getLsbD_eq`). Memoized per step (both sides
share it, as the reference), with a busy mark: a node met again while it
is read is a cycle of the view (rejected); fuel bounds the depth.

### lin (`V/Lin.lean`, `lin_sound : ClassSound linProc`, `linF_sound : FactSound linFProc`)

As arena-check.py's `lin_form`, `lin_sub`, `check_lin`, `zero_low` and
`check_atom_lin` on the view. A node read is a linear form mod 2^w
(`LForm w`: a list of (node, coefficient) sorted by node without zero
coefficients, and a constant, all `BitVec w`): a numeral is a constant;
bvadd, bvsub, bvneg, bvnot and bvmul with at most one argument that is not
a numeral are read through (their arguments read; the numerals of a bvmul
multiply the other argument's form; bvnot x is -x - 1, two's complement:
`LForm.not`, `LForm.eval_not` by core's `BitVec.not_eq_neg_add`); any
other node of sort bv w is a leaf of coefficient 1. Under the layer
ptr-erasure the pointer operators of bit-vector value are read by their
definitions (`ptrForm`, `Sem.ptrOp`): a pointer index is its base plus
the indices times their strides plus the constant and K, offset the same
without a base, ptr-diff the difference, a marker (addr, ptr-to-int,
ptr-from-int, ptr-to-bits, ptr-from-bits) its argument; ptr-segment and
overlap are leaves. A node of another
sort makes the procedure reject (none occurs below a bv w node of a well-sorted store). The forms are
compared as data, so the sorting and the dropped zeros matter for
completeness only; soundness needs `LForm.eval` (Σ coef·value + const)
and `form_ok`: a node's form evaluates to the node's value under every
interpretation (`tsum_addT`, `tsum_subT`, `tsum_negT`, `tsum_scaleT` by
`grind` over core's `BitVec` ring laws; `mulSplit_ok`: a product is the
numerals' product times the other factor). Memoized per step with a busy
mark (a cycle of the view is rejected), fuel bounds the depth.

An e step (`linProc`): a (read) of sort bv w: the form of a - b is 0. Or
a (read) is an equation l = r of bit-vectors (l, r its arguments, read),
da the form of l - r, and b (read) is

- an equation of width w whose form of l' - r' is da or -da;
- `true` and da is 0;
- `false` and the constant c of da has a one in its low z bits, where z
  is the least of w and tz(coef) + zl(node) over the terms of da (tz the
  trailing zeros of a coefficient, zl the `zero_low` bound of a node).
  This covers both refutations of the reference: no terms (z = w, c is
  not 0), and the low-zero-bits argument.

An equation is `=` or ptr-eq (`isEqOp`): the meaning of ptr-eq is the
equality of its two bit-vectors (`Sem.ptrOp`), so either has the value
`decide (l = r)` (`eqop_val`; `ptrEq_val` for ptr-eq). So
ptr-eq(p + c, q + c) = ptr-eq(p, q) is a lin step like its `=` form.

The class lin as run (`linOrBool`, `Procs.vcheck` and
`Procs.vcheckWith`): `linProc`, else bool's procedure (below) on the
same step. A lin step can rest on Boolean structure that the forms do
not read, e.g. an ite under the equation whose arms bool splits and
then decides by linear forms; `linOrBool_sound` is the disjunction of
`lin_sound` and `boolD_sound`.

`zl` (`zero_low`) bounds the low zero bits of a node's value (`ZL z x`:
x.toNat % 2^z = 0, equivalently its low z bits are 0, `ZL_iff_bits`): a
numeral its trailing zeros; bvmul the sum of its arguments' (`ZL_mul`, by
`Nat.mul_dvd_mul`), bvadd, bvor, bvxor the least (`ZL_add` by divisibility
mod 2^w, `ZL_or`, `ZL_xor` by bits), bvand the greatest, ite the least of
its branches, bvshl by a numeral k its argument's plus k (w for k >= w); 0
otherwise, for a node met again, and when fuel runs out (0 is always a
bound). `ZL_refute`: if s has z low zero bits and c does not, s + c is not
0. An f step (`linFProc`, a and b read): `diff a b c` when the form of
a - b has no terms and its constant is `BitVec.ofInt w c`; `ne a b` when
its constant has a one in its low z bits, z the least of w and the
trailing zeros of its coefficients (zl = 0). The adv witness is not read.

Arithmetic: `BitVec`'s compiled `+`, `-`, `*` compute 2^w (a `Nat` power,
GMP for w = 64) at every operation; the forms use `cadd`, `csub`, `cneg`,
`cmul`, `cnum` with the modulus computed once per step (`Wd w`), proved
equal to the `BitVec` operations (`cadd_eq`, ...). With a subtraction
merge (`subT`) in place of adding a negated form, this took the added
instructions on the largest log from 3.6 G (first version) to 1.1 G.

### bool (`V/Bool.lean`, `bool_sound : ClassSound boolProc`)

As arena-check.py's `check_bool` and `ite_push` on the view. The step is
accepted by ite-push (a = b, then b = a), else by the decision tree at
depth D = 1, ..., 6.

ite-push (`pushTop`, `pgo`): a (read) is `=`, ptr-eq or `iff` of l and r
(read, `isEqI`), and b (read) is their push, checked top-down on (l, r,
n), n from b: n is a leaf when it is `=`, ptr-eq or `iff` of l and r in
either order (`isEq`), or the literal true / false that the compare of l
and r is decided to (`pdec`: true when l and r are one node; two
literals, true when equal and false when not; a cited fact, below; else
the linear forms of l and r, `linDecideV`: their difference is 0, or a
constant with a one below the terms' low zero bits). The decision is
computed only when n is a literal (`pdecK`). Otherwise, when n
is an ite over condition c (read), the arms of l and r over c (`arms`:
an ite over the same node c gives its branches, any other node itself
twice) are pushed into n's branches; when n is a literal and the compare
is not decided, an ite of l (else of r) is split over its condition and
both arms must push into n. Conditions are compared by identity.
Memoized on (l, r, n), at most 100,000 entries, fuel bounds the depth.
Proof (`pgo_ok`): an accepted (l, r, n) is the compare, `Arg.bool (val
I n) = Arg.beq (val I l) (val I r)` under every I (`GoOk`); the three
identities are `two_ok` with `arms_ok` and `iteOf_ok` (the value of an
ite is its chosen branch's); `eqnode_ok` reads `=` as `Arg.beq`, ptr-eq
as `Arg.beq` of two bit-vectors of one width (`ptrEq_beq`) and `iff` as
`Arg.beq` of two Booleans; `pdec_ok` takes a linear decision from
`linDecideV_sound`. The arena-check.py lookup of an equation
node in the signature table (`is_eq`) has no counterpart on a view
(docs/ElaboratedLog.md); no corpus step needs it.

The decision tree (`explore`, `leafEval`, `bev`): a value is a Boolean,
a numeral (width, value) or a node standing for its own value (`BVal`).
`bev` evaluates a node read through the view under a partial assignment
of atoms: a literal is its constant; a node within depth D of a or b
(`openSet`, breadth first over read arguments) is interpreted when it
is not, and, or, xor (with the short cut of the reference: and stops
at the first false, or at the first true), =>, iff, ite (of any sort:
its chosen branch's value), `=`, ptr-eq or `distinct`, or an order
(bvult, bvule, bvugt, bvuge, bvslt, bvsle, bvsgt, bvsge; `bevOrd`); any
other node is a leaf: a Boolean node is the atom of the node (`BKey.n`),
another node itself. An order whose two arguments (read) have one value,
one node or two equal numerals (`valOf`; the arguments are not
evaluated), is false when strict and true otherwise (`ordRefl`); any
other order is the atom of the node, as a leaf. `=` on two Booleans is
`==`; on two other values (ptr-eq too) true when they are one value,
false on two numerals, else decided by a
cited fact, else by the atom of the pair of values when the assignment
has it (`BKey.eq`, looked up either way round), else by the linear form
d of the difference of the two values' nodes (`cmpv`, `cmpForm`; a node
value is its node, a numeral the argument node it was read from,
`vnode`): decided when d is 0 or refuted by low zero bits
(`linDecideF`, as `linDecideV`); else each term of d whose node is an
ite (an ite under a pointer index or another linear operator, which the
tree does not open) is replaced by the form of its chosen branch, its
condition known as a literal, a value of the memo or an atom of the
assignment (`iteSub`, `condOf`; at most 8 rounds), and when a condition
is not known its node is the atom the leaf needs (`BKey.n`); the form
after the replacement is decided again, else it is the atom
(`BKey.lin`, `linKey`: d or -d, the one whose first coefficient is the
smaller number). When
the two nodes have no form of one width, the atom of the pair is needed.
So ptr-eq(x, y) and ptr-eq(y, x) are one atom, a compare of x + 1 and
1 + x is true without an atom, and x + k = y + k, x = y and y = x are
one atom. An
atom not in the assignment stops the leaf (`need`); the tree splits on
it, false then true, and every leaf must give a and b one value; at
most 4096 leaves per try. Each depth has up to two tries (`boolTree`):
first the nodes within depth D + 1 of both a and b (`sharedSet`, by
read node) are taken out of the opened set, so a subterm both sides
share is an atom (a Boolean) or itself (another sort) and is not
expanded; when that fails, or when no shared node is opened, the tree
runs with every node within depth D opened, as before. The assignment is a `HashMap`; fuel bounds
the depth. The memo (`BMemo`) goes down the tree: a node of the tree
evaluates a, then b when a has a value, with the memo of the node
above, and a needed atom returns the memo to both subtrees. It holds the
values of interpreted nodes, and for an opened and / or the number of
leading arguments that do not decide it (true for and, false for or),
where the evaluation resumes (`bevAO`). A value found under a partial
assignment is the value under every extension, so the tree, its splits
and its leaves are those of an evaluation from scratch at every node.

Proof: an interpretation I gives every atom a value (`KeyOk`: a node
its Boolean value, a pair whether the values' meanings are equal, a
linear atom whether its form evaluates to 0; `linKey_ok`: the atom of d
holds iff d evaluates to 0; `iteSub_ok`: the replacement keeps the
form's value under I, since the condition's known value is its value
under I, `condOf_ok`, and an ite's value is its chosen branch's,
`iteOf_ok`), and
an assignment that agrees with it is `Cons`. `bev_ok`: under a `Cons`
assignment and true decided compares, the value of a node is its
meaning (`EvOk`: `val I t = mean v`, a numeral below 2^w, from the
store's `wf`). The memo holds under I (`BMemoOk`: each value is the
node's meaning, each recorded prefix of an and / or has the
non-deciding value under I, `PrefOk`) whatever assignment it was found
under, and every result of `bev` (a value or a needed atom) returns a
memo that holds. A compare decided by linear forms is the compare of the
values (`cmpv_ok`: `vnode_ok` gives the node of each value its meaning,
`linDecideV_sound` the decision). An order decided by `bevOrd` has two
arguments of one meaning (`valOf_mean`), and x < x is false and x <= x
true, unsigned and signed (`evalOp_ordRefl`, `bevOrd_ok`). `explore_ok`:
when the tree accepts, for each I follow the branch whose atom value I
gives (`Cons` extends, the memo handed
down holds); it ends at a leaf that agrees, so a and b have one value
under I. Neither proof
depends on which nodes are opened, on D or on the bounds: those affect
completeness only. So `boolTreeWith_ok` holds for any opened set, and
`boolTree_ok` takes the try that accepted (shared nodes out of the set,
or the full set); `bool_sound` keeps its statement.

The cited facts (`decOf`, `decOf_ok`): a hint that is `ne [p, q]` decides
the compare of the values of p and q (read) false, `diff [p, q] [c]`
true when c is 0 mod 2^w and false otherwise (`ofInt_zero_iff`); a value
is a numeral literal's or the node's (`valOf`). Range facts and
equalities among the hints are not read.

### subst (`V/Subst.lean`, `subst_sound : ClassSound substProc`)

As arena-check.py's `check_subst` on the view. a and b (read) are `and`
nodes of one arity; the advice is `[k]`, the index of the defining
conjunct d = a_k (explicit, so the check is one pass). A key (`skey`) is
the read node, or the Boolean of a `true` / `false` literal. d and b_k
have one key. d (read) gives the hypothesis pair (`hypOf`): the keys of
p and q for `= p q` or `iff p q`, (key of l, false) for `not l`, else
(key of d, true). Every pair a_i, b_i, i ≠ k, must pass `eqh`: one key,
the hypothesis pair in either order, or one operator (with its
parameters; `iff` and `=` are not mixed) and sort over pairwise eqh
arguments (read). eqh is memoized per node pair (a `HashSet`) and
bounded by fuel (the store's size + 1), so a shared DAG costs the pairs
met, not its paths.

Proof, per interpretation I (`PairOk`: equal values under I, not under
every I). A key means its node's value (`skey_ok`, by `rd_val`, which is
`rd_ok` under I, and the literal's denotation). If d is false under I,
both `and` nodes are false (`and_false_of`, `fold1_and_false`; b_k has
d's value). If d is true, the pair is equal under I (`hyp_ok`: `=` by
`Arg.beq_iff`, `iff` by `evalOp_iff_eq`, `not l` and the literal by
`val_bool`); then every accepted eqh pair is equal under I (`eqh_ok`,
fuel induction with the memo invariant `MemoH` under I, as `teq_ok`;
`cong_val`: one operator and sort over equal argument values), so the
argument lists have equal values and so do the sides. Both cases give
`val I a = val I b` for every I: a plain `EqN`, so `ClassSound` and the q
claim are unchanged.

Batch subst (`batchProc`, `adv` [k_1 .. k_m], m >= 2; sea-mlir's
SolveEqs.md "Checker extensions"). a and b (read) are `and` nodes of one
arity; the k_j are distinct and in range (`defPairs`). The hypothesis
pairs are read from b's conjuncts b_kj (`hypOf`), not from a. Check 4
(`batchDefs`): in witness order, eqh(a_kj, b_kj) under the pairs of the
definitions before it, then b_kj's pair joins the set (a `HashSet`, both
orders looked up: `hypSet`). Check 5: every conjunct pair by eqh under all
the pairs; a pair of check 4 passes again at once (its memo entry or its
key test, under a larger set). One memo for all checks holds successes
only; the sets only grow along that order, so a memoized pair stays
proved. eqh takes its hypotheses as a test on two keys (`hyp1` for one
pair, `hypSet` for a batch) and `eqh_ok` assumes only that every pair
the test accepts has one meaning (`HypOk`).

Proof (`batch_sound`, per interpretation I; `batchDefs_ok`): if every
pair holds under I, the memo and the set hold, and check 5 gives every
conjunct pair by congruence. Otherwise let j be the least index whose
pair is false; its check used only the pairs before it, all true, so
a_kj = b_kj under I; b_kj is not true (`hyp_ok`: a true conjunct makes
its pair hold), so both a_kj and b_kj are false and so are both `and`
nodes. `subst_sound` is `substOne_sound` (one pair, as before) or
`batch_sound`.

### cmp (`V/Cmp.lean`, `cmp_sound : ClassSound cmpProc`)

As arena-check.py's `check_cmp`, `cmp_atom` and `cmp_bit` on the view.
a and b (read) are walked through not / and / or (`cCollect`, depth 16);
a Boolean literal is a value; any other node must be an atom (`cAtom`):
an order, `=` or `distinct` (`cRel`: a relation code and whether it is
signed) of two arguments, exactly one a numeral literal (read), the other
an operand o (read). o is read as a view of a base term: an extract hi lo
of z is bits lo.. of z (read) (`cSlice`), and a bvadd of p and one
numeral k is p (read) plus k (`cBase`). The atom is `CAtom` (kf, lo, hi,
ks, c, rel) over the base b of width w: it holds iff rel(y, c), y =
((((v + kf) mod 2^w) >> lo) mod 2^m + ks) mod 2^m, v the base's value, m
the operand's width, ks = 2^(m-1) for a signed order (c shifted alike).
All atoms read one base and width (at most 128 entries, repeats counted); arena-check.py bounds 64 distinct atoms and no depth.

The automaton (`cstep`, `crun a v i`: the state after bits 0..i-1 of v):
the carry of v + kf from bit 0, the carry of the slice plus ks from bit
lo, and the order code (`oc`: 1 less, 0 equal, 2 greater) of the sum bits
against c from the least significant bit up, where a differing higher
bit decides; bits above hi change nothing. `cexplore` builds the levels:
level 0 holds the initial vector, level i + 1 the successors of every
vector of level i under bit 0 and bit 1 (`cnext`, a `HashSet` of state
vectors, at most 4096). The class evaluates a and b (`cEval`) at the
atom values of every final vector (`cAsg`: an atom's relation on its
order code) and accepts when every value is defined and they agree.

Proof:

- `crun_inv`: after i ≤ hi + 1 bits the carries are (v mod 2^i + kf mod
  2^i) / 2^i and the slice's, and the order code is that of (y' mod
  2^(i-lo), c mod 2^(i-lo)), y' = (v + kf) / 2^lo + ks. The steps are
  `add_bit` / `add_carry` (a ripple-carry adder over naturals, from
  `Nat.mod_pow_succ`) and `cmp_bit` (the compare of two numbers below
  2^(j+1) by bit j, then below 2^j); `crun_final`: after w bits, the
  order code of the atom's y against c (the slice of (v + kf) mod 2^w).
- `cexplore_covers`: for every v, the vector of all atoms' states after i
  bits is in level i (`foldl_insert_mem`, `HashSet.mem_insert`,
  `HashSet.mem_toList`).
- `cAtom_ok`: an atom's node is its relation on the automaton's final
  code under every I: `cSlice_ok` (extract: `extractLsb'_toNat`),
  `cBase_ok` (bvadd of two: `toNat_add`, the numeral's value),
  `cNum_ok`, and `cmp_sem`: an unsigned order is the order of the
  `toNat`s, a signed one that of `toNat + 2^(m-1)` mod 2^m (`slt_nat`,
  `sle_nat`, from `toInt_eq_toNat_cond`), `=` / `distinct` the equality
  of the `toNat`s; a numeral on the left flips the relation
  (`relHolds_flip`).
- `cEval_ok`: when the atom values are true under I, `cEval` gives a
  node's Boolean value (not / and / or as `Sem.boolOp`).

So for every I, the vector of v = the base's value under I is final, its
atom values are true under I, and a and b have one value under I: a
plain `EqN`, so `ClassSound` and the q claim are unchanged. Neither proof
depends on the bounds (4096, 128, depth 16): they affect completeness
only.

### Coverage

On the development corpus (389 logs of sea-mlir's arena rewriter, each
inline and by reference to its input file), `--survey` shows that every
class step is decided by its class procedure: ac(op), slice, lin (e and
f steps), bool and subst reject none of them (the survey was taken before cmp existed), and bool decides each step
by ite-push or by its tree at depth 1 (the deeper levels and the bound
of 4096 leaves are not reached). Every log is `checked`: no step is left
to a hypothesis or to the fallback.

The classes' cost is their own work, which a checker that accepts class
steps unchecked skips: for ac(op), sorting and flattening the items; for
lin, the linear forms of both sides, rebuilt per step from the step's
view, and big-number arithmetic for 64-bit coefficients above 2^63
(Lean's `Nat`); for bool, re-evaluating both sides at every leaf of the
tree, so a step with n atoms in an `or` has n + 1 leaves of up to n
evaluations each. bool's evaluator keeps a memo down the tree and a hash
map for the assignment, with no memo for literals and leaves.

## Drops (`V/Drop.lean`, `drop_sound : DropSound`)

A w step (`EStep.w a b defs`, docs/Format.md "Drops") states the weak
fact a -> b hiding the atoms x_j of its definitions E_j. `dropCheck`:
each E_j is `=` or `iff` with the atom node x_j as one side and t_j the
other (`defOf`); the symbols are pairwise distinct (`distinctSyms`); no
symbol occurs in a t_j (`noOccList`, a walk over node ids with a visited
set); and the positive walk `pw` from (a, b) at polarity + succeeds.

`pw` (memo of pairs and polarities shown, visited set of nodes free of the
symbols): a pair (u, v) holds when u is one of the E_j at polarity + and v
is the literal `true`; when u and v are one node free of the symbols; or
when they have one operator and sort, the operator is `and`, `or`, `not`,
`=>` or a Boolean `ite`, and the arguments hold pairwise at their
polarities (`not` and the antecedent of `=>` flip it; an `ite` has one
condition node, free of the symbols). Its invariant (`PWOk`): v's term
does not depend on the symbols (`Indep`); under every I, u implies v (polarity +) or v implies u
(polarity -); and under every I where every E_j holds (`HE`), u and v have
one value. The step per operator is the monotonicity of `and` and `or` in
their arguments, of `=>` in its consequent and antitonicity in its
antecedent, of `not` (antitone) and of `ite` in its branches
(`holds_and`, `holds_or`, `holds_implies`, `holds_not`, `holds_ite`); the
value part is congruence (`pw_ok`). The proof does not depend on where
the E_j are: a root conjunct is one case of the same walk.

`drop_sound`: a implies b by `PWOk` at +. Given I with b true, let I'
set each x_j to the value of t_j under I (`updAtoms`; the symbols are
distinct, so each gets its own term's value). No t_j mentions a dropped
symbol, so t_j keeps its value and E_j holds under I' (`holds_eq_same`);
b is free of the symbols, so it holds under I' too; and where every E_j
holds, a and b have one value, so a holds under I'. I' agrees with I
outside the symbols: `WeakT a b xs`.

The claim at q (`hiddenOk`, `roots_claim`): each root's fact gives
`WeakT` of its input and output terms (through the binding, as for
equalities). `owners` maps each hidden atom to its root (failing when two
roots hide one atom), `coneOwn` gives each node the one root whose hidden
atoms occur in its cone (memoized; a cone with two roots' atoms fails),
and `rootsOwn` requires root i's input to have hidden atoms of root i
only and every output root none. `claimW_cons` composes the roots into
`ClaimW` (the input implies the output, and every interpretation of the
output extends to one of the input agreeing outside the hidden atoms):
extend an interpretation of the outputs for the later roots first; root
i's output keeps its value (no hidden atom in an output), its drop
extends further, and the later roots' inputs keep theirs (no atom of root
i in another root's input). Disjointness of the hidden sets is checked as
specified; the composition uses the other two conditions.
`claimUpTo_of_claimW` turns `ClaimW` into the trusted `ClaimUpTo`: an
interpretation that satisfies the input after the hidden atoms are
changed satisfies the output, and the output, free of hidden atoms
(`rootsOwn`, through `RootsOk.outs`), has the same value under the
unchanged interpretation. So the check that no hidden atom occurs in an
output root is part of the proof of the printed claim. With no hidden
atom (`hiddenOk` by `qx.all isEmpty`) the owner map is empty and the
claim is `Claim`.

## Ackermann (`V/Ack.lean`, `ack_sound : DecideSound dec → AckSound dec`)

An ack step (`EStep.ack a b body arrays reads lemmas`, docs/Format.md
section 2, `ack`) states the weak fact a -> b hiding the arrays M on the
input side and the cell values V on the output side (`WeakN2`, `Weak2`:
a implies b under some cell values, and b implies a under some arrays,
each agreeing with I elsewhere). `ackCheck` is split into recursive
parts with one lemma each: `ackReads` (the read table R and the cells,
`ReadsInv`: one cell per value, every entry a `select` of a listed array
at a J the cell's J is one with, every cell the value of an entry at its
J), the walk `ackWalk` from (a, body) and from each read to its value
(`WClosed`: every pair of the visited set is a read and its value with
(index, J) visited, or one operator and sort over visited arguments and
no atom of M or V on the input side), `ackTop` (b is and(body, lemmas)),
`ackLemmas` (`LemmaOk`: each lemma not(E) or F, E => F, E over the J of
two distinct cells of one array, F their values equal) and `ackPairs`
(every other pair of cells of one array decided distinct). The index
decision `dec` is a parameter with the contract `DecideSound`: some true
only for nodes of one value under every interpretation, some false only
for nodes of two values under every one. `Procs.vcheck` uses
`linDecide` (the difference's linear form `fdiff`: zero, or a constant
with a one in the low t bits), proved by `linDecide_sound`.
A lemma's E is matched to the cells' J by `sameIdx` (the same node, or
`dec` some true), not by the classes of the log as the reference matches
it: a lemma whose E sides are equal to the J only by e steps is rejected
(`ack.lemma`), a known completeness gap.

`arel_closed`: every pair (u, v) of a closed set relates u's value under
the input-side atoms to v's under the output-side atoms, by strong
induction on the size of u's term, given the read case. Input to output
(`fwd_rel`): set each cell value to the value of the read of its cell of
least term size (`fwdAtoms`). A read's value is M at its index; the index
is related to its J (a smaller term), the J is one with the cell's J
(`sameIdx_val`), and so is the least read's J, whose index is smaller
still; so the read and the cell's value agree. The lemmas hold under the
cell values: two cells of one array with equal J have values M(J), equal.
Output to input (`bwd_rel`): set each listed array to map the J value of
each of its cells to the cell's value (`bwdAtoms`, a choice among the
cells with that J value), else as before. A read's index is related to
its J, so the array returns the value of some cell of its array with that
J value; that cell is the read's own cell or another one with equal J,
whose values are equal by its lemma (holding in b) or impossible by a
distinct decision (`cells_agree`).

At q, the roots' facts carry the hidden atoms of both sides
(`Fact.weak a b X Y`, `CS.qh`); `hiddenOutOk` requires the output-side
atoms of each root to be its own (`owners`, `rootsOwn` on the swapped
pairs) and to occur in no input root (`noOccList`); `roots_claim2`
composes the roots into `ClaimW2` and `claimUpTo2_of_claimW2` turns it
into the trusted `ClaimUpTo2`, with the output roots free of the
input-side atoms and the input roots free of the output-side ones.

## The fallback (M5)

Every class procedure is incomplete by design (it decides what the
rewriter's rules produce, through the elaborator's view). M5 puts a
complete procedure behind each of them: `Procs.vcheckWith sat cfg`
(`V/Procs.lean`) runs, for an e step of class ac(op), lin, slice,
bool, subst or cmp, the class procedure and, when it rejects, `fallback`; for
an eval step that the evaluator rejects (atoms or foreign nodes below it,
a cycle of the view, two values), `fallback` alone (`P.eval`); for an f
step, `linFProc` and then `fallbackF`. The label only chooses the fast
procedure that runs first. `sat : String → SatOracle` gives the oracle
of each class (`ac`, `lin`, `slice`, `bool`, `subst`, `cmp`, `eval`, `fact`; the
executable passes one oracle and counts its calls per class); a
`SatOracle` (`CNF Nat → Array LRAT.IntAction`) is an untrusted SAT
solver; the executable's is CaDiCaL (the one shipped with the Lean
toolchain, as `bv_decide` uses it; `SEA_ARENA_CADICAL` names another,
docs/Backend.md), called
through the CNF in DIMACS and its binary LRAT proof, parsed by Std's
parser. Every answer is checked; the theorems hold for every oracle. A
step both reject is reported as `class C and the fallback reject the
step` (`class C rejects the step` with `--no-fallback`); an eval step
keeps the evaluator's kind (`e.eval`, `el.cycle`) with `; the fallback
rejects the step`.

The CNF and the proof are temporary files in `$TMPDIR`, removed after
each call. CaDiCaL runs under `setpriv --pdeathsig KILL` when
/usr/bin/setpriv exists, so it dies with sea-arena-vcheck even when that
is killed (Lean's `IO.Process` has no `prctl`); it stays in vcheck's
process group, so a driver that kills the group kills both
(`scripts/fb-measure.py` does, and gives each run its own `TMPDIR`, which
it removes: a killed run leaves its temporary files behind).

```lean
theorem fallback_sound (sat : SatOracle) : ClassSound (fallback sat)
theorem fallbackF_sound (sat : SatOracle) : FactSound (fallbackF sat)
theorem Procs.vcheckWith_sound (sat : String → SatOracle) (cfg : FbCfg) : (Procs.vcheckWith sat cfg).Sound
theorem check_sound_vcheckWith (sat : String → SatOracle) (cfg : FbCfg) (F : Terms.Files) (byRef : Bool)
    (log : Array (Nat × EStep)) (r : Result)
    (h : check (Procs.vcheckWith sat cfg) F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut
```

The eval step in `step_ok` (`V/Sound.lean`): when the evaluator's two
values are equal, as before (`ev_ok`); when the evaluator rejects and
`P.eval` accepts, the step's equality is `ClassSound P.eval`'s, as for
the other classes. `Procs.restrict` keeps `P.eval` when P calls eval
verified (`Procs.vcheck` does), and counts an eval step `P.eval`
accepted as unchecked otherwise (`step_restrict_or`).

### The formula (`V/BVEnc.lean`, `V/Fallback.lean`)

The language is `bv_decide`'s (`Std.Tactic.BVDecide`): `BVExpr w`
(variables, constants, extract, `&&&`, `|||`, `^^^`, `+`, `*`, `/`, `%`,
`~~~`, append, shifts) and `BVLogicalExpr` (Boolean structure over `==`,
`<u` and single bits). Node n is variable n (`vE w n`, width w; a Boolean
node is bit 0 of a variable of width 1, `bE n`; a node of sort `other` a
variable of width K, below). A node's operator over its (read) arguments
is one constraint over the variables of the node and of its arguments
(`opDef`): `v_n == e` for the operators that `BVExpr` has, with `-x` as
`~~~x + 1`, `x - y` as `x + -y`, `bvudiv` as the case split `y == 0`
(all ones) / `x / y`, `bvsdiv`, `bvsrem`, `bvsmod` as the four sign
cases of their SMT-LIB definitions (core's `smtSDiv`, `srem`, `smod`),
`zero_extend` as an extract, `sign_extend` as the two cases of the sign
bit over an append, an `ite` (of any sort) as an `ite` of two
equalities, `x <s y` as `(msb x ^^ msb y) ^^ x <u y`; Boolean nodes `bE
n == e` with the Boolean operators and the comparisons; `=` / `distinct`
of any sort as the equality of the variables. Atoms of one name and sort
are one value: the first node of an atom is recorded, every other one is
constrained equal to it.

How a constraint reads its arguments (`Ax`, `axOf`): a numeral
argument as its `BVExpr.const`, `true`/`false` as `BoolExpr.const`, a
node with an expansion as its expression, any other as its variable;
`=` over sort `other` and the readers outside the constraints (view
entries, atoms, Ackermann's constraints, facts, the sides) read
variables. Std's bit-blaster folds an operator over a constant (its
multiplier skips the zero bits of a constant operand; its AIG folds
gates over constants). The proofs of `opDef_iff` need only that each
argument is read as its value (`ArgOk`: `AxOk` for bool and bv, the
variable for `other`). Expansions (`Expn`: a node of sort bv to a
`BVExpr`, `bvExpr`, or a node of sort bool to a `BVLogicalExpr`,
`boolDef`; the node then has the constraint `true`, `nodeC`, and its
readers, the roots included, read the expression, `axOf`) are
`sea-arena-solve`'s (`Solve.lean`, `expand`; docs/Backend.md); their soundness is
`MSound` (each has its node's value wherever every variable has its
node's value: `expand_sound` by `bvExpr_eval` and `boolDef_ok`), so
soundness does not depend on which nodes are expanded. The fallback has none
(`gather` with `∅`): the completeness proofs below are about that
encoding, with `axOf_ok` for the constants.

The carrier of sort `other`: width K = log2(size of the store) + 1
(`kOf`), so 2^K is above the number of nodes of the store, and the
values of its nodes of sort `other` under any interpretation (at most one
per node) have distinct codes. The soundness argument encodes each such
value by its index among them (`agreeAll_exists`); the completeness
argument reads the variables back as the values of a carrier of 2^K
elements (below). K is the store's, not the formula's, so the encoding
of an interpretation is one for every formula of the step; it is at
most 18 bits on the corpus (the largest store has about 130,000 nodes).

Foreign nodes (`app`): the collection records them (`GS.apps`) and
visits their arguments. Ackermann's constraints (`ackC`): for every pair
of recorded nodes of one symbol (name, argument sorts, sort), "the
arguments pairwise equal imply the nodes equal"
(`implE (conj of sameT args) (sameT m1 m2)`); every pair of the recorded
foreign nodes is tried (quadratic in the foreign nodes of the formula, a
pair of two symbols gives no constraint). Nothing is free any more
except what a try leaves free on purpose (below).

The nodes are collected by a work list from the sides (`gather`): each
node's constraint, then the nodes it reads; each node once (a seen set);
fuel one per node. The cited facts (the step's hints) are constraints
too (`factC`): `eq p q` as `v_p == v_q` (any sort), `ne` as its
negation, `diff p q c` as `v_p + -v_q == c`, `range p lo hi` as two `<u`
bounds. A view entry n -> h of a node visited is `v_n == v_h`. The
formula is "all constraints, Ackermann's constraints of the recorded
foreign nodes, and not (v_a == v_b)" (`formula`); for an f step the
negation of the atom's constraint (`factFormula`). The fallback tries
three formulas, each a SAT call, and accepts the first refuted one:

1. through the view (arguments read by `rd`, as the classes read them),
   with the nodes below both sides free (`shared`: a class step rewrites
   the top of a term over shared subterms);
2. through the view, nothing free;
3. through the nodes' own arguments, the view's entries as equalities
   (the formula of the completeness theorem).

`refutes sat φ` bit-blasts φ with Std (`BVLogicalExpr.bitblast`,
`relabelNat`, `AIG.toCNF`), asks the oracle and checks its proof with
Std's `LRAT.check`.

### Soundness

Std proves (the theorems `bv_decide`'s reflection uses; the
compiled checker runs the same definitions, no `Lean.ofReduceBool` in
our theorems):

```lean
theorem Std.Tactic.BVDecide.LRAT.check_sound (lratProof : Array IntAction) (cnf : CNF Nat) :
    LRAT.check lratProof cnf = true → cnf.Unsat
theorem Std.Sat.AIG.toCNF_equisat (entry : Entrypoint Nat) : (toCNF entry).Unsat ↔ entry.Unsat
theorem Std.Sat.AIG.Entrypoint.relabelNat_unsat_iff : entry.relabelNat.Unsat ↔ entry.Unsat
theorem Std.Tactic.BVDecide.BVLogicalExpr.unsat_of_bitblast (expr : BVLogicalExpr) :
    expr.bitblast.Unsat → expr.Unsat          -- Unsat x := ∀ f, x.eval f = false
```

so `refutes_ok : refutes sat φ = true → φ.Unsat`. The translation: an
interpretation I has an encoding `enc : I.U → BitVec K` and an
assignment A that give every node of the store its value (`AgreeAll S I
enc A`: `Agree enc A n (val I t)` for node n of term t, a value of sort
`other` as its code; and the code of a value of sort `other` determines
the value among the store's values). `agreeAll_exists`: the code of a
value is its index in the list of the store's values of sort `other`
(fewer than 2^K), the assignment `Lean.RArray.ofFn` over the store's
ids. `opDef_iff`: for a node of operator o and sort s over arguments
whose variables hold their values vs, the constraint holds iff the
node's variable holds `Sem.evalOp o s vs` (both directions; a case per
operator, with core's `BitVec` lemmas for `slt`, `signExtend`, `smod`,
...; an `=` over `other` needs the encoding injective on its arguments'
values, `InjOn`). So every constraint the collection builds holds under
every A that agrees with an I (`Valid`, `opDef_valid` with `rd_ok` for
the read arguments, `sameE_valid` for atoms and view entries,
`factC_valid` for the facts; `gather_ok`), and so does every Ackermann
constraint (`ackC_valid`: arguments with equal codes have equal values,
so the two nodes apply I's function of their symbol to one list of
arguments). A refuted formula has no satisfying assignment, so under
every I the sides' variables hold one value: `EqN a b`
(`formula_sound`). The proofs do not depend on which nodes are visited
or left free, on the fuel, or on the order of the tries.

### Completeness (`V/Complete.lean`)

```lean
def OracleComplete (sat : SatOracle) : Prop := ∀ φ : LE, φ.Unsat → refutes sat φ = true

theorem formula_complete (x : ClassIn) (hS : StoreOk x.store) (heq : EqN x.store x.a x.b)
    {φ : LE} (hφ : formula x true {} = some φ) : φ.Unsat
theorem formula_some (x : ClassIn) (hS : StoreOk x.store) (hF : FactsOk x.store x.facts)
    (hV : ViewOk x.store x.view)
    (hab : ∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧ ea.term.srt = eb.term.srt) :
    (formula x true {}).isSome = true
theorem fallback_complete (sat : SatOracle) (hO : OracleComplete sat) (x : ClassIn)
    (hS : StoreOk x.store) (hF : FactsOk x.store x.facts) (hV : ViewOk x.store x.view)
    (heq : EqN x.store x.a x.b) : fallback sat x = true

theorem factFormula_complete (x : FactIn) (hS : StoreOk x.store) (hh : AtomHolds x.store x.k x.args x.ints)
    {φ : LE} (hφ : factFormula x true = some φ) : φ.Unsat
theorem fallbackF_complete (sat : SatOracle) (hO : OracleComplete sat) (x : FactIn)
    (hS : StoreOk x.store) (hF : FactsOk x.store x.facts) (hV : ViewOk x.store x.view)
    (hsh : (x.args.size, x.ints.size) = atomShape x.k) (hw : bvOneWidth x.store x.args.toList = true)
    (hh : AtomHolds x.store x.k x.args x.ints) : fallbackF sat x = true

theorem vcheckWith_complete (sat : String → SatOracle) (hO : ∀ k, OracleComplete (sat k)) (cfg : FbCfg)
    (hfb : cfg.fallback = true) :
    (∀ x : ClassIn, StoreOk x.store → FactsOk x.store x.facts → ViewOk x.store x.view → EqN x.store x.a x.b →
      (∀ o, (Procs.vcheckWith sat cfg).ac o x = true) ∧ (Procs.vcheckWith sat cfg).lin x = true ∧
      (Procs.vcheckWith sat cfg).slice x = true ∧ (Procs.vcheckWith sat cfg).bool x = true ∧
      (Procs.vcheckWith sat cfg).eval x = true) ∧
    (∀ x : FactIn, StoreOk x.store → FactsOk x.store x.facts → ViewOk x.store x.view →
      (x.args.size, x.ints.size) = atomShape x.k → bvOneWidth x.store x.args.toList = true →
      AtomHolds x.store x.k x.args x.ints → (Procs.vcheckWith sat cfg).linF x = true)
theorem step_e_complete (sat : String → SatOracle) (hO : ∀ k, OracleComplete (sat k)) (cfg : FbCfg)
    (hfb : cfg.fallback = true) {c : CS} (hc : Inv c) (hq : c.query = false)
    {line a b : Nat} {cls : EClass} {rule : String} {hints adv : Array Int} {view : Array (Nat × Nat × Int)}
    {ea eb : Node} {V : View} (ha : c.store[a]? = some ea) (hb : c.store[b]? = some eb)
    (hs : ea.term.srt = eb.term.srt) (hh : hintsOk c.facts hints = true)
    (hV : readView c.store c.facts line view.toList {} = .ok V) (heq : EqN c.store a b) :
    ∃ c', step (Procs.vcheckWith sat cfg) c (line, .e a b cls rule hints adv view) = .ok c'
```

In words: if the step's sides have one value under every interpretation,
the third formula is unsatisfiable, and an oracle that refutes every
unsatisfiable formula makes the fallback accept, whatever the sorts and
operators below the sides (atoms, foreign nodes, sort `other` included:
the fragment of the first version, no `app` and no sort `other`, is
gone). `vcheckWith_complete` lifts this to every procedure of
`sea-arena-vcheck` with the fallback on (each class, eval, f steps), and
`step_e_complete` to the checker's e steps: a true e step of any class,
eval included, whose certificate is well-formed (sides defined and of
one sort, hints earlier facts, a view that `readView` accepts) is
accepted.

The proof: after the collection every node seen is done (its constraint
collected, its arguments seen; a foreign node recorded) and every atom
recorded (`gather_done`, an invariant of the work list). An assignment A
that satisfies the constraints and Ackermann's constraints defines an
interpretation (`interpOf`): the carrier of `other` is `BitVec K`, an
atom is its first node's variable, and the function of a symbol at
arguments `as` is the variable of the first recorded foreign node of
that symbol whose arguments' variables hold `as` (`fnOf`; any value at
other arguments). Every node seen then holds its value under `interpOf`
with the identity as encoding (`node_agree`, by induction on the term:
`opDef_iff` from right to left, with `opDef_some`: every operator that
is not an atom or foreign over well-sorted arguments has a constraint;
for a foreign node m, the node `fnOf` finds has m's argument values, so
Ackermann's constraint of the pair, which holds under A, makes its
variable m's). The step is true there, so `v_a == v_b` holds and the
formula is false. Any K would do for this direction (the carrier read
back is `BitVec K` whatever K is); K matters for soundness only.

f steps likewise (`fallbackF_complete`, by its second try,
`factFormula x true`): the atom's nodes hold their values under
`interpOf` (`node_agree`), the atom holds there (`AtomHolds` is for every
interpretation), so its constraint holds (`factC_eval`) and the formula is
false. The extra hypotheses are the ones `step` checks before calling
`linF` (and `FactSound` assumes): the atom's shape and bit-vectors of one
width, which give the atom a constraint (`factC_atom_some`); the fuel is
enough as for e steps (`factFormula_some`).

What the statements assume, and why:

- `OracleComplete`: the bit-blaster's completeness (Std proves only
  `unsat_of_bitblast`, one direction), the SAT solver's (CaDiCaL is
  complete and emits LRAT for every unsatisfiable CNF) and the LRAT
  checker's (Std proves its soundness only). This is what "complete
  relative to the solver" means here. The theorems are about the
  procedure without a resource limit: the executable stops each SAT call
  at a conflict limit (below), an oracle that is not `OracleComplete`.
  The limit can only add rejections, which are counted and reported as
  such (`e.limit`, `limit-hit`), never an acceptance.
- The well-formed state (`StoreOk`, `FactsOk`, `ViewOk`): what the
  checker's invariant gives at every step (`Inv`). The collection's fuel
  (store size + 1) is then enough (`formula_some`): a node is pushed once
  (the seen set), every node pushed is defined (arguments by `StoreOk`,
  view handles by `ViewOk`, the cited facts' nodes by `FactsOk`), and
  the stack's length plus the defined nodes not seen (`unseen`, over the
  store's keys) starts at the store's size and drops by one per node
  visited (`gather_some`).

The first two tries are abstractions of the third (fewer constraints, or
the view's substitution); they are there for speed, and a step they do
not refute goes to the third.

### Arrays (`V/Fallback.lean`, `rowC_valid`)

The layer `arrays` (docs/Format.md, "Versions and layers") extends the
trusted semantics: `Srt.array i e` denotes `BitVec i → BitVec e`,
`select`, `store` and `const-array` their SMT-LIB functions
(`Sem/Denote.lean`, `arrOp`). The class `array` has its own procedure
(below, "The class array"); a step it rejects goes to the fallback. An
array has no variable in the
formula; a select is a free bit-vector variable; the operators of arrays
have no constraint of their own (`gather` visits their arguments and
records them). `rowC` adds read-over-write instances between the nodes
of the formula (no new node), each valid by the semantics:

- a select x = select(a, j) and the store chain from a (a = store(b, k,
  v), b = store(...), ...): x = v when j = k and j differs from the
  indices of the stores passed; x = v for a const-array(v) on the chain;
- two selects x = select(a, j), y = select(a', j') with a' on the store
  chain of a: x = y when j = j' and j differs from the indices passed
  (a' = a: Ackermann's constraint of select);
- a' an arm of an ite a: x = y when j = j' and the condition selects
  that arm.

`rowC_valid` proves each instance valid; with them in `ackC`,
`fallback_sound` is unchanged.

Extensionality (`extC`, `extOf_holds`): two arrays are equal when they
agree at every index. A group reads two arrays x, y at one fresh index
variable k, with fresh value variables sx, sy, numbered above the
store's nodes (`keyBound`; group t: k = B + 3t, sx = B + 3t + 1, sy = B +
3t + 2, B = keyBound + 1). A step whose sides are arrays has the group
of its sides and the goal sx = sy (`goalOf`); each equality node n = (x =
y) of arrays in the formula has a group with the constraint n <-> sx = sy
(`groupC`). The group reads take part in the read-over-write instances
like selects (`rowOneD`, `rowTwoD` in both orders with every other read,
and `sharedD`: two reads whose store chains meet at a node). These
constraints are not valid for every assignment: they hold when k is an
index where x and y differ, if they do (`witnessIdx`). `ext_exists`
extends an assignment that agrees with the interpretation by such values
(`agreeAll_ext`: the fresh variables lie above every node, so the nodes
keep theirs), and `formula_sound` concludes: an unsatisfiable formula
leaves no index where the sides differ, so they are equal (funext). For
an equality node the witness makes n <-> sx = sy exact in both
directions; it reads the equality at one index, so an equation between
two array equalities ((= m n) and (= n m)) is not decided
(`tests/arrays/ext-eq-comm`, a gap). Completeness is stated for stores
without arrays (`ArrayFree`), where no group arises.

### The class array (`V/Arr.lean`, `arrProc_sound`)

`arrProc` decides the array steps sea-mlir's arena writes (the rules of
`FlatArrayRules.hh`, as `arena_arrays.py` `check_array` checks them) on
the nodes read through the step's view (`look`: a node's operator, sort
and arguments, each argument read). Two nodes are the same when they are
one node or read as one (`sameV`). An index pair k, j is decided
(`idxDec`): equal when the same; otherwise by linear forms through the
view (`linDecideV`, the decision of the ack step with the view: equal
when k - j is 0, distinct when the constant of k - j has a one below the
least trailing-zero count of its coefficients; pointer index operators
read by their definitions).

- a = select(M, j) (`rowWalk`): M is walked down through stores whose
  index is decided distinct from j. At each array m of the walk, b may be
  select(m, j) (`row.store-skip`); at a store(M', k, v): v when k = j is
  decided (`row.store-hit`), or ite(c, v, select(M', j)) for any k, c the
  equation k = j (`=` or `ptr-eq`, either order; `row.store`); at a
  const-array(v): v; at an ite(c, X, Y) of arrays: ite(c, select(X, j),
  select(Y, j)) (`row.ite`). The condition c of `row.store` is compared
  as read and as its own node: when its class has a constant, the view
  reads c as that constant (`look2`, `lookSelf`).
- a = store(N, j, w), b = store(C, j', w') with j' and w' the same as j
  and w (`sqWalk`, `wow.collapse`, `wow.squash`): N's stores above a
  store of N at an index decided equal to j are C's, in order, with the
  same indices and values, and the array below that store is the rest of
  C. The arena writes the rule only when the stores above have indices
  decided distinct from j (`_check_store`); the procedure does not ask for
  it, since a and b agree at every index but j whatever those indices are,
  and at j both are w.

Soundness is by the semantics alone: `look_ok` gives each node's term as
the operator over terms equal to its arguments'; `tval_sel`,
`tval_store`, `tval_const`, `tval_ite`, `tval_eq`, `tval_ptrEq` give the
values of well-sorted terms of these operators. The walk keeps "b's value
is m's at j" (`rowWalk_ok`); `sqWalk_ok` gives "N and C agree at every
index but j". Arrays are functions, so two arrays equal at every index
are equal (`arr_val_eq`, funext): no fresh index, no SAT call.

Design: the procedure follows the arena's rules, not the general array
theory. The alternatives were (a) a smaller fallback formula for array
steps (the cone of the indices only, with the read-over-write instances
as premises): each step would still cost a bit-blast, a CNF and an LRAT
check of the index arithmetic, and (b) a congruence-closure decision of
the array axioms with the index pairs as atoms: complete for more shapes
but a larger proof, for shapes the arena does not write. The rules the
procedure leaves out (`wow.self`, `wow.const-same`, `arr.const-eq`, an
ite of arrays with equal arms or a constant condition, array
extensionality, reads past a store whose index the linear forms do not
decide) go to the fallback; `sea-arena-vcheck` prints
`paths: array.fast=N array.fallback=M`, the path each array step took.

### Pointer operators (`V/BVEnc.lean`, `ptrBv_eq`, `ptrBool_ok`)

The layer `ptr-erasure` (docs/Format.md) extends the trusted semantics
with `Op.ptr p ints`: a pointer operator and its integer arguments'
values, its meaning the bit-vector erasure (`Sem/Denote.lean`, `ptrOp`).
The readers turn a foreign operator named as a pointer operator into
`Op.ptr` when the layer is declared: by the log for its d steps, by a
term file's own header for its nodes (`Sem.ptrConv`, used by
`Sem.ofFile` and by `V.addStep` / the d steps of the check alike, so the
claim and the store read one meaning; a term file with a pointer
operator and without the layer is `terms.layer`). The names are reserved: a
malformed node becomes an `Op.ptr` that breaks `opOk`, so the d check
rejects it (`d.sort`); M0 checks the same rule (`Sem.ptrOk`) in its d
step. The fallback encodes the
operators by their definitions: `ptrBv_eq` and `ptrBool_ok` prove the
encodings exact (both directions, `opDef_iff`), and the completeness
statement covers them (`opDef_some`). The class procedures read the
pointer operators by the same definitions: lin reads the operators of
bit-vector value through and ptr-eq as an equation (`ptrForm`,
`isEqOp`); bool interprets ptr-eq as `=` and decides compares by linear
forms (`ptrEq_beq`, `cmpv`); slice reads the markers through
(`isMarker`); overlap and ptr-segment are leaves, and a step they reject
goes to the fallback.

`sea-arena-solve` reads the layer the same way (a term file's header,
`ptrLayer` on its steps, `ptrConv` in `ofFile` and `loadSteps`) and
encodes the operators with the fallback's `ptrBvDef` and `ptrBoolDef`;
its theorems (`solve_unsat_sound`, `solve_unsat_sound_units`,
`solve_sat_sound`) hold for every list of steps and need nothing new
for the layer. It refuses a term file that uses arrays (docs/Backend.md).

### The conflict limit

Each SAT call of the executable stops after N conflicts (CaDiCaL's `-c
N`, deterministic: the same CNF stops at the same point on every
machine and load; no time limit). Default N = 100,000; `--sat-conflicts
N` sets another, `--sat-conflicts 0` (or `unlimited`) none. A call that
stops at the limit answers no proof; when the step is rejected after
such a call (no later call refuted its formula), the report says so:
`error: [e.limit] ...` and the line `fallback: conflict limit reached (N
conflicts): the step is not shown false`, and `limit-hit=K` counts the
calls stopped. A rejection `e.class` (or the evaluator's kind for an
eval step) is a step whose formulas the fallback did not refute below
the limit: CaDiCaL answered satisfiable (the step is false, if CaDiCaL is
right; a satisfiable answer is not checked, it only rejects) or the call
failed (CaDiCaL missing, killed, an unreadable proof).

Why 100,000: it is large enough for every step the fallback decided in
the measurements and small enough to bound a hard step.

- Decided steps: the fallback-only unit tests (tests/elab/fb-*) need at
  most a few thousand conflicts per call (fb-mul-commute, x * y = y * x
  at 6 bits, the input of the limit test); with one class turned off and
  no limit (`scripts/fb-measure.py ... --fast-off C --sat-conflicts 0`)
  on a sample of 20 corpus logs, the most conflicts of one call were
  below 50,000 (ac and lin steps over 64-bit multiplication; slice and
  bool steps need a few hundred). The default is about twice the
  largest.
- A hard step: x * y against y * x + (x * y = C ? 1 : 0) at 64 bits,
  C = 0x9e3779b97f4a7c15 (false: it needs x * y = C, which CaDiCaL does
  not find quickly). At the default limit the step is rejected as
  `e.limit`; without a limit it runs as long as CaDiCaL needs, as would
  the commutativity of a 64-bit multiplier.

The limit is a number of conflicts, so it bounds the search, not the
time: the time per conflict grows with the CNF (bvmul steps cost most).

### Rejection sources

Where the checker rejects a step for a reason other than the step being
false, and what M5 does:

| where | bound | with M5 |
|---|---|---|
| ac(op) `flat` | fuel (store size + 1), a cycle of op nodes through the view | fallback |
| slice `segs`, lin `form` | fuel, busy mark (a cycle of the view) | fallback |
| lin: only linear forms, `zero_low` | incompleteness of the procedure | fallback |
| bool `pgo` (ite-push) | memo cap 100,000 entries, fuel 3 · size + 3 | fallback |
| bool tree | depth ≤ 6, two tries per depth (shared nodes as atoms, then opened), 4096 leaves per try, cited facts: only `ne` / `diff` | fallback |
| linF (f steps) | only `diff` and `ne`, linear forms | `fallbackF` (also `range`) |
| class eval (`ev`) | fuel (store size + 1), a cycle of the view (`el.cycle`), a node without ground value (`e.eval`: atoms, foreign nodes, sort `other`) | fallback (`P.eval`) |
| fallback `gather` | fuel store size + 1 | enough (`formula_some`) |
| fallback abstraction | none: foreign nodes by Ackermann's constraints, sort `other` by a carrier of width K | — |
| fallback oracle | the conflict limit (default 100,000, `--sat-conflicts`) | `e.limit`, counted (`limit-hit`) |
| fallback oracle process (CaDiCaL missing or killed, exit ≠ 20, unparsable proof, temp-file I/O) | — | empty proof, rejected |
| views (`readView`), hints, c / v / t / q citations, d sorts | the certificate's form, not the step's truth | — |
| binding `teq` | fuel (file store size + 1; terms are trees, depth < size) | — |

### Cost

On the development corpus every class step is decided by its class
procedure. On 80 logs with the layers arrays and ptr-erasure (sea-mlir's
arena rewriter with the Ackermann reduction of arrays), the fallback
decides no class step: every one is decided by its class procedure.
Before the classes read the pointer operators (ptr-eq as an equation,
the markers in slice) and bool decided compares by linear forms (keyed
undecided ones by them, and split the ites under linear operators), 945
steps went to the fallback (583 lin, 338 bool, 24 slice; about 71 s of
SAT and LRAT time; 118 s of check time over the 80 logs, against 11 s
with these readings). With a class procedure turned off (`--fast-off`), its steps
go to the fallback: most formulas are small (tens of clauses for a
Boolean ac step) and cost the solver's process start; the steps over
64-bit `bvmul` (ac(bvmul), lin with products) bit-blast to CNFs of
50,000-110,000 clauses, whose LRAT proofs Std's checker takes about as
long to check as CaDiCaL takes to find them (`ARENA_FB_TRACE=1`). The
first try (shared nodes free) refutes almost every bool and slice step;
lin steps go on to the second try more often.

bool's tree at depth 1 decides every bool step the full procedure
decides on the corpus, so with the fallback behind it the depths 2..6
could go at no cost there. ite-push alone is not competitive: most bool
steps then go to the fallback.

The class procedures stay in front: the fallback is complete but costs
one to three orders of magnitude more than a class procedure per step;
it is a backstop for the steps the procedures miss (none on the corpus)
and for new rules before their procedure exists.

## Direct checking

The arena logs everything it does: every equality it uses is an `e`
step or a merge (`x n into v`), and the patches follow from them. A
checker that keeps only the current structure can therefore check each
line locally, without an elaborated log, a union-find or congruence
closure. `sea-arena-vcheck --arena LOG --input IN.terms --output
OUT.terms` is that checker. The elaborated path (sea-arena-elab, then
sea-arena-vcheck) stays the general path: it accepts logs that rely on
equalities the log never states (congruence of duplicate structure). We
do not need the direct path's contract for certification; when a log
satisfies it, certification is faster.

### The model (`DirectModel.lean`)

An abstract signature (operators `Op` with parameters and sort,
interpreted over values `Val` by `opI`); a valuation `I : Nat → Val` is
consistent with the definitions D when every node's value is its
operator over its d arguments' values. The state: D (immutable), the
current arguments `cur`, the facts, the forward edges (a -> b after `e a
b` and after `x a into b`, in log order) and the claim. The invariant,
for a consistent valuation: (1) every node's value is its operator over
its current arguments' values; (2) the facts hold; (3) the forward edges
join equal values; (4) the claimed pairs are equal. Steps: `d` (a fresh
id, its arguments defined earlier), `e a b` (the oracle accepts; patch any subset of a's users), the
merge (one operator, current arguments pairwise joined by forward
edges: some node reached from both), kill (no effect on the
semantics), `q` (each output root reached from its input root through
forward edges). The oracle's contract `OSound`: it accepts only
equalities that hold under every consistent valuation satisfying the
invariant.

- `run_sound`: an accepted log from the empty state proves every claimed
  pair equal under every consistent valuation.
- `curVal_eq`: the value of a node's current tree (read to any depth) is
  the node's value: the binding of the output file through the current
  structure.
- `arena_complete` (relative completeness): the arena as a transition
  system over the same state with root slots: `mk` (a fresh node over
  arguments defined earlier, duplicates allowed), `replace a b` when its rule claims
  a = b (patching any subset of the uses and of the root slots), merge,
  kill, the input roots, the claim (input roots against slots). Every
  log a run writes from the empty state is accepted, and the checker's
  state after each line is the arena's. Assumptions, both explicit:
  `OComplete` (the oracle accepts every equality the arena's rule
  claims, on the arena's state), and the arena merges only when the
  checker's merge condition holds (`mergeOk` itself: one operator,
  current arguments joined by forward edges already in the log), the
  contract below. The model's `e` and merge steps name the users they
  patch, so an arena that patches a subset of the uses is covered; the
  log format and `checkD` patch every live user, so subset patching is a
  property of the model only.

Neither theorem assumes hash-consing or liveness. The definitions are
well-founded (a `d` step's arguments are defined earlier), so every
consistent valuation is the terms' value; the current structure may be
cyclic (values are fixed by D, so a cycle there is harmless to
soundness), and duplicates in the input are allowed.

### The contract

What the direct path needs is about how the arena evolves, not how it
starts: every equality a step relies on is performed in the log before
the step uses it, and the classes read the current structure by node
identity. An arena may create terms without sharing checks and strash
later; the strash is a sequence of logged merges. Concretely:

- a merge `x n into v` and a `cong` step `e a b`: one head (operator with
  its parameters, `iff` as `=`, and sort) and current arguments pairwise
  identical or joined by forward edges. Bottom-up merges have identical
  arguments; a merge whose arguments were replaced (an `e` step) or merged
  before is joined through the forward edges. A merge that relies on an
  inner merge that comes later, or never (top-down order, skipped inner
  merges), relies on an equality not yet performed;
- `q`: each output root reached from its input root through forward
  edges (the root slots of the arena follow the edges);
- a class step: decided by its procedure or the fallback on the current
  structure (the view). Since the fallback encodes the operators'
  semantics, it decides a step whose sides are equal through duplicate
  structure (the class procedures, which compare leaves by identity,
  may not).

A log outside the contract is rejected with a kind `fast.*`
(`fast.merge`, `fast.cong`, `fast.q`), verdict `outside-fast-path` and
exit code 5: it relies on an equality it never performs, and the
elaborated path decides it. A class step that its procedure and the
fallback both reject is `e.class`, exit code 1, as in the elaborated
path: the fallback encodes the operators' semantics, so the elaborated
path's classes would not prove it either. With `--no-fallback` (the
class procedures alone) such a step is `fast.class`, exit code 5: the
elaborated path's views read class constants and leaf classes, which may
decide it. Every other rejection (format, sort rules, liveness, fact
ids, the binding, `e.cycle` with `--cycle-check`) is exit code 1.

Hash-consing of the input is not a precondition. A duplicate-free input
is the common case in which no merge of input nodes is needed; with
duplicates, a step that relies on two of them being equal needs their
merge in the log first. On our producer's logs no such merge occurs
(the arena hash-conses its import), and the direct path accepts every
corpus log ("Corpus").

### The checker (`V/Direct.lean`)

The proved state (`DS`): the node store of the elaborated checker
(`Store`), holding the d nodes and one version node per patched user u,
with id `VBASE + u` (`VBASE` = 2^32; log node ids are below it, checked):
its term is the operator over the d terms of u's current arguments, and
each patch of u replaces it; the view (u -> `VBASE + u`), which is the
current structure as one persistent view; the facts; the eval memo;
the forward edges; the claimed pairs. Untrusted bookkeeping: M0's node
table without closure (`St`, `noClosure`: arity, sort rules, liveness,
the sorts the term files fix), the users of each node (which nodes a
patch visits; any subset is sound), the map from the log's fact ids to
the fact table, counters.

Per line: `d` adds the node (`addNode`, the sort rules of `Sem`); `e`
checks liveness, fact ids, hints and sorts, decides the class (a `cong`
step by the local check, eval by the built-in evaluator, the other
classes by `Procs` on `ClassIn` with the current view), adds the fact,
with `--cycle-check` rejects a cycle through the current structure
(`e.cycle`), patches every current user of a (its version node
replaced, the view updated, the version's memo entry erased), adds the
forward
edge; `f` as in the elaborated checker, with the current view; `x n
into v` the local merge check, the patch, the forward edge, the kill; `x
n` checks that n has no live user; `w` runs the elaborated checker's
`dropCheck` through the current view (the definitions read through the
view, the positive walk `pw` over a's and b's current structure),
checks that a has no live user and that no earlier weak edge leaves a
node joined with a (a format rule), and records the weak edge a -> b with
its hidden atoms; `e` and `f` steps after a `w` step are `w.phase`; `q`
checks liveness, premises and, per pair, a path from the input root to
the output root through forward edges and weak edges (`qPath`: the
forward-edge reach of the current node, then a weak edge leaving it),
the hidden atoms of the weak edges per root. After the binding,
`hiddenOk` as in the elaborated checker: inputs by their d structure,
outputs through the view (`noOcc` over the current structure). The binding: input roots by id
(by reference) or as d trees (`teq`), output roots through the view
(`teqV`: the current structure, version by version, against the output
file's trees).

### The theorem (`V/DirectSound.lean`)

```lean
theorem checkD_sound (P : Procs) (hP : P.Sound) (F : Terms.Files) (inName outName : String)
    (byRef : Bool) (log : List Step) (cycle : Bool) (r : DResult)
    (h : checkD P F inName outName byRef log cycle = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo tin tout r.hidden
```

The claim of `check_sound` without ack steps, which the direct path
refuses (`Claim` when no atom is hidden, `checkD_sound_claim`), for any list of arena steps (the reader
`JsonLog.stepOf` is not trusted). `checkD_sound_vcheckWith` is the
executable's instance (`Procs.vcheckWith`, any SAT oracle): no
hypothesis, whether the cycle check runs or not. The invariant `DInv`:
`StoreOk`, `FactsOk`, `ViewOk` (every entry u -> `VBASE + u` a proved
equality), `MemoOk`, `FwdOk` (every forward edge a proved equality), the
claimed pairs; and what makes a version replaceable: no node has a
version as an argument (`Low`), facts, forward edges and claimed pairs
name log nodes only, and the view maps u to `VBASE + u`. The store is
not monotone (a version is replaced); a step keeps every log node of
the store (`SubO`), which is what the facts, edges and pairs need. The class procedures
and the fallback are reused unchanged with their contract
`ClassSound`: they are handed the current view, which satisfies
`ViewOk`. The patch is the v-step argument (congruence of the old
version and the new one over the patched argument's fact); the merge
and `cong` check are the c-step argument (`cong_ok`) over arguments
joined by forward edges; q chains forward edges; the output binding is
`teq` through the view (`teqV_ok`). A `w` step is `drop_sound` on the
direct store and view (`DS.dW_ok`; `DropSound` takes the view, the
elaborated checker passes the empty one): the walk reads through the
view, so its invariant states that b's term does not depend on the
hidden atoms (`Indep`, semantic, preserved by the view's equalities)
rather than that they do not occur in it. Weak edges are kept with
`WeakN` in `DInv` (log nodes, so preserved by `SubO`), q's paths chain
forward edges and weak edges (`DS.qPath_ok`), and the claim composes the
roots as in the elaborated checker (`roots_claim`, `claimUpTo_of_claimW`
with the outputs' current structure independent of the hidden atoms, from
`hiddenOk_ok`). `#print axioms` of `checkD_sound`, `checkD_sound_claim`,
`checkD_sound_vcheckWith`: `propext`, `Classical.choice`, `Quot.sound`;
of `DirectModel.run_sound`, `curVal_eq`, `arena_complete`: `propext`,
`Quot.sound`.

The model (`DirectModel.lean`) does not have `w` steps: `run_sound` and
`arena_complete` are about logs without drops; a model of drops needs
its claim up to hidden atoms, not the equality of claimed pairs.

Not proved: the relative completeness of the concrete checker (the
model's `arena_complete` is about the abstract checker; the concrete
one adds format checks and uses the class procedures, whose completeness
is the fallback's, `fallback_complete`). The `e.cycle` check is a format
rule, not used by the proof: it is off unless `--cycle-check` is given;
without it, a cyclic current structure below an output root fails the
binding (its walk does not match the output file's finite tree), unless
the root's pair is not joined by forward edges, which is `fast.q`
first; a cycle elsewhere is harmless.

### Corpus

`scripts/direct-sweep.py` (`just direct-sweep`) runs both paths on every
log of a corpus with its term files, each run under `/usr/bin/time`.
Wall time of the direct path against sea-arena-elab plus sea-arena-vcheck,
four runs in parallel on one machine:

| corpus | logs | direct checked | elaborated checked | direct | elab + vcheck | median speed-up | slowest relative |
|---|---|---|---|---|---|---|---|
| term-format gate (inline input) | 389 | 389 | 389 | 107 s | 201 s | 1.9x | 1.33x |
| extension rules | 311 | 311 | 311 | 386 s | 614 s | 1.65x | 1.09x |

No log is outside the fast path: every merge has identical current
arguments (`merge.fwd` is 0) and every q pair is joined by forward edges.
No log is slower on the direct path. One log dominates the second corpus
(127 s direct, 192 s vcheck: its time is in the fallback, which both
paths share). Peak memory against the larger of sea-arena-elab and
sea-arena-vcheck: median ratio 0.98 on both corpora, at most 1.30x
(212 MB against 163 MB); the largest run takes 432 MB against 403 MB.
Each user has one version node, replaced by each patch: keeping every
version instead took up to 1.37 GB on a log that patches `or` nodes of
7476 arguments one argument at a time.

The direct path spends its time in the class procedures (as vcheck), the
d steps (M0's table and the store) and the JSON reader. The cycle check
(`--cycle-check`, off by default) walks the cone of b on every `e` step;
it took about a quarter of the time on the slowest log.

Planted faults: 100 mutants of the first corpus (`scripts/mutate.py
make --per 20`: a merge into another atom, a killed node used again, a
wrong eval value, a wrong q root, a cycle) are all refused: 60 rejected
(`d.dead-arg`, `e.class`; the cycles fail the output binding,
`q.bind-out`, since the cycle check is off), 40 outside the fast path
(`fast.merge`, `fast.q`; the elaborated path rejects them).

## Proved, assumed, trusted

Proved (`check_sound`): every step kind d, v, c (with `-1`), t, e with
class eval, view entries, f steps as facts cited by classes, w steps
(`drop_sound`), q's chains and the checks of the hidden atoms,
and the binding (input by tree or by id, output by tree), from the two
files' conversion by `ofFile` to the claim. The ack steps (`ack_sound`, with the index decision
`linDecide`, `linDecide_sound`). The classes ac(op), slice,
lin, bool, subst, cmp and array (`ac_sound`, `slice_sound`, `lin_sound`, `linF_sound`,
`bool_sound`, `subst_sound`, `cmp_sound`, `arrProc_sound`).

Assumed: nothing, for the executable's checker (`Procs.vcheckWith_sound`,
`check_sound_vcheckWith`, for every SAT oracle; `Procs.vcheck_sound`,
`check_sound_vcheck_all` for the class procedures alone). `check_sound` keeps `P.Sound` as a
hypothesis for any other `Procs` (a class added later, or a test's).

Trusted:

- the statement: `Sem` (terms, `denote`, `Claim`, `ClaimUpTo`, `ClaimUpTo2`, `TermFile.wf`),
  `ofFile`, and the reader `Terms.read` that produces `F` (M4 work);
- Lean's kernel and the standard axioms;
- the compiler: `sea-arena-vcheck` runs the compiled code of `V.check`
  (and of `HashMap`, `BitVec` arithmetic, ...), as `bv_decide` and
  `native_decide` trust compiled code; the theorem itself does not use
  native evaluation;
- `VCheckMain.lean`'s plumbing: reading the files, passing `byRef` from
  the header, printing the verdict and the hidden atoms (`r.hidden`, the
  claim's X);
- Std's bit-blaster and LRAT checker run as compiled code, like the rest;
  their soundness theorems are part of `fallback_sound`. The SAT solver
  (CaDiCaL) and the LRAT parser are not trusted: their output is checked.
  The oracle is an `opaque` constant implemented by `unsafeBaseIO`
  (`cadicalOracle`); the theorems quantify over every oracle.

The direct path ("Direct checking"): the same, with `checkD` for `check`;
its arena-log reader `JsonLog.stepOf`/`fold` and M0's node table (sorts
fixed by the term files, arity and liveness checks) are not trusted.

Not trusted: the log reader `V.readLog` (the theorem is about every list
of steps), the input hash check (it binds the log to the file it was
written for; the claim is about the file read), the messages.

## The executable

`sea-arena-vcheck [--survey] --input IN.terms --output OUT.terms
ELAB_LOG`: reads the log (`V.readLog`) and the files (`Terms.readFiles`,
hash check for a log by reference), then `V.check` with
`Procs.vcheckWith cadicalOracle cfg` (the class procedures and the
fallback, "The fallback (M5)"). Verdict `checked`
(no step of an unverified class: `check_sound_vcheck`, no hypothesis;
every accepted log, since every class is verified),
`partial` (the theorem under the classes listed as unchecked; only
`--survey` gives it now), `rejected`. Exit code: 0 only for `checked`, 4 for `partial`, 1
rejected, 2 usage or unreadable file, 3 unbound; a gate that requires
`checked` can key on exit code 0. The executable prints `key: value` lines ending in the verdict. `--unbound
ELAB_LOG` checks the steps alone (no files, no claim, verdict `unbound`;
for tests of single steps; outside the theorem). `--survey` is a
measurement outside the theorems: the verified procedures run on every
step of their class, a step one rejects is reported on stderr
(`survey: <class> rejects a=.. b=.. rule=..`) and accepted, every class step is
counted as unchecked (verdict `partial` for a log with a class step).
Measurement flags (every configuration is sound, `Procs.vcheckWith_sound`):
`--no-fallback` (the class procedures alone), `--fast-off CLASS` (ac,
lin, slice, bool, subst, cmp, array, fact.lin, or all: that class's procedure off,
its steps go to the fallback), `--bool-depth D` (bool's tree to depth D;
6 by default), `--sat-conflicts N` (the conflict limit of a SAT call,
default 100,000; 0 or `unlimited`: none; "The conflict limit"). The report
(also with `--unbound`) has a line

```
fallback: sat-calls=<n> unsat=<n> limit-hit=<n> max-conflicts=<n> time=<s> by-class: ac=<n> lin=<n> slice=<n> bool=<n> subst=<n> cmp=<n> eval=<n> array=<n> fact=<n>
```

the SAT solver's calls, the refuted ones, the ones stopped by the
conflict limit, the most conflicts of one call, its wall time, and the
calls per class of the step (`fact`: f steps). On the corpus every count
is 0: a class procedure that starts missing steps shows up as calls of
its class. A rejection after a call stopped at the limit is `error:
[e.limit] ...` with the line `fallback: conflict limit reached (N
conflicts): the step is not shown false`. `ARENA_FB_TRACE=1` prints each
call's class, CNF size, exit code, conflicts and time on stderr.

For a log with array steps (not with `--unbound`), the report has a line
`paths: array.fast=<n> array.fallback=<n>`: the array steps the class
procedure decided and those that went to the fallback (`Stats.paths`;
`Procs.array` answers which path accepted a step, and no theorem reads
the path).

`sea-arena-vcheck --arena ARENA_LOG --input IN.terms --output OUT.terms`
(with the measurement flags above, not `--survey`) is the direct path
("Direct checking"): it reads the arena log itself and runs `V.checkD`.
Verdicts `checked` (exit 0), `rejected` (exit 1), and
`outside-fast-path` (exit 5, a rejection of kind `fast.*`: run the
elaborated path). `--cycle-check` adds the `e.cycle` format check.
The report has a line `direct:` with the patches (`versions`: one
version node per user, replaced by each patch) and the merges
(`merge.local`: identical current arguments, `merge.fwd`: joined by
forward edges).

## Tests

The direct path: tests/direct (`scripts/run-direct-tests.py`, part of
`just test`) runs `--arena`, `--arena --no-fallback` and the elaborated
path on tests/direct and on the logs of tests/logs with term files, and
requires that a log the direct path accepts is accepted by the
elaborated path. Logs: cong steps over patched arguments and over
merged duplicates (checked) and over unmerged duplicates (`fast.cong`);
merges bottom-up and through forward edges (checked), top-down and with
a skipped inner merge (`fast.merge`); a q pair of duplicates
(`fast.q`); the counterexample logs of the no-congruence experiment
(duplicates, stale handles and facts, an unmerged twin's constant:
checked, with the classes alone too since bool decides compares by
linear forms); false
steps, a cycle, a wrong output file, merges of nodes with other
operators, parameters or sorts (`fast.merge`).

Planted faults (`just elab-faults`, scripts/mutate-elab.py on 20 corpus
logs, and the unit faults of `just test`) are rejected by both
sea-arena-echeck and sea-arena-vcheck. Every operator's eval steps
(tests/logs/ok-eval-ops.log, 2610 steps with values from arena-check.py,
as an elaborated log) are accepted and a wrong value rejected.
tests/elab: same verdicts as sea-arena-echeck
(`tests/elab/vcheck-expected.txt`; a few kinds differ: a c step whose `-1`
cites two nodes is `el.cong`, not `el.refl`; a q pair of two sorts is
`el.cite`).

The unit tests that reach vcheck reach the step under test through true
steps: an atom x that a test needs equal to 3 is `ite(p, 3, 3)` (in the
log and in its term files; or both sides ite over one atom), justified
by a bool step. No test log carries a forged step. ok-const-array pins
the congruence of two `const-array` applications whose domain atoms
become equal through a true bool step (the symbol is uninterpreted: the
replay checks no domain). The counter and
the verdict `partial` are exercised by `--survey` (tests/elab: an ok log
with class steps is `partial`, exit 4); a plain run is never `partial`.
bool's own tests: tests/elab/ok-bool-laws.elab and rej-bool-* (wrong
branch, ite-push with swapped arms or another condition, a wrong split,
a wrong or unrelated cited fact, a wrong de Morgan), decided alike by the
reference on the views. The shared-node tries: ok-bool-shared and
ok-bool-shared-absorb (a 22-way `or` on both sides, decided with it as
one atom), ok-bool-shared-open (true only by the shared node's
structure, decided by the second try), rej-bool-shared-wrong and
rej-bool-shared-open-wrong (false steps around a shared node), and
fb-bool-shared-wide (true only by the structure of a 22-way shared node:
the class rejects it, the fallback decides it). An ok- log of tests/elab
is decided by the classes alone (`--no-fallback` gives its verdict).

The classes on pointer operators (tests/arrays, the `nofb-` lines give
the classes alone): ptr-eq-cancel (lin: ptr-eq(p + c, q + c) =
ptr-eq(p, q)), ptr-eq-order and ptr-eq (bool: ptr-eq as a compare),
ptr-eq-in-and (bool's tree: a compare decided by linear forms),
ptr-ite-push-lin and ptr-ite-push-deep (ite-push with compares decided
by linear forms; the deep one nests its ites below the tree's depth),
ptr-lin-by-bool (a lin step over an ite that bool decides),
ptr-eq-shift-bool and ptr-eq-shift-ite (compares equal up to a constant
shift and sign as one linear atom), ptr-load-resolve and
ptr-slice-marker (slice through the markers), ptr-ite-under-index (an
ite under a pointer index, its condition split) and ptr-ite-cond-known
(the condition known from the other side's ite), each with a false twin `bad-...`
that both the classes and the fallback reject.

## Open

- Resource bounds are not part of the checker: a huge width (`bv<w>`
  with w in the billions) makes `opOk`'s `v < 2 ^ w` and eval's
  `BitVec.ofNat` compute 2^w (memory, not soundness; M0 had a width
  limit). A shift left by w or more is computed as 0 without `Nat`
  shifting (`evalU`, proved equal to `Sem.evalOp`); the compiled
  `Nat.shiftLeft` panicked on it.

- Completeness: proved for the fallback relative to a complete oracle
  without a resource limit, for e steps of every class, eval included
  (`fallback_complete`, `vcheckWith_complete`, `step_e_complete`; the
  fuel by `formula_some`) and f steps (`fallbackF_complete`, its fuel by
  `factFormula_some`), over every operator and sort (foreign nodes by
  Ackermann's constraints, sort `other` by a carrier of width K). Not
  covered: the conflict limit of the executable (a counted `e.limit`
  rejection, "The conflict limit"); steps rejected for the certificate's
  form (views, hints, citations; "Rejection sources").
- Ackermann's constraints are quadratic in the foreign nodes of a
  formula (every pair is tried); grouping by symbol would make them
  linear in the pairs of one symbol. No corpus step reaches the fallback,
  so this is not measured on the corpus.
- The conflict limit's default (100,000) is chosen on a 20-log sample
  and the unit tests ("The conflict limit"); a corpus with harder
  fallback steps may need another.
- The bool class's tree is the most expensive class procedure on the
  corpus, mostly the evaluator's constant factor on many small trees.
- M4: `Terms.read` is trusted code; a proof that it reads the format (or
  a smaller reader) is the remaining trusted reading step.
- The binding's messages name the root, not the first differing node pair
  (sea-arena-echeck's do).
- The direct path: its relative completeness is proved for the model
  (`arena_complete`), not for `checkD` (format checks, the class
  procedures and the conflict limit come on top). It reads the whole log
  into memory before checking (the theorem is about a list of steps); a
  streaming reader would need the theorem stated over reachable states.
  The cycle check (`--cycle-check`) walks the cone of b on every `e`
  step, as M0 does. A version node copies all arguments of its user, so
  a wide node patched one argument at a time costs its width in time per
  patch (memory is one version per user).
