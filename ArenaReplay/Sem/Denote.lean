-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The meaning of terms of the arena term format (docs/Format.md,
"Semantics"): interpretations, values, the operators' meaning as SMT-LIB
2.7 gives it, the meaning of a term file and the claim of a certificate.
docs/Semantics.md explains each definition.

Trusted: this is the statement of what a checked certificate claims.
-/
import ArenaReplay.Sem.Term
set_option autoImplicit false
namespace ArenaReplay.Sem

/-- The values of a sort, U the carrier of `other`. An array is a function
from its indices to its elements (SMT-LIB's arrays are extensional). -/
def Srt.Val (U : Type) : Srt → Type
  | .bool => Bool
  | .bv w => BitVec w
  | .other => U
  | .array i e => BitVec i → BitVec e

/-- A value with its sort (an argument of an operator). -/
abbrev Arg (U : Type) := (s : Srt) × s.Val U

/-- An interpretation (docs/Format.md, "Semantics"): a nonempty carrier U
for `other`, a value of each atom (name, sort), and a function for each
function symbol. `fn name r` is the function of every symbol (name,
argument sorts, r) at once: it takes the arguments with their sorts, so
two symbols of one name and result sort and two lists of argument sorts
are applied to disjoint sets of argument lists, and are independent (an
equivalent encoding of one total function per symbol, docs/Semantics.md).
`deq` decides equality on U, so that `=` on `other` is a Boolean;
classically every U has one, and the meaning does not depend on which
(`Decidable` is a subsingleton). -/
structure Interp where
  U : Type
  elem : U
  deq : DecidableEq U
  atom : String → (s : Srt) → s.Val U
  fn : String → (r : Srt) → List (Arg U) → r.Val U

/-- Equality of two arrays, decided by comparing every index (2^i of
them). The meaning needs a decision for `=` on arrays; no checker runs
it (the class eval gives arrays no value, `V.noVal`). -/
def decEqArr (i e : Nat) : DecidableEq (BitVec i → BitVec e) := fun f g =>
  if h : ∀ k, k < 2 ^ i → f (BitVec.ofNat i k) = g (BitVec.ofNat i k) then
    isTrue (funext fun x => by
      have := h x.toNat x.isLt
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this)
  else isFalse (fun hfg => h fun k _ => by rw [hfg])

namespace Srt
instance instInhabitedVal {U : Type} [Inhabited U] : (s : Srt) → Inhabited (s.Val U)
  | .bool => ⟨false⟩
  | .bv w => ⟨(0 : BitVec w)⟩
  | .other => ⟨(default : U)⟩
  | .array _ e => ⟨fun _ => (0 : BitVec e)⟩

instance instDecEqVal {U : Type} [DecidableEq U] : (s : Srt) → DecidableEq (s.Val U)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .bv w => inferInstanceAs (DecidableEq (BitVec w))
  | .other => inferInstanceAs (DecidableEq U)
  | .array i e => decEqArr i e
end Srt

variable {U : Type} [Inhabited U] [DecidableEq U]

/-- The argument as a value of sort s; the default of s when its sort is
another (only in a term that is not well-sorted, `Term.wf`). -/
def Arg.as (s : Srt) (a : Arg U) : s.Val U :=
  if h : a.1 = s then h ▸ a.2 else default

def Arg.bool (a : Arg U) : Bool := a.as .bool
def Arg.bv (w : Nat) (a : Arg U) : BitVec w := a.as (.bv w)

/-- Equality of two arguments: one sort and equal values. -/
def Arg.beq (a b : Arg U) : Bool :=
  if h : a.1 = b.1 then decide ((h ▸ a.2 : b.1.Val U) = b.2) else false

/-- The left fold of a binary operator over one or more arguments: one
argument is itself (docs/Format.md: "with one argument are that argument
and with more are the left fold"); none is d (not a node of the format). -/
def fold1 {α : Type} (f : α → α → α) (d : α) : List α → α
  | [] => d
  | x :: xs => xs.foldl f x

/-- concat over one or more bit-vectors: the left fold of `++`, the first
argument most significant; the width is the sum of the widths. -/
def concatAll : List (Σ n, BitVec n) → Σ n, BitVec n
  | [] => ⟨0, 0#0⟩
  | x :: xs => xs.foldl (fun acc y => ⟨acc.1 + y.1, acc.2 ++ y.2⟩) x

/-- The bit-vectors of the arguments, each at its own width (concat). -/
def bvsOf (as : List (Arg U)) : List (Σ n, BitVec n) :=
  as.map fun a => ⟨a.1.width, a.bv a.1.width⟩

/-- The value of a bit-vector of width n at width w (the node's sort):
itself when n = w, else 0 (not well-sorted). -/
def castBv {n : Nat} (w : Nat) (x : BitVec n) : BitVec w :=
  if h : n = w then h ▸ x else 0

/-- The meaning of a bit-vector operator of result width w on its
arguments (all of width w, by the sort rules). -/
def bvOp (o : Op) (w : Nat) (as : List (Arg U)) : BitVec w :=
  let xs := as.map (Arg.bv w)
  let x := (xs[0]?).getD 0
  let y := (xs[1]?).getD 0
  match o with
  | .num v => BitVec.ofNat w v
  | .bvnot => ~~~x
  | .bvneg => -x
  | .bvadd => fold1 (· + ·) 0 xs
  | .bvmul => fold1 (· * ·) 0 xs
  | .bvand => fold1 (· &&& ·) 0 xs
  | .bvor => fold1 (· ||| ·) 0 xs
  | .bvxor => fold1 (· ^^^ ·) 0 xs
  | .bvsub => x - y
  -- SMT-LIB 2.7: x / 0 = all ones, x rem 0 = x; signed ones through them
  | .bvudiv => x.smtUDiv y
  | .bvurem => x.umod y
  | .bvsdiv => x.smtSDiv y
  | .bvsrem => x.srem y
  | .bvsmod => x.smod y
  -- by the second argument read unsigned; by w or more: 0 / the sign
  | .bvshl => x <<< y
  | .bvlshr => x >>> y
  | .bvashr => x.sshiftRight' y
  | .concat => let c := concatAll (bvsOf as); castBv w c.2
  | .extract hi lo => match as with
    | [a] => if hi - lo + 1 = w then (a.bv a.1.width).extractLsb' lo w else 0
    | _ => 0
  | .zero_extend => match as with
    | [a] => (a.bv a.1.width).zeroExtend w
    | _ => 0
  | .sign_extend => match as with
    | [a] => (a.bv a.1.width).signExtend w
    | _ => 0
  | _ => 0

/-- The meaning of a comparison on two bit-vectors of the first
argument's width. -/
def cmpOp (o : Op) (as : List (Arg U)) : Bool :=
  match as with
  | [a, b] =>
    let w := a.1.width
    let x := a.bv w
    let y := b.bv w
    match o with
    | .bvult => x.ult y
    | .bvule => x.ule y
    | .bvugt => y.ult x
    | .bvuge => y.ule x
    | .bvslt => x.slt y
    | .bvsle => x.sle y
    | .bvsgt => y.slt x
    | .bvsge => y.sle x
    | _ => false
  | _ => false

/-- The meaning of a Boolean operator. -/
def boolOp (o : Op) (as : List (Arg U)) : Bool :=
  let bs := as.map Arg.bool
  let x := (bs[0]?).getD false
  let y := (bs[1]?).getD false
  match o with
  | .true_ => true
  | .false_ => false
  | .not => !x
  | .and => fold1 (· && ·) false bs
  | .or => fold1 (· || ·) false bs
  | .xor => fold1 Bool.xor false bs  -- parity
  | .implies => !x || y
  | .iff => x == y
  | .eq => match as with
    | [a, b] => a.beq b
    | _ => false
  | .distinct => match as with
    | [a, b] => !a.beq b
    | _ => false
  | _ => cmpOp o as

/-- The meaning of an array operator (the layer arrays) of result sort s:
select reads the array at the index; store is the array with the index
mapped to the value; const-array maps every index to the value. -/
def arrOp (o : Op) (s : Srt) (as : List (Arg U)) : s.Val U :=
  match o, s, as with
  | .select, .bv w, [a, j] =>
    match a.1 with
    | .array i e => castBv w ((a.as (.array i e)) (j.bv i))
    | _ => default
  | .store, .array i e, [a, j, v] =>
    fun k => if k = j.bv i then v.bv e else (a.as (.array i e)) k
  | .constArray, .array _ e, [v] => fun _ => v.bv e
  | _, _, _ => default

/-- The indices times their strides of a pointer index: the arguments
are pairs (index, stride) (a stride's argument is its integer atom; its
value is `ss`'s). -/
def ptrSum (w : Nat) : List (Arg U) → List Int → BitVec w
  | x :: _ :: rest, s :: ss => x.bv w * BitVec.ofInt w s + ptrSum w rest ss
  | _, _ => 0

/-- The meaning of a pointer operator (the layer ptr-erasure, arena-check.py
`PTR_DEFS`, the solver boundary's erasure): a pointer index is its base
plus the indices times their strides plus the constant and K (mod 2^w; the
promises of -nusw / -nuw are not part of the value); offset the same
without a base; ptr-diff p - q; ptr-eq p = q; overlap(p, n, q, m) p = q
for n = m = 1, true for a width of 2^w or more, else (q - p) <u n or
(p - q) <u m; a marker its argument. `ints`: the integer arguments in
order (strides, then the constant and K; overlap: n and m). -/
def ptrOp (p : PtrOp) (ints : List Int) (s : Srt) (as : List (Arg U)) : s.Val U :=
  let ss := ints.take (ints.length - 2)
  let ck : Int := (ints.drop (ints.length - 2)).sum
  match p, s, as with
  | .index, .bv w, b :: rest | .indexNusw, .bv w, b :: rest | .indexNuw, .bv w, b :: rest =>
    b.bv w + ptrSum w rest ss + BitVec.ofInt w ck
  | .offset, .bv w, as => ptrSum w as ss + BitVec.ofInt w ck
  | .diff, .bv w, [x, y] => x.bv w - y.bv w
  | .eq, .bool, [x, y] => decide (x.bv x.1.width = y.bv x.1.width)
  | .overlap, .bool, [x, _, y, _] =>
    let w := x.1.width
    match ints with
    | [n, m] =>
      if n = 1 ∧ m = 1 then decide (x.bv w = y.bv w)
      else if n ≥ 2 ^ w ∨ m ≥ 2 ^ w then true
      else decide (((y.bv w - x.bv w).toNat : Int) < n) || decide (((x.bv w - y.bv w).toNat : Int) < m)
    | _ => false
  | .addr, .bv w, [x] | .toInt, .bv w, [x] | .fromInt, .bv w, [x]
  | .toBits, .bv w, [x] | .fromBits, .bv w, [x] => x.bv w
  | _, _, _ => default

/-- The meaning of operator o with result sort s on its arguments, under
the atoms and functions of I (U, its default and equality given as
instances). Total: an argument of another sort than the rules say reads as
the default of its expected sort (only in a term that is not
well-sorted). -/
def evalOp (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)
    (o : Op) (s : Srt) (as : List (Arg U)) : s.Val U :=
  match o with
  | .atom n => atom n s
  | .app n => fn n s as
  | .ite => match as with
    | [c, a, b] => if c.bool then a.as s else b.as s
    | _ => default
  | .select | .store | .constArray => arrOp o s as
  | .ptr p ints => ptrOp p ints s as
  | _ => match s with
    | .bool => boolOp o as
    | .bv w => bvOp o w as
    | .other => default
    | .array _ _ => default

namespace Interp
variable (I : Interp)
instance : Inhabited I.U := ⟨I.elem⟩
instance : DecidableEq I.U := I.deq
end Interp

/-- The value of a term under I, of the term's sort. -/
def denote (I : Interp) : (t : Term) → t.srt.Val I.U
  | .node o s args => evalOp I.atom I.fn o s (denoteArgs I args)
where
  /-- The arguments' values, each with its sort. -/
  denoteArgs (I : Interp) : List Term → List (Arg I.U)
    | [] => []
    | a :: as => ⟨a.srt, denote I a⟩ :: denoteArgs I as

/-- An asserted root holds: it is of sort bool and denotes true. -/
def holds (I : Interp) (t : Term) : Bool :=
  Arg.bool (⟨t.srt, denote I t⟩ : Arg I.U)

/-- A term file, as the checker reads it: its asserted roots, in order. -/
abbrev TermFile := List Term

/-- A file denotes the conjunction of its roots, true when it has none. -/
def meaning (I : Interp) (f : TermFile) : Bool := f.all (holds I)

/-- A file of the format: every root is a well-sorted term of sort bool. -/
def TermFile.wf (f : TermFile) : Bool := f.all fun t => t.wf && t.srt == .bool

/-- The claim of a certificate: the input file and the output file have
one truth value under every interpretation. -/
def Claim (input output : TermFile) : Prop :=
  ∀ I : Interp, meaning I input = true ↔ meaning I output = true

/-- The claim of a certificate with drops (docs/Format.md, the `w` step):
output <=> exists X . input, X a list of atoms (name, sort). Under every
interpretation I, the output holds iff the input holds under some
interpretation that agrees with I on every atom outside X (the same
carrier and functions). With X empty it is `Claim`. -/
def ClaimUpTo (input output : TermFile) (X : List (String × Srt)) : Prop :=
  ∀ I : Interp, meaning I output = true ↔ ∃ atom : String → (s : Srt) → s.Val I.U,
    (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧ meaning { I with atom := atom } input = true

/-- The claim of a certificate with hidden atoms on both sides (the `ack`
step, docs/Format.md): exists Y . output <=> exists X . input. Under
every interpretation I, the output holds under some interpretation that
agrees with I outside Y iff the input holds under some interpretation that
agrees with I outside X. With Y empty it is `ClaimUpTo`
(`V.claimUpTo_of_claimUpTo2`). -/
def ClaimUpTo2 (input output : TermFile) (X Y : List (String × Srt)) : Prop :=
  ∀ I : Interp, (∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ Y → atom n s = I.atom n s) ∧ meaning { I with atom := atom } output = true) ↔
    ∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧ meaning { I with atom := atom } input = true

end ArenaReplay.Sem
