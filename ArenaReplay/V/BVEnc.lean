-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The bit-vector encoding of the fallback (M5; docs/Proof.md, "The
fallback"): a node of the store is a variable of `bv_decide`'s
`BVExpr` language (a bit-vector of its width; a Boolean node a
bit-vector of width 1; a node of sort `other` a bit-vector of width K,
the code of its value), and a node's operator over its (read) arguments
is a constraint over the variables of the node and of its arguments
(`opDef`). An interpretation I, with an encoding of its values of sort
`other` that is injective on the store's, gives every node its value
(`AgreeAll`, `agreeAll_exists`); every constraint the encoding builds holds there
(`opDef_ok`), and a constraint that holds under every such assignment
is `Valid`. The constraints are local: one node and its arguments, so
the proof does not depend on how the nodes were collected.
-/
import ArenaReplay.V.Sound
import Std.Tactic.BVDecide.Reflect
import Lean.Data.RArray
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std Std.Tactic.BVDecide

abbrev LE := BVLogicalExpr

/-! ## Expressions -/

/-- Node n as a variable of width w. -/
def vE (w n : Nat) : BVExpr w := .var n
/-- Boolean node n: bit 0 of its variable of width 1. -/
def bE (n : Nat) : LE := .literal (.getLsbD (vE 1 n) 0)
def eqE {w : Nat} (x y : BVExpr w) : LE := .literal (.bin x .eq y)
def ultE {w : Nat} (x y : BVExpr w) : LE := .literal (.bin x .ult y)
/-- The sign bit (w > 0). -/
def msbE {w : Nat} (x : BVExpr w) : LE := .literal (.getLsbD x (w - 1))
def notE {w : Nat} (x : BVExpr w) : BVExpr w := .un .not x
/-- Two's complement negation: ~x + 1. -/
def negE {w : Nat} (x : BVExpr w) : BVExpr w := .bin (.un .not x) .add (.const 1#w)
def negIf {w : Nat} (b : Bool) (x : BVExpr w) : BVExpr w := if b then negE x else x
def andE (x y : LE) : LE := .gate .and x y
def iffE (x y : LE) : LE := .gate .beq x y

/-- The left fold of a gate over one or more Booleans (`Sem.fold1`). -/
def foldG (g : Gate) : List LE → LE
  | [] => .const false
  | x :: xs => xs.foldl (.gate g) x

/-- The left fold of a binary operator over one or more bit-vectors. -/
def foldV {w : Nat} (op : BVBinOp) : List (BVExpr w) → BVExpr w
  | [] => .const 0
  | x :: xs => xs.foldl (fun a b => .bin a op b) x

/-- The conjunction of a list. -/
def conjE (l : List LE) : LE := l.foldl andE (.const true)

/-- The concatenation of bit-vector expressions, the first most
significant (as `Sem.concatAll`). -/
def catE : List (Σ n, BVExpr n) → Σ n, BVExpr n
  | [] => ⟨0, .const 0#0⟩
  | x :: xs => xs.foldl (fun acc y => ⟨acc.1 + y.1, .append acc.2 y.2 rfl⟩) x

/-! ## How a constraint reads its arguments

A node's constraint reads an argument node n of sort bv w as `ax.bv n w`
and one of sort bool as `ax.b n`; of sort `other`, always as its
variable. `Ax.vars`: the variables (the encoding of M5). The
encoding in use (`axOf`, `Fallback.lean`) reads a numeral as its
`BVExpr.const` and `true`/`false` as `BoolExpr.const`, so Std's
bit-blaster folds the operators over constants (multiplication,
division, shifts by a constant). Whatever `ax` is, the proofs need only
that it reads each argument's value (`AxOk`). -/

structure Ax where
  bv : Nat → (w : Nat) → BVExpr w
  b : Nat → LE

def Ax.vars : Ax := ⟨fun n w => vE w n, bE⟩

/-! ## The constraint of a node

`n` the node, `ks` its arguments (the variable of the read argument and
the argument's sort). `boolDef`: the Boolean value of a node of sort
bool; `bvDef`: the constraint of a node of sort bv w. A node of sort
`other` is a variable of width K, the carrier's (`Fallback.lean`:
enough bits to give every node of the store its own value). `none`: the
node has no constraint (atom, foreign operator: `Fallback.lean` relates
them; a node that is not well-sorted). -/

/-- `x = y` as a Boolean, by sort (K: the width of sort `other`). -/
def eqVal (K : Nat) (ax : Ax) : (Nat × Srt) → (Nat × Srt) → Option LE
  | (c, .bool), (d, .bool) => some (iffE (ax.b c) (ax.b d))
  | (c, .bv w), (d, .bv w') => if w = w' then some (eqE (ax.bv c w) (ax.bv d w)) else none
  | (c, .other), (d, .other) => some (eqE (vE K c) (vE K d))
  | _, _ => none

/-- x times the constant s (mod 2^w): a negative s as the negation of x
times -s (a stride of -1 is a negation, not a multiplier circuit the SAT
solver must see through). -/
def mulConstE {w : Nat} (x : BVExpr w) (s : Int) : BVExpr w :=
  if (BitVec.ofInt w s).msb then negE (.bin x .mul (.const (BitVec.ofInt w (-s))))
  else .bin x .mul (.const (BitVec.ofInt w s))

/-- The indices times their strides of a pointer index (`Sem.ptrSum`). -/
def ptrSumE (ax : Ax) (w : Nat) : List (Nat × Srt) → List Int → BVExpr w
  | x :: _ :: rest, s :: ss => .bin (mulConstE (ax.bv x.1 w) s) .add (ptrSumE ax w rest ss)
  | _, _ => .const 0

/-- A pointer operator of sort bv w (`Sem.ptrOp`): the constraint of node
n. The integer arguments are the operator's parameters (`ints`). -/
def ptrBvDef (ax : Ax) (n w : Nat) (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt)) : Option LE :=
  let ss := ints.take (ints.length - 2)
  let ck : Int := (ints.drop (ints.length - 2)).sum
  let v := vE w n
  match p, ks with
  | .index, b :: rest | .indexNusw, b :: rest | .indexNuw, b :: rest =>
    some (eqE v (.bin (.bin (ax.bv b.1 w) .add (ptrSumE ax w rest ss)) .add (.const (BitVec.ofInt w ck))))
  | .offset, ks => some (eqE v (.bin (ptrSumE ax w ks ss) .add (.const (BitVec.ofInt w ck))))
  | .diff, [x, y] => some (eqE v (.bin (ax.bv x.1 w) .add (negE (ax.bv y.1 w))))
  | .addr, [x] | .toInt, [x] | .fromInt, [x] | .toBits, [x] | .fromBits, [x] => some (eqE v (ax.bv x.1 w))
  | _, _ => none

/-- A pointer operator of sort bv w as an expression over its arguments
(`ptrBvDef`'s right sides; `sea-arena-solve` reads such nodes as their
expressions, `bvExpr`). -/
def ptrBvExpr (ax : Ax) (w : Nat) (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt)) : Option (BVExpr w) :=
  let ss := ints.take (ints.length - 2)
  let ck : Int := (ints.drop (ints.length - 2)).sum
  match p, ks with
  | .index, b :: rest | .indexNusw, b :: rest | .indexNuw, b :: rest =>
    some (.bin (.bin (ax.bv b.1 w) .add (ptrSumE ax w rest ss)) .add (.const (BitVec.ofInt w ck)))
  | .offset, ks => some (.bin (ptrSumE ax w ks ss) .add (.const (BitVec.ofInt w ck)))
  | .diff, [x, y] => some (.bin (ax.bv x.1 w) .add (negE (ax.bv y.1 w)))
  | .addr, [x] | .toInt, [x] | .fromInt, [x] | .toBits, [x] | .fromBits, [x] => some (ax.bv x.1 w)
  | _, _ => none

/-- A pointer operator of sort bool (`Sem.ptrOp`): its value. -/
def ptrBoolDef (ax : Ax) (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt)) : Option LE :=
  match p, ks with
  | .eq, [x, y] => some (eqE (ax.bv x.1 x.2.width) (ax.bv y.1 x.2.width))
  | .overlap, [x, _, y, _] =>
    let w := x.2.width
    let X := ax.bv x.1 w
    let Y := ax.bv y.1 w
    match ints with
    | [a, b] =>
      if a = 1 ∧ b = 1 then some (eqE X Y)
      else if a ≥ 2 ^ w ∨ b ≥ 2 ^ w then some (.const true)
      else some (.gate .or (ultE (.bin Y .add (negE X)) (.const (BitVec.ofInt w a)))
        (ultE (.bin X .add (negE Y)) (.const (BitVec.ofInt w b))))
    | _ => none
  | _, _ => none

/-- `x <s y` by the sign bits and `<u` (`BitVec.slt_eq_ult`). -/
def sltE {w : Nat} (x y : BVExpr w) : LE :=
  .gate .xor (.gate .xor (msbE x) (msbE y)) (ultE x y)

def cmpVal (ax : Ax) (o : Op) : (Nat × Srt) → (Nat × Srt) → Option LE
  | (c, .bv w), (d, .bv w') =>
    if w ≠ w' then none else
    let x := ax.bv c w
    let y := ax.bv d w
    match o with
    | .bvult => some (ultE x y)
    | .bvule => some (.not (ultE y x))
    | .bvugt => some (ultE y x)
    | .bvuge => some (.not (ultE x y))
    | .bvslt => some (sltE x y)
    | .bvsle => some (.not (sltE y x))
    | .bvsgt => some (sltE y x)
    | .bvsge => some (.not (sltE x y))
    | _ => none
  | _, _ => none

def boolDef (K : Nat) (ax : Ax) (o : Op) (ks : List (Nat × Srt)) : Option LE :=
  let bs := ks.map fun k => ax.b k.1
  match o, ks with
  | .true_, [] => some (.const true)
  | .false_, [] => some (.const false)
  | .not, [c] => some (.not (ax.b c.1))
  | .and, _ :: _ => some (foldG .and bs)
  | .or, _ :: _ => some (foldG .or bs)
  | .xor, _ :: _ => some (foldG .xor bs)
  | .implies, [c, d] => some (.gate .or (.not (ax.b c.1)) (ax.b d.1))
  | .iff, [c, d] => some (iffE (ax.b c.1) (ax.b d.1))
  | .ite, [c, d, e] => some (.ite (ax.b c.1) (ax.b d.1) (ax.b e.1))
  | .eq, [c, d] => eqVal K ax c d
  | .distinct, [c, d] => (eqVal K ax c d).map .not
  | .bvult, [c, d] | .bvule, [c, d] | .bvugt, [c, d] | .bvuge, [c, d]
  | .bvslt, [c, d] | .bvsle, [c, d] | .bvsgt, [c, d] | .bvsge, [c, d] => cmpVal ax o c d
  | .ptr p ints, ks => ptrBoolDef ax p ints ks
  | _, _ => none

/-- v = smtUDiv a d, negated when `neg` (x / 0 is all ones). -/
def udivC {w : Nat} (v : BVExpr w) (neg : Bool) (a d : BVExpr w) : LE :=
  .ite (eqE d (.const 0)) (eqE v (negIf neg (.const (BitVec.allOnes w))))
    (eqE v (negIf neg (.bin a .udiv d)))

/-- v = umod a d, negated when `neg`. -/
def uremC {w : Nat} (v : BVExpr w) (neg : Bool) (a d : BVExpr w) : LE :=
  eqE v (negIf neg (.bin a .umod d))

/-- Case split on the sign bits of x and y (as `BitVec.smtSDiv`, `srem`,
`smod`). -/
def signs {w : Nat} (x y : BVExpr w) (ff ft tf tt : LE) : LE :=
  .ite (msbE x) (.ite (msbE y) tt tf) (.ite (msbE y) ft ff)

def bvDef (ax : Ax) (n w : Nat) (o : Op) (ks : List (Nat × Srt)) : Option LE :=
  let v := vE w n
  let xs := ks.map fun k => ax.bv k.1 w
  let x := (xs[0]?).getD (.const 0)
  let y := (xs[1]?).getD (.const 0)
  match o with
  | .num k => some (eqE v (.const (BitVec.ofNat w k)))
  | .bvnot => some (eqE v (notE x))
  | .bvneg => some (eqE v (negE x))
  | .bvadd => some (eqE v (foldV .add xs))
  | .bvmul => some (eqE v (foldV .mul xs))
  | .bvand => some (eqE v (foldV .and xs))
  | .bvor => some (eqE v (foldV .or xs))
  | .bvxor => some (eqE v (foldV .xor xs))
  | .bvsub => some (eqE v (.bin x .add (negE y)))
  | .bvudiv => some (udivC v false x y)
  | .bvurem => some (uremC v false x y)
  | .bvsdiv => some (signs x y (udivC v false x y) (udivC v true x (negE y))
      (udivC v true (negE x) y) (udivC v false (negE x) (negE y)))
  | .bvsrem => some (signs x y (uremC v false x y) (uremC v false x (negE y))
      (uremC v true (negE x) y) (uremC v true (negE x) (negE y)))
  | .bvsmod =>
    let u1 : BVExpr w := .bin x .umod (negE y)
    let u2 : BVExpr w := .bin (negE x) .umod y
    some (signs x y (uremC v false x y)
      (.ite (eqE u1 (.const 0)) (eqE v u1) (eqE v (.bin u1 .add y)))
      (.ite (eqE u2 (.const 0)) (eqE v u2) (eqE v (.bin y .add (negE u2))))
      (uremC v true (negE x) (negE y)))
  | .bvshl => some (eqE v (.shiftLeft x y))
  | .bvlshr => some (eqE v (.shiftRight x y))
  | .bvashr => some (eqE v (.arithShiftRight x y))
  | .concat =>
    let c := catE (ks.map fun k => ⟨k.2.width, ax.bv k.1 k.2.width⟩)
    if h : c.1 = w then some (eqE v (h ▸ c.2)) else none
  | .extract hi lo => match ks with
    | [(c, .bv u)] => if hi - lo + 1 = w then some (eqE v (.extract lo w (ax.bv c u))) else none
    | _ => none
  | .zero_extend => match ks with
    | [(c, .bv u)] => if u ≤ w then some (eqE v (.extract 0 w (ax.bv c u))) else none
    | _ => none
  | .sign_extend => match ks with
    | [(c, .bv u)] =>
      if h : w = (w - u) + u then
        some (.ite (msbE (ax.bv c u)) (eqE v (.append (.const (BitVec.allOnes (w - u))) (ax.bv c u) h))
          (eqE v (.append (.const 0#(w - u)) (ax.bv c u) h)))
      else none
    | _ => none
  | .ite => match ks with
    | [(c, .bool), (d, _), (e, _)] => some (.ite (ax.b c) (eqE v (ax.bv d w)) (eqE v (ax.bv e w)))
    | _ => none
  | .ptr p ints => ptrBvDef ax n w p ints ks
  | _ => none

/-- w copies of the bit c. -/
def maskE (w : Nat) (c : BVExpr 1) : BVExpr w := .replicate w c (by omega)

/-- A node of sort bv w as an expression over its arguments (read by
`ax`): the operators whose value `BVExpr` expresses without a case
split (`bvDef`'s `v == e` cases but `bvudiv` and the signed divisions;
`sign_extend` as the mask of the sign bit appended to the argument), and `ite c d e` as `(d &&& m) ||| (e &&& ~~~m)`, m the
mask of c's variable (width 1). `sea-arena-solve` reads such nodes as
their expressions (`Solve.lean`, `expand`). -/
def bvExpr (ax : Ax) (w : Nat) (o : Op) (ks : List (Nat × Srt)) : Option (BVExpr w) :=
  let xs := ks.map fun k => ax.bv k.1 w
  let x := (xs[0]?).getD (.const 0)
  let y := (xs[1]?).getD (.const 0)
  match o with
  | .num k => some (.const (BitVec.ofNat w k))
  | .bvnot => some (notE x)
  | .bvneg => some (negE x)
  | .bvadd => some (foldV .add xs)
  | .bvmul => some (foldV .mul xs)
  | .bvand => some (foldV .and xs)
  | .bvor => some (foldV .or xs)
  | .bvxor => some (foldV .xor xs)
  | .bvsub => some (.bin x .add (negE y))
  | .bvurem => some (.bin x .umod y)
  | .bvshl => some (.shiftLeft x y)
  | .bvlshr => some (.shiftRight x y)
  | .bvashr => some (.arithShiftRight x y)
  | .concat =>
    let c := catE (ks.map fun k => ⟨k.2.width, ax.bv k.1 k.2.width⟩)
    if h : c.1 = w then some (h ▸ c.2) else none
  | .extract hi lo => match ks with
    | [(c, .bv u)] => if hi - lo + 1 = w then some (.extract lo w (ax.bv c u)) else none
    | _ => none
  | .zero_extend => match ks with
    | [(c, .bv u)] => if u ≤ w then some (.extract 0 w (ax.bv c u)) else none
    | _ => none
  | .sign_extend => match ks with
    | [(c, .bv u)] =>
      if h : w = (w - u) + u then
        some (.append (maskE (w - u) (.extract (u - 1) 1 (ax.bv c u))) (ax.bv c u) h)
      else none
    | _ => none
  | .ite => match ks with
    | [(c, .bool), (d, _), (e, _)] =>
      some (.bin (.bin (ax.bv d w) .and (maskE w (vE 1 c))) .or (.bin (ax.bv e w) .and (.un .not (maskE w (vE 1 c)))))
    | _ => none
  | .ptr p ints => ptrBvExpr ax w p ints ks
  | _ => none

/-- The constraint of a node of sort `other` (width K): an ite. -/
def otherDef (K : Nat) (ax : Ax) (n : Nat) (o : Op) (ks : List (Nat × Srt)) : Option LE :=
  match o, ks with
  | .ite, [(c, .bool), (d, _), (e, _)] => some (.ite (ax.b c) (eqE (vE K n) (vE K d)) (eqE (vE K n) (vE K e)))
  | _, _ => none

/-- The constraint of node n: operator o, sort s, arguments ks read by
`ax` (K: the width of sort `other`). -/
def opDef (K : Nat) (ax : Ax) (n : Nat) (o : Op) (s : Srt) (ks : List (Nat × Srt)) : Option LE :=
  match s with
  | .bool => (boolDef K ax o ks).map (iffE (bE n))
  | .bv w => bvDef ax n w o ks
  | .other => otherDef K ax n o ks
  -- arrays have no variable: an array node has no constraint
  | .array _ _ => none

/-- A sort with a variable in the formulas: not an array (the fallback
reads array nodes as nothing, and the array operators' bit-vector results
as free variables). -/
def _root_.ArenaReplay.Sem.Srt.hasVar : Srt → Bool
  | .array _ _ => false
  | _ => true

/-- Nodes m and h have one value (by their sort; K the width of `other`).
An array has no variable: `true` (used only where `Srt.hasVar` holds,
`sameE`, `ackOne`). -/
def sameT (K m h : Nat) : Srt → LE
  | .bool => iffE (bE m) (bE h)
  | .bv w => eqE (vE w m) (vE w h)
  | .other => eqE (vE K m) (vE K h)
  | .array _ _ => .const true

/-- `sameT`, as an option: none for arrays (no variable). -/
def sameE (K m h : Nat) (s : Srt) : Option LE := if s.hasVar then some (sameT K m h s) else none

/-! ## Assignments that agree with an interpretation -/

def bvOf (A : BVExpr.Assignment) (n w : Nat) : BitVec w := (vE w n).eval A
def bitOf (A : BVExpr.Assignment) (n : Nat) : Bool := (bvOf A n 1).getLsbD 0

/-- The variable of node n holds the value v; a value of sort `other` is
encoded by `enc` (a bit-vector of width K). -/
def Agree {U : Type} {K : Nat} (enc : U → BitVec K) (A : BVExpr.Assignment) (n : Nat) : Arg U → Prop
  | ⟨.bool, b⟩ => bitOf A n = b
  | ⟨.bv w, x⟩ => bvOf A n w = x
  | ⟨.other, u⟩ => bvOf A n K = enc u
  | ⟨.array _ _, _⟩ => True

/-- The carrier value of an argument of sort `other`. -/
def oval {U : Type} [Inhabited U] (a : Arg U) : U := a.as .other

/-- The width of the carrier of sort `other` in the formulas over store S:
2^K is above the store's size, so the values of its nodes of sort
`other` (at most one per node) have distinct codes. -/
def kOf (S : Store) : Nat := S.size.log2 + 1

/-- Every node's variable holds the node's value under I, and the code of
a value of sort `other` determines the value among the store's values. -/
def AgreeAll (S : Store) (I : Interp) (enc : I.U → BitVec (kOf S)) (A : BVExpr.Assignment) : Prop :=
  (∀ n t, S.term? n = some t → Agree enc A n (val I t)) ∧
  ∀ n m tn tm, S.term? n = some tn → S.term? m = some tm → tn.srt = .other → tm.srt = .other →
    enc (oval (val I tn)) = enc (oval (val I tm)) → val I tn = val I tm

/-- A constraint that holds under every assignment that agrees with an
interpretation. -/
def Valid (S : Store) (C : LE) : Prop :=
  ∀ (I : Interp) (enc : I.U → BitVec (kOf S)) (A : BVExpr.Assignment), AgreeAll S I enc A → C.eval A = true

def packV {U : Type} {K : Nat} (enc : U → BitVec K) : Arg U → BVExpr.PackedBitVec
  | ⟨.bool, b⟩ => ⟨BitVec.ofBool b⟩
  | ⟨.bv _, x⟩ => ⟨x⟩
  | ⟨.other, u⟩ => ⟨enc u⟩
  | ⟨.array _ _, _⟩ => ⟨0#0⟩

theorem agree_of_get {U : Type} {K : Nat} (enc : U → BitVec K) (A : BVExpr.Assignment) (n : Nat) (v : Arg U)
    (h : A.get n = packV enc v) : Agree enc A n v := by
  rcases v with ⟨s, x⟩
  cases s with
  | bool =>
    have h' : A.get n = ⟨BitVec.ofBool x⟩ := h
    simp only [Agree, bitOf, bvOf, vE, BVExpr.eval_var]
    rw [h']; cases x <;> rfl
  | bv w =>
    have h' : A.get n = ⟨x⟩ := h
    simp only [Agree, bvOf, vE, BVExpr.eval_var]
    rw [h']; exact BitVec.setWidth_eq (x : BitVec w)
  | other =>
    have h' : A.get n = ⟨enc x⟩ := h
    simp only [Agree, bvOf, vE, BVExpr.eval_var]
    rw [h']; exact BitVec.setWidth_eq _
  | array => trivial

/-- Two values of sort `other` are equal when their carrier values are. -/
theorem Arg.eq_of_as_other {U : Type} [Inhabited U] {a b : Arg U} (ha : a.1 = .other) (hb : b.1 = .other)
    (h : oval a = oval b) : a = b := by
  rcases a with ⟨sa, xa⟩; rcases b with ⟨sb, xb⟩
  simp only at ha hb; subst ha; subst hb
  simp only [oval, Arg.as, ↓reduceDIte] at h
  rw [h]

/-- A bound above every node id of the store. -/
def keyBound (S : Store) : Nat := S.fold (fun m k _ => max m (k + 1)) 0

theorem foldl_max_ge (l : List (Nat × Node)) (m : Nat) :
    m ≤ l.foldl (fun a b => max a (b.1 + 1)) m ∧
      ∀ p ∈ l, p.1 < l.foldl (fun a b => max a (b.1 + 1)) m := by
  induction l generalizing m with
  | nil => simp
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih (max m (p.1 + 1))
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp only [List.foldl_cons]; omega
    · exact h2 q hq

theorem lt_keyBound {S : Store} {n : Nat} {e : Node} (h : S[n]? = some e) : n < keyBound S := by
  unfold keyBound
  rw [HashMap.fold_eq_foldl_toList]
  exact (foldl_max_ge _ 0).2 (n, e) (HashMap.mem_toList_iff_getElem?_eq_some.mpr h)

/-- The values of the store's nodes of sort `other` under I. -/
def otherVals (S : Store) (I : Interp) : List I.U :=
  S.toList.filterMap fun p => if p.2.term.srt = .other then some (oval (val I p.2.term)) else none

theorem otherVals_mem {S : Store} {I : Interp} {n : Nat} {t : Term} (ht : S.term? n = some t) (hs : t.srt = .other) :
    oval (val I t) ∈ otherVals S I := by
  simp only [Store.term?, Option.map_eq_some_iff] at ht
  obtain ⟨e, he, rfl⟩ := ht
  exact List.mem_filterMap.mpr ⟨(n, e), HashMap.mem_toList_iff_getElem?_eq_some.mpr he, by simp [hs]⟩

theorem otherVals_length (S : Store) (I : Interp) : (otherVals S I).length < 2 ^ kOf S := by
  have h1 : (otherVals S I).length ≤ S.toList.length := List.length_filterMap_le _ _
  rw [HashMap.length_toList] at h1
  have h2 : S.size < 2 ^ (S.size.log2 + 1) := Nat.lt_log2_self
  unfold kOf; omega

/-- Every interpretation has an encoding of its carrier and an assignment
that agree with it: a value of sort `other` is coded by its position among
the store's values of sort `other` (fewer than 2^K). -/
theorem agreeAll_exists (S : Store) (I : Interp) : ∃ enc A, AgreeAll S I enc A := by
  let enc : I.U → BitVec (kOf S) := fun u => BitVec.ofNat _ ((otherVals S I).idxOf u)
  let f : Fin (keyBound S + 1) → BVExpr.PackedBitVec := fun i =>
    match S.term? i.1 with
    | some t => packV enc (val I t)
    | none => ⟨0#0⟩
  refine ⟨enc, Lean.RArray.ofFn f (by omega), fun n t ht => ?_, fun n m tn tm hn hm hsn hsm he => ?_⟩
  · apply agree_of_get
    have hn : n < keyBound S + 1 := by
      simp only [Store.term?, Option.map_eq_some_iff] at ht
      obtain ⟨e, he, -⟩ := ht
      have := lt_keyBound he; omega
    have := Lean.RArray.get_ofFn f (by omega) ⟨n, hn⟩
    simp only at this
    rw [BVExpr.Assignment.get, this]
    simp [f, ht]
  · have mx := otherVals_mem (I := I) hn hsn
    have my := otherVals_mem (I := I) hm hsm
    have lx := List.idxOf_lt_length_of_mem mx
    have ly := List.idxOf_lt_length_of_mem my
    have hl := otherVals_length S I
    have e2 : (otherVals S I).idxOf (oval (val I tn)) = (otherVals S I).idxOf (oval (val I tm)) := by
      have := congrArg BitVec.toNat he
      simp only [enc, BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (Nat.lt_trans lx hl), Nat.mod_eq_of_lt (Nat.lt_trans ly hl)] at this
    apply Arg.eq_of_as_other hsn hsm
    rw [← List.getElem_idxOf lx, ← List.getElem_idxOf ly]
    simp only [e2]

/-- Agreement reads only the node's variable. -/
theorem agree_congr {U : Type} {K : Nat} {enc : U → BitVec K} {A A' : BVExpr.Assignment} {n : Nat} {v : Arg U}
    (h : A'.get n = A.get n) (ha : Agree enc A n v) : Agree enc A' n v := by
  rcases v with ⟨s, x⟩
  cases s <;> simp only [Agree, bitOf, bvOf, vE, BVExpr.eval_var] at ha ⊢ <;> (try rw [h]) <;> (try exact ha)

theorem bvOf_of_get {A : BVExpr.Assignment} {n w : Nat} {x : BitVec w} (h : A.get n = ⟨x⟩) : bvOf A n w = x := by
  simp only [bvOf, vE, BVExpr.eval_var]
  rw [h]; exact BitVec.setWidth_eq x

/-- An assignment that agrees with I on the nodes and holds given values
at the T variables above them (`keyBound S + 1 + r`). -/
theorem agreeAll_ext (S : Store) (I : Interp) (T : Nat) (ext : Nat → BVExpr.PackedBitVec) :
    ∃ enc A, AgreeAll S I enc A ∧ ∀ r, r < T → A.get (keyBound S + 1 + r) = ext r := by
  obtain ⟨enc, A0, h0⟩ := agreeAll_exists S I
  let f : Fin (keyBound S + 1 + T) → BVExpr.PackedBitVec := fun i =>
    if i.1 < keyBound S + 1 then A0.get i.1 else ext (i.1 - (keyBound S + 1))
  refine ⟨enc, Lean.RArray.ofFn f (by omega), ⟨fun n t ht => ?_, h0.2⟩, fun r hr => ?_⟩
  · have hn : n < keyBound S + 1 := by
      simp only [Store.term?, Option.map_eq_some_iff] at ht
      obtain ⟨e, he, -⟩ := ht
      have := lt_keyBound he; omega
    refine agree_congr ?_ (h0.1 n t ht)
    have := Lean.RArray.get_ofFn f (by omega) ⟨n, by omega⟩
    simp only at this
    rw [BVExpr.Assignment.get, this]
    simp [f, hn, BVExpr.Assignment.get]
  · have := Lean.RArray.get_ofFn f (by omega) ⟨keyBound S + 1 + r, by omega⟩
    simp only at this
    rw [BVExpr.Assignment.get, this]
    simp only [f]
    rw [if_neg (by omega)]
    congr 1; omega

/-! ## Evaluation of the expressions -/

section
variable (A : BVExpr.Assignment)

@[simp] theorem eval_bE (n : Nat) : (bE n).eval A = bitOf A n := rfl
@[simp] theorem eval_vE (w n : Nat) : (vE w n).eval A = bvOf A n w := rfl
@[simp] theorem eval_eqE {w : Nat} (x y : BVExpr w) : (eqE x y).eval A = (x.eval A == y.eval A) := rfl
@[simp] theorem eval_ultE {w : Nat} (x y : BVExpr w) : (ultE x y).eval A = (x.eval A).ult (y.eval A) := rfl
@[simp] theorem eval_msbE {w : Nat} (x : BVExpr w) : (msbE x).eval A = (x.eval A).msb := by
  simp [msbE, BitVec.msb_eq_getLsbD_last]
@[simp] theorem eval_negE {w : Nat} (x : BVExpr w) : (negE x).eval A = -(x.eval A) := by
  simp [negE, BitVec.neg_eq_not_add]
@[simp] theorem eval_notE {w : Nat} (x : BVExpr w) : (notE x).eval A = ~~~(x.eval A) := rfl
@[simp] theorem eval_negIf {w : Nat} (b : Bool) (x : BVExpr w) :
    (negIf b x).eval A = if b then -(x.eval A) else x.eval A := by
  cases b <;> simp [negIf]
@[simp] theorem eval_andE (x y : LE) : (andE x y).eval A = (x.eval A && y.eval A) := rfl
@[simp] theorem eval_iffE (x y : LE) : (iffE x y).eval A = (x.eval A == y.eval A) := rfl
@[simp] theorem eval_sltE {w : Nat} (x y : BVExpr w) : (sltE x y).eval A = (x.eval A).slt (y.eval A) := by
  simp [sltE, BitVec.slt_eq_ult, Gate.eval]

theorem eval_foldG (g : Gate) (l : List LE) :
    (foldG g l).eval A = fold1 g.eval false (l.map (·.eval A)) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [foldG, fold1, List.map_cons]
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]; rfl

theorem eval_foldV {w : Nat} (op : BVBinOp) (l : List (BVExpr w)) :
    (foldV op l).eval A = fold1 op.eval 0 (l.map (·.eval A)) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [foldV, fold1, List.map_cons]
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]; rfl

theorem eval_conjE (l : List LE) : (conjE l).eval A = true ↔ ∀ c ∈ l, c.eval A = true := by
  unfold conjE
  suffices ∀ acc : LE, (l.foldl andE acc).eval A = true ↔ acc.eval A = true ∧ ∀ c ∈ l, c.eval A = true by
    rw [this]; simp
  induction l with
  | nil => simp
  | cons c l ih => intro acc; rw [List.foldl_cons, ih]; simp [and_assoc]

theorem eval_getD {w : Nat} (l : List (BVExpr w)) (i : Nat) :
    ((l[i]?).getD (.const 0)).eval A = ((l.map (·.eval A))[i]?).getD 0 := by
  rw [List.getElem?_map]
  cases l[i]? <;> rfl

/-- The value of a concatenation (as a sigma: width and value). -/
def catV (A : BVExpr.Assignment) (c : Σ n, BVExpr n) : Σ n, BitVec n := ⟨c.1, c.2.eval A⟩

theorem eval_catE (l : List (Σ n, BVExpr n)) : catV A (catE l) = concatAll (l.map (catV A)) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [catE, concatAll, List.map_cons]
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]; rfl
end

/-! ## Agreement on arguments -/

section
variable {U : Type} [Inhabited U] (A : BVExpr.Assignment) {K : Nat} {enc : U → BitVec K}

theorem agree_bool {k : Nat} {v : Arg U} (h : Agree enc A k v) (hs : v.1 = .bool) : bitOf A k = v.bool := by
  rcases v with ⟨s, x⟩
  simp only at hs; subst hs
  exact h

theorem agree_bv {k w : Nat} {v : Arg U} (h : Agree enc A k v) (hs : v.1 = .bv w) : bvOf A k w = Arg.bv w v := by
  rcases v with ⟨s, x⟩
  simp only at hs; subst hs
  simp only [Arg.bv, Arg.as, ↓reduceDIte]
  exact h

/-- `ax` reads the value v of an argument node n of sort bv w or bool. -/
def AxOk (ax : Ax) (n : Nat) (v : Arg U) : Prop :=
  (∀ w, v.1 = .bv w → (ax.bv n w).eval A = Arg.bv w v) ∧ (v.1 = .bool → (ax.b n).eval A = v.bool)

/-- An argument as a constraint reads it: its variable holds its value
(sort `other`), and `ax` reads its value (sorts bool, bv w). -/
def ArgOk (enc : U → BitVec K) (ax : Ax) (n : Nat) (v : Arg U) : Prop := Agree enc A n v ∧ AxOk A ax n v

/-- The variables read every value. -/
theorem axOk_vars {k : Nat} {v : Arg U} (h : Agree enc A k v) : AxOk A Ax.vars k v :=
  ⟨fun _ hs => agree_bv A h hs, fun hs => agree_bool A h hs⟩

theorem argOk_bool {ax : Ax} {k : Nat} {v : Arg U} (h : ArgOk A enc ax k v) (hs : v.1 = .bool) :
    (ax.b k).eval A = v.bool := h.2.2 hs

theorem argOk_bv {ax : Ax} {k w : Nat} {v : Arg U} (h : ArgOk A enc ax k v) (hs : v.1 = .bv w) :
    (ax.bv k w).eval A = Arg.bv w v := h.2.1 w hs

theorem map_bool {ax : Ax} {ks : List (Nat × Srt)} {vs : List (Arg U)} (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs)
    (hs : ∀ v ∈ vs, v.1 = .bool) : (ks.map fun k => ax.b k.1).map (·.eval A) = vs.map Arg.bool := by
  induction hag with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨argOk_bool A h (hs _ (by simp)), ih fun v hv => hs v (by simp [hv])⟩

theorem map_bv {ax : Ax} {w : Nat} {ks : List (Nat × Srt)} {vs : List (Arg U)}
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs)
    (hs : ∀ v ∈ vs, v.1 = .bv w) : (ks.map fun k => ax.bv k.1 w).map (·.eval A) = vs.map (Arg.bv w) := by
  induction hag with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨argOk_bv A h (hs _ (by simp)), ih fun v hv => hs v (by simp [hv])⟩
end


/-! ## Boolean nodes -/

section
variable {U : Type} [Inhabited U] [DecidableEq U] (A : BVExpr.Assignment) {K : Nat} {enc : U → BitVec K}
  (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)

/-- Two arguments of sort `other` with one code are one value (the
encoding is injective on the values at hand). -/
def InjOn (enc : U → BitVec K) (vc vd : Arg U) : Prop :=
  vc.1 = .other → vd.1 = .other → enc (oval vc) = enc (oval vd) → vc = vd

theorem eqVal_ok {ax : Ax} {c d : Nat × Srt} {vc vd : Arg U} (hc : ArgOk A enc ax c.1 vc)
    (hd : ArgOk A enc ax d.1 vd)
    (hsc : c.2 = vc.1) (hsd : d.2 = vd.1) (hinj : InjOn enc vc vd) {E : LE} (hE : eqVal K ax c d = some E) :
    E.eval A = vc.beq vd := by
  rcases c with ⟨c, sc⟩; rcases d with ⟨d, sd⟩
  rcases vc with ⟨tc, xc⟩; rcases vd with ⟨td, xd⟩
  simp only at hsc hsd hc hd; subst hsc; subst hsd
  cases sc <;> cases sd <;> simp [eqVal] at hE
  · subst hE
    have h1 := argOk_bool A hc rfl
    have h2 := argOk_bool A hd rfl
    simp only [eval_iffE, Arg.beq, ↓reduceDIte]
    rw [h1, h2]; cases xc <;> cases xd <;> rfl
  · next w w' =>
    obtain ⟨rfl, rfl⟩ := hE
    have h1 := argOk_bv A hc rfl
    have h2 := argOk_bv A hd rfl
    have ex : Arg.bv w (⟨.bv w, xc⟩ : Arg U) = xc := by simp [Arg.bv, Arg.as]; rfl
    have ey : Arg.bv w (⟨.bv w, xd⟩ : Arg U) = xd := by simp [Arg.bv, Arg.as]; rfl
    simp only [eval_eqE, Arg.beq, ↓reduceDIte]
    rw [h1, h2, ex, ey]
    exact (Bool.beq_eq_decide_eq (α := BitVec w) xc xd).trans (by congr 1)
  · subst hE
    have hc := hc.1
    have hd := hd.1
    simp only [eval_eqE, eval_vE, Arg.beq, ↓reduceDIte]
    rw [hc, hd]
    change (enc xc == enc xd) = decide (xc = xd)
    by_cases h : xc = xd
    · subst h; simp
    · have h' : enc xc ≠ enc xd := fun h' => h (by
        have := hinj rfl rfl (by simpa [oval, Arg.as] using h')
        simpa using this)
      simp [h, h']

omit [DecidableEq U] in
theorem cmpVal_ok {ax : Ax} (o : Op) {c d : Nat × Srt} {vc vd : Arg U} (hc : ArgOk A enc ax c.1 vc)
    (hd : ArgOk A enc ax d.1 vd)
    (hsc : c.2 = vc.1) (hsd : d.2 = vd.1) {E : LE} (hE : cmpVal ax o c d = some E) :
    E.eval A = cmpOp o [vc, vd] := by
  rcases c with ⟨c, sc⟩; rcases d with ⟨d, sd⟩
  rcases vc with ⟨tc, xc⟩; rcases vd with ⟨td, xd⟩
  simp only at hsc hsd hc hd; subst hsc; subst hsd
  cases sc <;> cases sd <;> simp [cmpVal] at hE
  next w w' =>
  obtain ⟨rfl, hE⟩ := hE
  have ex : Arg.bv w (⟨.bv w, xc⟩ : Arg U) = xc := by simp [Arg.bv, Arg.as]; rfl
  have ey : Arg.bv w (⟨.bv w, xd⟩ : Arg U) = xd := by simp [Arg.bv, Arg.as]; rfl
  have hc := argOk_bv A hc rfl
  have hd := argOk_bv A hd rfl
  rw [ex] at hc; rw [ey] at hd
  change BitVec w at xc xd
  cases o <;> simp at hE <;> subst hE <;> simp [cmpOp, Srt.width, ex, ey, hc, hd] <;>
    first | (rw [BitVec.ule_eq_not_ult]; simp) | (rw [BitVec.sle_eq_not_slt]; simp)

theorem allBool_of {vs : List (Arg U)} (h : (vs.map (·.1)).all (· == .bool) = true) :
    ∀ v ∈ vs, v.1 = .bool := by
  intro v hv
  have := List.all_eq_true.mp h v.1 (List.mem_map_of_mem hv)
  simpa using this

omit [DecidableEq U] in
theorem ptrOp_index (p : PtrOp) (hp : p = .index ∨ p = .indexNusw ∨ p = .indexNuw) (ints : List Int) (w : Nat)
    (b : Arg U) (rest : List (Arg U)) :
    Sem.ptrOp p ints (.bv w) (b :: rest) = b.bv w + Sem.ptrSum w rest (ints.take (ints.length - 2)) +
      BitVec.ofInt w (ints.drop (ints.length - 2)).sum := by
  rcases hp with rfl | rfl | rfl <;> rfl
omit [DecidableEq U] in
theorem ptrOp_offset (ints : List Int) (w : Nat) (as : List (Arg U)) :
    Sem.ptrOp .offset ints (.bv w) as = Sem.ptrSum w as (ints.take (ints.length - 2)) +
      BitVec.ofInt w (ints.drop (ints.length - 2)).sum := rfl
omit [DecidableEq U] in
theorem ptrOp_diff (ints : List Int) (w : Nat) (x y : Arg U) :
    Sem.ptrOp .diff ints (.bv w) [x, y] = x.bv w - y.bv w := rfl
omit [DecidableEq U] in
theorem ptrOp_marker (p : PtrOp) (hp : p = .addr ∨ p = .toInt ∨ p = .fromInt ∨ p = .toBits ∨ p = .fromBits)
    (ints : List Int) (w : Nat) (x : Arg U) : Sem.ptrOp p ints (.bv w) [x] = x.bv w := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
omit [DecidableEq U] in
theorem ptrOp_eq (ints : List Int) (x y : Arg U) :
    Sem.ptrOp .eq ints .bool [x, y] = decide (x.bv x.1.width = y.bv x.1.width) := rfl
omit [DecidableEq U] in
theorem ptrOp_overlap (n m : Int) (x a y b : Arg U) : Sem.ptrOp .overlap [n, m] .bool [x, a, y, b] =
    (if n = 1 ∧ m = 1 then decide (x.bv x.1.width = y.bv x.1.width)
      else if n ≥ 2 ^ x.1.width ∨ m ≥ 2 ^ x.1.width then true
      else decide (((y.bv x.1.width - x.bv x.1.width).toNat : Int) < n) ||
        decide (((x.bv x.1.width - y.bv x.1.width).toNat : Int) < m)) := rfl

theorem eval_mulConstE {w : Nat} (x : BVExpr w) (s : Int) :
    (mulConstE x s).eval A = x.eval A * BitVec.ofInt w s := by
  unfold mulConstE
  split
  · simp only [eval_negE, BVExpr.eval_bin, BVExpr.eval_const, BitVec.ofInt_neg]
    show -(x.eval A * -BitVec.ofInt w s) = _
    rw [BitVec.mul_neg, BitVec.neg_neg]
  · rfl

omit [DecidableEq U] in
/-- `ptrSumE` reads `Sem.ptrSum` (the arguments in pairs (bv w, other)). -/
theorem ptrSumE_eval {ax : Ax} {w : Nat} : ∀ (ss : List Int) (ks : List (Nat × Srt)) (vs : List (Arg U)) (T : List Srt),
    All2 (fun k v => ArgOk A enc ax k.1 v) ks vs →
    vs.map (·.1) = (List.replicate ss.length [Srt.bv w, .other]).flatten ++ T →
    (ptrSumE ax w ks ss).eval A = Sem.ptrSum w vs ss
  | [], ks, vs, _, _, _ => by
    rcases ks with _ | ⟨_, _ | _⟩ <;> rcases vs with _ | ⟨_, _ | _⟩ <;> simp [ptrSumE, Sem.ptrSum]
  | s :: ss, ks, vs, T, hag, hs => by
    rcases vs with _ | ⟨v1, _ | ⟨v2, vs⟩⟩ <;> simp [List.replicate_succ] at hs
    cases hag with
    | cons h1 hag =>
    cases hag with
    | cons h2 hag =>
    simp only [ptrSumE, Sem.ptrSum, BVExpr.eval_bin, eval_mulConstE]
    rw [argOk_bv A h1 hs.1, ptrSumE_eval ss _ _ T hag hs.2.2]
    rfl

theorem take_len_sub {ints : List Int} (h : ints.length ≥ 2) :
    (ints.take (ints.length - 2)).length = ints.length - 2 := by rw [List.length_take]; omega

omit [DecidableEq U] in
theorem ptrBv_eq {ax : Ax} (n w : Nat) (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : ptrOk p ints (.bv w) (vs.map (·.1)) = true)
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) {C : LE} (hC : ptrBvDef ax n w p ints ks = some C) :
    C.eval A = (bvOf A n w == Sem.ptrOp p ints (.bv w) vs) := by
  cases p <;> simp only [ptrOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  case index | indexNusw | indexNuw =>
    obtain ⟨h2, hs⟩ := hok
    cases hag with
    | nil => simp at hs
    | @cons k v ks' vs' hb hrest =>
      simp only [List.map_cons, List.cons.injEq] at hs
      simp only [ptrBvDef, Option.some.injEq] at hC; subst hC
      simp only [eval_eqE, eval_vE, BVExpr.eval_bin, BVExpr.eval_const]
      rw [argOk_bv A hb hs.1, ptrSumE_eval A _ _ _ [Srt.other, Srt.other] hrest (by rw [hs.2, ptrIdxSorts, take_len_sub h2]),
        ptrOp_index _ (by simp) ints w v vs']
      rfl
  case offset =>
    obtain ⟨h2, hs⟩ := hok
    simp only [ptrBvDef, Option.some.injEq] at hC; subst hC
    simp only [eval_eqE, eval_vE, BVExpr.eval_bin, BVExpr.eval_const]
    rw [ptrSumE_eval A _ _ _ [Srt.other, Srt.other] hag (by rw [hs, ptrIdxSorts, take_len_sub (by omega)]),
      ptrOp_offset]
    rfl
  case diff =>
    obtain ⟨-, hs⟩ := hok
    rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hs
    rcases hag with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩
    simp only [ptrBvDef, Option.some.injEq] at hC; subst hC
    simp only [eval_eqE, eval_vE, BVExpr.eval_bin, eval_negE]
    rw [argOk_bv A hx hs.1, argOk_bv A hy hs.2, ptrOp_diff, BitVec.sub_eq_add_neg]
    rfl
  case addr | toInt | fromInt | toBits | fromBits =>
    obtain ⟨-, hs⟩ := hok
    rcases vs with _ | ⟨x, _ | _⟩ <;> simp at hs
    rcases hag with _ | ⟨hx, _ | _⟩
    simp only [ptrBvDef, Option.some.injEq] at hC; subst hC
    simp only [eval_eqE, eval_vE]
    rw [argOk_bv A hx hs, ptrOp_marker _ (by simp)]
  all_goals simp only [reduceCtorEq, false_and] at hok

omit [DecidableEq U] in
/-- A pointer operator's expression (`ptrBvExpr`) over arguments read
with their values has the operator's value. -/
theorem ptrBvExpr_eval {ax : Ax} (w : Nat) (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : ptrOk p ints (.bv w) (vs.map (·.1)) = true)
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) {e : BVExpr w} (he : ptrBvExpr ax w p ints ks = some e) :
    e.eval A = Sem.ptrOp p ints (.bv w) vs := by
  cases p <;> simp only [ptrOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  case index | indexNusw | indexNuw =>
    obtain ⟨h2, hs⟩ := hok
    cases hag with
    | nil => simp at hs
    | @cons k v ks' vs' hb hrest =>
      simp only [List.map_cons, List.cons.injEq] at hs
      simp only [ptrBvExpr, Option.some.injEq] at he; subst he
      simp only [BVExpr.eval_bin, BVExpr.eval_const]
      rw [argOk_bv A hb hs.1, ptrSumE_eval A _ _ _ [Srt.other, Srt.other] hrest (by rw [hs.2, ptrIdxSorts, take_len_sub h2]),
        ptrOp_index _ (by simp) ints w v vs']
      rfl
  case offset =>
    obtain ⟨h2, hs⟩ := hok
    simp only [ptrBvExpr, Option.some.injEq] at he; subst he
    simp only [BVExpr.eval_bin, BVExpr.eval_const]
    rw [ptrSumE_eval A _ _ _ [Srt.other, Srt.other] hag (by rw [hs, ptrIdxSorts, take_len_sub (by omega)]),
      ptrOp_offset]
    rfl
  case diff =>
    obtain ⟨-, hs⟩ := hok
    rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hs
    rcases hag with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩
    simp only [ptrBvExpr, Option.some.injEq] at he; subst he
    simp only [BVExpr.eval_bin, eval_negE]
    rw [argOk_bv A hx hs.1, argOk_bv A hy hs.2, ptrOp_diff, BitVec.sub_eq_add_neg]
    rfl
  case addr | toInt | fromInt | toBits | fromBits =>
    obtain ⟨-, hs⟩ := hok
    rcases vs with _ | ⟨x, _ | _⟩ <;> simp at hs
    rcases hag with _ | ⟨hx, _ | _⟩
    simp only [ptrBvExpr, Option.some.injEq] at he; subst he
    rw [argOk_bv A hx hs, ptrOp_marker _ (by simp)]
  all_goals simp only [reduceCtorEq, false_and] at hok

omit [DecidableEq U] in
theorem ptrBool_ok {ax : Ax} (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : ptrOk p ints .bool (vs.map (·.1)) = true) (hsrt : ks.map (·.2) = vs.map (·.1))
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) {E : LE} (hE : ptrBoolDef ax p ints ks = some E) :
    E.eval A = (Sem.ptrOp p ints .bool vs : Bool) := by
  cases p
  case eq =>
    rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [ptrOk, List.map] at hok <;> try simp at hok
    generalize hsx : x.1 = sx at hok
    generalize hsy : y.1 = sy at hok
    cases sx <;> cases sy <;> simp at hok
    next v v' =>
    obtain ⟨-, rfl⟩ := hok
    rcases hag with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
    simp only [ptrBoolDef, Option.some.injEq] at hE; subst hE
    rw [hsrt.1, hsx]
    simp only [eval_eqE, Srt.width]
    rw [argOk_bv A hx hsx, argOk_bv A hy hsy]
    rw [ptrOp_eq, hsx]; simp only [Srt.width]; exact Bool.beq_eq_decide_eq _ _
  case overlap =>
    rcases vs with _ | ⟨x, _ | ⟨a, _ | ⟨y, _ | ⟨b, _ | _⟩⟩⟩⟩ <;> simp only [ptrOk, List.map] at hok <;> try simp at hok
    rcases ints with _ | ⟨n, _ | ⟨m, _ | _⟩⟩ <;> try simp at hok
    generalize hsx : x.1 = sx at hok
    generalize hsy : y.1 = sy at hok
    generalize hsa : a.1 = sa at hok
    generalize hsb : b.1 = sb at hok
    cases sx <;> cases sy <;> cases sa <;> cases sb <;> simp at hok
    next v v' =>
    obtain ⟨⟨rfl, hn⟩, hm⟩ := hok
    rcases ks with _ | ⟨kx, _ | ⟨ka, _ | ⟨ky, _ | ⟨kb, _ | _⟩⟩⟩⟩ <;> try simp at hsrt
    rcases hag with _ | ⟨hx, _ | ⟨-, _ | ⟨hy, _ | ⟨-, _ | _⟩⟩⟩⟩
    have hk : kx.2 = .bv v := hsrt.1.trans hsx
    rcases kx with ⟨cx, sx'⟩
    simp only at hk; subst hk
    simp only [ptrBoolDef, Srt.width] at hE
    have ex := argOk_bv A hx hsx
    have ey := argOk_bv A hy hsy
    rcases x with ⟨sx, xv⟩
    simp only at hsx; subst hsx
    rw [ptrOp_overlap]
    simp only [Srt.width]
    by_cases h1 : n = 1 ∧ m = 1
    · simp only [h1, and_self, ↓reduceIte, Option.some.injEq] at hE ⊢; subst hE
      simp only [eval_eqE, ex, ey]
      exact Bool.beq_eq_decide_eq _ _
    by_cases h2 : n ≥ 2 ^ v ∨ m ≥ 2 ^ v
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hE ⊢; subst hE; rfl
    simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hE ⊢; subst hE
    simp only [BVLogicalExpr.eval_gate, eval_ultE, BVExpr.eval_bin, eval_negE, BVExpr.eval_const, ex, ey,
      Gate.eval, BitVec.ult]
    have hp : ((2 ^ v : Nat) : Int) = (2 : Int) ^ v := by push_cast; rfl
    have hn' : (BitVec.ofInt v n).toNat = n.toNat := by
      rw [BitVec.toNat_ofInt]; congr 1; apply Int.emod_eq_of_lt <;> omega
    have hm' : (BitVec.ofInt v m).toNat = m.toNat := by
      rw [BitVec.toNat_ofInt]; congr 1; apply Int.emod_eq_of_lt <;> omega
    rw [hn', hm']
    have e1 : ∀ a b : BitVec v, BVBinOp.add.eval a (-b) = a - b := fun a b => by
      rw [BitVec.sub_eq_add_neg]; rfl
    simp only [e1]
    congr 1 <;> exact decide_eq_decide.mpr Int.lt_toNat
  all_goals simp [ptrOk] at hok

theorem boolDef_ok {ax : Ax} (o : Op) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : opOk o .bool (vs.map (·.1)) = true) (hsrt : ks.map (·.2) = vs.map (·.1))
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) (hinj : ∀ v ∈ vs, ∀ u ∈ vs, InjOn enc v u)
    {E : LE} (hE : boolDef K ax o ks = some E) :
    E.eval A = (Sem.evalOp atom fn o .bool vs : Bool) := by
  have hall : (∀ v ∈ vs, v.1 = .bool) → (ks.map fun k => ax.b k.1).map (·.eval A) = vs.map Arg.bool :=
    map_bool A hag
  by_cases hp : ∃ p ints, o = .ptr p ints
  · obtain ⟨p, ints, rfl⟩ := hp
    exact ptrBool_ok A p ints ks vs (by simp only [opOk, Bool.and_eq_true] at hok; exact hok.2) hsrt hag (by simpa [boolDef] using hE)
  cases hag with
  | nil => cases o <;> simp [boolDef] at hE <;> (try exact absurd ⟨_, _, rfl⟩ hp) <;> subst hE <;> rfl
  | @cons k v ks' vs' hkv hrest =>
    simp only [List.map_cons, List.cons.injEq] at hsrt
    obtain ⟨hs1, hsrt⟩ := hsrt
    cases o
    all_goals first
      | (simp [boolDef] at hE; done)
      | skip
    case ptr => exact absurd ⟨_, _, rfl⟩ hp
    case and | or | xor =>
      simp only [boolDef, Option.some.injEq] at hE; subst hE
      have hb : ∀ x ∈ v :: vs', x.1 = .bool := by
        apply allBool_of
        simp only [opOk, Bool.and_eq_true] at hok
        exact hok.2.2
      rw [eval_foldG, hall hb]; rfl
    case not =>
      cases hrest with
      | nil =>
        simp only [boolDef, Option.some.injEq] at hE; subst hE
        have hb : v.1 = .bool := by simp [opOk] at hok; exact hok.2
        simp [Sem.evalOp, boolOp, argOk_bool A hkv hb]
      | cons => simp [boolDef] at hE
    case implies | iff =>
      rcases hrest with _ | ⟨hkv2, _ | ⟨_, _⟩⟩ <;> simp [boolDef] at hE
      subst hE
      rename_i v2
      have hb : v.1 = .bool ∧ v2.1 = .bool := by simp [opOk] at hok; exact hok.2
      simp [Sem.evalOp, boolOp, argOk_bool A hkv hb.1, argOk_bool A hkv2 hb.2, Gate.eval]
    case ite =>
      cases hrest with
      | nil => simp [boolDef] at hE
      | @cons k2 v2 _ _ hkv2 hrest2 =>
        cases hrest2 with
        | nil => simp [boolDef] at hE
        | @cons k3 v3 _ _ hkv3 hrest3 =>
          cases hrest3 with
          | cons => simp [boolDef] at hE
          | nil =>
            simp only [boolDef, Option.some.injEq] at hE; subst hE
            have hb : v.1 = .bool ∧ v2.1 = .bool ∧ v3.1 = .bool := by simp [opOk] at hok; exact ⟨hok.2.1.1, hok.2.1.2, hok.2.2⟩
            simp only [BVLogicalExpr.eval_ite, Sem.evalOp]
            rw [argOk_bool A hkv hb.1, argOk_bool A hkv2 hb.2.1, argOk_bool A hkv3 hb.2.2]
            cases Arg.bool v <;> rfl
    case eq | distinct =>
      rcases hrest with _ | ⟨hkv2, _ | ⟨_, _⟩⟩ <;> simp [boolDef] at hE
      · simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
        first
        | (rw [eqVal_ok A hkv hkv2 hs1 hsrt.1 (hinj _ (by simp) _ (by simp)) hE]; rfl)
        | (obtain ⟨E', hE', rfl⟩ := hE
           simp only [BVLogicalExpr.eval_not]
           rw [eqVal_ok A hkv hkv2 hs1 hsrt.1 (hinj _ (by simp) _ (by simp)) hE']; rfl)
    case bvult | bvule | bvugt | bvuge | bvslt | bvsle | bvsgt | bvsge =>
      rcases hrest with _ | ⟨hkv2, _ | ⟨_, _⟩⟩ <;> simp [boolDef] at hE
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
      rw [cmpVal_ok A _ hkv hkv2 hs1 hsrt.1 hE]; rfl

end

/-! ## Bit-vector nodes -/

theorem smtUDiv_eq {w : Nat} (x y : BitVec w) : x.smtUDiv y = if y = 0 then BitVec.allOnes w else x / y := rfl

theorem udivC_eval (A : BVExpr.Assignment) {w : Nat} (v : BVExpr w) (neg : Bool) (a d : BVExpr w) :
    (udivC v neg a d).eval A =
      (v.eval A == if neg then -((a.eval A).smtUDiv (d.eval A)) else (a.eval A).smtUDiv (d.eval A)) := by
  simp only [udivC, BVLogicalExpr.eval_ite, eval_eqE, eval_negIf, BVExpr.eval_const, BVExpr.eval_bin,
    BVBinOp.eval_udiv, smtUDiv_eq]
  by_cases h : d.eval A = 0#w <;> cases neg <;> simp [h]

theorem uremC_eval (A : BVExpr.Assignment) {w : Nat} (v : BVExpr w) (neg : Bool) (a d : BVExpr w) :
    (uremC v neg a d).eval A =
      (v.eval A == if neg then -((a.eval A).umod (d.eval A)) else (a.eval A).umod (d.eval A)) := by
  simp only [uremC, eval_eqE, eval_negIf, BVExpr.eval_bin, BVBinOp.eval_umod]; rfl

theorem signs_eval (A : BVExpr.Assignment) {w : Nat} (x y : BVExpr w) (ff ft tf tt : LE) :
    (signs x y ff ft tf tt).eval A =
      match (x.eval A).msb, (y.eval A).msb with
      | false, false => ff.eval A | false, true => ft.eval A
      | true, false => tf.eval A | true, true => tt.eval A := by
  simp only [signs, BVLogicalExpr.eval_ite, eval_msbE]
  cases (x.eval A).msb <;> cases (y.eval A).msb <;> rfl

theorem allBv_of {U : Type} {w : Nat} {vs : List (Arg U)} (h : allBv w (vs.map (·.1)) = true) :
    ∀ v ∈ vs, v.1 = .bv w := by
  intro v hv
  have := List.all_eq_true.mp h v.1 (List.mem_map_of_mem hv)
  simpa using this

section
variable {U : Type} [Inhabited U] [DecidableEq U] (A : BVExpr.Assignment) {K : Nat} {enc : U → BitVec K}
  (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)

/-- The ops of one width (every argument of sort bv w). -/
def oneWidth (o : Op) : Bool := match o with
  | .bvnot | .bvneg | .bvadd | .bvmul | .bvand | .bvor | .bvxor | .bvsub | .bvudiv | .bvurem
  | .bvsdiv | .bvsrem | .bvsmod | .bvshl | .bvlshr | .bvashr => true
  | _ => false

theorem oneWidth_args {o : Op} {w : Nat} {vs : List (Arg U)} (ho : oneWidth o = true)
    (hok : opOk o (.bv w) (vs.map (·.1)) = true) : ∀ v ∈ vs, v.1 = .bv w := by
  intro v hv
  have hm : v.1 ∈ vs.map (·.1) := List.mem_map_of_mem hv
  cases o <;> simp [oneWidth] at ho <;> simp only [opOk, Bool.and_eq_true] at hok
  all_goals first
    | exact allBv_of hok.2.2 v hv
    | (have h := hok.2
       simp only [beq_iff_eq] at h
       rw [h] at hm; simpa using hm)

theorem bvDef_one_eq {ax : Ax} (n w : Nat) (o : Op) (ho : oneWidth o = true) (ks : List (Nat × Srt))
    (vs : List (Arg U))
    (hok : opOk o (.bv w) (vs.map (·.1)) = true)
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs)
    {C : LE} (hC : bvDef ax n w o ks = some C) : C.eval A = (bvOf A n w == bvOp o w vs) := by
  have hxs := map_bv A hag (oneWidth_args ho hok)
  have hX := eval_getD A (ks.map fun k => ax.bv k.1 w) 0
  have hY := eval_getD A (ks.map fun k => ax.bv k.1 w) 1
  rw [hxs] at hX hY
  have hF : ∀ op : BVBinOp, (foldV op (ks.map fun k => ax.bv k.1 w)).eval A = fold1 op.eval 0 (vs.map (Arg.bv w)) := by
    intro op; rw [eval_foldV, hxs]
  unfold bvDef at hC
  simp only at hC
  generalize ((ks.map fun k => ax.bv k.1 w)[0]?).getD (.const 0) = x at hX hC
  generalize ((ks.map fun k => ax.bv k.1 w)[1]?).getD (.const 0) = y at hY hC
  unfold bvOp
  simp only
  generalize ((vs.map (Arg.bv w))[0]?).getD 0 = X at hX ⊢
  generalize ((vs.map (Arg.bv w))[1]?).getD 0 = Y at hY ⊢
  cases o <;> simp [oneWidth] at ho <;> simp only [Option.some.injEq] at hC <;> subst hC
  all_goals simp only [eval_eqE, eval_vE, eval_notE, eval_negE, BVExpr.eval_bin, BVExpr.eval_shiftLeft,
    BVExpr.eval_shiftRight, BVExpr.eval_arithShiftRight, hF, hX, hY, udivC_eval, uremC_eval, signs_eval]
  all_goals try rfl
  case bvsub => rw [BitVec.sub_eq_add_neg]; rfl
  case bvsdiv =>
    unfold BitVec.smtSDiv
    cases X.msb <;> cases Y.msb <;> simp [BitVec.neg_eq]
  case bvsrem =>
    unfold BitVec.srem
    cases X.msb <;> cases Y.msb <;> simp [BitVec.neg_eq, BitVec.umod_eq]
  case bvsmod =>
    try simp only [hX, hY]
    unfold BitVec.smod
    cases X.msb <;> cases Y.msb <;> simp [BitVec.neg_eq, BitVec.umod_eq] <;>
      split <;> simp_all [BitVec.sub_eq_add_neg, BitVec.add_eq, BitVec.zero_eq, BitVec.sub_eq]

theorem bvDef_one {ax : Ax} (n w : Nat) (o : Op) (ho : oneWidth o = true) (ks : List (Nat × Srt))
    (vs : List (Arg U))
    (hok : opOk o (.bv w) (vs.map (·.1)) = true)
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs)
    (hn : bvOf A n w = bvOp o w vs) {C : LE} (hC : bvDef ax n w o ks = some C) : C.eval A = true := by
  rw [bvDef_one_eq A n w o ho ks vs hok hag hC, hn]; exact beq_self_eq_true _

end

theorem cast_getLsbD {w l r : Nat} (h : w = l + r) (x : BitVec (l + r)) (i : Nat) :
    (h ▸ x : BitVec w).getLsbD i = x.getLsbD i := by subst h; rfl

theorem signExtend_eq (w u : Nat) (x : BitVec u) (h : w = (w - u) + u) :
    x.signExtend w = (h ▸ ((if x.msb then BitVec.allOnes (w - u) else 0#(w - u)) ++ x) : BitVec w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [cast_getLsbD h]
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases hiu : i < u
  · simp [hiu]
  · simp only [hiu, ↓reduceIte]
    cases x.msb <;> simp <;> omega

theorem eval_append' (A : BVExpr.Assignment) {w l r : Nat} (a : BVExpr l) (b : BVExpr r) (h : w = l + r) :
    (BVExpr.append a b h).eval A = (h ▸ (a.eval A ++ b.eval A) : BitVec w) := rfl

theorem cast_eval (A : BVExpr.Assignment) {w : Nat} (c : Σ n, BVExpr n) (h : c.1 = w) :
    (h ▸ c.2 : BVExpr w).eval A = castBv w (catV A c).2 := by
  rcases c with ⟨m, e⟩
  simp only at h; subst h
  simp [castBv, catV]

theorem catV_mk (A : BVExpr.Assignment) {U : Type} [Inhabited U] {K : Nat} {enc : U → BitVec K} {ax : Ax}
    {k : Nat × Srt} {v : Arg U}
    (h : ArgOk A enc ax k.1 v) (hs : k.2 = v.1) (hb : ∃ u, v.1 = .bv u) :
    catV A ⟨k.2.width, ax.bv k.1 k.2.width⟩ = ⟨v.1.width, Arg.bv v.1.width v⟩ := by
  obtain ⟨u, hu⟩ := hb
  rw [hs, hu]
  simp only [catV, Srt.width]
  rw [argOk_bv A h hu]

section
variable {U : Type} [Inhabited U] [DecidableEq U] (A : BVExpr.Assignment) {K : Nat} {enc : U → BitVec K}
  (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)

theorem map_cat {ax : Ax} {ks : List (Nat × Srt)} {vs : List (Arg U)}
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs)
    (hsrt : ks.map (·.2) = vs.map (·.1)) (hb : ∀ v ∈ vs, ∃ u, v.1 = .bv u) :
    (ks.map fun k => (⟨k.2.width, ax.bv k.1 k.2.width⟩ : Σ n, BVExpr n)).map (catV A) = bvsOf vs := by
  induction hag with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, List.cons.injEq] at hsrt ⊢
    simp only [bvsOf, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨catV_mk A h hsrt.1 (hb _ (by simp)), ih hsrt.2 fun v hv => hb v (by simp [hv])⟩

theorem bvDef_eq {ax : Ax} (n w : Nat) (o : Op) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : opOk o (.bv w) (vs.map (·.1)) = true) (hsrt : ks.map (·.2) = vs.map (·.1))
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) {C : LE} (hC : bvDef ax n w o ks = some C) :
    C.eval A = (bvOf A n w == (Sem.evalOp atom fn o (.bv w) vs : BitVec w)) := by
  by_cases ho : oneWidth o = true
  · rw [bvDef_one_eq A n w o ho ks vs hok hag hC]
    cases o <;> simp [oneWidth] at ho <;> rfl
  cases o <;> simp [oneWidth] at ho
  case num k =>
    simp only [bvDef, Option.some.injEq] at hC; subst hC
    simp only [eval_eqE, eval_vE, BVExpr.eval_const]; simp [Sem.evalOp, bvOp]
  case concat =>
    simp only [bvDef] at hC
    split at hC
    · next h =>
      simp only [Option.some.injEq] at hC; subst hC
      have hb : ∀ v ∈ vs, ∃ u, v.1 = .bv u := by
        intro v hv
        simp only [opOk, Bool.and_eq_true, List.all_eq_true] at hok
        have := hok.2.1.2 v.1 (List.mem_map_of_mem hv)
        revert this; cases v.1 <;> simp
      simp only [eval_eqE, eval_vE, cast_eval]
      rw [eval_catE, map_cat A hag hsrt hb]
      simp [Sem.evalOp, bvOp]
    · simp at hC
  case extract hi lo =>
    simp only [bvDef] at hC
    cases hag with
    | nil => simp at hC
    | @cons k v ks' vs' hkv hrest =>
      cases hrest with
      | cons => simp at hC
      | nil =>
        rcases k with ⟨c, _ | u | _⟩ <;> simp at hC
        obtain ⟨hw, rfl⟩ := hC
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
        simp only [eval_eqE, eval_vE, BVExpr.eval_extract, Sem.evalOp, bvOp]
        rw [← hsrt.1, argOk_bv A hkv hsrt.1.symm]; simp [Srt.width, hw]
  case zero_extend =>
    simp only [bvDef] at hC
    cases hag with
    | nil => simp at hC
    | @cons k v ks' vs' hkv hrest =>
      cases hrest with
      | cons => simp at hC
      | nil =>
        rcases k with ⟨c, _ | u | _⟩ <;> simp at hC
        obtain ⟨hw, rfl⟩ := hC
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
        simp only [eval_eqE, eval_vE, BVExpr.eval_extract, Sem.evalOp, bvOp]
        rw [← hsrt.1, argOk_bv A hkv hsrt.1.symm]
        simp only [Srt.width]
        congr 1
        apply BitVec.eq_of_toNat_eq; simp
  case sign_extend =>
    simp only [bvDef] at hC
    cases hag with
    | nil => simp at hC
    | @cons k v ks' vs' hkv hrest =>
      cases hrest with
      | cons => simp at hC
      | nil =>
        rcases k with ⟨c, _ | u | _⟩ <;> simp at hC
        obtain ⟨hw, rfl⟩ := hC
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
        have hx := argOk_bv A hkv hsrt.1.symm
        have hval : (Sem.evalOp atom fn .sign_extend (.bv w) [v] : BitVec w) = (Arg.bv u v).signExtend w := by
          rcases v with ⟨sv, xv⟩
          have : sv = .bv u := hsrt.1.symm
          subst this; rfl
        simp only [BVLogicalExpr.eval_ite, eval_msbE, eval_eqE, eval_vE, eval_append', BVExpr.eval_const,
          hval, hx]
        rw [signExtend_eq w u _ hw]
        cases (Arg.bv u v).msb <;> simp
  case ite =>
    simp only [bvDef] at hC
    cases hag with
    | nil => simp at hC
    | @cons k v ks' vs' hkv hrest =>
    cases hrest with
    | nil => simp at hC
    | @cons k2 v2 _ _ hkv2 hrest2 =>
    cases hrest2 with
    | nil => simp at hC
    | @cons k3 v3 _ _ hkv3 hrest3 =>
    cases hrest3 with
    | cons => simp at hC
    | nil =>
      rcases k with ⟨c, _ | _ | _⟩ <;> simp at hC
      subst hC
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
      have hb : v.1 = .bool ∧ v2.1 = .bv w ∧ v3.1 = .bv w := by
        simp [opOk] at hok; exact ⟨hok.2.1.1, hok.2.1.2, hok.2.2⟩
      simp only [BVLogicalExpr.eval_ite, eval_eqE, eval_vE, Sem.evalOp]
      rw [argOk_bool A hkv hb.1, argOk_bv A hkv2 hb.2.1, argOk_bv A hkv3 hb.2.2]
      cases Arg.bool v <;> rfl
  case ptr p ints =>
    simp only [bvDef] at hC
    exact ptrBv_eq A n w p ints ks vs (by simp only [opOk, Bool.and_eq_true] at hok; exact hok.2) hag hC
  all_goals simp [bvDef] at hC

theorem bvDef_ok {ax : Ax} (n w : Nat) (o : Op) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : opOk o (.bv w) (vs.map (·.1)) = true) (hsrt : ks.map (·.2) = vs.map (·.1))
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs)
    (hn : bvOf A n w = Sem.evalOp atom fn o (.bv w) vs) {C : LE} (hC : bvDef ax n w o ks = some C) :
    C.eval A = true := by
  rw [bvDef_eq A atom fn n w o ks vs hok hsrt hag hC, hn]; exact beq_self_eq_true _

theorem getLsbD_cast' {a b : Nat} (h : a = b) (x : BitVec b) (i : Nat) :
    (h ▸ x : BitVec a).getLsbD i = x.getLsbD i := by subst h; rfl

theorem eval_maskE (A : BVExpr.Assignment) (w : Nat) (c : BVExpr 1) :
    (maskE w c).eval A = if (c.eval A).getLsbD 0 then BitVec.allOnes w else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold maskE
  rw [BVExpr.eval.eq_def]
  simp only
  rw [getLsbD_cast' (by omega)]
  simp only [BitVec.getLsbD_replicate, Nat.mod_one, Nat.one_mul, hi, decide_true, Bool.true_and]
  split <;> simp_all

theorem ite_bits {w : Nat} (b : Bool) (x y : BitVec w) :
    (x &&& (if b then BitVec.allOnes w else 0)) ||| (y &&& ~~~(if b then BitVec.allOnes w else 0)) =
      (if b then x else y) := by
  cases b <;> simp

/-- An expression of a node (`bvExpr`) over arguments read with their
values has the node's value. -/
theorem bvExpr_eval {ax : Ax} (w : Nat) (o : Op) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : opOk o (.bv w) (vs.map (·.1)) = true) (hsrt : ks.map (·.2) = vs.map (·.1))
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) {e : BVExpr w} (he : bvExpr ax w o ks = some e) :
    e.eval A = (Sem.evalOp atom fn o (.bv w) vs : BitVec w) := by
  by_cases ho : oneWidth o = true
  · have hxs := map_bv A hag (oneWidth_args ho hok)
    have hX := eval_getD A (ks.map fun k => ax.bv k.1 w) 0
    have hY := eval_getD A (ks.map fun k => ax.bv k.1 w) 1
    rw [hxs] at hX hY
    have hF : ∀ op : BVBinOp, (foldV op (ks.map fun k => ax.bv k.1 w)).eval A =
        fold1 op.eval 0 (vs.map (Arg.bv w)) := by
      intro op; rw [eval_foldV, hxs]
    have hv : (Sem.evalOp atom fn o (.bv w) vs : BitVec w) = bvOp o w vs := by
      cases o <;> simp [oneWidth] at ho <;> rfl
    rw [hv]
    unfold bvExpr at he
    simp only at he
    generalize ((ks.map fun k => ax.bv k.1 w)[0]?).getD (.const 0) = x at hX he
    generalize ((ks.map fun k => ax.bv k.1 w)[1]?).getD (.const 0) = y at hY he
    unfold bvOp
    simp only
    generalize ((vs.map (Arg.bv w))[0]?).getD 0 = X at hX ⊢
    generalize ((vs.map (Arg.bv w))[1]?).getD 0 = Y at hY ⊢
    cases o <;> simp [oneWidth] at ho <;> simp only [Option.some.injEq, reduceCtorEq] at he <;> try subst he
    all_goals simp only [eval_notE, eval_negE, BVExpr.eval_bin, BVExpr.eval_shiftLeft,
      BVExpr.eval_shiftRight, BVExpr.eval_arithShiftRight, BVBinOp.eval_umod, hF, hX, hY]
    all_goals try rfl
    case bvsub => rw [BitVec.sub_eq_add_neg]; rfl
  cases o <;> simp [oneWidth] at ho
  case num k =>
    simp only [bvExpr, Option.some.injEq] at he; subst he
    simp [Sem.evalOp, bvOp]
  case concat =>
    simp only [bvExpr] at he
    split at he
    · next h =>
      simp only [Option.some.injEq] at he; subst he
      have hb : ∀ v ∈ vs, ∃ u, v.1 = .bv u := by
        intro v hv
        simp only [opOk, Bool.and_eq_true, List.all_eq_true] at hok
        have := hok.2.1.2 v.1 (List.mem_map_of_mem hv)
        revert this; cases v.1 <;> simp
      rw [cast_eval, eval_catE, map_cat A hag hsrt hb]
      simp [Sem.evalOp, bvOp]
    · simp at he
  case extract hi lo =>
    simp only [bvExpr] at he
    cases hag with
    | nil => simp at he
    | @cons k v ks' vs' hkv hrest =>
      cases hrest with
      | cons => simp at he
      | nil =>
        rcases k with ⟨c, _ | u | _⟩ <;> simp at he
        obtain ⟨hw, rfl⟩ := he
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
        simp only [BVExpr.eval_extract, Sem.evalOp, bvOp]
        rw [← hsrt.1, argOk_bv A hkv hsrt.1.symm]; simp [Srt.width, hw]
  case zero_extend =>
    simp only [bvExpr] at he
    cases hag with
    | nil => simp at he
    | @cons k v ks' vs' hkv hrest =>
      cases hrest with
      | cons => simp at he
      | nil =>
        rcases k with ⟨c, _ | u | _⟩ <;> simp at he
        obtain ⟨hw, rfl⟩ := he
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
        simp only [BVExpr.eval_extract, Sem.evalOp, bvOp]
        rw [← hsrt.1, argOk_bv A hkv hsrt.1.symm]
        simp only [Srt.width]
        apply BitVec.eq_of_toNat_eq; simp
  case sign_extend =>
    simp only [bvExpr] at he
    cases hag with
    | nil => simp at he
    | @cons k v ks' vs' hkv hrest =>
      cases hrest with
      | cons => simp at he
      | nil =>
        rcases k with ⟨c, _ | u | _⟩ <;> simp at he
        obtain ⟨hw, rfl⟩ := he
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsrt
        have hx := argOk_bv A hkv hsrt.1.symm
        have hval : (Sem.evalOp atom fn .sign_extend (.bv w) [v] : BitVec w) = (Arg.bv u v).signExtend w := by
          rcases v with ⟨sv, xv⟩
          have : sv = .bv u := hsrt.1.symm
          subst this; rfl
        rw [hval, signExtend_eq w u _ hw, eval_append', eval_maskE, BVExpr.eval_extract, hx]
        congr 2
        rw [BitVec.getLsbD_extractLsb']
        simp only [Nat.lt_one_iff, decide_true, Bool.true_and, Nat.add_zero]
        rcases u with _ | u
        · simp [BitVec.msb, BitVec.getMsbD]
        · simp [BitVec.msb_eq_getLsbD_last]
  case ite =>
    simp only [bvExpr] at he
    cases hag with
    | nil => simp at he
    | @cons k v ks' vs' hkv hrest =>
    cases hrest with
    | nil => simp at he
    | @cons k2 v2 _ _ hkv2 hrest2 =>
    cases hrest2 with
    | nil => simp at he
    | @cons k3 v3 _ _ hkv3 hrest3 =>
    cases hrest3 with
    | cons => simp at he
    | nil =>
      rcases k with ⟨c, _ | _ | _⟩ <;> simp at he
      subst he
      have hb : v.1 = .bool ∧ v2.1 = .bv w ∧ v3.1 = .bv w := by
        simp [opOk] at hok; exact ⟨hok.2.1.1, hok.2.1.2, hok.2.2⟩
      have hc := agree_bool A hkv.1 hb.1
      simp only [BVExpr.eval_bin, BVBinOp.eval_and, BVBinOp.eval_or, BVExpr.eval_un, BVUnOp.eval_not,
        eval_maskE, Sem.evalOp]
      rw [argOk_bv A hkv2 hb.2.1, argOk_bv A hkv3 hb.2.2]
      have hc' : ((vE 1 c).eval A).getLsbD 0 = v.bool := hc
      rw [hc', ite_bits]
      rfl
  case ptr p ints =>
    simp only [bvExpr] at he
    exact ptrBvExpr_eval A w p ints ks vs (by simp only [opOk, Bool.and_eq_true] at hok; exact hok.2) hag he
  all_goals simp [bvExpr] at he

omit [DecidableEq U] in
theorem agree_other {k : Nat} {v : Arg U} (h : Agree enc A k v) (hs : v.1 = .other) :
    bvOf A k K = enc (oval v) := by
  rcases v with ⟨s, x⟩
  simp only at hs; subst hs
  simp only [oval, Arg.as, ↓reduceDIte]
  exact h

theorem otherDef_iff {ax : Ax} (n : Nat) (o : Op) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : opOk o .other (vs.map (·.1)) = true)
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) {C : LE} (hC : otherDef K ax n o ks = some C) :
    C.eval A = true ↔ Agree enc A n (⟨.other, Sem.evalOp atom fn o .other vs⟩ : Arg U) := by
  cases hag with
  | nil => simp [otherDef] at hC
  | @cons k v ks' vs' hkv hrest =>
  cases hrest with
  | nil => cases o <;> simp [otherDef] at hC
  | @cons k2 v2 _ _ hkv2 hrest2 =>
  cases hrest2 with
  | nil => cases o <;> simp [otherDef] at hC
  | @cons k3 v3 _ _ hkv3 hrest3 =>
  cases hrest3 with
  | cons => cases o <;> simp [otherDef] at hC
  | nil =>
    cases o <;> simp [otherDef] at hC
    rcases k with ⟨c, _ | _ | _⟩ <;> simp at hC
    subst hC
    have hb : v.1 = .bool ∧ v2.1 = .other ∧ v3.1 = .other := by
      simp [opOk] at hok; exact ⟨hok.2.1.1, hok.2.1.2, hok.2.2⟩
    simp only [BVLogicalExpr.eval_ite, eval_eqE, eval_vE, Sem.evalOp]
    rw [argOk_bool A hkv hb.1, agree_other A hkv2.1 hb.2.1, agree_other A hkv3.1 hb.2.2]
    simp only [Agree]
    cases Arg.bool v <;> simp [oval]

/-- The constraint of a node holds exactly when the node's variable holds
the operator's value over its arguments' values (both directions: the
soundness and the completeness of the encoding). An `=` over sort
`other` needs the encoding to be injective on its arguments' values. -/
theorem opDef_iff {ax : Ax} (n : Nat) (o : Op) (s : Srt) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : opOk o s (vs.map (·.1)) = true) (hsrt : ks.map (·.2) = vs.map (·.1))
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) (hinj : ∀ v ∈ vs, ∀ u ∈ vs, InjOn enc v u)
    {C : LE} (hC : opDef K ax n o s ks = some C) :
    C.eval A = true ↔ Agree enc A n (⟨s, Sem.evalOp atom fn o s vs⟩ : Arg U) := by
  cases s with
  | bool =>
    simp only [opDef, Option.map_eq_some_iff] at hC
    obtain ⟨E, hE, rfl⟩ := hC
    simp only [eval_iffE, eval_bE, beq_iff_eq]
    rw [boolDef_ok A atom fn o ks vs hok hsrt hag hinj hE]
    exact Iff.rfl
  | bv w =>
    rw [bvDef_eq A atom fn n w o ks vs hok hsrt hag hC]
    exact beq_iff_eq (a := bvOf A n w) (b := (Sem.evalOp atom fn o (.bv w) vs : BitVec w))
  | other => exact otherDef_iff A atom fn n o ks vs hok hag hC
  | array => simp [opDef] at hC

/-- The constraint of a node holds when its arguments' and its own
variables hold their values. -/
theorem opDef_ok {ax : Ax} (n : Nat) (o : Op) (s : Srt) (ks : List (Nat × Srt)) (vs : List (Arg U))
    (hok : opOk o s (vs.map (·.1)) = true) (hsrt : ks.map (·.2) = vs.map (·.1))
    (hag : All2 (fun k v => ArgOk A enc ax k.1 v) ks vs) (hinj : ∀ v ∈ vs, ∀ u ∈ vs, InjOn enc v u)
    (hn : Agree enc A n (⟨s, Sem.evalOp atom fn o s vs⟩ : Arg U)) {C : LE} (hC : opDef K ax n o s ks = some C) :
    C.eval A = true :=
  (opDef_iff A atom fn n o s ks vs hok hsrt hag hinj hC).mpr hn

omit [DecidableEq U] in
/-- `sameT` reads "one value" exactly. -/
theorem sameT_iff {m h : Nat} {s : Srt} {v u : Arg U} (hm : Agree enc A m v) (hh : Agree enc A h u)
    (hv : v.1 = s) (hu : u.1 = s) (hinj : InjOn enc v u) (hs : s.hasVar = true) :
    (sameT K m h s).eval A = true ↔ v = u := by
  rcases v with ⟨sv, xv⟩; rcases u with ⟨su, xu⟩
  simp only at hv hu; subst hv; subst hu
  cases su with
  | bool =>
    simp only [sameT, eval_iffE, eval_bE, beq_iff_eq]
    rw [hm, hh]; simp; exact Iff.rfl
  | bv w =>
    simp only [sameT, eval_eqE, eval_vE, beq_iff_eq]
    rw [hm, hh]; simp; exact Iff.rfl
  | other =>
    simp only [sameT, eval_eqE, eval_vE, beq_iff_eq]
    rw [hm, hh]
    constructor
    · intro h; exact hinj rfl rfl (by simpa [oval, Arg.as] using h)
    · intro h; cases h; rfl
  | array => simp [Srt.hasVar] at hs

/-- `sameE` reads "one value" exactly. -/
theorem sameE_iff {m h : Nat} {s : Srt} {v u : Arg U} (hm : Agree enc A m v) (hh : Agree enc A h u)
    (hv : v.1 = s) (hu : u.1 = s) (hinj : InjOn enc v u) {C : LE} (hC : sameE K m h s = some C) :
    C.eval A = true ↔ v = u := by
  unfold sameE at hC
  split at hC
  · next hs => simp only [Option.some.injEq] at hC; subst hC; exact sameT_iff A hm hh hv hu hinj hs
  · simp at hC
end

/-- The identity is injective. -/
theorem injOn_id {K : Nat} (v u : Arg (BitVec K)) : InjOn id v u := fun hv hu h =>
  Arg.eq_of_as_other hv hu h

end ArenaReplay.V
