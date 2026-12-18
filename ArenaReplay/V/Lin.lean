-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class lin (M3; docs/Proof.md, "The verified classes", lin): linear forms mod
2^w (arena-check.py `lin_form`, `lin_sub`, `check_lin`, `zero_low`,
`check_atom_lin`), run on the step's view.

A node read through the view is a linear form Σ coef·node + const over
bit-vectors of width w, read through bvadd, bvsub, bvneg, bvnot (two's
complement: ~x = -x - 1) and bvmul with at most one argument that is not a
numeral; any other node is a leaf of coefficient 1, a numeral a
constant. Forms are association lists sorted by node id without zero
coefficients, so two forms of one value written alike are equal as data.
The meaning of a form is its value
(`LForm.eval`); `form_ok` proves that a node's form is the node's value.

Under the layer ptr-erasure the pointer operators of bit-vector value are
read by their definitions (`ptrForm`), and ptr-eq is an equation
(`isEqOp`, `ptrEq_val`: its meaning is `=` of the two bit-vectors).

An e step: bit-vector sides with one form (their difference is 0); or a
bit-vector equation l = r and b true (l - r is 0), false (l - r is a
nonzero constant, or refuted by low zero bits: every term of l - r has z
low zero bits, `zl`, and the constant does not), or an equation with the
form of l - r up to sign. An f step: `diff a b c` when a - b is the
constant c; `ne a b` when the constant of a - b has a one in the low t
bits, t the least trailing-zero count of the coefficients.
-/
import ArenaReplay.V.AC
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## Arithmetic mod 2^w with 2^w computed once

`BitVec`'s operations compute 2^w at every operation (a `Nat` power); the
forms add, negate and multiply many coefficients of one width, so they take
the modulus once (`Wd`) and are proved equal to `BitVec`'s operations. -/

/-- The modulus 2^w. -/
structure Wd (w : Nat) where
  M : Nat
  hM : M = 2 ^ w

def Wd.of (w : Nat) : Wd w := ⟨2 ^ w, rfl⟩

section
variable {w : Nat}
def cadd (K : Wd w) (x y : BitVec w) : BitVec w :=
  let s := x.toNat + y.toNat
  if h : s < K.M then .ofNatLT s (K.hM ▸ h) else
    .ofNatLT (s - K.M) (by have hx := x.isLt; have hy := y.isLt; rw [← K.hM] at hx hy ⊢; omega)
def cneg (K : Wd w) (x : BitVec w) : BitVec w :=
  if h : x.toNat = 0 then x else .ofNatLT (K.M - x.toNat) (by have hx := x.isLt; rw [← K.hM] at hx ⊢; omega)
def csub (K : Wd w) (x y : BitVec w) : BitVec w :=
  if h : y.toNat ≤ x.toNat then .ofNatLT (x.toNat - y.toNat) (by have := x.isLt; omega)
  else .ofNatLT (x.toNat + K.M - y.toNat) (by have hy := y.isLt; rw [← K.hM] at hy ⊢; omega)
def cmul (K : Wd w) (x y : BitVec w) : BitVec w :=
  .ofNatLT (x.toNat * y.toNat % K.M) (by rw [K.hM]; exact Nat.mod_lt _ (Nat.two_pow_pos w))
def cnum (K : Wd w) (v : Nat) : BitVec w :=
  .ofNatLT (v % K.M) (by rw [K.hM]; exact Nat.mod_lt _ (Nat.two_pow_pos w))

@[simp] theorem cadd_eq (K : Wd w) (x y : BitVec w) : cadd K x y = x + y := by
  apply BitVec.eq_of_toNat_eq
  rcases K with ⟨M, rfl⟩
  have hx := x.isLt; have hy := y.isLt
  simp only [cadd, BitVec.toNat_add]
  split
  · simp; rw [Nat.mod_eq_of_lt (by omega)]
  · simp; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
@[simp] theorem cneg_eq (K : Wd w) (x : BitVec w) : cneg K x = -x := by
  apply BitVec.eq_of_toNat_eq
  rcases K with ⟨M, rfl⟩
  have hx := x.isLt
  simp only [cneg, BitVec.toNat_neg]
  split
  · next h => simp [h]
  · simp; rw [Nat.mod_eq_of_lt (by omega)]
@[simp] theorem csub_eq (K : Wd w) (x y : BitVec w) : csub K x y = x - y := by
  apply BitVec.eq_of_toNat_eq
  rcases K with ⟨M, rfl⟩
  have hx := x.isLt; have hy := y.isLt
  simp only [csub, BitVec.toNat_sub]
  split
  · simp; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
@[simp] theorem cmul_eq (K : Wd w) (x y : BitVec w) : cmul K x y = x * y := by
  apply BitVec.eq_of_toNat_eq; simp [cmul, K.hM]
@[simp] theorem cnum_eq (K : Wd w) (v : Nat) : cnum K v = BitVec.ofNat w v := by
  apply BitVec.eq_of_toNat_eq; simp [cnum, K.hM]

end

/-! ## Linear forms -/

/-- A linear form mod 2^w: terms (node, coefficient), sorted by node and
without zero coefficients (for completeness only; soundness does not need
it), and a constant. -/
structure LForm (w : Nat) where
  terms : List (Nat × BitVec w)
  const : BitVec w
  deriving DecidableEq, Inhabited

section
variable {w : Nat} (K : Wd w)

/-- The sum of two sorted term lists; a zero coefficient is dropped. -/
def addT : List (Nat × BitVec w) → List (Nat × BitVec w) → List (Nat × BitVec w)
  | [], g => g
  | (n, a) :: f, [] => (n, a) :: f
  | (n, a) :: f, (m, b) :: g =>
    if n < m then (n, a) :: addT f ((m, b) :: g)
    else if m < n then (m, b) :: addT ((n, a) :: f) g
    else if (cadd K a b).toNat = 0 then addT f g else (n, cadd K a b) :: addT f g
termination_by f g => f.length + g.length

/-- The negation of a term list. -/
def negT (f : List (Nat × BitVec w)) : List (Nat × BitVec w) := f.map fun p => (p.1, cneg K p.2)

/-- The difference of two sorted term lists; a zero coefficient is dropped. -/
def subT : List (Nat × BitVec w) → List (Nat × BitVec w) → List (Nat × BitVec w)
  | [], g => negT K g
  | (n, a) :: f, [] => (n, a) :: f
  | (n, a) :: f, (m, b) :: g =>
    if n < m then (n, a) :: subT f ((m, b) :: g)
    else if m < n then (m, cneg K b) :: subT ((n, a) :: f) g
    else if a = b then subT f g else (n, csub K a b) :: subT f g
termination_by f g => f.length + g.length

/-- k times a term list; a zero coefficient is dropped. -/
def scaleT (k : BitVec w) (f : List (Nat × BitVec w)) : List (Nat × BitVec w) :=
  f.filterMap fun p => if (cmul K k p.2).toNat = 0 then none else some (p.1, cmul K k p.2)

def LForm.add (f g : LForm w) : LForm w := ⟨addT K f.terms g.terms, cadd K f.const g.const⟩
def LForm.scale (k : BitVec w) (f : LForm w) : LForm w := ⟨scaleT K k f.terms, cmul K k f.const⟩
def LForm.neg (f : LForm w) : LForm w := ⟨negT K f.terms, cneg K f.const⟩
def LForm.sub (f g : LForm w) : LForm w := ⟨subT K f.terms g.terms, csub K f.const g.const⟩
/-- The bitwise complement of a form: ~f = -f - 1 (two's complement). -/
def LForm.not (f : LForm w) : LForm w := ⟨negT K f.terms, csub K (cneg K f.const) (cnum K 1)⟩
def LForm.isZero (f : LForm w) : Bool := f.terms.isEmpty && f.const.toNat == 0

/-- The value of node n at width w under I. -/
def tval (S : Store) (I : Interp) (n : Nat) : BitVec w := Arg.bv w (val I ((S.term? n).getD default))

def tsum (S : Store) (I : Interp) : List (Nat × BitVec w) → BitVec w
  | [] => 0
  | (n, a) :: r => a * tval S I n + tsum S I r

/-- The value of a form. -/
def LForm.eval (S : Store) (I : Interp) (f : LForm w) : BitVec w := tsum S I f.terms + f.const

variable (S : Store) (I : Interp)

theorem toNat_zero_iff (x : BitVec w) : x.toNat = 0 ↔ x = 0 := by
  constructor
  · intro h; exact BitVec.eq_of_toNat_eq (by simp [h])
  · rintro rfl; simp


theorem tsum_addT (f g : List (Nat × BitVec w)) : tsum S I (addT K f g) = tsum S I f + tsum S I g := by
  fun_induction addT K f g <;> simp only [tsum, cadd_eq, toNat_zero_iff] at * <;> grind

theorem tsum_negT (f : List (Nat × BitVec w)) : tsum S I (negT K f) = - tsum S I f := by
  induction f with
  | nil => simp [negT, tsum]
  | cons p f ih =>
    obtain ⟨n, a⟩ := p
    simp only [negT, List.map_cons, tsum, cneg_eq] at *
    rw [ih]; grind

theorem tsum_subT (f g : List (Nat × BitVec w)) : tsum S I (subT K f g) = tsum S I f - tsum S I g := by
  fun_induction subT K f g <;> simp only [tsum, tsum_negT, cneg_eq, csub_eq] at * <;> grind

theorem tsum_scaleT (k : BitVec w) (f : List (Nat × BitVec w)) : tsum S I (scaleT K k f) = k * tsum S I f := by
  induction f with
  | nil => simp [scaleT, tsum]
  | cons p f ih =>
    obtain ⟨n, a⟩ := p
    simp only [scaleT, List.filterMap_cons, cmul_eq, toNat_zero_iff] at *
    split
    · next h => rw [ih]; simp only [tsum]; grind
    · simp only [tsum]; rw [ih]; grind

theorem LForm.eval_add (f g : LForm w) : (f.add K g).eval S I = f.eval S I + g.eval S I := by
  simp only [LForm.eval, LForm.add, tsum_addT, cadd_eq]; grind

theorem LForm.eval_scale (k : BitVec w) (f : LForm w) : (f.scale K k).eval S I = k * f.eval S I := by
  simp only [LForm.eval, LForm.scale, tsum_scaleT, cmul_eq]; grind

theorem LForm.eval_neg (f : LForm w) : (f.neg K).eval S I = - f.eval S I := by
  simp only [LForm.neg, LForm.eval, tsum_negT, cneg_eq]; grind

theorem LForm.eval_sub (f g : LForm w) : (f.sub K g).eval S I = f.eval S I - g.eval S I := by
  simp only [LForm.sub, LForm.eval, tsum_subT, csub_eq]; grind

theorem LForm.eval_not (f : LForm w) : (f.not K).eval S I = ~~~ f.eval S I := by
  simp only [LForm.not, LForm.eval, tsum_negT, cneg_eq, csub_eq, cnum_eq, BitVec.not_eq_neg_add]; grind

theorem LForm.eval_isZero {f : LForm w} (h : f.isZero = true) : f.eval S I = 0 := by
  rcases f with ⟨ts, c⟩
  simp only [LForm.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, toNat_zero_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [LForm.eval, tsum]

end

/-! ## Low zero bits -/

/-- The low z bits of x are zero. -/
def ZL {w : Nat} (z : Nat) (x : BitVec w) : Prop := x.toNat % 2 ^ z = 0

section
variable {w : Nat}

theorem ZL_iff_bits (z : Nat) (x : BitVec w) : ZL z x ↔ ∀ i < z, x.getLsbD i = false := by
  unfold ZL
  rw [← BitVec.toNat_setWidth]
  constructor
  · intro h i hi
    have h0 : x.setWidth z = 0#z := BitVec.eq_of_toNat_eq (by simp [h])
    have := congrArg (fun y => y.getLsbD i) h0
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at this
    simpa [hi] using this
  · intro h
    have h0 : x.setWidth z = 0#z := BitVec.eq_of_getLsbD_eq fun i hi => by
      simp [hi, h i hi]
    rw [h0]; rfl

theorem ZL_zero (z : Nat) : ZL z (0 : BitVec w) := by simp [ZL]

theorem ZL_mono {z z' : Nat} {x : BitVec w} (hz : z' ≤ z) (h : ZL z x) : ZL z' x := by
  rw [ZL_iff_bits] at *
  exact fun i hi => h i (by omega)

theorem ZL_min (z : Nat) (x : BitVec w) : ZL z x ↔ ZL (min z w) x := by
  simp only [ZL_iff_bits]
  constructor
  · exact fun h i hi => h i (by omega)
  · intro h i hi
    by_cases hw : i < w
    · exact h i (by omega)
    · exact BitVec.getLsbD_of_ge x i (by omega)

/-- 2^z divides the value. -/
theorem ZL_dvd {z : Nat} {x : BitVec w} : ZL z x ↔ 2 ^ z ∣ x.toNat := Nat.dvd_iff_mod_eq_zero.symm

theorem ZL_add {z : Nat} {x y : BitVec w} (hx : ZL z x) (hy : ZL z y) : ZL z (x + y) := by
  rw [ZL_min] at *
  rw [ZL_dvd] at *
  rw [BitVec.toNat_add, Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.min_le_right z w))]
  exact Nat.dvd_add hx hy

theorem ZL_neg {z : Nat} {x : BitVec w} (hx : ZL z x) : ZL z (-x) := by
  rw [ZL_min] at *
  rw [ZL_dvd] at *
  have hd := Nat.pow_dvd_pow 2 (Nat.min_le_right z w)
  rw [BitVec.toNat_neg, Nat.dvd_mod_iff hd]
  exact Nat.dvd_sub hd hx

theorem ZL_sub {z : Nat} {x y : BitVec w} (hx : ZL z x) (hy : ZL z y) : ZL z (x - y) := by
  rw [BitVec.sub_eq_add_neg]; exact ZL_add hx (ZL_neg hy)

theorem ZL_mul {a b : Nat} {x y : BitVec w} (hx : ZL a x) (hy : ZL b y) : ZL (a + b) (x * y) := by
  rw [ZL_min (a + b)]
  rw [ZL_dvd] at *
  rw [BitVec.toNat_mul, Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.min_le_right _ w))]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ w))
    (by rw [Nat.pow_add]; exact Nat.mul_dvd_mul hx hy)

theorem ZL_or {z : Nat} {x y : BitVec w} (hx : ZL z x) (hy : ZL z y) : ZL z (x ||| y) := by
  rw [ZL_iff_bits] at *
  intro i hi; simp [hx i hi, hy i hi]

theorem ZL_xor {z : Nat} {x y : BitVec w} (hx : ZL z x) (hy : ZL z y) : ZL z (x ^^^ y) := by
  rw [ZL_iff_bits] at *
  intro i hi; simp [hx i hi, hy i hi]

theorem ZL_and_l {z : Nat} {x : BitVec w} (y : BitVec w) (hx : ZL z x) : ZL z (x &&& y) := by
  rw [ZL_iff_bits] at *
  intro i hi; simp [hx i hi]

theorem ZL_and_r {z : Nat} (x : BitVec w) {y : BitVec w} (hy : ZL z y) : ZL z (x &&& y) := by
  rw [ZL_iff_bits] at *
  intro i hi; simp [hy i hi]

theorem ZL_shl {z : Nat} {x : BitVec w} (k : Nat) (hx : ZL z x) : ZL (k + z) (x <<< k) := by
  rw [ZL_iff_bits] at *
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hk : i < k
  · simp [hk]
  · simp [hk, hx (i - k) (by omega)]

theorem ZL_shl_ge {z : Nat} (x : BitVec w) (k : Nat) (hk : w ≤ k) : ZL z (x <<< k) := by
  rw [ZL_iff_bits]
  intro i _
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hi : i < w
  · simp [show i < k by omega]
  · simp [hi]

/-- The trailing zeros of x from bit i on, at most k more. -/
def tzFrom (x : BitVec w) (i : Nat) : Nat → Nat
  | 0 => i
  | k + 1 => if x.getLsbD i then i else tzFrom x (i + 1) k

/-- The trailing zeros of x (w for 0; arena-check.py `tz`). -/
def tz (x : BitVec w) : Nat := tzFrom x 0 w

theorem tzFrom_ok (x : BitVec w) (k : Nat) :
    ∀ i, (∀ j < i, x.getLsbD j = false) → (∀ j < tzFrom x i k, x.getLsbD j = false) ∧ tzFrom x i k ≤ i + k := by
  induction k with
  | zero => intro i h; exact ⟨h, by simp [tzFrom]⟩
  | succ k ih =>
    intro i h
    simp only [tzFrom]
    split
    · exact ⟨h, by omega⟩
    · next hb =>
      obtain ⟨h1, h2⟩ := ih (i + 1) fun j hj => by
        by_cases e : j = i
        · subst e; simpa using hb
        · exact h j (by omega)
      exact ⟨h1, by omega⟩

theorem tz_ok (x : BitVec w) : ZL (tz x) x ∧ tz x ≤ w := by
  obtain ⟨h1, h2⟩ := tzFrom_ok x w 0 (fun j hj => absurd hj (Nat.not_lt_zero j))
  exact ⟨(ZL_iff_bits _ _).mpr h1, by simpa [tz] using h2⟩

/-- A constant with a one in its low z bits refutes `sum + c = 0` for a
sum with z low zero bits. -/
theorem ZL_refute {z : Nat} {s c : BitVec w} (hs : ZL z s) (hc : c.toNat % 2 ^ z ≠ 0) : s + c ≠ 0 := by
  intro h
  have : c = 0 - s := by rw [← h]; grind
  exact hc (this ▸ ZL_sub (ZL_zero z) hs)

end

/-! ## The form of a node -/

/-- The forms of the nodes read so far in a step (`none`: being read; a
node met again while it is read is a cycle of the view). -/
abbrev LMemo (w : Nat) := HashMap Nat (Option (LForm w))

section
variable (S : Store) (V : View) {w : Nat} (K : Wd w)

/-- The numeral value of node n, if it is a numeral of width w. -/
def numOf (n : Nat) : Option (BitVec w) :=
  match S.term? n with
  | some (.node (.num v) (.bv w') _) => if w' = w then some (cnum K v) else none
  | _ => none

/-- bvmul: the product of the numeral arguments (read) and the other
arguments (read). -/
def mulSplit : List Nat → BitVec w × List Nat
  | [] => (cnum K 1, [])
  | y :: ys =>
    let p := mulSplit ys
    match numOf S K (rd V y) with
    | some c => (cmul K c p.1, p.2)
    | none => (p.1, rd V y :: p.2)

/-- The operators lin reads through: bvadd, bvsub, bvneg, bvnot, and bvmul
with at most one argument that is not a numeral; under the layer
ptr-erasure also the pointer operators of bit-vector value, by their
definitions (`Sem.ptrOp`): a pointer index and offset (a sum of the
indices times their strides plus constants), ptr-diff and the markers. -/
def linHead (o : Op) (ys : List Nat) : Bool :=
  match o with
  | .bvadd | .bvsub | .bvneg | .bvnot => true
  | .bvmul => (mulSplit S V K ys).2.length ≤ 1
  | .ptr p _ => match p with
    | .eq | .overlap => false
    | _ => true
  | _ => false

end

/-- The index arguments of a pointer index or offset (after its base) with
their strides: the arguments are x1, s1, ..., xk, sk, c, K and the strides
`ss` the integers of s1 .. sk (`Sem.ptrSum`). -/
def ptrPairs : List Nat → List Int → List (Nat × Int)
  | x :: _ :: rest, s :: ss => (x, s) :: ptrPairs rest ss
  | _, _ => []

section
variable (S : Store) (V : View) {w : Nat} (K : Wd w)

/-- The sum of the index arguments times their strides, added to the form
acc (`Sem.ptrSum`). -/
def ptrSumForm (rec : LMemo w → Nat → Option (LForm w × LMemo w)) (zs : List Nat) (ss : List Int)
    (acc : LForm w × LMemo w) : Option (LForm w × LMemo w) :=
  (ptrPairs zs ss).foldlM (fun acc xs =>
    (rec acc.2 (rd V xs.1)).map fun q => (acc.1.add K (q.1.scale K (BitVec.ofInt w xs.2)), q.2)) acc

/-- A pointer index: its base b plus the sum of its indices (`rest`)
times their strides ss, plus the constant ck. -/
def ptrIdxForm (rec : LMemo w → Nat → Option (LForm w × LMemo w)) (ss : List Int) (ck : BitVec w)
    (b : Nat) (rest : List Nat) (memo : LMemo w) : Option (LForm w × LMemo w) :=
  match rec memo (rd V b) with
  | some (fb, m1) => ptrSumForm V K rec rest ss (fb.add K ⟨[], ck⟩, m1)
  | none => none

/-- The form of a pointer operator node of bit-vector value over its
arguments ys (`Sem.ptrOp`). -/
def ptrForm (rec : LMemo w → Nat → Option (LForm w × LMemo w)) (p : PtrOp) (ints : List Int) (ys : List Nat)
    (memo : LMemo w) : Option (LForm w × LMemo w) :=
  let ss := ints.take (ints.length - 2)
  let ck : BitVec w := BitVec.ofInt w (ints.drop (ints.length - 2)).sum
  match p, ys with
  | .index, b :: rest | .indexNusw, b :: rest | .indexNuw, b :: rest =>
    ptrIdxForm V K rec ss ck b rest memo
  | .offset, zs => ptrSumForm V K rec zs ss (⟨[], ck⟩, memo)
  | .diff, [y, z] =>
    match rec memo (rd V y) with
    | some (fy, m1) => (rec m1 (rd V z)).map fun q => (fy.sub K q.1, q.2)
    | none => none
  | .addr, [y] | .toInt, [y] | .fromInt, [y] | .toBits, [y] | .fromBits, [y] => rec memo (rd V y)
  | _, _ => none

/-- The form of an op node over its arguments ys, `rec` the form of a
(read) node. -/
def formOp (rec : LMemo w → Nat → Option (LForm w × LMemo w)) (o : Op) (ys : List Nat) (memo : LMemo w) :
    Option (LForm w × LMemo w) :=
  match o, ys with
  | .bvadd, ys =>
    ys.foldlM (fun acc y => (rec acc.2 (rd V y)).map fun p => (acc.1.add K p.1, p.2)) (⟨[], cnum K 0⟩, memo)
  | .bvsub, [y, z] =>
    match rec memo (rd V y) with
    | some (fy, m1) => (rec m1 (rd V z)).map fun p => (fy.sub K p.1, p.2)
    | none => none
  | .bvneg, [y] => (rec memo (rd V y)).map fun p => (p.1.neg K, p.2)
  | .bvnot, [y] => (rec memo (rd V y)).map fun p => (p.1.not K, p.2)
  | .bvmul, ys =>
    match mulSplit S V K ys with
    | (k, []) => some (⟨[], k⟩, memo)
    | (k, [y]) => (rec memo y).map fun p => (p.1.scale K k, p.2)
    | _ => none
  | .ptr p ints, ys => ptrForm V K rec p ints ys memo
  | _, _ => none

/-- The form of node m (read already) at width w (arena-check.py
`lin_form`): a numeral is a constant; bvadd, bvsub, bvneg, bvnot (as
-x - 1) and bvmul by numerals are read through (their arguments read
through the view); any other node of sort bv w is a leaf. Memoized per step; fuel bounds the
depth. -/
def form : Nat → LMemo w → Nat → Option (LForm w × LMemo w)
  | 0, _, _ => none
  | fuel + 1, memo, m =>
    match memo[m]? with
    | some (some f) => some (f, memo)
    | some none => none
    | none =>
      match S[m]? with
      | none => none
      | some e =>
        match e.term with
        | .node (.num v) (.bv w') _ => if w' = w then some (⟨[], cnum K v⟩, memo) else none
        | .node o (.bv w') _ =>
          if w' ≠ w then none
          else if linHead S V K o e.args.toList then
            match formOp S V K (form fuel) o e.args.toList (memo.insert m none) with
            | some (f, mm) => some (f, mm.insert m (some f))
            | none => none
          else some (⟨[(m, cnum K 1)], cnum K 0⟩, memo)
        | _ => none

/-- The form of x - y (arena-check.py `lin_sub`). -/
def diffForm (fuel : Nat) (memo : LMemo w) (x y : Nat) : Option (LForm w × LMemo w) :=
  match form S V K fuel memo x with
  | some (fx, m1) => (form S V K fuel m1 y).map fun p => (fx.sub K p.1, p.2)
  | none => none

end

/-! ## Soundness of the forms -/

/-- The form f is node m's value: m is a bit-vector of width w. -/
def FormOk (S : Store) (w m : Nat) (f : LForm w) : Prop :=
  ∃ t, S.term? m = some t ∧ t.srt = .bv w ∧ ∀ I, f.eval S I = Arg.bv w (val I t)

def LMemoOk (S : Store) (w : Nat) (memo : LMemo w) : Prop :=
  ∀ n f, memo[n]? = some (some f) → FormOk S w n f

section
variable {S : Store} {V : View} {w : Nat} {K : Wd w}

theorem LMemoOk.insert_none {memo : LMemo w} (h : LMemoOk S w memo) (m : Nat) : LMemoOk S w (memo.insert m none) := by
  intro n r hn
  rw [HashMap.getElem?_insert] at hn
  split at hn
  · simp at hn
  · exact h n r hn

theorem LMemoOk.insert_some {memo : LMemo w} (h : LMemoOk S w memo) {m : Nat} {f : LForm w}
    (hf : FormOk S w m f) : LMemoOk S w (memo.insert m (some f)) := by
  intro n r hn
  rw [HashMap.getElem?_insert] at hn
  split at hn
  · next heq => simp at heq hn; subst heq; subst hn; exact hf
  · exact h n r hn

theorem tval_of {I : Interp} {n : Nat} {t : Term} (h : S.term? n = some t) : tval S I n = Arg.bv w (val I t) := by
  simp [tval, h]

/-- An argument's value is the value of its read node. -/
theorem tval_rd (hV : ViewOk S V) {y : Nat} {ty : Term} (hy : S.term? y = some ty) (I : Interp) :
    tval S I (rd V y) = Arg.bv w (val I ty) := by
  obtain ⟨t', ht', he⟩ := rd_ok hV hy
  rw [tval_of ht', he I]

/-- An argument's form, read through a proved view, is the argument's value. -/
theorem arg_form (hV : ViewOk S V) {y : Nat} {ty : Term} (hy : S.term? y = some ty) {f : LForm w}
    (h : FormOk S w (rd V y) f) : ty.srt = .bv w ∧ ∀ I, f.eval S I = Arg.bv w (val I ty) := by
  obtain ⟨t', ht', he⟩ := rd_ok hV hy
  obtain ⟨t, ht, hs, hf⟩ := h
  rw [ht'] at ht; cases ht
  exact ⟨by rw [he.srt]; exact hs, fun I => by rw [hf, he I]⟩

theorem numOf_ok {n : Nat} {c : BitVec w} (h : numOf S K n = some c) (I : Interp) : tval S I n = c := by
  unfold numOf at h
  split at h
  · next v w' _ ht =>
    split at h
    · next hw =>
      subst hw
      simp only [Option.some.injEq] at h; subst h
      rw [tval_of ht, val_node]
      simp [Sem.evalOp, Sem.bvOp]
    · simp at h
  · simp at h

theorem foldl_mul (x : BitVec w) (xs : List (BitVec w)) : xs.foldl (· * ·) x = x * xs.foldr (· * ·) 1 := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => simp only [List.foldl_cons, List.foldr_cons, ih]; grind

theorem fold1_mul (xs : List (BitVec w)) (h : xs ≠ []) : fold1 (· * ·) 0 xs = xs.foldr (· * ·) 1 := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => simp only [fold1, foldl_mul, List.foldr_cons]

theorem fold1_add (xs : List (BitVec w)) : fold1 (· + ·) 0 xs = xs.foldl (· + ·) 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [fold1]

/-- mulSplit: the product of the arguments is the numerals' product times
the product of the others. -/
theorem mulSplit_ok (hV : ViewOk S V) (I : Interp) :
    ∀ (ys : List Nat) (targs : List Term), All2 (fun a t => S.term? a = some t) ys targs →
      (targs.map fun t => Arg.bv w (val I t)).foldr (· * ·) 1 =
        (mulSplit S V K ys).1 * ((mulSplit S V K ys).2.map (tval S I)).foldr (· * ·) 1 := by
  intro ys
  induction ys with
  | nil => intro targs h; cases h; simp [mulSplit]
  | cons y ys ih =>
    intro targs h
    cases h with | cons hy hr =>
    rename_i ty targs'
    have e := ih _ hr
    simp only [mulSplit]
    split
    · next c hc =>
      simp only [List.map_cons, List.foldr_cons, e, ← tval_rd hV hy I, numOf_ok hc I, cmul_eq]; grind
    · simp only [List.map_cons, List.foldr_cons, e, ← tval_rd hV hy I]; grind

theorem mulSplit_mem (ys : List Nat) : ∀ n ∈ (mulSplit S V K ys).2, ∃ y ∈ ys, n = rd V y := by
  induction ys with
  | nil => simp [mulSplit]
  | cons y ys ih =>
    simp only [mulSplit]
    split
    · intro n hn; obtain ⟨y', h1, h2⟩ := ih n hn; exact ⟨y', List.mem_cons_of_mem _ h1, h2⟩
    · intro n hn
      simp only [List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact ⟨y, List.mem_cons_self, rfl⟩
      · obtain ⟨y', h1, h2⟩ := ih n hn; exact ⟨y', List.mem_cons_of_mem _ h1, h2⟩

end

/-! ## The form of a node is its value -/

section
variable {S : Store} {V : View} {w : Nat} {K : Wd w}

/-- bvadd: the forms of the arguments, added in order. -/
theorem add_fold (hV : ViewOk S V) {rec : LMemo w → Nat → Option (LForm w × LMemo w)}
    (hrec : ∀ memo y r memo', LMemoOk S w memo → rec memo y = some (r, memo') → LMemoOk S w memo' ∧ FormOk S w y r) :
    ∀ (ys : List Nat) (targs : List Term) (acc res : LForm w × LMemo w),
      All2 (fun a t => S.term? a = some t) ys targs → LMemoOk S w acc.2 →
      ys.foldlM (fun acc y => (rec acc.2 (rd V y)).map fun p => (acc.1.add K p.1, p.2)) acc = some res →
      LMemoOk S w res.2 ∧
      ∀ I, res.1.eval S I = targs.foldl (fun s t => s + Arg.bv w (val I t)) (acc.1.eval S I) := by
  intro ys
  induction ys with
  | nil =>
    intro targs acc res hargs hm h
    cases hargs
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨hm, fun I => rfl⟩
  | cons y ys ih =>
    intro targs acc res hargs hm h
    cases hargs with | cons hy hrest =>
    simp only [List.foldlM_cons] at h
    cases hr : rec acc.2 (rd V y) with
    | none => simp [hr] at h
    | some p =>
    obtain ⟨f, mm⟩ := p
    simp only [hr, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨hmm, hf⟩ := hrec _ _ _ _ hm hr
    obtain ⟨-, hv⟩ := arg_form hV hy hf
    obtain ⟨r1, r2⟩ := ih _ _ res hrest hmm h
    refine ⟨r1, fun I => ?_⟩
    rw [r2, LForm.eval_add, hv I]
    rfl

theorem bvOp_val (I : Interp) (o : Op) (w : Nat) (ts : List Term)
    (ho : o ≠ .ite ∧ (∀ n, o ≠ .atom n) ∧ (∀ n, o ≠ .app n) ∧ o ≠ .select ∧ o ≠ .store ∧ o ≠ .constArray ∧
      (∀ p ints, o ≠ .ptr p ints)) :
    Arg.bv w (val I (.node o (.bv w) ts)) = Sem.bvOp o w (ts.map (val I)) := by
  rw [val_node]
  simp only [Arg.bv, Arg.as, dite_true]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ho
  cases o <;> simp_all [Sem.evalOp]

theorem ptr_val (I : Interp) (p : PtrOp) (ints : List Int) (w : Nat) (ts : List Term) :
    Arg.bv w (val I (.node (.ptr p ints) (.bv w) ts)) = Sem.ptrOp p ints (.bv w) (ts.map (val I)) := by
  rw [val_node]
  simp only [Arg.bv, Arg.as, dite_true]
  rfl

section
variable {U : Type} [Inhabited U]
theorem ptrOp_idx' (p : PtrOp) (hp : p = .index ∨ p = .indexNusw ∨ p = .indexNuw) (ints : List Int) (w : Nat)
    (b : Arg U) (rest : List (Arg U)) :
    Sem.ptrOp p ints (.bv w) (b :: rest) = b.bv w + Sem.ptrSum w rest (ints.take (ints.length - 2)) +
      BitVec.ofInt w (ints.drop (ints.length - 2)).sum := by
  rcases hp with rfl | rfl | rfl <;> rfl
theorem ptrOp_offset' (ints : List Int) (w : Nat) (as : List (Arg U)) :
    Sem.ptrOp .offset ints (.bv w) as = Sem.ptrSum w as (ints.take (ints.length - 2)) +
      BitVec.ofInt w (ints.drop (ints.length - 2)).sum := rfl
theorem ptrOp_diff' (ints : List Int) (w : Nat) (x y : Arg U) :
    Sem.ptrOp .diff ints (.bv w) [x, y] = x.bv w - y.bv w := rfl
theorem ptrOp_marker' (p : PtrOp) (hp : p = .addr ∨ p = .toInt ∨ p = .fromInt ∨ p = .toBits ∨ p = .fromBits)
    (ints : List Int) (w : Nat) (x : Arg U) : Sem.ptrOp p ints (.bv w) [x] = x.bv w := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
end

/-- The sum of a pointer index's or offset's indices times their strides. -/
theorem ptrSumForm_ok (hV : ViewOk S V) {rec : LMemo w → Nat → Option (LForm w × LMemo w)}
    (hrec : ∀ memo y r memo', LMemoOk S w memo → rec memo y = some (r, memo') → LMemoOk S w memo' ∧ FormOk S w y r)
    (zs : List Nat) (ss : List Int) :
    ∀ (targs : List Term) (acc res : LForm w × LMemo w),
      All2 (fun a t => S.term? a = some t) zs targs → LMemoOk S w acc.2 →
      ptrSumForm V K rec zs ss acc = some res →
      LMemoOk S w res.2 ∧ ∀ I, res.1.eval S I = acc.1.eval S I + Sem.ptrSum w (targs.map (val I)) ss := by
  induction zs, ss using ptrPairs.induct with
  | case1 x y rest s ss ih =>
    intro targs acc res hargs hm h
    cases hargs with | cons hx h2 =>
    cases h2 with | cons hy hrest =>
    simp only [ptrSumForm, ptrPairs, List.foldlM_cons] at h
    cases hr : rec acc.2 (rd V x) with
    | none => simp [hr] at h
    | some q =>
    obtain ⟨f, mm⟩ := q
    simp only [hr, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨hmm, hf⟩ := hrec _ _ _ _ hm hr
    obtain ⟨-, hv⟩ := arg_form hV hx hf
    obtain ⟨r1, r2⟩ := ih _ _ res hrest hmm h
    refine ⟨r1, fun I => ?_⟩
    rw [r2, LForm.eval_add, LForm.eval_scale, hv I]
    simp only [List.map_cons, Sem.ptrSum]
    rw [BitVec.mul_comm]
    ac_rfl
  | case2 zs ss hne =>
    intro targs acc res hargs hm h
    have hp : ptrPairs zs ss = [] := by
      unfold ptrPairs; split
      · next x y rest s ss' =>
        exact (hne x y rest s ss' rfl rfl).elim
      · rfl
    simp only [ptrSumForm, hp, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨hm, fun I => ?_⟩
    have h0 : Sem.ptrSum w (targs.map (val I)) ss = 0 := by
      cases hargs with
      | nil => simp [Sem.ptrSum]
      | cons hx h2 =>
        cases h2 with
        | nil => simp [Sem.ptrSum]
        | cons hy hrest =>
          cases ss with
          | nil => simp [Sem.ptrSum]
          | cons s ss' => exact (hne _ _ _ s ss' rfl rfl).elim
    simp [h0]

/-- The form of a pointer operator node is its value. -/
theorem ptrForm_ok (hV : ViewOk S V) {rec : LMemo w → Nat → Option (LForm w × LMemo w)}
    (hrec : ∀ memo y r memo', LMemoOk S w memo → rec memo y = some (r, memo') → LMemoOk S w memo' ∧ FormOk S w y r)
    {m : Nat} {p : PtrOp} {ints : List Int} {ys : List Nat} {targs : List Term} {memo1 mm : LMemo w} {f : LForm w}
    (he : S.term? m = some (.node (.ptr p ints) (.bv w) targs)) (hargs : All2 (fun a t => S.term? a = some t) ys targs)
    (hm : LMemoOk S w memo1)
    (h : ptrForm V K rec p ints ys memo1 = some (f, mm)) : LMemoOk S w mm ∧ FormOk S w m f := by
  unfold ptrForm at h
  have hidx : ∀ (b : Nat) (rest : List Nat), ys = b :: rest →
      (∀ I, Arg.bv w (val I (.node (.ptr p ints) (.bv w) targs)) =
        Arg.bv w (val I (targs.head!)) + Sem.ptrSum w ((targs.drop 1).map (val I)) (ints.take (ints.length - 2)) +
          BitVec.ofInt w (ints.drop (ints.length - 2)).sum) →
      ptrIdxForm V K rec (ints.take (ints.length - 2)) (BitVec.ofInt w (ints.drop (ints.length - 2)).sum) b rest memo1
        = some (f, mm) → LMemoOk S w mm ∧ FormOk S w m f := by
    intro b rest hys hval hI
    rw [hys] at hargs
    cases hargs with | cons hb hrest =>
    unfold ptrIdxForm at hI
    split at hI
    · next fb m1 hfb =>
      obtain ⟨hm1, okb⟩ := hrec _ _ _ _ hm hfb
      obtain ⟨-, vb⟩ := arg_form hV hb okb
      obtain ⟨r1, r2⟩ := ptrSumForm_ok hV hrec rest _ _ _ (f, mm) hrest hm1 hI
      refine ⟨r1, _, he, rfl, fun I => ?_⟩
      rw [r2, LForm.eval_add, vb I, hval I]
      simp only [LForm.eval, tsum, List.head!, List.drop_one, List.tail_cons]
      ac_rfl
    · simp at hI
  have hmark : ∀ y, ys = [y] → (p = .addr ∨ p = .toInt ∨ p = .fromInt ∨ p = .toBits ∨ p = .fromBits) →
      rec memo1 (rd V y) = some (f, mm) → LMemoOk S w mm ∧ FormOk S w m f := by
    intro y hys hp hI
    rw [hys] at hargs
    cases hargs with | cons hy hnil =>
    cases hnil
    obtain ⟨hm1, ok1⟩ := hrec _ _ _ _ hm hI
    obtain ⟨-, v1⟩ := arg_form hV hy ok1
    exact ⟨hm1, _, he, rfl, fun I => by
      rw [v1, ptr_val, List.map_cons, List.map_nil, ptrOp_marker' _ hp]⟩
  split at h
  · exact hidx _ _ rfl (fun I => by cases hargs; rw [ptr_val, List.map_cons, ptrOp_idx' _ (.inl rfl)]; rfl) h
  · exact hidx _ _ rfl (fun I => by cases hargs; rw [ptr_val, List.map_cons, ptrOp_idx' _ (.inr (.inl rfl))]; rfl) h
  · exact hidx _ _ rfl (fun I => by cases hargs; rw [ptr_val, List.map_cons, ptrOp_idx' _ (.inr (.inr rfl))]; rfl) h
  · -- offset
    obtain ⟨r1, r2⟩ := ptrSumForm_ok hV hrec ys _ _ _ (f, mm) hargs hm h
    refine ⟨r1, _, he, rfl, fun I => ?_⟩
    rw [r2, ptr_val, ptrOp_offset']
    simp only [LForm.eval, tsum]
    ac_rfl
  · -- diff
    next y z =>
    cases hargs with | cons hy h2 =>
    cases h2 with | cons hz hnil =>
    cases hnil
    split at h
    · next fy m1 hfy =>
      obtain ⟨⟨fz, m2⟩, hfz, hq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      obtain ⟨hm1, ok1⟩ := hrec _ _ _ _ hm hfy
      obtain ⟨hm2, ok2⟩ := hrec _ _ _ _ hm1 hfz
      obtain ⟨-, v1⟩ := arg_form hV hy ok1
      obtain ⟨-, v2⟩ := arg_form hV hz ok2
      refine ⟨hm2, _, he, rfl, fun I => ?_⟩
      rw [LForm.eval_sub, v1, v2, ptr_val, List.map_cons, List.map_cons, List.map_nil, ptrOp_diff']
    · simp at h
  all_goals first
    | exact hmark _ rfl (by simp) h
    | simp at h

/-- The form of an op node is its value, when its arguments' are. -/
theorem formOp_ok (hV : ViewOk S V) {rec : LMemo w → Nat → Option (LForm w × LMemo w)}
    (hrec : ∀ memo y r memo', LMemoOk S w memo → rec memo y = some (r, memo') → LMemoOk S w memo' ∧ FormOk S w y r)
    {m : Nat} {o : Op} {ys : List Nat} {targs : List Term} {memo1 mm : LMemo w} {f : LForm w}
    (he : S.term? m = some (.node o (.bv w) targs)) (hargs : All2 (fun a t => S.term? a = some t) ys targs)
    (hwf : opOk o (.bv w) (targs.map Term.srt) = true) (hm : LMemoOk S w memo1)
    (h : formOp S V K rec o ys memo1 = some (f, mm)) : LMemoOk S w mm ∧ FormOk S w m f := by
  unfold formOp at h
  split at h
  · -- bvadd
    obtain ⟨r1, r2⟩ := add_fold hV hrec _ _ _ (f, mm) hargs hm h
    refine ⟨r1, _, he, rfl, fun I => ?_⟩
    rw [r2, bvOp_val I _ w _ (by simp)]
    simp only [Sem.bvOp, List.map_map, fold1_add, List.foldl_map, LForm.eval, tsum]
    simp
  · -- bvsub
    next y z =>
    cases hargs with | cons hy h2 =>
    cases h2 with | cons hz hnil =>
    cases hnil
    split at h
    · next fy m1 hfy =>
      obtain ⟨⟨fz, m2⟩, hfz, hp⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨hm1, ok1⟩ := hrec _ _ _ _ hm hfy
      obtain ⟨hm2, ok2⟩ := hrec _ _ _ _ hm1 hfz
      obtain ⟨-, v1⟩ := arg_form hV hy ok1
      obtain ⟨-, v2⟩ := arg_form hV hz ok2
      refine ⟨hm2, _, he, rfl, fun I => ?_⟩
      rw [LForm.eval_sub, v1, v2, bvOp_val I _ w _ (by simp)]
      simp [Sem.bvOp]
    · simp at h
  · -- bvneg
    next y =>
    cases hargs with | cons hy hnil =>
    cases hnil
    obtain ⟨⟨fy, m1⟩, hfy, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hm1, ok1⟩ := hrec _ _ _ _ hm hfy
    obtain ⟨-, v1⟩ := arg_form hV hy ok1
    refine ⟨hm1, _, he, rfl, fun I => ?_⟩
    rw [LForm.eval_neg, v1, bvOp_val I _ w _ (by simp)]
    simp [Sem.bvOp]
  · -- bvnot
    next y =>
    cases hargs with | cons hy hnil =>
    cases hnil
    obtain ⟨⟨fy, m1⟩, hfy, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hm1, ok1⟩ := hrec _ _ _ _ hm hfy
    obtain ⟨-, v1⟩ := arg_form hV hy ok1
    refine ⟨hm1, _, he, rfl, fun I => ?_⟩
    rw [LForm.eval_not, v1, bvOp_val I _ w _ (by simp)]
    simp [Sem.bvOp]
  · -- bvmul
    have hne : targs ≠ [] := by
      rintro rfl; simp [opOk] at hwf
    have hprod : ∀ I, Arg.bv w (val I (.node .bvmul (.bv w) targs)) =
        (mulSplit S V K ys).1 * ((mulSplit S V K ys).2.map (tval S I)).foldr (· * ·) 1 := by
      intro I
      rw [bvOp_val I _ w _ (by simp)]
      simp only [Sem.bvOp, List.map_map]
      rw [fold1_mul _ (by simpa using hne), ← mulSplit_ok hV I ys targs hargs]
      rfl
    split at h
    · next k hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hm, _, he, rfl, fun I => ?_⟩
      rw [hprod I, hk]
      simp [LForm.eval, tsum]
    · next k y hk =>
      obtain ⟨⟨fy, m1⟩, hfy, hp⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨hm1, ok1⟩ := hrec _ _ _ _ hm hfy
      obtain ⟨t, ht, -, hv⟩ := ok1
      refine ⟨hm1, _, he, rfl, fun I => ?_⟩
      rw [hprod I, hk, LForm.eval_scale, hv I]
      simp [tval_of ht]
    · simp at h
  · exact ptrForm_ok hV hrec he hargs hm h
  · simp at h

theorem leaf_form {m : Nat} {t : Term} (he : S.term? m = some t) (hs : t.srt = .bv w) :
    FormOk S w m ⟨[(m, cnum K 1)], cnum K 0⟩ :=
  ⟨t, he, hs, fun I => by simp [LForm.eval, tsum, tval_of he]⟩

/-- The form of a node is its value. -/
theorem form_ok (hS : StoreOk S) (hV : ViewOk S V) :
    ∀ fuel memo m f memo', LMemoOk S w memo → form S V K fuel memo m = some (f, memo') →
      LMemoOk S w memo' ∧ FormOk S w m f := by
  intro fuel
  induction fuel with
  | zero => intro memo m f memo' _ h; simp [form] at h
  | succ fuel ih =>
    intro memo m f memo' hm h
    simp only [form] at h
    split at h
    · next r0 hr0 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm, hm m r0 hr0⟩
    · simp at h
    · split at h
      · simp at h
      · next e he =>
        have ht := term?_of he
        split at h
        · next v w' targs het =>
          split at h
          · next hw =>
            subst hw
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [het] at ht
            refine ⟨hm, _, ht, rfl, fun I => ?_⟩
            rw [val_node]; simp [LForm.eval, tsum, Sem.evalOp, Sem.bvOp]
          · simp at h
        · next o w' targs hnum het =>
          split at h
          · simp at h
          · next hw =>
            simp only [ne_eq, Decidable.not_not] at hw
            subst hw
            rw [het] at ht
            split at h
            · split at h
              · next f0 mm hop =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hargs := hS.args he
                have hwf := (hS m e he).1
                rw [het] at hargs hwf
                simp only [Term.args] at hargs
                simp only [Term.wf, Bool.and_eq_true] at hwf
                obtain ⟨h1, h2⟩ := formOp_ok hV ih ht hargs hwf.1 (hm.insert_none m) hop
                exact ⟨h1.insert_some h2, h2⟩
              · simp at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨hm, leaf_form ht rfl⟩
        · simp at h

theorem diffForm_ok (hS : StoreOk S) (hV : ViewOk S V) {fuel : Nat} {memo : LMemo w} {x y : Nat}
    {d : LForm w} {memo' : LMemo w} (hm : LMemoOk S w memo) (h : diffForm S V K fuel memo x y = some (d, memo')) :
    LMemoOk S w memo' ∧ ∃ tx ty, S.term? x = some tx ∧ S.term? y = some ty ∧ tx.srt = .bv w ∧ ty.srt = .bv w ∧
      ∀ I, d.eval S I = Arg.bv w (val I tx) - Arg.bv w (val I ty) := by
  unfold diffForm at h
  split at h
  · next fx m1 hx =>
    obtain ⟨⟨fy, m2⟩, hy, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hm1, tx, htx, hsx, vx⟩ := form_ok hS hV _ _ _ _ _ hm hx
    obtain ⟨hm2, ty, hty, hsy, vy⟩ := form_ok hS hV _ _ _ _ _ hm1 hy
    exact ⟨hm2, tx, ty, htx, hty, hsx, hsy, fun I => by rw [LForm.eval_sub, vx, vy]⟩
  · simp at h

end

/-! ## Low zero bits of a node (arena-check.py `zero_low`) -/

abbrev ZMemo := HashMap Nat Nat

section
variable (S : Store) (V : View) {w : Nat} (K : Wd w)

/-- The lower bounds of the low zero bits of nodes ys, `rec` the bound of a node. -/
def zlList (rec : ZMemo → Nat → Nat × ZMemo) : List Nat → ZMemo → List Nat × ZMemo
  | [], memo => ([], memo)
  | y :: ys, memo =>
    let p := rec memo y
    let q := zlList rec ys p.2
    (p.1 :: q.1, q.2)

/-- The low zero bits of an op node of sort bv w over its arguments ys
(read): a product has the sum of its factors', a sum, or and xor the
least of their arguments', and the greatest, ite the least of its
branches', a shift left by a numeral k its argument's plus k. -/
def zlOp (rec : ZMemo → Nat → Nat × ZMemo) (o : Op) (ys : List Nat) (memo : ZMemo) : Nat × ZMemo :=
  match o, ys with
  | .num v, _ => (tz (BitVec.ofNat w v), memo)
  | .bvmul, ys => let p := zlList rec ys memo; (min w p.1.sum, p.2)
  | .bvadd, ys | .bvor, ys | .bvxor, ys => let p := zlList rec ys memo; (p.1.foldl min w, p.2)
  | .bvand, ys => let p := zlList rec ys memo; (p.1.foldl max 0, p.2)
  | .ite, [_, y, z] => let p := zlList rec [y, z] memo; (p.1.foldl min w, p.2)
  | .bvshl, [y, k] =>
    match numOf S K k with
    | some c => if w ≤ c.toNat then (w, memo) else let p := rec memo y; (min w (c.toNat + p.1), p.2)
    | none => (0, memo)
  | _, _ => (0, memo)

/-- A lower bound of the low zero bits of node n (read already) in every
value; 0 for a node met again while it is read, and when fuel runs out. -/
def zl : Nat → ZMemo → Nat → Nat × ZMemo
  | 0, memo, _ => (0, memo)
  | fuel + 1, memo, n =>
    match memo[n]? with
    | some z => (z, memo)
    | none =>
      let memo := memo.insert n 0
      match S[n]? with
      | none => (0, memo)
      | some e =>
        match e.term with
        | .node o (.bv w') _ =>
          if w' = w then
            let p := zlOp S K (zl fuel) o (e.args.toList.map (rd V)) memo
            (p.1, p.2.insert n p.1)
          else (0, memo)
        | _ => (0, memo)

/-- The least low zero bits of the terms of a form (w without terms):
every term a·n has tz(a) + `rec` n. -/
def zMinT (w : Nat) (rec : ZMemo → Nat → Nat × ZMemo) : List (Nat × BitVec w) → ZMemo → Nat × ZMemo
  | [], memo => (w, memo)
  | (n, a) :: r, memo =>
    let p := rec memo n
    let q := zMinT w rec r p.2
    (min (tz a + p.1) q.1, q.2)

end

section
variable {S : Store} {V : View} {w : Nat} {K : Wd w}

/-- z low bits of node n's value are zero, under every interpretation. -/
def ZLOk (S : Store) (w n z : Nat) : Prop := ∀ I, ZL z (tval (w := w) S I n)

def ZMemoOk (S : Store) (w : Nat) (memo : ZMemo) : Prop := ∀ n z, memo[n]? = some z → ZLOk S w n z

theorem ZL_zero_bits (x : BitVec w) : ZL 0 x := by simp [ZL, Nat.mod_one]

theorem ZMemoOk.insert {memo : ZMemo} (h : ZMemoOk S w memo) {n z : Nat} (hz : ZLOk S w n z) :
    ZMemoOk S w (memo.insert n z) := by
  intro m z' hm
  rw [HashMap.getElem?_insert] at hm
  split at hm
  · next heq => simp at heq hm; subst heq; subst hm; exact hz
  · exact h m z' hm

theorem zlList_ok {rec : ZMemo → Nat → Nat × ZMemo}
    (hrec : ∀ memo y, ZMemoOk S w memo → ZMemoOk S w (rec memo y).2 ∧ ZLOk S w y (rec memo y).1) :
    ∀ (ys : List Nat) (memo : ZMemo), ZMemoOk S w memo →
      ZMemoOk S w (zlList rec ys memo).2 ∧ All2 (fun z y => ZLOk S w y z) (zlList rec ys memo).1 ys := by
  intro ys
  induction ys with
  | nil => intro memo hm; exact ⟨hm, .nil⟩
  | cons y ys ih =>
    intro memo hm
    obtain ⟨h1, h2⟩ := hrec memo y hm
    obtain ⟨h3, h4⟩ := ih _ h1
    exact ⟨h3, .cons h2 h4⟩

/-- The read arguments' bounds are bounds of the arguments' values. -/
theorem all2_rd (hV : ViewOk S V) {ys : List Nat} {targs : List Term} {zs : List Nat}
    (hargs : All2 (fun a t => S.term? a = some t) ys targs) (h : All2 (fun z y => ZLOk S w y z) zs (ys.map (rd V))) :
    All2 (fun z t => ∀ I, ZL z (Arg.bv w (val I t))) zs targs := by
  induction hargs generalizing zs with
  | nil => cases h; exact .nil
  | cons hy _ ih =>
    cases h with
    | cons hz hr => exact .cons (fun I => by rw [← tval_rd hV hy I]; exact hz I) (ih hr)

theorem ZL_foldl_same {g : BitVec w → BitVec w → BitVec w} {z : Nat}
    (hg : ∀ x y, ZL z x → ZL z y → ZL z (g x y)) (xs : List (BitVec w)) :
    ∀ x, ZL z x → (∀ y ∈ xs, ZL z y) → ZL z (xs.foldl g x) := by
  induction xs with
  | nil => intro x hx _; exact hx
  | cons y ys ih =>
    intro x hx hr
    exact ih (g x y) (hg _ _ hx (hr y List.mem_cons_self)) fun u hu => hr u (List.mem_cons_of_mem _ hu)

theorem ZL_fold_same {g : BitVec w → BitVec w → BitVec w} {z : Nat}
    (hg : ∀ x y, ZL z x → ZL z y → ZL z (g x y)) (xs : List (BitVec w)) (h : ∀ x ∈ xs, ZL z x) :
    ZL z (fold1 g 0 xs) := by
  cases xs with
  | nil => exact ZL_zero z
  | cons x xs =>
    exact ZL_foldl_same hg xs x (h x List.mem_cons_self) fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem foldl_min_le (zs : List Nat) (a : Nat) : zs.foldl min a ≤ a ∧ ∀ z ∈ zs, zs.foldl min a ≤ z := by
  induction zs generalizing a with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨h1, h2⟩ := ih (min a z)
    refine ⟨by simp only [List.foldl_cons]; omega, fun u hu => ?_⟩
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp only [List.foldl_cons]; omega
    · exact h2 u hu

/-- The least bound holds for every value in the list. -/
theorem all2_min {zs : List Nat} {targs : List Term} (h : All2 (fun z t => ∀ I, ZL z (Arg.bv w (val I t))) zs targs)
    (a : Nat) (I : Interp) : ∀ x ∈ targs.map (fun t => Arg.bv w (val I t)), ZL (zs.foldl min a) x := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have : ∃ z ∈ zs, ∀ I, ZL z (Arg.bv w (val I t)) := by
    induction h with
    | nil => simp at ht
    | cons hz _ ih =>
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨_, List.mem_cons_self, hz⟩
      · obtain ⟨z, hz', h'⟩ := ih ht; exact ⟨z, List.mem_cons_of_mem _ hz', h'⟩
  obtain ⟨z, hz, h'⟩ := this
  exact ZL_mono ((foldl_min_le zs a).2 z hz) (h' I)

theorem ZL_mul_fold {zs : List Nat} {targs : List Term} (h : All2 (fun z t => ∀ I, ZL z (Arg.bv w (val I t))) zs targs)
    (I : Interp) (a : Nat) (acc : BitVec w) (hacc : ZL a acc) :
    ZL (a + zs.sum) ((targs.map fun t => Arg.bv w (val I t)).foldl (· * ·) acc) := by
  induction h generalizing a acc with
  | nil => simpa using hacc
  | cons hz _ ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [← Nat.add_assoc]
    exact ih _ _ (ZL_mul hacc (hz I))

theorem ZL_and_max {a b : Nat} {x y : BitVec w} (hx : ZL a x) (hy : ZL b y) : ZL (max a b) (x &&& y) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact ZL_and_r _ hy
  · rw [Nat.max_eq_left h]; exact ZL_and_l _ hx

theorem ZL_and_fold {zs : List Nat} {targs : List Term} (h : All2 (fun z t => ∀ I, ZL z (Arg.bv w (val I t))) zs targs)
    (I : Interp) (a : Nat) (acc : BitVec w) (hacc : ZL a acc) :
    ZL (zs.foldl max a) ((targs.map fun t => Arg.bv w (val I t)).foldl (· &&& ·) acc) := by
  induction h generalizing a acc with
  | nil => simpa using hacc
  | cons hz _ ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ _ (ZL_and_max hacc (hz I))

theorem ite_val (I : Interp) (s : Srt) (tc tx ty : Term) (hx : tx.srt = s) (hy : ty.srt = s) :
    val I (.node .ite s [tc, tx, ty]) = if (val I tc).bool then val I tx else val I ty := by
  rw [val_node]
  simp only [List.map, Sem.evalOp]
  split
  · exact sigma_as _ hx
  · exact sigma_as _ hy

/-- The bound of an op node holds, when its arguments' do. -/
theorem zlOp_ok (hV : ViewOk S V) {rec : ZMemo → Nat → Nat × ZMemo}
    (hrec : ∀ memo y, ZMemoOk S w memo → ZMemoOk S w (rec memo y).2 ∧ ZLOk S w y (rec memo y).1)
    {n : Nat} {o : Op} {ys : List Nat} {targs : List Term} {memo : ZMemo}
    (he : S.term? n = some (.node o (.bv w) targs)) (hargs : All2 (fun a t => S.term? a = some t) ys targs)
    (hwf : opOk o (.bv w) (targs.map Term.srt) = true) (hm : ZMemoOk S w memo) :
    ZMemoOk S w (zlOp S K rec o (ys.map (rd V)) memo).2 ∧ ZLOk S w n (zlOp S K rec o (ys.map (rd V)) memo).1 := by
  have hval : ∀ I, tval S I n = Arg.bv w (val I (.node o (.bv w) targs)) := fun I => tval_of he
  have hall : ∀ memo, ZMemoOk S w memo →
      ZMemoOk S w (zlList rec (ys.map (rd V)) memo).2 ∧
      All2 (fun z t => ∀ I, ZL z (Arg.bv w (val I t))) (zlList rec (ys.map (rd V)) memo).1 targs := by
    intro memo hm
    obtain ⟨h1, h2⟩ := zlList_ok hrec _ memo hm
    exact ⟨h1, all2_rd hV hargs h2⟩
  unfold zlOp
  split
  · -- num
    next v _ =>
    refine ⟨hm, fun I => ?_⟩
    rw [hval, bvOp_val I _ w _ (by simp)]
    simp only [Sem.bvOp]
    exact (tz_ok _).1
  · -- bvmul
    obtain ⟨h1, h2⟩ := hall memo hm
    refine ⟨h1, fun I => ?_⟩
    rw [hval, bvOp_val I _ w _ (by simp)]
    simp only [Sem.bvOp, List.map_map]
    apply ZL_mono (Nat.min_le_right _ _)
    generalize (zlList rec (List.map (rd V) ys) memo).1 = zs at h2 ⊢
    cases h2 with
    | nil => exact ZL_zero _
    | cons hz hr =>
      simp only [List.map_cons, fold1, List.sum_cons, Function.comp_def]
      exact ZL_mul_fold hr I _ _ (hz I)
  · -- bvadd
    obtain ⟨h1, h2⟩ := hall memo hm
    refine ⟨h1, fun I => ?_⟩
    rw [hval, bvOp_val I _ w _ (by simp)]
    simp only [Sem.bvOp, List.map_map]
    exact ZL_fold_same (fun _ _ => ZL_add) _ (by simpa [Function.comp_def] using all2_min h2 w I)
  · -- bvor
    obtain ⟨h1, h2⟩ := hall memo hm
    refine ⟨h1, fun I => ?_⟩
    rw [hval, bvOp_val I _ w _ (by simp)]
    simp only [Sem.bvOp, List.map_map]
    exact ZL_fold_same (fun _ _ => ZL_or) _ (by simpa [Function.comp_def] using all2_min h2 w I)
  · -- bvxor
    obtain ⟨h1, h2⟩ := hall memo hm
    refine ⟨h1, fun I => ?_⟩
    rw [hval, bvOp_val I _ w _ (by simp)]
    simp only [Sem.bvOp, List.map_map]
    exact ZL_fold_same (fun _ _ => ZL_xor) _ (by simpa [Function.comp_def] using all2_min h2 w I)
  · -- bvand
    obtain ⟨h1, h2⟩ := hall memo hm
    refine ⟨h1, fun I => ?_⟩
    rw [hval, bvOp_val I _ w _ (by simp)]
    simp only [Sem.bvOp, List.map_map]
    generalize (zlList rec (List.map (rd V) ys) memo).1 = zs at h2 ⊢
    cases h2 with
    | nil => exact ZL_zero _
    | cons hz hr =>
      simp only [List.map_cons, fold1, List.foldl_cons, Function.comp_def]
      exact ZL_and_fold hr I _ _ (by rw [Nat.zero_max]; exact hz I)
  · -- ite
    next _ _ c y z hys =>
    obtain ⟨c0, y0, z0, rfl⟩ : ∃ c0 y0 z0, ys = [c0, y0, z0] := by
      cases ys with
      | nil => simp at hys
      | cons c0 r => cases r with
        | nil => simp at hys
        | cons y0 r => cases r with
          | nil => simp at hys
          | cons z0 r => cases r with
            | nil => exact ⟨c0, y0, z0, rfl⟩
            | cons _ _ => simp at hys
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hys
    obtain ⟨-, rfl, rfl, -⟩ := hys
    cases hargs with | @cons _ tc _ _ hc h2 =>
    cases h2 with | @cons _ ty _ _ hy h3 =>
    cases h3 with | @cons _ tz' _ _ hz hnil =>
    cases hnil
    obtain ⟨m1, za⟩ := hrec memo (rd V y0) hm
    obtain ⟨m2, zb⟩ := hrec _ (rd V z0) m1
    simp only [zlList, List.foldl_cons, List.foldl_nil]
    refine ⟨m2, fun I => ?_⟩
    simp only [opOk, Srt.ok, List.map, Bool.and_eq_true, beq_iff_eq] at hwf
    have hsy : ty.srt = .bv w := hwf.2.1.2
    have hsz : tz'.srt = .bv w := hwf.2.2
    rw [hval, ite_val I _ _ _ _ hsy hsz]
    have ha := za I; rw [tval_rd hV hy I] at ha
    have hb := zb I; rw [tval_rd hV hz I] at hb
    split
    · exact ZL_mono (by omega) ha
    · exact ZL_mono (by omega) hb
  · -- bvshl
    next _ _ y k hys =>
    obtain ⟨y0, k0, rfl⟩ : ∃ y0 k0, ys = [y0, k0] := by
      cases ys with
      | nil => simp at hys
      | cons y0 r => cases r with
        | nil => simp at hys
        | cons k0 r => cases r with
          | nil => exact ⟨y0, k0, rfl⟩
          | cons _ _ => simp at hys
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hys
    obtain ⟨rfl, rfl, -⟩ := hys
    cases hargs with | @cons _ ty _ _ hy h2 =>
    cases h2 with | @cons _ tk _ _ hk hnil =>
    cases hnil
    have hv : ∀ I, tval S I n = Arg.bv w (val I ty) <<< Arg.bv w (val I tk) := by
      intro I; rw [hval, bvOp_val I _ w _ (by simp)]; rfl
    split
    · next c hc =>
      have hck : ∀ I, Arg.bv w (val I tk) = c := fun I => by rw [← tval_rd hV hk I, numOf_ok hc I]
      split
      · next hge =>
        refine ⟨hm, fun I => ?_⟩
        rw [hv, hck, BitVec.shiftLeft_eq']
        exact ZL_shl_ge _ _ hge
      · obtain ⟨h1, h2⟩ := hrec memo (rd V y0) hm
        refine ⟨h1, fun I => ?_⟩
        rw [hv, hck, BitVec.shiftLeft_eq']
        have := h2 I; rw [tval_rd hV hy I] at this
        exact ZL_mono (Nat.min_le_right _ _) (ZL_shl _ this)
    · exact ⟨hm, fun I => ZL_zero_bits _⟩
  · exact ⟨hm, fun I => ZL_zero_bits _⟩

theorem zl_ok (hS : StoreOk S) (hV : ViewOk S V) :
    ∀ fuel memo n, ZMemoOk S w memo → ZMemoOk S w (zl S V K fuel memo n).2 ∧ ZLOk S w n (zl S V K fuel memo n).1 := by
  intro fuel
  induction fuel with
  | zero => intro memo n hm; exact ⟨hm, fun I => ZL_zero_bits _⟩
  | succ fuel ih =>
    intro memo n hm
    simp only [zl]
    split
    · next z hz => exact ⟨hm, hm n z hz⟩
    · have hm0 : ZMemoOk S w (memo.insert n 0) := hm.insert fun I => ZL_zero_bits _
      split
      · exact ⟨hm0, fun I => ZL_zero_bits _⟩
      · next e he =>
        split
        · next o w' targs het =>
          split
          · next hw =>
            subst hw
            have ht := term?_of he
            rw [het] at ht
            have hargs := hS.args he
            have hwf := (hS n e he).1
            rw [het] at hargs hwf
            simp only [Term.args] at hargs
            simp only [Term.wf, Bool.and_eq_true] at hwf
            obtain ⟨h1, h2⟩ := zlOp_ok hV (fun m y hm => ih m y hm) ht hargs hwf.1 hm0
            exact ⟨h1.insert h2, h2⟩
          · exact ⟨hm0, fun I => ZL_zero_bits _⟩
        · exact ⟨hm0, fun I => ZL_zero_bits _⟩

theorem zMinT_ok {rec : ZMemo → Nat → Nat × ZMemo}
    (hrec : ∀ memo y, ZMemoOk S w memo → ZMemoOk S w (rec memo y).2 ∧ ZLOk S w y (rec memo y).1) :
    ∀ (ts : List (Nat × BitVec w)) (memo : ZMemo), ZMemoOk S w memo →
      ZMemoOk S w (zMinT w rec ts memo).2 ∧ ∀ I, ZL (zMinT w rec ts memo).1 (tsum S I ts) := by
  intro ts
  induction ts with
  | nil => intro memo hm; exact ⟨hm, fun I => ZL_zero _⟩
  | cons p r ih =>
    obtain ⟨n, a⟩ := p
    intro memo hm
    obtain ⟨h1, h2⟩ := hrec memo n hm
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨h3, fun I => ?_⟩
    simp only [zMinT, tsum]
    exact ZL_add (ZL_mono (Nat.min_le_left _ _) (ZL_mul (tz_ok a).1 (h2 I)))
      (ZL_mono (Nat.min_le_right _ _) (h4 I))

end

/-! ## The class lin -/

/-- The equations: `=` and, of the layer ptr-erasure, `ptr-eq` (an
equation of two bit-vectors, `Sem.ptrOp`). -/
def isEqOp : Op → Bool
  | .eq => true
  | .ptr .eq _ => true
  | _ => false

section
variable (S : Store) (V : View)

/-- b against the equation l = r of width w whose l - r has the form da:
b is an equation (`=` or ptr-eq) of width w with the form of l - r up to sign, or true
and da is 0, or false and da is refuted (a nonzero constant, or its
terms have z low zero bits and its constant does not). -/
def linEqB {w : Nat} (K : Wd w) (fuel : Nat) (memo : LMemo w) (da : LForm w) (b : Nat) : Bool :=
  match S[b]? with
  | none => false
  | some eb =>
    match eb.term.op, eb.args.toList with
    | .true_, _ => da.isZero
    | .false_, _ => da.const.toNat % 2 ^ (zMinT w (zl S V K fuel) da.terms {}).1 != 0
    | o, [lb0, rb0] =>
      isEqOp o &&
      match diffForm S V K fuel memo (rd V lb0) (rd V rb0) with
      | some (db, _) => da == db || da == db.neg K
      | none => false
    | _, _ => false

end

/-- The class lin (arena-check.py `check_lin` on the view): bit-vector
sides a and b (read) have one linear form; or a (read) is an equation
(`=` or ptr-eq) l = r of bit-vectors (its arguments read) and b (read) decides it
(`linEqB`). -/
def linProc (x : ClassIn) : Bool :=
  let S := x.store
  let V := x.view
  let a := rd V x.a
  let b := rd V x.b
  let fuel := S.size + 1
  match S[a]? with
  | none => false
  | some ea =>
    match ea.term.srt with
    | .bv w =>
      match diffForm S V (Wd.of w) fuel {} a b with
      | some (d, _) => d.isZero
      | none => false
    | _ =>
      match ea.term.op, ea.args.toList with
      | o, [l0, r0] =>
        isEqOp o &&
        match S.term? (rd V l0) with
        | some (.node _ (.bv w) _) =>
          let K := Wd.of w
          match diffForm S V K fuel {} (rd V l0) (rd V r0) with
          | some (da, memo) => linEqB S V K fuel memo da b
          | none => false
        | _ => false
      | _, _ => false

/-- The form of a - b (both read) at the width of a. -/
def fdiff (S : Store) (V : View) (a0 b0 : Nat) : Option ((w : Nat) × LForm w) :=
  match S.term? (rd V a0) with
  | some (.node _ (.bv w) _) => (diffForm S V (Wd.of w) (S.size + 1) {} (rd V a0) (rd V b0)).map fun p => ⟨w, p.1⟩
  | _ => none

/-- The class lin of f steps (arena-check.py `check_atom_lin` on the
view): `diff a b c` when a - b is the constant c mod 2^w; `ne a b` when
the constant of a - b has a one in the low t bits, t the least
trailing-zero count of its coefficients (w without terms). -/
def linFProc (x : FactIn) : Bool :=
  match x.k, x.args.toList, x.ints.toList with
  | .diff, [a0, b0], [c] =>
    match fdiff x.store x.view a0 b0 with
    | some ⟨w, d⟩ => d.terms.isEmpty && d.const == BitVec.ofInt w c
    | none => false
  | .ne, [a0, b0], [] =>
    match fdiff x.store x.view a0 b0 with
    | some ⟨w, d⟩ => d.const.toNat % 2 ^ (zMinT w (fun m _ => (0, m)) d.terms {}).1 != 0
    | none => false
  | _, _, _ => false

/-! ## Soundness of the class lin -/

section
variable {S : Store} {V : View} {w : Nat} {K : Wd w}

theorem as_mk {U : Type} [Inhabited U] [DecidableEq U] (s : Srt) (x : s.Val U) : Arg.as s (⟨s, x⟩ : Arg U) = x := by
  simp [Arg.as]

theorem eqn_val (I : Interp) (tl tr : Term) (hl : tl.srt = .bv w) (hr : tr.srt = .bv w) :
    Arg.bool (val I (.node .eq .bool [tl, tr])) = decide (Arg.bv w (val I tl) = Arg.bv w (val I tr)) := by
  rw [val_node]
  simp only [List.map, Sem.evalOp, Sem.boolOp, Arg.bool_mk]
  rw [← sigma_as (val I tl) hl, ← sigma_as (val I tr) hr]
  simp only [Arg.beq, Arg.bv]
  simp
  apply decide_eq_decide.mpr
  rw [as_mk, as_mk]
  exact Iff.rfl

/-- ptr-eq of two bit-vectors of width w is their equality (`Sem.ptrOp`:
the meaning of ptr-eq is the equality of the addresses). -/
theorem ptrEq_val (I : Interp) (ints : List Int) (tl tr : Term) (hl : tl.srt = .bv w) :
    Arg.bool (val I (.node (.ptr .eq ints) .bool [tl, tr])) = decide (Arg.bv w (val I tl) = Arg.bv w (val I tr)) := by
  rw [val_node]
  have e : Sem.evalOp I.atom I.fn (.ptr .eq ints) .bool ([tl, tr].map (val I)) =
      decide (Arg.bv tl.srt.width (val I tl) = Arg.bv tl.srt.width (val I tr)) := rfl
  rw [e, hl, Arg.bool_mk]
  rfl

/-- An equation (`isEqOp`: `=` or ptr-eq) of two bit-vectors of width w
is Boolean, its value the equality of its arguments' values. -/
theorem eqop_val {o : Op} {s : Srt} {tl tr : Term} (ho : isEqOp o = true) (hwf : (Term.node o s [tl, tr]).wf = true)
    (hl : tl.srt = .bv w) (hr : tr.srt = .bv w) :
    s = .bool ∧ ∀ I, Arg.bool (val I (.node o s [tl, tr])) = decide (Arg.bv w (val I tl) = Arg.bv w (val I tr)) := by
  unfold isEqOp at ho
  split at ho
  · simp only [Term.wf, opOk, Bool.and_eq_true, List.map, beq_iff_eq] at hwf
    have hs : s = .bool := hwf.1.2.1
    subst hs
    exact ⟨rfl, fun I => eqn_val I tl tr hl hr⟩
  · next ints =>
    simp only [Term.wf, opOk, ptrOk, Bool.and_eq_true, List.map, beq_iff_eq] at hwf
    obtain ⟨⟨-, ⟨rfl, -⟩, -⟩, -⟩ := hwf
    exact ⟨rfl, fun I => ptrEq_val I ints tl tr hl⟩
  · simp at ho

theorem sub_zero_iff (x y : BitVec w) : decide (x = y) = decide (x - y = 0) := by
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0 := fun h' => h (by grind)
    rw [decide_eq_false h, decide_eq_false this]

theorem term_rd_eq {x : Nat} {t t' : Term} (hV : ViewOk S V) (hx : S.term? x = some t)
    (hx' : S.term? (rd V x) = some t') : EqT t t' := by
  obtain ⟨t'', h1, h2⟩ := rd_ok hV hx
  rw [hx'] at h1; cases h1; exact h2

/-- An equation node l = r read through its arguments: its value is
whether the form of l - r is 0. -/
theorem eqn_ok (hS : StoreOk S) (hV : ViewOk S V) {a : Nat} {ea : Node} (he : S[a]? = some ea)
    (hop : isEqOp ea.term.op = true) {l0 r0 : Nat} (hargs : ea.args.toList = [l0, r0]) {fuel : Nat} {memo memo' : LMemo w}
    {d : LForm w} (hm : LMemoOk S w memo) (h : diffForm S V K fuel memo (rd V l0) (rd V r0) = some (d, memo')) :
    LMemoOk S w memo' ∧ ea.term.srt = .bool ∧ ∀ I, Arg.bool (val I ea.term) = decide (d.eval S I = 0) := by
  obtain ⟨hm', tx, ty, htx, hty, hsx, hsy, hd⟩ := diffForm_ok hS hV hm h
  have ha := hS.args he
  have hwf := (hS a ea he).1
  rw [hargs] at ha
  rcases het : ea.term with ⟨o, s, ts⟩
  rw [het] at ha hwf hop
  simp only [Term.op] at hop
  simp only [Term.args] at ha
  cases ha with | @cons _ tl _ _ hl ha2 =>
  cases ha2 with | @cons _ tr _ _ hr hnil =>
  cases hnil
  have el := term_rd_eq hV hl htx
  have er := term_rd_eq hV hr hty
  obtain ⟨hs, hv⟩ := eqop_val hop hwf (by rw [el.srt]; exact hsx) (by rw [er.srt]; exact hsy)
  subst hs
  refine ⟨hm', rfl, fun I => ?_⟩
  rw [hv I, el I, er I, hd I, sub_zero_iff]

theorem lit_val (I : Interp) (o : Op) (s : Srt) (ts : List Term) (hs : s = .bool) (ho : o = .true_ ∨ o = .false_) :
    Arg.bool (val I (.node o s ts)) = decide (o = .true_) := by
  subst hs
  rcases ho with rfl | rfl <;> rw [val_node] <;> simp [Sem.evalOp, Sem.boolOp]

/-- b decides the equation whose l - r has the form da. -/
theorem linEqB_ok (hS : StoreOk S) (hV : ViewOk S V) {fuel : Nat} {memo : LMemo w} {da : LForm w} {b : Nat}
    {eb : Node} (hb : S[b]? = some eb) (hm : LMemoOk S w memo) (h : linEqB S V K fuel memo da b = true) :
    eb.term.srt = .bool ∧ ∀ I, Arg.bool (val I eb.term) = decide (da.eval S I = 0) := by
  unfold linEqB at h
  rw [hb] at h
  simp only at h
  have hwf := (hS b eb hb).1
  split at h
  · next hop =>
    rcases het : eb.term with ⟨o, s, ts⟩
    rw [het] at hop hwf
    simp only [Term.op] at hop; subst hop
    simp only [Term.wf, opOk, Bool.and_eq_true, beq_iff_eq] at hwf
    have hs : s = .bool := hwf.1.2.1
    refine ⟨hs, fun I => ?_⟩
    rw [lit_val I _ _ _ hs (.inl rfl), LForm.eval_isZero S I h]
    simp
  · next hop =>
    rcases het : eb.term with ⟨o, s, ts⟩
    rw [het] at hop hwf
    simp only [Term.op] at hop; subst hop
    simp only [Term.wf, opOk, Bool.and_eq_true, beq_iff_eq] at hwf
    have hs : s = .bool := hwf.1.2.1
    refine ⟨hs, fun I => ?_⟩
    rw [lit_val I _ _ _ hs (.inr rfl)]
    simp only [bne_iff_ne, ne_eq] at h
    have hz := (zMinT_ok (fun m y hm => zl_ok (K := K) hS hV fuel m y hm) da.terms {} (fun n z hn => by simp at hn)).2 I
    have := ZL_refute hz h
    simp only [LForm.eval]; exact (decide_eq_false this).symm ▸ rfl
  · next _ _ lb0 rb0 hargs _ _ =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨heq, h⟩ := h
    split at h
    · next db m' hdb =>
      obtain ⟨-, hs, hv⟩ := eqn_ok hS hV hb heq hargs hm hdb
      refine ⟨hs, fun I => ?_⟩
      rw [hv I]
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl
      · rfl
      · rw [LForm.eval_neg]
        simp only [decide_eq_decide]
        constructor <;> intro h0 <;> grind
    · simp at h
  · simp at h

/-- The class lin is sound. -/
theorem lin_sound : ClassSound linProc := by
  intro x hS _ hV _ hab h
  obtain ⟨ea0, eb0, ha, hb, hsab⟩ := hab
  obtain ⟨ta', hta', hea⟩ := rd_ok hV (term?_of ha)
  obtain ⟨tb', htb', heb⟩ := rd_ok hV (term?_of hb)
  have hm0 : ∀ w, LMemoOk x.store w {} := fun w n f hn => by simp at hn
  refine ⟨ea0.term, eb0.term, term?_of ha, term?_of hb, fun I => ?_⟩
  rw [hea I, heb I]
  simp only [linProc] at h
  split at h
  · simp at h
  · next ea hea' =>
    have hta : ta' = ea.term := by simp [Store.term?, hea'] at hta'; exact hta'.symm
    subst hta
    split at h
    · next w hw =>
      split at h
      · next d m' hd =>
        obtain ⟨-, tx, ty, htx, hty, hsx, hsy, hv⟩ := diffForm_ok hS hV (hm0 w) hd
        rw [hta'] at htx; cases htx
        rw [htb'] at hty; cases hty
        have h0 := LForm.eval_isZero x.store I h
        rw [hv I] at h0
        exact bv_inj w I _ _ hsx hsy (by grind)
      · simp at h
    · split at h
      · next _ _ l0 r0 hargs =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨heq, h⟩ := h
        split at h
        · next o' w ts hl =>
          split at h
          · next da memo hda =>
            obtain ⟨hm1, hsa, hva⟩ := eqn_ok hS hV hea' heq hargs (hm0 w) hda
            obtain ⟨eb, heb'⟩ : ∃ eb, x.store[rd x.view x.b]? = some eb := by
              simp only [Store.term?, Option.map_eq_some_iff] at htb'
              obtain ⟨eb, h1, -⟩ := htb'; exact ⟨eb, h1⟩
            have htb : tb' = eb.term := by simp [Store.term?, heb'] at htb'; exact htb'.symm
            subst htb
            obtain ⟨hsb, hvb⟩ := linEqB_ok hS hV heb' hm1 h
            exact bool_inj I _ _ hsa hsb (by rw [hva I, hvb I])
          · simp at h
        · simp at h
      · simp at h

theorem fdiff_ok (hS : StoreOk S) (hV : ViewOk S V) {a0 b0 : Nat} {d : LForm w}
    (h : fdiff S V a0 b0 = some ⟨w, d⟩) (ha : (S.term? a0).isSome) (hb : (S.term? b0).isSome) :
    ∃ ta tb, S.term? a0 = some ta ∧ S.term? b0 = some tb ∧ ta.srt = .bv w ∧ tb.srt = .bv w ∧
      ∀ I, d.eval S I = Arg.bv w (val I ta) - Arg.bv w (val I tb) := by
  unfold fdiff at h
  split at h
  · next o w' ts hw' =>
    obtain ⟨⟨d', m'⟩, hd, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Sigma.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    simp only [heq_eq_eq] at hp; subst hp
    obtain ⟨-, tx, ty, htx, hty, hsx, hsy, hv⟩ := diffForm_ok hS hV (fun n f hn => by simp at hn) hd
    obtain ⟨ta, hta⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.mp hb
    have e1 := term_rd_eq hV hta htx
    have e2 := term_rd_eq hV htb hty
    exact ⟨ta, tb, hta, htb, by rw [e1.srt]; exact hsx, by rw [e2.srt]; exact hsy,
      fun I => by rw [hv I, e1 I, e2 I]⟩
  · simp at h

end

/-- The form of x - y for a compare (both nodes defined): `fdiff`. -/
def cmpForm (S : Store) (V : View) (x y : Nat) : Option ((w : Nat) × LForm w) :=
  if !((S.term? x).isSome && (S.term? y).isSome) then none else fdiff S V x y

/-- The decision of a form d of x - y: true when d is 0, false when its
constant has a one in the low t bits, t the least trailing-zero count of
its coefficients (w without terms). -/
def linDecideF {w : Nat} (d : LForm w) : Option Bool :=
  if d.isZero then some true
  else if d.const.toNat % 2 ^ (zMinT w (fun m _ => (0, m)) d.terms {}).1 != 0 then some false
  else none

/-- The index decision by linear forms, reading through view V (the
class array reads its indices through the step's view). -/
def linDecideV (S : Store) (V : View) (x y : Nat) : Option Bool :=
  match cmpForm S V x y with
  | some ⟨_, d⟩ => linDecideF d
  | none => none

theorem bv_val_eq {I : Interp} {t u : Term} {w : Nat} (ht : t.srt = .bv w) (hu : u.srt = .bv w) :
    val I t = val I u ↔ Arg.bv w (val I t) = Arg.bv w (val I u) := by
  constructor
  · intro h; rw [h]
  · intro h
    rw [← sigma_as (val I t) ht, ← sigma_as (val I u) hu]
    simp only [Arg.bv] at h
    rw [h]

/-- `cmpForm`: the compare of x and y is whether the form is 0. -/
theorem cmpForm_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {x y w : Nat} {d : LForm w}
    (h : cmpForm S V x y = some ⟨w, d⟩) :
    ∃ tx ty, S.term? x = some tx ∧ S.term? y = some ty ∧ tx.srt = .bv w ∧ ty.srt = .bv w ∧
      ∀ I, (val I tx = val I ty ↔ d.eval S I = 0) := by
  unfold cmpForm at h
  by_cases hxy : ((S.term? x).isSome && (S.term? y).isSome) = true
  · simp only [hxy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hxy
    obtain ⟨tx, ty, htx, hty, hsx, hsy, hv⟩ := fdiff_ok hS hV h hxy.1 hxy.2
    refine ⟨tx, ty, htx, hty, hsx, hsy, fun I => ?_⟩
    rw [bv_val_eq hsx hsy, hv I]
    exact decide_eq_decide.mp (sub_zero_iff _ _)
  · simp only [Bool.not_eq_true] at hxy
    simp [hxy] at h

/-- `linDecideF`: a decision of d = 0. -/
theorem linDecideF_ok {S : Store} {w : Nat} {d : LForm w} {b : Bool} (h : linDecideF d = some b) (I : Interp) :
    (d.eval S I = 0 ↔ b = true) := by
  unfold linDecideF at h
  split at h
  · next hz =>
    simp only [Option.some.injEq] at h; subst h
    simp only [iff_true]
    exact LForm.eval_isZero (S := S) (I := I) hz
  · split at h
    · next hc =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.false_eq_true, iff_false]
      intro h0
      simp only [bne_iff_ne, ne_eq] at hc
      have hz := (zMinT_ok (S := S) (w := w) (rec := fun m _ => (0, m))
        (fun m y hm => ⟨hm, fun I => ZL_zero_bits _⟩) d.terms {} (fun n z hn => by simp at hn)).2 I
      exact ZL_refute hz hc (by simpa [LForm.eval] using h0)
    · simp at h

/-- Some true only for nodes of one value under every interpretation,
some false only for nodes of two values under every one. -/
theorem linDecideV_sound {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {x y : Nat} {b : Bool}
    (h : linDecideV S V x y = some b) :
    ∃ tx ty, S.term? x = some tx ∧ S.term? y = some ty ∧ tx.srt = ty.srt ∧ ∀ I, (val I tx = val I ty ↔ b = true) := by
  unfold linDecideV at h
  split at h
  · next w d hd =>
    obtain ⟨tx, ty, htx, hty, hsx, hsy, hv⟩ := cmpForm_ok hS hV hd
    exact ⟨tx, ty, htx, hty, by rw [hsx, hsy], fun I => (hv I).trans (linDecideF_ok h I)⟩
  · simp at h

section
variable {S : Store} {V : View} {w : Nat} {K : Wd w}

theorem termsOf_two {a b : Nat} {ta tb : Term} (ha : S.term? a = some ta) (hb : S.term? b = some tb) :
    termsOf S [a, b] = some [ta, tb] := by
  simp only [Store.term?, Option.map_eq_some_iff] at ha hb
  obtain ⟨ea, ha, rfl⟩ := ha
  obtain ⟨eb, hb, rfl⟩ := hb
  simp [termsOf, ha, hb]

/-- The class lin of f steps is sound. -/
theorem linF_sound : FactSound linFProc := by
  intro x hS _ hV _ _ hw h
  have hdef : ∀ n ∈ x.args.toList, (x.store.term? n).isSome := by
    intro n hn
    simp only [bvOneWidth] at hw
    split at hw
    · next w rest hl =>
      have := congrArg (fun l => (n, l)) hl
      have hmem : (x.store.term? n).map Term.srt ∈ some (Srt.bv w) :: rest := by
        rw [← hl]; exact List.mem_map_of_mem hn
      simp only [List.mem_cons] at hmem
      rcases hmem with h1 | h1
      · cases h2 : x.store.term? n <;> simp_all
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hw
        have := hw.2 _ h1
        cases h2 : x.store.term? n <;> simp_all
    · simp at hw
  unfold linFProc at h
  split at h
  · next a0 b0 c hk hargs hints =>
    split at h
    · next w d hd =>
      obtain ⟨ta, tb, hta, htb, hsa, hsb, hv⟩ := fdiff_ok hS hV hd
        (hdef a0 (by rw [hargs]; simp)) (hdef b0 (by rw [hargs]; simp))
      refine ⟨[ta, tb], by rw [hargs]; exact termsOf_two hta htb, fun I => ?_⟩
      rw [hk, hints]
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      refine ⟨w, hsa, hsb, ?_⟩
      rw [← hv I]
      simp [LForm.eval, h.1, h.2, tsum]
    · simp at h
  · next a0 b0 hk hargs hints =>
    split at h
    · next w d hd =>
      obtain ⟨ta, tb, hta, htb, hsa, hsb, hv⟩ := fdiff_ok hS hV hd
        (hdef a0 (by rw [hargs]; simp)) (hdef b0 (by rw [hargs]; simp))
      refine ⟨[ta, tb], by rw [hargs]; exact termsOf_two hta htb, fun I => ?_⟩
      rw [hk, hints]
      intro heq
      simp only [bne_iff_ne, ne_eq] at h
      have hz := (zMinT_ok (S := x.store) (w := w) (rec := fun m _ => (0, m))
        (fun m y hm => ⟨hm, fun I => ZL_zero_bits _⟩) d.terms {} (fun n z hn => by simp at hn)).2 I
      have h0 := ZL_refute hz h
      apply h0
      have : d.eval x.store I = 0 := by rw [hv I, heq]; grind
      simpa [LForm.eval] using this
    · simp at h
  · simp at h

end

end ArenaReplay.V
