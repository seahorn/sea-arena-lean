-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class cmp (docs/Proof.md, "The verified classes", cmp): Boolean
combinations of comparisons of views of one base term with numerals
(arena-check.py `check_cmp`, `cmp_atom`, `cmp_bit`, crun on the step's
view).

a and b (read) are not / and / or of atoms and Boolean literals. An atom
(`cAtom`) is an order, = or distinct of a numeral and a view of a base
term t: [extract hi lo of] [t + kf, a bvadd of t and one numeral, read
as t, else] t; it holds iff rel(((((v + kf) mod 2^w) >> lo) mod 2^m + ks)
mod 2^m, c), v the value of t, m the width of the view, ks = 2^(m-1) for a
signed order (which makes it the unsigned order of value + 2^(m-1) and
c + 2^(m-1)). All atoms must read one base of width w.

Each atom is a bit-serial automaton over the bits of v (`cstep`: the
ripple carry of + kf from bit 0, the ripple carry of + ks from bit lo,
and the order of the sum bits against c from the least significant bit
up); `crun_final`: after w bits its order code is the compare above. The
class explores the state vectors of all atoms together over the w bits
(`cexplore`: each level the successors of the previous one under bit 0
and 1, at most `cmpStates`), and a and b must have one value at the atom
values of every final vector. `cexplore_covers`: every v reaches a vector
of every level, so under every interpretation a and b have one value.
-/
import ArenaReplay.V.Subst
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## The automaton -/

def bt (x i : Nat) : Nat := x / 2 ^ i % 2

def oc (a b : Nat) : Nat := if a < b then 1 else if a = b then 0 else 2

theorem bt_le (x i : Nat) : bt x i ≤ 1 := by unfold bt; omega

theorem mod_succ (x i : Nat) : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * bt x i := by
  unfold bt; exact Nat.mod_pow_succ

theorem add_div (a b i : Nat) : (a + b) / 2 ^ i = a / 2 ^ i + b / 2 ^ i + (a % 2 ^ i + b % 2 ^ i) / 2 ^ i := by
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  have ha := Nat.div_add_mod a (2 ^ i)
  have hb := Nat.div_add_mod b (2 ^ i)
  have e : a + b = (a % 2 ^ i + b % 2 ^ i) + 2 ^ i * (a / 2 ^ i + b / 2 ^ i) := by
    rw [Nat.mul_add]; omega
  rw [e, Nat.add_mul_div_left _ _ hp]; omega

theorem add_bit (a b i : Nat) : bt (a + b) i = (bt a i + bt b i + (a % 2 ^ i + b % 2 ^ i) / 2 ^ i) % 2 := by
  unfold bt; rw [add_div]; omega

theorem add_carry (a b i : Nat) :
    (a % 2 ^ (i + 1) + b % 2 ^ (i + 1)) / 2 ^ (i + 1) = (bt a i + bt b i + (a % 2 ^ i + b % 2 ^ i) / 2 ^ i) / 2 := by
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [mod_succ a, mod_succ b, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have e : a % 2 ^ i + 2 ^ i * bt a i + (b % 2 ^ i + 2 ^ i * bt b i)
      = (a % 2 ^ i + b % 2 ^ i) + 2 ^ i * (bt a i + bt b i) := by rw [Nat.mul_add]; omega
  rw [e, Nat.add_mul_div_left _ _ hp]; congr 1; omega

theorem oc_lt {a b : Nat} (h : a < b) : oc a b = 1 := by unfold oc; simp [h]
theorem oc_eq {a b : Nat} (h : a = b) : oc a b = 0 := by unfold oc; simp [h]
theorem oc_gt {a b : Nat} (h : b < a) : oc a b = 2 := by
  have h1 : ¬ a < b := by omega
  have h2 : ¬ a = b := by omega
  unfold oc; simp [h1, h2]

theorem cmp_bit (y c j : Nat) :
    oc (y % 2 ^ (j + 1)) (c % 2 ^ (j + 1)) =
      if bt y j = bt c j then oc (y % 2 ^ j) (c % 2 ^ j) else if bt y j < bt c j then 1 else 2 := by
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  have hy : y % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
  have hc : c % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
  rw [mod_succ y, mod_succ c]
  have h1 := bt_le y j
  have h2 := bt_le c j
  generalize bt y j = p at *
  generalize bt c j = q at *
  generalize 2 ^ j = P at *
  generalize y % P = Y at *
  generalize c % P = C at *
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · simp
  · rw [oc_lt (by omega)]; simp
  · rw [oc_gt (by omega)]; simp
  · simp only [Nat.mul_one, ite_true]
    rcases Nat.lt_trichotomy Y C with h | h | h
    · rw [oc_lt h, oc_lt (by omega)]
    · rw [oc_eq h, oc_eq (by omega)]
    · rw [oc_gt h, oc_gt (by omega)]

/-- A comparison atom over a base value v of width w: it holds iff
rel(((((v + kf) mod 2^w) >> lo) mod 2^m + ks) mod 2^m vs c), m = hi - lo + 1
(rel: 0 <, 1 <=, 2 >, 3 >=, 4 =, 5 distinct). -/
structure CAtom where
  kf : Nat
  lo : Nat
  hi : Nat
  ks : Nat
  c : Nat
  rel : Nat
  deriving DecidableEq, Hashable, Repr

/-- The state after a prefix of the bits: the carries of + kf and of + ks,
the order code of the bits compared so far. -/
structure CSt where
  cf : Nat
  cs : Nat
  o : Nat
  deriving DecidableEq, Hashable, Repr

def cstep (a : CAtom) (s : CSt) (i b : Nat) : CSt :=
  if a.hi < i then s else
  let t := b + bt a.kf i + s.cf
  if i < a.lo then { s with cf := t / 2 } else
  let j := i - a.lo
  let u := t % 2 + bt a.ks j + s.cs
  { cf := t / 2, cs := u / 2,
    o := if u % 2 = bt a.c j then s.o else if u % 2 < bt a.c j then 1 else 2 }

def cinit : CSt := ⟨0, 0, 0⟩

/-- The state of atom a after bits 0..i-1 of v. -/
def crun (a : CAtom) (v : Nat) : Nat → CSt
  | 0 => cinit
  | i + 1 => cstep a (crun a v i) i (bt v i)

theorem bt_div (x lo j : Nat) : bt (x / 2 ^ lo) j = bt x (lo + j) := by
  unfold bt; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- The invariant: after i ≤ hi + 1 bits, the carries and the order of the
low i - lo bits of the slice plus ks against c. -/
theorem crun_inv (a : CAtom) (v : Nat) : ∀ i, i ≤ a.hi + 1 →
    (crun a v i).cf = (v % 2 ^ i + a.kf % 2 ^ i) / 2 ^ i ∧
    (crun a v i).cs = ((v + a.kf) / 2 ^ a.lo % 2 ^ (i - a.lo) + a.ks % 2 ^ (i - a.lo)) / 2 ^ (i - a.lo) ∧
    (crun a v i).o = oc (((v + a.kf) / 2 ^ a.lo + a.ks) % 2 ^ (i - a.lo)) (a.c % 2 ^ (i - a.lo)) := by
  intro i
  induction i with
  | zero => intro _; simp [crun, cinit, oc, Nat.mod_one]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    simp only [crun, cstep]
    rw [if_neg (by omega)]
    have hc : (bt v i + bt a.kf i + (crun a v i).cf) / 2 = (v % 2 ^ (i + 1) + a.kf % 2 ^ (i + 1)) / 2 ^ (i + 1) := by
      rw [add_carry, h1]
    by_cases hl : i < a.lo
    · rw [if_pos hl]
      refine ⟨hc, ?_, ?_⟩
      · rw [show i + 1 - a.lo = 0 by omega]; simp [h2, show i - a.lo = 0 by omega]
      · rw [show i + 1 - a.lo = 0 by omega]; simp [h3, show i - a.lo = 0 by omega]
    · rw [if_neg hl]
      have hj : i + 1 - a.lo = (i - a.lo) + 1 := by omega
      have hsb : (bt v i + bt a.kf i + (crun a v i).cf) % 2 = bt ((v + a.kf) / 2 ^ a.lo) (i - a.lo) := by
        rw [bt_div, show a.lo + (i - a.lo) = i by omega, add_bit, h1]
      refine ⟨hc, ?_, ?_⟩
      · simp only [hsb, h2, hj]; rw [add_carry]
      · simp only [hsb, h2, h3, hj]
        rw [cmp_bit, ← add_bit]

theorem crun_after (a : CAtom) (v : Nat) : ∀ k, crun a v (a.hi + 1 + k) = crun a v (a.hi + 1) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show a.hi + 1 + (k + 1) = (a.hi + 1 + k) + 1 by omega]
    show cstep a (crun a v (a.hi + 1 + k)) (a.hi + 1 + k) (bt v (a.hi + 1 + k)) = _
    unfold cstep; rw [if_pos (by omega), ih]

/-- The order code of the atom's compare after all w bits of v. -/
theorem crun_final (a : CAtom) (v w : Nat) (hlo : a.lo ≤ a.hi) (hw : a.hi < w) :
    (crun a v w).o = oc ((((v + a.kf) % 2 ^ w) / 2 ^ a.lo % 2 ^ (a.hi - a.lo + 1) + a.ks)
      % 2 ^ (a.hi - a.lo + 1)) (a.c % 2 ^ (a.hi - a.lo + 1)) := by
  have e := crun_after a v (w - (a.hi + 1))
  rw [show a.hi + 1 + (w - (a.hi + 1)) = w by omega] at e
  rw [e, (crun_inv a v (a.hi + 1) (Nat.le_refl _)).2.2, show a.hi + 1 - a.lo = a.hi - a.lo + 1 by omega]
  generalize hm : a.hi - a.lo + 1 = m
  have hs : (v + a.kf) % 2 ^ w / 2 ^ a.lo % 2 ^ m = (v + a.kf) / 2 ^ a.lo % 2 ^ m := by
    have hw' : w = a.lo + (w - a.lo) := by omega
    rw [hw', Nat.pow_add, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  rw [hs, Nat.mod_add_mod]

/-- The state vectors of the atoms one bit further: under bit 0 and 1. -/
def csuccs (as : List CAtom) (i : Nat) (st : List CSt) : List (List CSt) :=
  [0, 1].map fun b => List.zipWith (fun a s => cstep a s i b) as st

def cnext (as : List CAtom) (i : Nat) (S : HashSet (List CSt)) : HashSet (List CSt) :=
  (S.toList.flatMap (csuccs as i)).foldl (fun acc x => acc.insert x) ∅

/-- The bound of the state vectors per level (arena-check.py CMP_STATES). -/
def cmpStates : Nat := 4096

/-- The reachable state vectors after i bits, if every level has at most
cmpStates. -/
def cexplore (as : List CAtom) : Nat → Option (HashSet (List CSt))
  | 0 => some ((∅ : HashSet (List CSt)).insert (as.map fun _ => cinit))
  | i + 1 => match cexplore as i with
    | some S => let T := cnext as i S; if T.size ≤ cmpStates then some T else none
    | none => none

theorem foldl_insert_mem {l : List (List CSt)} {x : List CSt} :
    ∀ (acc : HashSet (List CSt)), (x ∈ l ∨ x ∈ acc) → x ∈ l.foldl (fun acc x => acc.insert x) acc := by
  induction l with
  | nil => intro acc h; simpa using h
  | cons y l ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (HashSet.mem_insert.mpr (.inl (beq_self_eq_true _)))
      · exact .inl h
    · exact .inr (HashSet.mem_insert.mpr (.inr h))

theorem zipWith_map_crun (as : List CAtom) (v i b : Nat) :
    List.zipWith (fun a s => cstep a s i b) as (as.map fun a => crun a v i) = as.map fun a => cstep a (crun a v i) i b := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Every value v of the base reaches a state vector of every level. -/
theorem cexplore_covers (as : List CAtom) (v : Nat) : ∀ i S, cexplore as i = some S → (as.map fun a => crun a v i) ∈ S := by
  intro i
  induction i with
  | zero =>
    intro S h; simp only [cexplore, Option.some.injEq] at h; subst h
    exact HashSet.mem_insert.mpr (.inl (by simp [crun]))
  | succ i ih =>
    intro S h
    simp only [cexplore] at h
    split at h
    · next S0 h0 =>
      split at h
      · simp only [Option.some.injEq] at h; subst h
        apply foldl_insert_mem; left
        refine List.mem_flatMap.mpr ⟨_, HashSet.mem_toList.mpr (ih S0 h0), ?_⟩
        have hb := bt_le v i
        simp only [csuccs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, zipWith_map_crun]
        rcases (by omega : bt v i = 0 ∨ bt v i = 1) with hb | hb
        · left; simp [crun, hb]
        · right; simp [crun, hb]
      · simp at h
    · simp at h

/-! ## The procedure -/

/-- The numeral of a node read through the view. -/
def cNum (S : Store) (V : View) (x : Nat) : Option Nat :=
  match S[rd V x]? with
  | some e => match e.term.op with
    | .num v => some v
    | _ => none
  | none => none

/-- A comparison's relation code (0 <, 1 <=, 2 >, 3 >=, 4 =, 5 distinct)
and whether it is signed. -/
def cRel : Op → Option (Nat × Bool)
  | .bvult => some (0, false) | .bvule => some (1, false)
  | .bvugt => some (2, false) | .bvuge => some (3, false)
  | .bvslt => some (0, true) | .bvsle => some (1, true)
  | .bvsgt => some (2, true) | .bvsge => some (3, true)
  | .eq => some (4, false) | .distinct => some (5, false)
  | _ => none

/-- The relation with its sides swapped. -/
def cFlip : Nat → Nat
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | r => r

def cWidth (S : Store) (n : Nat) : Nat :=
  match S[n]? with
  | some e => e.term.srt.width
  | none => 0

/-- A read operand o as a slice: extract hi lo z as (z read, lo), else (o, 0). -/
def cSlice (S : Store) (V : View) (o : Nat) : Nat × Nat :=
  match S[o]? with
  | some e => match e.term.op, e.args.toList with
    | .extract _ lo, [z] => (rd V z, lo)
    | _, _ => (o, 0)
  | none => (o, 0)

/-- A read node q as base plus offset: a bvadd of p and one numeral k as
(p read, k), else (q, 0). -/
def cBase (S : Store) (V : View) (q : Nat) : Nat × Nat :=
  match S[q]? with
  | some e => match e.term.op, e.args.toList with
    | .bvadd, [p, r] => match cNum S V p, cNum S V r with
      | none, some k => (rd V p, k)
      | some k, none => (rd V r, k)
      | _, _ => (q, 0)
    | _, _ => (q, 0)
  | none => (q, 0)

/-- The atom of operand o (read) against the numeral c, relation r. -/
def cBuild (S : Store) (V : View) (o c r : Nat) (sg : Bool) : Option (Nat × Nat × CAtom) :=
  let m := cWidth S o
  let q := cSlice S V o
  let b := cBase S V q.1
  let w := cWidth S b.1
  if 0 < m ∧ q.2 + m ≤ w then
    let ks := if sg then 2 ^ (m - 1) else 0
    some (b.1, w, ⟨b.2 % 2 ^ w, q.2, q.2 + m - 1, ks, (c + ks) % 2 ^ m, r⟩)
  else none

/-- The atom of a read comparison node n: (base, base width, atom). -/
def cAtom (S : Store) (V : View) (n : Nat) : Option (Nat × Nat × CAtom) :=
  match S[n]? with
  | none => none
  | some e => match cRel e.term.op, e.args.toList with
    | some (r, sg), [x, y] =>
      match cNum S V x, cNum S V y with
      | none, some c => cBuild S V (rd V x) c r sg
      | some c, none => cBuild S V (rd V y) c (cFlip r) sg
      | _, _ => none
    | _, _ => none

/-- An atom of the step: its read node, base, base width and automaton. -/
abbrev CEnt := Nat × Nat × Nat × CAtom

/-- The atoms below a read node, through not / and / or (Boolean literals
are no atoms); none when a leaf is not an atom or the depth runs out. -/
def cCollect (S : Store) (V : View) : Nat → Nat → Option (List CEnt)
  | 0, _ => none
  | fuel + 1, n =>
    match S[n]? with
    | none => none
    | some e => match e.term.op with
      | .true_ | .false_ => some []
      | .not | .and | .or => (e.args.toList.mapM fun y => cCollect S V fuel (rd V y)).map List.flatten
      | _ => (cAtom S V n).map fun (b, w, a) => [(n, b, w, a)]

/-- The relation code on an order code. -/
def relHolds (r o : Nat) : Bool :=
  match r with
  | 0 => o == 1 | 1 => o != 2 | 2 => o == 2 | 3 => o != 1 | 4 => o == 0 | 5 => o != 0
  | _ => false

/-- The value of a read node under the atom values asg, through not / and
/ or and the Boolean literals. -/
def cEval (S : Store) (V : View) (asg : Nat → Option Bool) : Nat → Nat → Option Bool
  | 0, _ => none
  | fuel + 1, n =>
    match S[n]? with
    | none => none
    | some e => match e.term.op with
      | .true_ => some true
      | .false_ => some false
      | .not | .and | .or =>
        (e.args.toList.mapM fun y => cEval S V asg fuel (rd V y)).map fun bs =>
          match e.term.op with
          | .not => !((bs[0]?).getD false)
          | .and => fold1 (· && ·) false bs
          | _ => fold1 (· || ·) false bs
      | _ => asg n

/-- The atom values of a final state vector. -/
def cAsg (es : List CEnt) (st : List CSt) (n : Nat) : Option Bool :=
  ((es.zip st).find? fun p => p.1.1 == n).map fun p => relHolds p.1.2.2.2.rel p.2.o

/-- The bound of the atoms of a step (with repeats). -/
def cmpAtoms : Nat := 128

/-- The depth of not / and / or that the class reads. -/
def cmpDepth : Nat := 16

/-- The class cmp. -/
def cmpProc (x : ClassIn) : Bool :=
  let S := x.store
  let V := x.view
  let a := rd V x.a
  let b := rd V x.b
  match cCollect S V cmpDepth a, cCollect S V cmpDepth b with
  | some ea, some eb =>
    let es := ea ++ eb
    let w := (es.head?.map fun p => p.2.2.1).getD 0
    let bs := (es.head?.map fun p => p.2.1).getD 0
    if es.length ≤ cmpAtoms ∧ es.all (fun p => p.2.1 == bs && p.2.2.1 == w && decide (p.2.2.2.hi < w)) then
      match cexplore (es.map fun p => p.2.2.2) w with
      | some T => T.toList.all fun st =>
          match cEval S V (cAsg es st) cmpDepth a, cEval S V (cAsg es st) cmpDepth b with
          | some p, some q => p == q
          | _, _ => false
      | none => false
    else false
  | _, _ => false

/-! ## Reading the views -/

theorem argbv_mk' {U : Type} [Inhabited U] (m : Nat) (X : BitVec m) : Arg.bv m (⟨.bv m, X⟩ : Arg U) = X := by
  simp [Arg.bv, Arg.as]

theorem argbv_val {U : Type} [Inhabited U] (m : Nat) (X : Srt.Val U (.bv m)) : Arg.bv m (⟨.bv m, X⟩ : Arg U) = X := by
  simp [Arg.bv, Arg.as]; rfl


section
variable {S : Store} {V : View}

/-- The interpretation with nothing in it (sorts only). -/
def iUnit : Interp := ⟨Unit, (), inferInstance, fun _ _ => default, fun _ _ _ => default⟩

theorem rd_srt (hV : ViewOk S V) (x : Nat) : (tm S (rd V x)).srt = (tm S x).srt := by
  have := congrArg Sigma.fst (rd_val hV iUnit x); exact this

theorem tm_bv {I : Interp} {t : Term} {m : Nat} (h : t.srt = .bv m) : val I t = ⟨.bv m, Arg.bv m (val I t)⟩ :=
  (sigma_as (val I t) h).symm

theorem cWidth_tm (n : Nat) : cWidth S n = (tm S n).srt.width := by
  unfold cWidth tm Store.term?; cases S[n]? <;> rfl

/-- A numeral read through the view: its width and value. -/
theorem cNum_ok (hS : StoreOk S) (hV : ViewOk S V) {x v : Nat} (h : cNum S V x = some v) :
    ∃ m, (tm S x).srt = .bv m ∧ v < 2 ^ m ∧ ∀ I, Arg.bv m (val I (tm S x)) = BitVec.ofNat m v := by
  unfold cNum at h
  split at h
  · next e he =>
    split at h
    · next v' hop =>
      simp only [Option.some.injEq] at h; subst h
      have hwf := wf_of hS he
      rcases hte : e.term with ⟨o, srt, ts⟩
      rw [hte] at hwf hop; simp only [Term.op] at hop; subst hop
      have hok := opOk_of_wf hwf
      cases srt with
      | bv m =>
        simp only [opOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        refine ⟨m, ?_, hok.2.2, fun I => ?_⟩
        · rw [← rd_srt hV x, tm_of (term?_of he), hte]; rfl
        · rw [← rd_val hV I x, tm_of (term?_of he), hte, val_node]
          simp [Sem.evalOp, Sem.bvOp, Arg.bv, Arg.as]
      | bool => simp [opOk] at hok
      | other => simp [opOk] at hok
      | array => simp [opOk] at hok
    · simp at h
  · simp at h
end

section
variable {S : Store} {V : View}

theorem rd_def (hV : ViewOk S V) {x : Nat} {e : Node} (h : S[x]? = some e) : ∃ e', S[rd V x]? = some e' := by
  obtain ⟨t, ht, -⟩ := rd_ok hV (term?_of h)
  simp only [Store.term?, Option.map_eq_some_iff] at ht
  obtain ⟨e', he', -⟩ := ht; exact ⟨e', he'⟩

/-- A read node q of width w is its base b plus k (cBase). -/
theorem cBase_ok (hS : StoreOk S) (hV : ViewOk S V) {q w : Nat} {e : Node} (he : S[q]? = some e)
    (hw : e.term.srt = .bv w) :
    (tm S (cBase S V q).1).srt = .bv w ∧ ∀ I, (Arg.bv w (val I (tm S q))).toNat =
      ((Arg.bv w (val I (tm S (cBase S V q).1))).toNat + (cBase S V q).2) % 2 ^ w := by
  have hq : tm S q = e.term := tm_of (term?_of he)
  have dflt : (tm S q).srt = .bv w ∧ ∀ I, (Arg.bv w (val I (tm S q))).toNat =
      ((Arg.bv w (val I (tm S q))).toNat + 0) % 2 ^ w :=
    ⟨by rw [hq, hw], fun I => by rw [Nat.add_zero, Nat.mod_eq_of_lt (BitVec.isLt _)]⟩
  unfold cBase
  rw [he]; simp only
  split
  · next p r hop hargs =>
    have hall := hS.args he
    rw [hargs] at hall
    rcases hte : e.term with ⟨o, srt, ts⟩
    rw [hte] at hop hw hall hq; simp only [Term.op, Term.srt, Term.args] at hop hw hall; subst hop; subst hw
    rcases hall with _ | ⟨hp, _ | ⟨hr, hnil⟩⟩; cases hnil
    rename_i tp tr
    have hok := opOk_of_wf (hte ▸ wf_of hS he)
    simp only [opOk, allBv, List.map, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at hok
    obtain ⟨-, -, hps, hrs⟩ := hok
    have hpt : tm S p = tp := tm_of hp
    have hrt : tm S r = tr := tm_of hr
    have hval : ∀ I, Arg.bv w (val I (tm S q)) = Arg.bv w (val I tp) + Arg.bv w (val I tr) := by
      intro I
      rw [hq, val_node]
      simp only [List.map]
      rw [tm_bv (I := I) hps, tm_bv (I := I) hrs]
      simp only [Sem.evalOp, Sem.bvOp, List.map, argbv_mk', fold1, List.foldl]
    split
    · next k hp0 hk =>
      obtain ⟨m, hm, hkm, hkv⟩ := cNum_ok hS hV hk
      rw [hrt, hrs] at hm; cases hm
      refine ⟨by rw [rd_srt hV, hpt, hps], fun I => ?_⟩
      rw [hval, BitVec.toNat_add, rd_val hV, hpt, ← hrt, hkv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkm]
    · next k hk hr0 =>
      obtain ⟨m, hm, hkm, hkv⟩ := cNum_ok hS hV hk
      rw [hpt, hps] at hm; cases hm
      refine ⟨by rw [rd_srt hV, hrt, hrs], fun I => ?_⟩
      rw [hval, BitVec.toNat_add, rd_val hV, hrt, ← hpt, hkv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkm,
        Nat.add_comm]
    · exact dflt
  · exact dflt

/-- A read operand o of width m is bits lo.. of q (cSlice). -/
theorem cSlice_ok (hS : StoreOk S) (hV : ViewOk S V) {o m : Nat} {e : Node} (he : S[o]? = some e)
    (hm : e.term.srt = .bv m) :
    ∃ eq wq, S[(cSlice S V o).1]? = some eq ∧ eq.term.srt = .bv wq ∧ (cSlice S V o).2 + m ≤ wq ∧
      ∀ I, (Arg.bv m (val I (tm S o))).toNat = (Arg.bv wq (val I (tm S (cSlice S V o).1))).toNat /
        2 ^ (cSlice S V o).2 % 2 ^ m := by
  have ho : tm S o = e.term := tm_of (term?_of he)
  unfold cSlice
  rw [he]; simp only
  split
  · next hi lo z hop hargs =>
    have hall := hS.args he
    rw [hargs] at hall
    rcases hte : e.term with ⟨op, srt, ts⟩
    rw [hte] at hop hm hall ho; simp only [Term.op, Term.srt, Term.args] at hop hm hall; subst hop; subst hm
    rcases hall with _ | ⟨hz, hnil⟩; cases hnil
    rename_i tz
    have hok := opOk_of_wf (hte ▸ wf_of hS he)
    rcases htz : tz.srt with _ | v | _ <;> simp only [opOk, List.map, htz, Bool.and_eq_true, Srt.ok,
      List.all_cons, List.all_nil, Bool.and_true, reduceCtorEq, decide_eq_true_eq, beq_iff_eq] at hok
    all_goals try (exact absurd hok.2 id)
    obtain ⟨-, hlo, hhi, hmw⟩ := hok
    have hzd : ∃ ez, S[z]? = some ez := by
      simp only [Store.term?, Option.map_eq_some_iff] at hz; obtain ⟨ez, h1, -⟩ := hz; exact ⟨ez, h1⟩
    obtain ⟨ez, hez⟩ := hzd
    obtain ⟨e', he'⟩ := rd_def hV hez
    have hs' : e'.term.srt = .bv v := by
      rw [← tm_of (term?_of he'), rd_srt hV, tm_of hz, htz]
    refine ⟨e', v, he', hs', by omega, fun I => ?_⟩
    rw [ho, val_node, rd_val hV, tm_of hz]
    simp only [List.map]
    rw [tm_bv (I := I) htz]
    simp only [Sem.evalOp, Sem.bvOp, argbv_mk', Srt.width]
    simp only [ite_true, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · refine ⟨e, m, he, hm, by omega, fun I => ?_⟩
    rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (BitVec.isLt _)]
end

section
variable {S : Store} {V : View}

theorem srt_of_width {t : Term} {m : Nat} (h : t.srt.width = m) (hm : 0 < m) : t.srt = .bv m := by
  rcases ht : t.srt with _ | v | _ <;> rw [ht] at h <;> simp [Srt.width] at h <;> first | omega | rw [h]

/-- The operand of an atom: a read node o of width m is the slice of its
base plus offset. -/
theorem opnd_ok (hS : StoreOk S) (hV : ViewOk S V) {o m : Nat} {e : Node} (he : S[o]? = some e)
    (hm : e.term.srt = .bv m) :
    let q := cSlice S V o
    let b := cBase S V q.1
    q.2 + m ≤ cWidth S b.1 ∧ ∀ I, (Arg.bv m (val I (tm S o))).toNat =
      ((Arg.bv (cWidth S b.1) (val I (tm S b.1))).toNat + b.2 % 2 ^ cWidth S b.1) % 2 ^ cWidth S b.1
        / 2 ^ q.2 % 2 ^ m := by
  intro q b
  obtain ⟨eq, wq, heq, hwq, hle, hval⟩ := cSlice_ok hS hV he hm
  obtain ⟨hbs, hbv⟩ := cBase_ok hS hV heq hwq
  have hw : cWidth S b.1 = wq := by rw [cWidth_tm, hbs]; rfl
  refine ⟨by rw [hw]; exact hle, fun I => ?_⟩
  rw [hw, hval I, hbv I, Nat.add_mod_mod]
end

/-! ## The comparisons -/

theorem shift_mod {a H : Nat} (ha : a < 2 * H) : (a + H) % (2 * H) = if a < H then a + H else a - H := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem slt_nat {m : Nat} (hm : 0 < m) (X Y : BitVec m) :
    X.slt Y = decide ((X.toNat + 2 ^ (m - 1)) % 2 ^ m < (Y.toNat + 2 ^ (m - 1)) % 2 ^ m) := by
  have hM : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hx := X.isLt
  have hy := Y.isLt
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, decide_eq_true_iff]
  generalize 2 ^ (m - 1) = H at *
  rw [hM] at hx hy ⊢
  generalize X.toNat = a at *
  generalize Y.toNat = b at *
  rw [shift_mod hx, shift_mod hy]
  by_cases h1 : a < H <;> by_cases h2 : b < H <;> simp only [h1, h2, ite_true, ite_false] <;>
    (repeat' split) <;> omega

theorem sle_nat {m : Nat} (hm : 0 < m) (X Y : BitVec m) :
    X.sle Y = decide ((X.toNat + 2 ^ (m - 1)) % 2 ^ m ≤ (Y.toNat + 2 ^ (m - 1)) % 2 ^ m) := by
  rw [BitVec.sle_eq_not_slt, slt_nat hm, Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega

theorem relHolds_oc (a b : Nat) :
    relHolds 0 (oc a b) = decide (a < b) ∧ relHolds 1 (oc a b) = decide (a ≤ b) ∧
    relHolds 2 (oc a b) = decide (b < a) ∧ relHolds 3 (oc a b) = decide (b ≤ a) ∧
    relHolds 4 (oc a b) = decide (a = b) ∧ relHolds 5 (oc a b) = !decide (a = b) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [oc_lt h]; simp [relHolds]; omega
  · rw [oc_eq h]; simp [relHolds, h]
  · rw [oc_gt h]; simp [relHolds]; omega

theorem relHolds_flip {r : Nat} (hr : r ≤ 5) (a b : Nat) : relHolds (cFlip r) (oc a b) = relHolds r (oc b a) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := relHolds_oc a b
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := relHolds_oc b a
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [cFlip, h0, h1, h2, h3, h4, h5, g0, g1, g2, g3, g4, g5] <;> simp [eq_comm]

theorem cRel_le {o : Op} {r : Nat} {sg : Bool} (h : cRel o = some (r, sg)) : r ≤ 5 := by
  cases o <;> simp [cRel] at h <;> omega

/-- The compared value: + 2^(m-1) for a signed order. -/
def ctr (m : Nat) (sg : Bool) (z : Nat) : Nat := (z + if sg then 2 ^ (m - 1) else 0) % 2 ^ m

section
variable {U : Type} [Inhabited U] [DecidableEq U]

omit [DecidableEq U] in
theorem argbv_mk (m : Nat) (X : BitVec m) : Arg.bv m (⟨.bv m, X⟩ : Arg U) = X := by
  simp [Arg.bv, Arg.as]

/-- A comparison of two bit-vectors of width m is its relation code on the
compared values. -/
theorem cmp_sem {o : Op} {r : Nat} {sg : Bool} (h : cRel o = some (r, sg)) {m : Nat} (hm : 0 < m)
    (X Y : BitVec m) :
    Sem.boolOp o [(⟨.bv m, X⟩ : Arg U), ⟨.bv m, Y⟩] = relHolds r (oc (ctr m sg X.toNat) (ctr m sg Y.toNat)) := by
  have hx := X.isLt
  have hy := Y.isLt
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := relHolds_oc (ctr m sg X.toNat) (ctr m sg Y.toNat)
  have hu : ∀ z, z < 2 ^ m → ctr m false z = z := fun z hz => by simp [ctr, Nat.mod_eq_of_lt hz]
  cases o <;> simp only [cRel, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  all_goals simp only [Sem.boolOp, Sem.cmpOp, Srt.width, argbv_mk]
  · rw [h4, hu _ hx, hu _ hy]; simp [Arg.beq]; exact BitVec.toNat_inj.symm
  · rw [h5, hu _ hx, hu _ hy]; simp [Arg.beq]; exact BitVec.toNat_inj.symm
  · rw [h0, hu _ hx, hu _ hy]; simp [BitVec.ult]
  · rw [h1, hu _ hx, hu _ hy]; simp [BitVec.ule]
  · rw [h2, hu _ hx, hu _ hy]; simp [BitVec.ult]
  · rw [h3, hu _ hx, hu _ hy]; simp [BitVec.ule]
  · rw [h0, slt_nat hm]; rfl
  · rw [h1, sle_nat hm]; rfl
  · rw [h2, slt_nat hm]; rfl
  · rw [h3, sle_nat hm]; rfl
end


section
variable {S : Store} {V : View}

/-- cBuild: the atom's automaton gives the relation on the compared values
of the operand (u, read) and the numeral's node z. -/
theorem cBuild_ok (hS : StoreOk S) (hV : ViewOk S V) {u z c r : Nat} {sg : Bool} {b w : Nat} {a : CAtom}
    {eu : Node} (heu : S[u]? = some eu) (hsr : (tm S u).srt = (tm S z).srt) (hc : cNum S V z = some c)
    (h : cBuild S V (rd V u) c r sg = some (b, w, a)) :
    0 < cWidth S (rd V u) ∧ a.lo ≤ a.hi ∧ a.hi < w ∧ a.rel = r ∧
      (tm S u).srt = .bv (cWidth S (rd V u)) ∧ ∀ I,
      relHolds a.rel (oc (ctr (cWidth S (rd V u)) sg (Arg.bv (cWidth S (rd V u)) (val I (tm S u))).toNat)
        (ctr (cWidth S (rd V u)) sg (Arg.bv (cWidth S (rd V u)) (val I (tm S z))).toNat)) =
      relHolds a.rel (crun a (Arg.bv w (val I (tm S b))).toNat w).o := by
  unfold cBuild at h
  dsimp only at h
  by_cases hcond : 0 < cWidth S (rd V u) ∧
      (cSlice S V (rd V u)).2 + cWidth S (rd V u) ≤ cWidth S (cBase S V (cSlice S V (rd V u)).1).1
  · rw [if_pos hcond] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    generalize hm : cWidth S (rd V u) = m at *
    obtain ⟨eo, heo⟩ := rd_def hV heu
    have hos : eo.term.srt = .bv m := by
      have := cWidth_tm (S := S) (rd V u)
      rw [hm, tm_of (term?_of heo)] at this
      exact srt_of_width this.symm hcond.1
    obtain ⟨-, hopnd⟩ := opnd_ok hS hV heo hos
    have hus : (tm S u).srt = .bv m := by
      rw [← rd_srt hV, tm_of (term?_of heo), hos]
    obtain ⟨mz, hzs, hcm, hcv⟩ := cNum_ok hS hV hc
    rw [← hsr, hus] at hzs; cases hzs
    refine ⟨hcond.1, by simp; omega, by simp; omega, rfl, hus, fun I => ?_⟩
    simp only
    rw [crun_final _ _ _ (by simp; omega) (by simp; omega)]
    rw [show (cSlice S V (rd V u)).2 + m - 1 - (cSlice S V (rd V u)).2 + 1 = m by omega]
    rw [hcv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcm, ← rd_val hV I u, hopnd I]
    simp only [ctr, Nat.mod_mod]
  · rw [if_neg hcond] at h; simp at h
end

section
variable {S : Store} {V : View}

/-- A comparison node: its two arguments of one sort, its value the
comparison of theirs. -/
theorem cmp_node (hS : StoreOk S) {n x y r : Nat} {sg : Bool} {e : Node} (he : S[n]? = some e)
    (hrel : cRel e.term.op = some (r, sg)) (hargs : e.args.toList = [x, y]) :
    e.term.srt = .bool ∧ (∃ ex, S[x]? = some ex) ∧ (∃ ey, S[y]? = some ey) ∧ (tm S x).srt = (tm S y).srt ∧
      ∀ I, Arg.bool (val I e.term) = Sem.boolOp e.term.op [val I (tm S x), val I (tm S y)] := by
  have hall := hS.args he
  rw [hargs] at hall
  have hwf := wf_of hS he
  rcases hte : e.term with ⟨op, srt, ts⟩
  rw [hte] at hall hwf hrel
  simp only [Term.args, Term.op] at hall hrel
  rcases hall with _ | ⟨hx, _ | ⟨hy, hnil⟩⟩; cases hnil
  rename_i tx ty
  have hok := opOk_of_wf hwf
  have hsrt : srt = .bool ∧ tx.srt = ty.srt := by
    cases op <;> simp only [cRel, reduceCtorEq] at hrel <;>
      simp only [opOk, List.map, Bool.and_eq_true, beq_iff_eq] at hok
    all_goals first
      | exact ⟨hok.2.1, hok.2.2⟩
      | (revert hok; rcases tx.srt with _ | _ | _ <;> rcases ty.srt with _ | _ | _ <;> simp_all)
  obtain ⟨rfl, hxy⟩ := hsrt
  refine ⟨rfl, ?_, ?_, by rw [tm_of hx, tm_of hy]; exact hxy, fun I => ?_⟩
  · simp only [Store.term?, Option.map_eq_some_iff] at hx; obtain ⟨ex, h1, -⟩ := hx; exact ⟨ex, h1⟩
  · simp only [Store.term?, Option.map_eq_some_iff] at hy; obtain ⟨ey, h1, -⟩ := hy; exact ⟨ey, h1⟩
  · rw [val_node, tm_of hx, tm_of hy]
    cases op <;> simp only [cRel, reduceCtorEq] at hrel <;> simp [Sem.evalOp, Term.op, Arg.bool, Arg.as]

/-- The atom of a read comparison node is its meaning: its automaton's
order code after the w bits of the base's value. -/
theorem cAtom_ok (hS : StoreOk S) (hV : ViewOk S V) {n b w : Nat} {a : CAtom} (h : cAtom S V n = some (b, w, a)) :
    a.lo ≤ a.hi ∧ a.hi < w ∧ ∃ e, S[n]? = some e ∧
      ∀ I, Arg.bool (val I e.term) = relHolds a.rel (crun a (Arg.bv w (val I (tm S b))).toNat w).o := by
  unfold cAtom at h
  split at h
  · simp at h
  · next e he =>
    split at h
    · next r sg x y hrel hargs =>
      obtain ⟨-, ⟨ex, hex⟩, ⟨ey, hey⟩, hxy, hval⟩ := cmp_node hS he hrel hargs
      split at h
      · next hcx c hcy =>
        obtain ⟨hm0, hlo, hhi, hr, hus, hrun⟩ := cBuild_ok hS hV hex hxy hcy h
        refine ⟨hlo, hhi, e, he, fun I => ?_⟩
        obtain ⟨X, hX⟩ : ∃ X, val I (tm S x) = ⟨.bv _, X⟩ := ⟨_, tm_bv hus⟩
        obtain ⟨Y, hY⟩ : ∃ Y, val I (tm S y) = ⟨.bv _, Y⟩ := ⟨_, tm_bv (hxy ▸ hus)⟩
        have hr' := hrun I
        rw [hX, hY, argbv_val, argbv_val] at hr'
        rw [hval, hX, hY]
        refine (cmp_sem hrel hm0 X Y).trans ?_
        rw [← hr]; exact hr'
      · next c hcx hcy =>
        obtain ⟨hm0, hlo, hhi, hr, hus, hrun⟩ := cBuild_ok hS hV hey hxy.symm hcx h
        refine ⟨hlo, hhi, e, he, fun I => ?_⟩
        obtain ⟨X, hX⟩ : ∃ X, val I (tm S y) = ⟨.bv _, X⟩ := ⟨_, tm_bv hus⟩
        obtain ⟨Y, hY⟩ : ∃ Y, val I (tm S x) = ⟨.bv _, Y⟩ := ⟨_, tm_bv (hxy ▸ hus)⟩
        have hr' := hrun I
        rw [hX, hY, argbv_val, argbv_val] at hr'
        rw [hval, hX, hY]
        refine (cmp_sem hrel hm0 Y X).trans ?_
        rw [← relHolds_flip (cRel_le hrel), ← hr]; exact hr'
      · simp at h
    · simp at h
end

/-! ## Soundness -/

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {rs : List β}, l.mapM f = some rs → All2 (fun y r => f y = some r) l rs := by
  intro l
  induction l with
  | nil => intro rs h; simp at h; subst h; exact .nil
  | cons y l ih =>
    intro rs h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hy : f y with
    | none => simp [hy] at h
    | some r =>
      cases hl : l.mapM f with
      | none => simp [hy, hl] at h
      | some rs' =>
        simp only [hy, hl, Option.bind_some, Option.some.injEq] at h
        subst h; exact .cons hy (ih hl)

section
variable {S : Store} {V : View}

/-- Every entry cCollect gives is the atom of its node; the node it reads
is Boolean. -/
theorem cCollect_ok (hS : StoreOk S) :
    ∀ fuel n es, cCollect S V fuel n = some es →
      (∃ e, S[n]? = some e ∧ e.term.srt = .bool) ∧ ∀ ent ∈ es, cAtom S V ent.1 = some ent.2 := by
  intro fuel
  induction fuel with
  | zero => intro n es h; simp [cCollect] at h
  | succ fuel ih =>
    intro n es h
    unfold cCollect at h
    split at h
    · simp at h
    · next e he =>
      have hwf := wf_of hS he
      have hok := opOk_of_wf (show (Term.node e.term.op e.term.srt e.term.args).wf = true by
        rcases hte : e.term with ⟨o, s, ts⟩; rw [hte] at hwf; exact hwf)
      split at h
      · simp only [Option.some.injEq] at h; subst h
        rename_i hop; rw [hop] at hok
        simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨⟨e, he, hok.2.1⟩, by simp⟩
      · simp only [Option.some.injEq] at h; subst h
        rename_i hop; rw [hop] at hok
        simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨⟨e, he, hok.2.1⟩, by simp⟩
      all_goals first
        | (rename_i hop
           obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
           have hall := mapM_some hrs
           have hb : e.term.srt = .bool := by
             rw [hop] at hok; simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
             first | exact hok.2.1 | exact hok.2.1.1
           refine ⟨⟨e, he, hb⟩, fun ent hent => ?_⟩
           obtain ⟨l, hl, hent⟩ := List.mem_flatten.mp hent
           obtain ⟨y, -, hy⟩ := hall.mem_right hl
           exact (ih _ _ hy).2 ent hent)
        | skip
      · next hop =>
        obtain ⟨⟨b, w, a⟩, hat, rfl⟩ := Option.map_eq_some_iff.mp h
        unfold cAtom at hat
        rw [he] at hat
        simp only at hat
        split at hat
        · next r sg x y hrel hargs =>
          exact ⟨⟨e, he, (cmp_node hS he hrel hargs).1⟩, by
            intro ent hent; simp only [List.mem_singleton] at hent; subst hent
            unfold cAtom; rw [he]; simp only [hrel, hargs]; exact hat⟩
        · simp at hat
end

theorem all2_map_eq {α β γ : Type} {R1 : α → β → Prop} {R2 : α → γ → Prop} {g : γ → β}
    (hg : ∀ a b c, R1 a b → R2 a c → b = g c) :
    ∀ {l : List α} {bs : List β} {cs : List γ}, All2 R1 l bs → All2 R2 l cs → bs = cs.map g := by
  intro l
  induction l with
  | nil => intro bs cs h1 h2; cases h1; cases h2; rfl
  | cons a l ih =>
    intro bs cs h1 h2
    cases h1 with | cons hb t1 => cases h2 with | cons hc t2 =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hg _ _ _ hb hc, ih t1 t2⟩

section
variable {S : Store} {V : View}

/-- cEval is the meaning of a node when the atom values are true under I. -/
theorem cEval_ok (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) {asg : Nat → Option Bool}
    (htr : ∀ m p, asg m = some p → ∃ e, S[m]? = some e ∧ Arg.bool (val I e.term) = p) :
    ∀ fuel n p, cEval S V asg fuel n = some p → Arg.bool (val I (tm S n)) = p := by
  intro fuel
  induction fuel with
  | zero => intro n p h; simp [cEval] at h
  | succ fuel ih =>
    intro n p h
    unfold cEval at h
    split at h
    · simp at h
    · next e he =>
      rw [tm_of (term?_of he)]
      have hwf := wf_of hS he
      rcases hte : e.term with ⟨o, srt, ts⟩
      rw [hte] at hwf h
      simp only [Term.op] at h
      have hok := opOk_of_wf hwf
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨-, rfl, -⟩ := hok
        rw [val_node]; simp [Sem.evalOp, Sem.boolOp, Arg.bool, Arg.as]
      · simp only [Option.some.injEq] at h; subst h
        simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨-, rfl, -⟩ := hok
        rw [val_node]; simp [Sem.evalOp, Sem.boolOp, Arg.bool, Arg.as]
      all_goals first
        | (obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
           have h1 := mapM_some hbs
           have h2 := hS.args he
           rw [hte] at h2
           simp only [Term.args] at h2
           have hbs' : bs = ts.map fun t => Arg.bool (val I t) :=
             all2_map_eq (fun y b t hb ht => by
               rw [← ih _ _ hb, rd_val hV, tm_of ht]) h1 h2
           subst hbs'
           have hsb : srt = .bool := by
             simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
             first | exact hok.2.1 | exact hok.2.1.1
           subst hsb
           rw [val_node]
           simp [Sem.evalOp, Sem.boolOp, Arg.bool, Arg.as, List.map_map, Function.comp_def])
        | skip
      · obtain ⟨e', he', hp⟩ := htr n p h
        rw [he] at he'; cases he'
        rw [hte] at hp; exact hp
end

theorem zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map fun e => (e, f e)
  | [] => rfl
  | e :: l => by simp [zip_map_self f l]

section
variable {S : Store} {V : View}

/-- The atom values of the state vector of a value v of the base are the
atoms' meanings under I. -/
theorem cAsg_ok (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) {es : List CEnt} {bs w : Nat}
    (hall : ∀ ent ∈ es, cAtom S V ent.1 = some ent.2 ∧ ent.2.1 = bs ∧ ent.2.2.1 = w) :
    ∀ m p, cAsg es (es.map fun ent => crun ent.2.2.2 (Arg.bv w (val I (tm S bs))).toNat w) m = some p →
      ∃ e, S[m]? = some e ∧ Arg.bool (val I e.term) = p := by
  intro m p h
  unfold cAsg at h
  rw [zip_map_self] at h
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hq := List.find?_some hpr
  obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hpr)
  simp only [beq_iff_eq] at hq
  obtain ⟨hat, hb, hw⟩ := hall ent hent
  rcases ent with ⟨n, b', w', a⟩
  simp only at hq hb hw hat ⊢
  subst hq; subst hb; subst hw
  obtain ⟨-, -, e, he, hv⟩ := cAtom_ok hS hV hat
  exact ⟨e, he, hv I⟩
end

/-- The class cmp is sound. -/
theorem cmp_sound : ClassSound cmpProc := by
  intro x hS _ hV _ hab h
  obtain ⟨ea0, eb0, ha0, hb0, hsab⟩ := hab
  unfold cmpProc at h
  dsimp only at h
  split at h
  · next ea eb hca hcb =>
    split at h
    · next hcond =>
      split at h
      · next T hT =>
        obtain ⟨⟨eA, heA, hAb⟩, hA⟩ := cCollect_ok hS _ _ _ hca
        obtain ⟨⟨eB, heB, hBb⟩, hB⟩ := cCollect_ok hS _ _ _ hcb
        generalize hw : ((ea ++ eb).head?.map fun p => p.2.2.1).getD 0 = w at hcond h hT
        generalize hbs : ((ea ++ eb).head?.map fun p => p.2.1).getD 0 = bs at hcond h
        have hall : ∀ ent ∈ ea ++ eb, cAtom x.store x.view ent.1 = some ent.2 ∧ ent.2.1 = bs ∧ ent.2.2.1 = w := by
          intro ent hent
          have hc := List.all_eq_true.mp hcond.2 ent hent
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          refine ⟨?_, hc.1.1, hc.1.2⟩
          rcases List.mem_append.mp hent with h1 | h1
          · exact hA ent h1
          · exact hB ent h1
        refine ⟨ea0.term, eb0.term, term?_of ha0, term?_of hb0, fun I => ?_⟩
        let v := (Arg.bv w (val I (tm x.store bs))).toNat
        have hcov := cexplore_covers _ v w T hT
        have hst := List.all_eq_true.mp h _ (HashSet.mem_toList.mpr hcov)
        rw [List.map_map] at hst
        have hasg := cAsg_ok hS hV I hall
        simp only [Function.comp_def] at hst
        split at hst
        · next p q hp hq =>
          simp only [beq_iff_eq] at hst
          have e1 := cEval_ok hS hV I hasg _ _ _ hp
          have e2 := cEval_ok hS hV I hasg _ _ _ hq
          rw [rd_val hV, tm_of (term?_of ha0)] at e1
          rw [rd_val hV, tm_of (term?_of hb0)] at e2
          have hsa : ea0.term.srt = .bool := by
            rw [← tm_of (term?_of ha0), ← rd_srt hV, tm_of (term?_of heA)]; exact hAb
          have hsb : eb0.term.srt = .bool := by
            rw [← tm_of (term?_of hb0), ← rd_srt hV, tm_of (term?_of heB)]; exact hBb
          rw [val_bool hsa, val_bool hsb, e1, e2, hst]
        · simp at hst
      · simp at h
    · simp at h
  · simp at h

end ArenaReplay.V
