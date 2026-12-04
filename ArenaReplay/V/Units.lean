-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The CNF simplified before the SAT solver (docs/Backend.md, "Units and
equivalences"), in steps:

- units: the literals that unit propagation fixes at level 0, checked
  one by one against their reason clauses (`checkTrail`); the CNF is
  reduced by them (`reduce`: a clause with a true literal is dropped, a
  false literal is removed);
- equivalences: variable v has the value of literal l, checked against
  two binary clauses `(¬v ∨ l)`, `(v ∨ ¬l)` read through the earlier
  equivalences (`checkEquivs`); the CNF reads every variable through
  them (`subst`).

Every assignment that satisfies the CNF satisfies the checked steps and
so the simplified CNF (`simplify_sat`); a refutation of the simplified
CNF refutes the CNF (`unsat_of_simplify`). The steps (trails,
equivalences) are computed by untrusted code (`SolveMain.lean`); only the
checks are part of the proof.
-/
import Std.Sat.CNF
set_option autoImplicit false
namespace ArenaReplay.V
open Std Std.Sat

/-! ## Partial maps on variables

The checks read a partial map from variables (values, equivalent
literals) at every literal of the CNF; an array indexed by the variable
is cheaper there than a hash map. A map is made for the variables below
a bound (`PMap.empty n`); an entry beyond it is not kept (`PMap.set`),
which only makes later checks fail or keep a clause as it is. -/

/-- A partial map from the variables below its size. -/
abbrev PMap (α : Type) := Array (Option α)

/-- The empty map for the variables below n. -/
def PMap.empty {α : Type} (n : Nat) : PMap α := Array.replicate n none

/-- The entry of variable v. -/
@[inline] def PMap.get {α : Type} (m : PMap α) (v : Nat) : Option α := m[v]?.join

/-- Variable v has an entry. -/
@[inline] def PMap.has {α : Type} (m : PMap α) (v : Nat) : Bool := (m.get v).isSome

/-- Map v to x (ignored when v is not below the size). -/
@[inline] def PMap.set {α : Type} (m : PMap α) (v : Nat) (x : α) : PMap α := m.setIfInBounds v (some x)

@[simp] theorem PMap.get_empty {α : Type} (n v : Nat) : (PMap.empty n : PMap α).get v = none := by
  simp only [PMap.get, PMap.empty, Array.getElem?_replicate]
  split <;> rfl

theorem PMap.get_set {α : Type} {m : PMap α} {v w : Nat} {x y : α} (h : (m.set v x).get w = some y) :
    (v = w ∧ x = y) ∨ m.get w = some y := by
  simp only [PMap.get, PMap.set, Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · simp only [Option.join_some, Option.some.injEq] at h
      exact Or.inl ⟨by assumption, h⟩
    · simp at h
  · exact Or.inr h

/-- One more than the largest of the variables (0 for none). -/
def varBound (vs : List Nat) : Nat := vs.foldl (fun m v => max m (v + 1)) 0

/-- The value of a literal under a partial assignment, if its variable
has one. -/
def litV (σ : PMap Bool) (l : Literal Nat) : Option Bool := (σ.get l.1).map (· == l.2)

/-- Literal l is the unit of clause c under σ: l is in c and every other
literal of c is false. -/
def unitOk (σ : PMap Bool) (c : CNF.Clause Nat) (l : Literal Nat) : Bool :=
  c.literals.contains l && c.literals.all fun k => k == l || litV σ k == some false

/-- Check a trail (literal, index of its reason clause), in order, from
σ; the assignment with the trail's literals. `none`: a step does not
check. -/
def checkTrail (f : CNF Nat) (σ : PMap Bool) : List (Literal Nat × Nat) → Option (PMap Bool)
  | [] => some σ
  | (l, i) :: tr =>
    match f.clauses[i]? with
    | some c => if unitOk σ c l then checkTrail f (σ.set l.1 l.2) tr else none
    | none => none

/-- A clause under σ: as it is when σ has none of its variables (the
common case, without rebuilding it), dropped (`none`) when a literal is
true, else without its false literals. -/
@[inline] def reduceC (σ : PMap Bool) (c : CNF.Clause Nat) : Option (CNF.Clause Nat) :=
  if !c.atoms.any σ.has then some c
  else if c.literals.any fun k => litV σ k == some true then none
  else some (CNF.Clause.ofLiterals (c.literals.filter fun k => litV σ k != some false))

/-- The CNF under σ. -/
def reduce (σ : PMap Bool) (f : CNF Nat) : CNF Nat := ⟨f.clauses.filterMap (reduceC σ)⟩

/-- Assignment a agrees with σ. -/
def Agrees (a : Nat → Bool) (σ : PMap Bool) : Prop := ∀ v b, σ.get v = some b → a v = b

theorem clause_eval_iff (a : Nat → Bool) (c : CNF.Clause Nat) :
    c.eval a = true ↔ ∃ k ∈ c.literals, a k.1 = k.2 := by
  simp [CNF.Clause.eval, List.any_eq_true]

theorem litV_true {a : Nat → Bool} {σ : PMap Bool} (h : Agrees a σ) {k : Literal Nat}
    (hk : a k.1 = k.2) : litV σ k ≠ some false := by
  unfold litV
  cases hv : σ.get k.1 with
  | none => simp
  | some b =>
    have := h _ _ hv
    simp only [Option.map_some, ne_eq, Option.some.injEq, beq_eq_false_iff_ne]
    intro hne
    exact hne (this ▸ hk)

theorem unitOk_sound {a : Nat → Bool} {σ : PMap Bool} (h : Agrees a σ) {c : CNF.Clause Nat}
    (hc : c.eval a = true) {l : Literal Nat} (hu : unitOk σ c l = true) : a l.1 = l.2 := by
  obtain ⟨k, hk, hak⟩ := (clause_eval_iff a c).mp hc
  simp only [unitOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu.2 k hk with rfl | hf
  · exact hak
  · exact absurd hf (litV_true h hak)

theorem checkTrail_sound {f : CNF Nat} {a : Nat → Bool} (hf : f.eval a = true) :
    ∀ (tr : List (Literal Nat × Nat)) (σ σ' : PMap Bool), Agrees a σ →
      checkTrail f σ tr = some σ' → Agrees a σ' := by
  intro tr
  induction tr with
  | nil => intro σ σ' h ht; simp only [checkTrail, Option.some.injEq] at ht; exact ht ▸ h
  | cons p tr ih =>
    obtain ⟨l, i⟩ := p
    intro σ σ' h ht
    simp only [checkTrail] at ht
    split at ht
    · next c hc =>
      split at ht
      · next hu =>
        refine ih _ _ ?_ ht
        have hcl : c.eval a = true := by
          simp only [CNF.eval, Array.all_eq_true] at hf
          obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hc
          exact hf i hi
        have hl := unitOk_sound h hcl hu
        intro v b hv
        rcases PMap.get_set hv with ⟨rfl, rfl⟩ | hv
        · exact hl
        · exact h v b hv
      · simp at ht
    · simp at ht

theorem reduceC_sat {a : Nat → Bool} {σ : PMap Bool} (h : Agrees a σ) {c c' : CNF.Clause Nat}
    (hc : c.eval a = true) (hr : reduceC σ c = some c') : c'.eval a = true := by
  unfold reduceC at hr
  split at hr
  · simp only [Option.some.injEq] at hr
    exact hr ▸ hc
  split at hr
  · simp at hr
  · simp only [Option.some.injEq] at hr
    subst hr
    obtain ⟨k, hk, hak⟩ := (clause_eval_iff a c).mp hc
    refine (clause_eval_iff a _).mpr ⟨k, ?_, hak⟩
    simp only [CNF.Clause.literals_ofLiterals, List.mem_filter, bne_iff_ne, ne_eq]
    exact ⟨hk, litV_true h hak⟩

/-- Where a agrees with σ, the reduced CNF is true wherever the CNF is. -/
theorem reduce_sat {a : Nat → Bool} {σ : PMap Bool} (h : Agrees a σ) {f : CNF Nat}
    (hf : f.eval a = true) : (reduce σ f).eval a = true := by
  simp only [CNF.eval, Array.all_eq_true] at hf
  simp only [reduce, CNF.eval, Array.all_eq_true]
  intro j hj
  have hmem : (f.clauses.filterMap (reduceC σ))[j] ∈ f.clauses.filterMap (reduceC σ) := Array.getElem_mem hj
  obtain ⟨c, hc, hr⟩ := Array.mem_filterMap.mp hmem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
  exact reduceC_sat h (hf i hi) hr

/-- The CNF reduced by a checked trail (σ an array over the trail's
variables). -/
def reduceBy (f : CNF Nat) (tr : List (Literal Nat × Nat)) : CNF Nat :=
  match checkTrail f (PMap.empty (varBound (tr.map (·.1.1)))) tr with
  | some σ => reduce σ f
  | none => f

theorem reduceBy_sat {f : CNF Nat} {tr : List (Literal Nat × Nat)} {a : Nat → Bool} (hf : f.eval a = true) :
    (reduceBy f tr).eval a = true := by
  unfold reduceBy
  split
  · next σ hσ => exact reduce_sat (checkTrail_sound hf tr _ σ (fun v b hv => by simp at hv) hσ) hf
  · exact hf

/-- A refutation of the CNF reduced by a trail refutes the CNF (a trail
that does not check leaves the CNF as it is). -/
theorem unsat_of_reduceBy {f : CNF Nat} {tr : List (Literal Nat × Nat)} (hu : (reduceBy f tr).Unsat) :
    f.Unsat := by
  intro a
  cases hf : f.eval a
  · rfl
  · have := hu a
    rw [reduceBy_sat hf] at this
    exact Bool.noConfusion this

/-! ## Equivalent literals

Two binary clauses `(¬v ∨ l)` and `(v ∨ ¬l)` say that variable v has the
value of literal l. The equivalences of one step are checked in order,
each against its two clauses read through the earlier ones
(`checkEquivs`), so a chain `v ≡ u`, `u ≡ w` is one step; the CNF then
reads each variable through them (`subst`; a clause that becomes a
tautology is dropped, a repeated literal kept once). -/

/-- Variable v has the value of literal l, by clauses i `(¬v ∨ l)` and j
`(v ∨ ¬l)` (read through the earlier equivalences). -/
structure Equiv where
  v : Nat
  l : Literal Nat
  i : Nat
  j : Nat

/-- Every entry of ρ holds under a: variable v has the value of literal
ρ[v]. -/
def EqValid (a : Nat → Bool) (ρ : PMap (Literal Nat)) : Prop :=
  ∀ v l, ρ.get v = some l → a v = (a l.1 == l.2)

/-- A literal read through ρ, following at most `fuel` entries. -/
def findLit (ρ : PMap (Literal Nat)) : Nat → Literal Nat → Literal Nat
  | 0, k => k
  | n + 1, k =>
    match ρ.get k.1 with
    | some l => findLit ρ n (l.1, k.2 == l.2)
    | none => k

theorem findLit_val {a : Nat → Bool} {ρ : PMap (Literal Nat)} (h : EqValid a ρ) :
    ∀ (n : Nat) (k : Literal Nat), (a (findLit ρ n k).1 = (findLit ρ n k).2) ↔ (a k.1 = k.2) := by
  intro n
  induction n with
  | zero => intro k; exact Iff.rfl
  | succ n ih =>
    intro k
    simp only [findLit]
    split
    · next l hl =>
      rw [ih]
      have := h _ _ hl
      simp only
      rw [this]
      cases a l.1 <;> cases k.2 <;> cases l.2 <;> simp
    · exact Iff.rfl

/-- Clause c read through ρ is the literals x and y, in either order. -/
def isPairVia (ρ : PMap (Literal Nat)) (fuel : Nat) (c : CNF.Clause Nat) (x y : Literal Nat) : Bool :=
  let ls := c.literals.map (findLit ρ fuel)
  ls == [x, y] || ls == [y, x]

theorem clause_of_mem {f : CNF Nat} {a : Nat → Bool} (hf : f.eval a = true) {i : Nat} {c : CNF.Clause Nat}
    (hc : f.clauses[i]? = some c) : c.eval a = true := by
  simp only [CNF.eval, Array.all_eq_true] at hf
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hc
  exact hf i hi

theorem isPairVia_sat {a : Nat → Bool} {ρ : PMap (Literal Nat)} (hρ : EqValid a ρ) {fuel : Nat}
    {c : CNF.Clause Nat} {x y : Literal Nat} (hc : c.eval a = true)
    (h : isPairVia ρ fuel c x y = true) : a x.1 = x.2 ∨ a y.1 = y.2 := by
  obtain ⟨k, hk, hak⟩ := (clause_eval_iff a c).mp hc
  have hk' : findLit ρ fuel k ∈ c.literals.map (findLit ρ fuel) := List.mem_map_of_mem hk
  have hak' := (findLit_val hρ fuel k).mpr hak
  simp only [isPairVia, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> rw [h] at hk' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk' <;>
    rcases hk' with h' | h' <;> rw [h'] at hak' <;> simp [hak']

/-- Check the equivalences in order from ρ, each against its two clauses
read through the earlier ones; the substitution with all of them.
`none`: one does not check. -/
def checkEquivs (f : CNF Nat) (fuel : Nat) : List Equiv → PMap (Literal Nat) → Option (PMap (Literal Nat))
  | [], ρ => some ρ
  | e :: es, ρ =>
    match f.clauses[e.i]?, f.clauses[e.j]? with
    | some ci, some cj =>
      if isPairVia ρ fuel ci (e.v, false) e.l && isPairVia ρ fuel cj (e.v, true) (e.l.1, !e.l.2) then
        checkEquivs f fuel es (ρ.set e.v e.l)
      else none
    | _, _ => none

theorem checkEquivs_sound {f : CNF Nat} {a : Nat → Bool} (hf : f.eval a = true) (fuel : Nat) :
    ∀ (es : List Equiv) (ρ ρ' : PMap (Literal Nat)), EqValid a ρ →
      checkEquivs f fuel es ρ = some ρ' → EqValid a ρ' := by
  intro es
  induction es with
  | nil => intro ρ ρ' h hc; simp only [checkEquivs, Option.some.injEq] at hc; exact hc ▸ h
  | cons e es ih =>
    intro ρ ρ' h hc
    simp only [checkEquivs] at hc
    split at hc
    · next ci cj hi hj =>
      split at hc
      · next hp =>
        refine ih _ _ ?_ hc
        simp only [Bool.and_eq_true] at hp
        have h1 := isPairVia_sat h (clause_of_mem hf hi) hp.1
        have h2 := isPairVia_sat h (clause_of_mem hf hj) hp.2
        simp only at h1 h2
        have he : a e.v = (a e.l.1 == e.l.2) := by
          cases hv : a e.v <;> cases hl : a e.l.1 <;> cases hp : e.l.2 <;> simp_all
        intro v l hv
        rcases PMap.get_set hv with ⟨rfl, rfl⟩ | hv
        · exact he
        · exact h v l hv
      · simp at hc
    · simp at hc

/-- A clause read through ρ: as it is when ρ has none of its variables;
dropped when it becomes a tautology; its literals once each. -/
@[inline] def substC (ρ : PMap (Literal Nat)) (fuel : Nat) (c : CNF.Clause Nat) : Option (CNF.Clause Nat) :=
  if !c.atoms.any ρ.has then some c else
  let ls := c.literals.map (findLit ρ fuel)
  if ls.any (fun k => ls.contains (k.1, !k.2)) then none
  else some (CNF.Clause.ofLiterals ls.eraseDups)

theorem substC_sat {a : Nat → Bool} {ρ : PMap (Literal Nat)} (h : EqValid a ρ) {fuel : Nat}
    {c c' : CNF.Clause Nat} (hc : c.eval a = true) (hr : substC ρ fuel c = some c') : c'.eval a = true := by
  unfold substC at hr
  split at hr
  · simp only [Option.some.injEq] at hr
    exact hr ▸ hc
  · simp only at hr
    split at hr
    · simp at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      obtain ⟨k, hk, hak⟩ := (clause_eval_iff a c).mp hc
      refine (clause_eval_iff a _).mpr ⟨findLit ρ fuel k, ?_, (findLit_val h fuel k).mpr hak⟩
      simp only [CNF.Clause.literals_ofLiterals, List.mem_eraseDups]
      exact List.mem_map_of_mem hk

def subst (ρ : PMap (Literal Nat)) (fuel : Nat) (f : CNF Nat) : CNF Nat :=
  ⟨f.clauses.filterMap (substC ρ fuel)⟩

theorem subst_sat {a : Nat → Bool} {ρ : PMap (Literal Nat)} (h : EqValid a ρ) {fuel : Nat} {f : CNF Nat}
    (hf : f.eval a = true) : (subst ρ fuel f).eval a = true := by
  simp only [CNF.eval, Array.all_eq_true] at hf
  simp only [subst, CNF.eval, Array.all_eq_true]
  intro j hj
  have hmem : (f.clauses.filterMap (substC ρ fuel))[j] ∈ f.clauses.filterMap (substC ρ fuel) :=
    Array.getElem_mem hj
  obtain ⟨c, hc, hr⟩ := Array.mem_filterMap.mp hmem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
  exact substC_sat h (hf i hi) hr

/-- The CNF with checked equivalences substituted (chains followed up to
the number of equivalences; ρ an array over the replaced variables); if
one does not check, the CNF as it is. -/
def substBy (f : CNF Nat) (es : List Equiv) : CNF Nat :=
  match checkEquivs f (es.length + 1) es (PMap.empty (varBound (es.map (·.v)))) with
  | some ρ => subst ρ (es.length + 1) f
  | none => f

theorem substBy_sat {f : CNF Nat} {es : List Equiv} {a : Nat → Bool} (hf : f.eval a = true) :
    (substBy f es).eval a = true := by
  unfold substBy
  split
  · next ρ hρ => exact subst_sat (checkEquivs_sound hf _ es _ ρ (fun v l hv => by simp at hv) hρ) hf
  · exact hf

/-! ## Rounds -/

/-- One step of the CNF simplification: units (a trail) or equivalences. -/
inductive CStep where
  | units (tr : List (Literal Nat × Nat))
  | equivs (es : List Equiv)

/-- The CNF after the steps, in order; each checked against the CNF
before it. -/
def simplify : CNF Nat → List CStep → CNF Nat
  | f, [] => f
  | f, .units tr :: s => simplify (reduceBy f tr) s
  | f, .equivs es :: s => simplify (substBy f es) s

theorem simplify_sat {a : Nat → Bool} : ∀ (s : List CStep) (f : CNF Nat), f.eval a = true →
    (simplify f s).eval a = true
  | [], _, hf => hf
  | .units _ :: s, _, hf => simplify_sat s _ (reduceBy_sat hf)
  | .equivs _ :: s, _, hf => simplify_sat s _ (substBy_sat hf)

/-- A refutation of the simplified CNF refutes the CNF. -/
theorem unsat_of_simplify {f : CNF Nat} {s : List CStep} (hu : (simplify f s).Unsat) : f.Unsat := by
  intro a
  cases hf : f.eval a
  · rfl
  · have := hu a
    rw [simplify_sat s f hf] at this
    exact Bool.noConfusion this

end ArenaReplay.V
