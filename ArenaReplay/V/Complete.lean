-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The fallback's completeness (M5; docs/Proof.md, "The fallback:
completeness"). For every step, a true step's formula of the third try
(`formula x true {}`, the nodes' own arguments) is unsatisfiable: every
assignment that satisfies its constraints is the meaning of the nodes
under an interpretation built from it (`interpOf`: the carrier of sort
`other` is the bit-vectors of width K, an atom is its first node's
variable, a foreign function is read off the foreign nodes whose
arguments have the given values, which Ackermann's constraints make one
function), and there the sides are equal. With an oracle that refutes
every unsatisfiable formula (`OracleComplete`), the fallback accepts
every true step (`fallback_complete`); the collection's fuel is enough
(`formula_some`). The same for f steps: a true atom of the right shape
over bit-vectors of one width is accepted by the second try of
`fallbackF` (`fallbackF_complete`).
-/
import ArenaReplay.V.Fallback
import ArenaReplay.V.Procs
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std Std.Tactic.BVDecide Std.Sat

/-- The width of a concatenation is the sum of the parts' widths. -/
theorem catE_fst (l : List (Σ n, BVExpr n)) : (catE l).1 = (l.map (·.1)).sum := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [catE, List.map_cons, List.sum_cons]
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; simp only; omega

/-- A store without arrays: every node has a sort with a variable. The
fallback is complete on such stores; with arrays it reads array nodes as
nothing and the bit-vector results of array operators as free variables,
which is sound but not complete. The readers refuse array sorts in a
version 1 log or term file (without the layer arrays), so the hypothesis
holds for every version 1 log; that is not proved here. -/
def ArrayFree (S : Store) : Prop := ∀ n t, S.term? n = some t → t.srt.hasVar = true

theorem ptrOk_other (p : PtrOp) (ints : List Int) (as : List Srt) : ptrOk p ints .other as = false := by
  cases p <;> simp [ptrOk]

theorem ptrBvDef_some (ax : Ax) (n w : Nat) (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt))
    (hok : ptrOk p ints (.bv w) (ks.map (·.2)) = true) : ∃ C, ptrBvDef ax n w p ints ks = some C := by
  cases p <;> simp only [ptrOk, Bool.and_eq_true, beq_iff_eq] at hok
  case offset => exact ⟨_, rfl⟩
  all_goals first
    | (rcases ks with _ | ⟨k, rest⟩ <;> simp at hok; exact ⟨_, rfl⟩)
    | (rcases ks with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hok <;> exact ⟨_, rfl⟩)
    | (simp at hok)

theorem ptrBoolDef_some (ax : Ax) (p : PtrOp) (ints : List Int) (ks : List (Nat × Srt))
    (hok : ptrOk p ints .bool (ks.map (·.2)) = true) : ∃ E, ptrBoolDef ax p ints ks = some E := by
  cases p
  case eq =>
    rcases ks with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [ptrOk] at hok
    exact ⟨_, rfl⟩
  case overlap =>
    rcases ks with _ | ⟨x, _ | ⟨a, _ | ⟨y, _ | ⟨b, _ | _⟩⟩⟩⟩ <;> simp only [ptrOk, List.map] at hok <;>
      try simp at hok
    rcases ints with _ | ⟨n, _ | ⟨m, _ | _⟩⟩ <;> try simp at hok
    simp only [ptrBoolDef]
    by_cases h1 : n = 1 ∧ m = 1
    · simp only [h1, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
    by_cases h2 : n ≥ 2 ^ x.snd.width ∨ m ≥ 2 ^ x.snd.width
    · simp only [h1, h2, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [h1, h2, ↓reduceIte]; exact ⟨_, rfl⟩
  all_goals simp [ptrOk] at hok

set_option maxHeartbeats 1000000 in
/-- An operator that is not an atom or a foreign operator, over
well-sorted arguments, has a constraint (no array among its sorts). -/
theorem opDef_some (K : Nat) (ax : Ax) (n : Nat) (o : Op) (s : Srt) (ks : List (Nat × Srt))
    (hok : opOk o s (ks.map (·.2)) = true)
    (hna : ∀ name, o ≠ .atom name) (hnp : ∀ name, o ≠ .app name)
    (hs : s.hasVar = true) (hks : ∀ k ∈ ks, k.2.hasVar = true) : ∃ C, opDef K ax n o s ks = some C := by
  by_cases hp : ∃ p ints, o = .ptr p ints
  · obtain ⟨p, ints, rfl⟩ := hp
    simp only [opOk, Bool.and_eq_true] at hok
    cases s with
    | other => simp [ptrOk_other] at hok
    | bool =>
      obtain ⟨E, hE⟩ := ptrBoolDef_some ax p ints ks hok.2
      exact ⟨_, by simp only [opDef, boolDef, hE]; rfl⟩
    | bv w =>
      exact ptrBvDef_some ax n w p ints ks hok.2
    | array => simp [Srt.hasVar] at hs
  cases s with
  | other =>
    simp only [opDef]
    revert hks
    cases o <;> simp [opOk] at hok hna hnp <;>
      rcases ks with _ | ⟨⟨c, sc⟩, _ | ⟨⟨d, sd⟩, _ | ⟨⟨e, se⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp_all [otherDef] <;> (try cases sc) <;> (try cases sd) <;> simp_all [Srt.hasVar]
  | bool =>
    simp only [opDef, Option.map_eq_some_iff]
    suffices ∃ E, boolDef K ax o ks = some E by obtain ⟨E, h⟩ := this; exact ⟨_, E, h, rfl⟩
    revert hks
    cases o <;> simp [opOk] at hok hna hnp <;>
      rcases ks with _ | ⟨⟨c, sc⟩, _ | ⟨⟨d, sd⟩, _ | ⟨⟨e, se⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp_all [boolDef, eqVal, cmpVal] <;> (try cases sc) <;> (try cases sd) <;>
      simp_all [Srt.ok, Srt.hasVar]
  | bv w =>
    simp only [opDef]
    by_cases hc : o = .concat
    · subst hc
      simp only [bvDef]
      have : (catE (ks.map fun k => (⟨k.2.width, ax.bv k.1 k.2.width⟩ : Σ n, BVExpr n))).1 = w := by
        rw [catE_fst]
        simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
        rw [← hok.2.2]; simp [Function.comp_def]
      exact ⟨_, dif_pos this⟩
    revert hks
    cases o <;> simp [opOk] at hok hna hnp hc <;>
      rcases ks with _ | ⟨⟨c, sc⟩, _ | ⟨⟨d, sd⟩, _ | ⟨⟨e, se⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp_all [bvDef] <;> (try cases sc) <;> (try cases sd) <;> (try cases se) <;>
      simp_all [Srt.ok, Srt.hasVar]
  | array => simp [Srt.hasVar] at hs

/-! ## What the collection leaves behind -/

/-- `pushNew`: the nodes seen grow by the list, the stack grows, and a
node seen now was seen before or is on the stack. -/
theorem pushNew_spec (seen : HashSet Nat) (st l : List Nat) :
    let p := pushNew seen st l
    (∀ k, seen.contains k = true → p.1.contains k = true) ∧ (∀ k ∈ l, p.1.contains k = true) ∧
      (∀ k ∈ st, k ∈ p.2) ∧ (∀ k, p.1.contains k = true → seen.contains k = true ∨ k ∈ p.2) ∧
      (∀ k ∈ p.2, k ∈ st ∨ p.1.contains k = true) := by
  induction l generalizing seen st with
  | nil => simp only [pushNew]; exact ⟨fun _ h => h, by simp, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
  | cons k l ih =>
    simp only [pushNew]
    split
    · next hk =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih seen st
      refine ⟨h1, ?_, h3, h4, h5⟩
      intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact h1 _ hk
      · exact h2 j hj
    · next hk =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (seen.insert k) (k :: st)
      refine ⟨fun j hj => h1 j (by simp [HashSet.contains_insert, hj]), ?_, fun j hj => h3 j (by simp [hj]), ?_, ?_⟩
      · intro j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact h1 _ (by simp [HashSet.contains_insert])
        · exact h2 j hj
      · intro j hj
        rcases h4 j hj with h | h
        · simp only [HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with rfl | h
          · exact .inr (h3 _ (by simp))
          · exact .inl h
        · exact .inr h
      · intro j hj
        rcases h5 j hj with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inr (h1 _ (by simp [HashSet.contains_insert]))
          · exact .inl h
        · exact .inr h

/-- g' extends g: constraints, nodes seen, atoms kept, foreign nodes kept. -/
def GLe (g g' : GS) : Prop :=
  (∀ c ∈ g.cs.toList, c ∈ g'.cs.toList) ∧ (∀ k, g.seen.contains k = true → g'.seen.contains k = true) ∧
    (∀ (k : String × Srt) (r : Nat), g.atoms[k]? = some r → g'.atoms[k]? = some r) ∧
    (∀ m ∈ g.apps.toList, m ∈ g'.apps.toList)

theorem GLe.refl (g : GS) : GLe g g := ⟨fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem GLe.trans {g g' g'' : GS} (h : GLe g g') (h' : GLe g' g'') : GLe g g'' :=
  ⟨fun c hc => h'.1 c (h.1 c hc), fun k hk => h'.2.1 k (h.2.1 k hk), fun k r hk => h'.2.2.1 k r (h.2.2.1 k r hk),
    fun m hm => h'.2.2.2 m (h.2.2.2 m hm)⟩

theorem GS.add_apps (g : GS) (c : Option LE) : (g.add c).apps = g.apps := by cases c <;> rfl
theorem GS.add_atoms (g : GS) (c : Option LE) : (g.add c).atoms = g.atoms := by cases c <;> rfl
theorem GS.add_seen (g : GS) (c : Option LE) : (g.add c).seen = g.seen := by cases c <;> rfl

theorem GLe.add (g : GS) (c : Option LE) : GLe g (g.add c) := by
  cases c with
  | none => exact GLe.refl g
  | some c => exact ⟨fun d hd => by simp [GS.add, hd], fun _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem mem_add {g : GS} {C : LE} : C ∈ (g.add (some C)).cs.toList := by simp [GS.add]

/-- Node m is done in g: its constraint is collected and the nodes it
reads are seen; an atom's first node is recorded, and another node of
the atom is equal to it; a foreign node is recorded, its arguments
seen. -/
def Done (S : Store) (V : View) (full : Bool) (g : GS) (m : Nat) : Prop :=
  ∃ e, S[m]? = some e ∧
    (∀ name s ts, e.term = .node (.atom name) s ts → ∃ r, g.atoms[(name, s)]? = some r ∧
      ∀ C, sameE (kOf S) m r s = some C → r = m ∨ C ∈ g.cs.toList) ∧
    (∀ name s ts, e.term = .node (.app name) s ts →
      m ∈ g.apps.toList ∧ ∀ k ∈ kidsOf V full e, g.seen.contains k = true) ∧
    (∀ o s ts, e.term = .node o s ts → (∀ name, o ≠ .atom name) → (∀ name, o ≠ .app name) → ∀ C,
      opDef (kOf S) (axOf S {}) m o s ((kidsOf V full e).zip (ts.map Term.srt)) = some C →
      C ∈ g.cs.toList ∧ ∀ k ∈ kidsOf V full e, g.seen.contains k = true)

theorem Done.mono {S : Store} {V : View} {full : Bool} {g g' : GS} (h : GLe g g') {m : Nat}
    (hd : Done S V full g m) : Done S V full g' m := by
  obtain ⟨e, he, ha, hp, ho⟩ := hd
  refine ⟨e, he, fun name s ts ht => ?_, fun name s ts ht => ?_, fun o s ts ht hna hnp C hC => ?_⟩
  · obtain ⟨r, hr, hc⟩ := ha name s ts ht
    exact ⟨r, h.2.2.1 _ _ hr, fun C hC => (hc C hC).imp_right (h.1 C)⟩
  · obtain ⟨h1, h2⟩ := hp name s ts ht
    exact ⟨h.2.2.2 m h1, fun k hk => h.2.1 k (h2 k hk)⟩
  · obtain ⟨h1, h2⟩ := ho o s ts ht hna hnp C hC
    exact ⟨h.1 C h1, fun k hk => h.2.1 k (h2 k hk)⟩

/-- The first node of each atom is the atom. -/
def AtomsOk (S : Store) (g : GS) : Prop :=
  ∀ (k : String × Srt) (r : Nat), g.atoms[k]? = some r → S.term? r = some (.node (.atom k.1) k.2 [])

/-- The collection's invariant: the stack is seen, a node seen and off the
stack is done, the atoms are recorded. -/
def GInv (S : Store) (V : View) (full : Bool) (st : List Nat) (g : GS) : Prop :=
  (∀ m ∈ st, g.seen.contains m = true) ∧
    (∀ m, g.seen.contains m = true → m ∉ st → Done S V full g m) ∧ AtomsOk S g

theorem GInv.next {S : Store} {V : View} {full : Bool} {m : Nat} {st st2 : List Nat} {g g2 : GS}
    (hI : GInv S V full (m :: st) g) (h1 : GLe g g2) (hD : Done S V full g2 m) (hA : AtomsOk S g2)
    (hst : ∀ k ∈ st, k ∈ st2) (hseen : ∀ k, g2.seen.contains k = true → g.seen.contains k = true ∨ k ∈ st2)
    (hst2 : ∀ k ∈ st2, k ∈ st ∨ g2.seen.contains k = true) : GInv S V full st2 g2 := by
  refine ⟨fun k hk => ?_, fun k hk hn => ?_, hA⟩
  · rcases hst2 k hk with h | h
    · exact h1.2.1 k (hI.1 k (by simp [h]))
    · exact h
  · rcases hseen k hk with h | h
    · by_cases hkm : k = m
      · subst hkm; exact hD
      · have : k ∉ m :: st := by
          simp only [List.mem_cons, not_or]; exact ⟨hkm, fun h' => hn (hst k h')⟩
        exact (hI.2.1 k h this).mono h1
    · exact absurd h hn

theorem viewStep_spec (K : Nat) (V : View) (m : Nat) (e : Node) (g : GS) (st : List Nat) :
    let p := viewStep K V m e g st
    GLe g p.1 ∧ p.1.atoms = g.atoms ∧ (∀ k ∈ st, k ∈ p.2) ∧
      (∀ k, p.1.seen.contains k = true → g.seen.contains k = true ∨ k ∈ p.2) ∧
      (∀ k ∈ p.2, k ∈ st ∨ p.1.seen.contains k = true) := by
  unfold viewStep
  split
  · next h hh =>
    obtain ⟨q1, -, q3, q4, q5⟩ := pushNew_spec g.seen st [h]
    have ha := GS.add_atoms g (sameE K m h e.term.srt)
    refine ⟨⟨fun c hc => (GLe.add g _).1 c hc, fun k hk => q1 k hk, fun k r hk => ?_, fun m hm => ?_⟩,
      ha, q3, q4, q5⟩
    · dsimp only; rw [ha]; exact hk
    · dsimp only; rw [GS.add_apps]; exact hm
  · exact ⟨GLe.refl g, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩

theorem atom_args {S : Store} (hS : StoreOk S) {m : Nat} {e : Node} (he : S[m]? = some e) {name : String}
    {s : Srt} {ts : List Term} (het : e.term = .node (.atom name) s ts) : ts = [] := by
  have hwf := (hS m e he).1
  rw [het] at hwf
  simp only [Term.wf, opOk, Bool.and_eq_true] at hwf
  have := hwf.1.2
  simpa using this

/-- After the collection (the third try: no node free), every node seen is
done and the atoms are recorded. -/
theorem gather_done {S : Store} {V : View} (hS : StoreOk S) (full : Bool) :
    ∀ (fuel : Nat) (st : List Nat) (g g' : GS), gather S {} V full {} fuel st g = some g' →
      GInv S V full st g → (∀ m, g'.seen.contains m = true → Done S V full g' m) ∧ AtomsOk S g' ∧ GLe g g' := by
  intro fuel
  induction fuel with
  | zero => intro st g g' h; simp [gather] at h
  | succ fuel ih =>
    intro st g g' h hI
    cases st with
    | nil =>
      simp only [gather, Option.some.injEq] at h; subst h
      exact ⟨fun m hm => hI.2.1 m hm (by simp), hI.2.2, GLe.refl _⟩
    | cons m st =>
      simp only [gather, HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · next e he =>
        obtain ⟨v1, v2, v3, v4, v5⟩ := viewStep_spec (kOf S) V m e g st
        have hA1 : AtomsOk S (viewStep (kOf S) V m e g st).1 := by
          intro k r hk; rw [v2] at hk; exact hI.2.2 k r hk
        generalize viewStep (kOf S) V m e g st = p at h v1 v2 v3 v4 v5 hA1
        -- the recursive call's result from an extension g2 of p.1 and a stack st2
        have fin : ∀ g2 st2, GLe p.1 g2 → Done S V full g2 m → AtomsOk S g2 → (∀ k ∈ p.2, k ∈ st2) →
            (∀ k, g2.seen.contains k = true → p.1.seen.contains k = true ∨ k ∈ st2) →
            (∀ k ∈ st2, k ∈ p.2 ∨ g2.seen.contains k = true) →
            gather S {} V full {} fuel st2 g2 = some g' →
            (∀ m, g'.seen.contains m = true → Done S V full g' m) ∧ AtomsOk S g' ∧ GLe g g' := by
          intro g2 st2 h12 hD hA hs1 hs2 hs3 hg
          have hI2 : GInv S V full st2 g2 := by
            refine GInv.next hI (v1.trans h12) hD hA (fun k hk => hs1 k (v3 k hk)) (fun k hk => ?_) (fun k hk => ?_)
            · rcases hs2 k hk with h' | h'
              · rcases v4 k h' with h'' | h''
                · exact .inl h''
                · exact .inr (hs1 k h'')
              · exact .inr h'
            · rcases hs3 k hk with h' | h'
              · rcases v5 k h' with h'' | h''
                · exact .inl h''
                · exact .inr (h12.2.1 k h'')
              · exact .inr h'
          obtain ⟨r1, r2, r3⟩ := ih st2 g2 g' hg hI2
          exact ⟨r1, r2, (v1.trans h12).trans r3⟩
        split at h
        · next name s ts0 het =>
          split at h
          · next r hr =>
            have hat : atomAt S r name s = true := by
              have := hA1 _ _ hr
              simp [atomAt, this]
            simp only [hat, ↓reduceIte] at h
            refine fin _ _ (GLe.add _ _) ⟨e, he, fun name' s' ts' ht => ?_, fun name' s' ts' ht => ?_,
                fun o' s' ts' ht hna hnp => ?_⟩ ?_
              (fun _ h => h) (fun k hk => .inl ?_) (fun k hk => .inl hk) h
            · rw [het] at ht; cases ht
              refine ⟨r, ?_, fun C hC => .inr ?_⟩
              · rw [GS.add_atoms]; exact hr
              · rw [hC]; exact mem_add
            · rw [het] at ht; cases ht
            · rw [het] at ht; cases ht; exact absurd rfl (hna name)
            · intro k r' hk
              rw [GS.add_atoms] at hk; exact hA1 k r' hk
            · rw [GS.add_seen] at hk; exact hk
          · next hr =>
            refine fin { p.1 with atoms := p.1.atoms.insert (name, s) m } p.2
              ⟨fun c hc => hc, fun k hk => hk, ?_, fun _ h => h⟩
              ⟨e, he, fun name' s' ts' ht => ?_, fun name' s' ts' ht => ?_, fun o' s' ts' ht hna hnp => ?_⟩ ?_
              (fun _ h => h) (fun k hk => .inl hk) (fun k hk => .inl hk) h
            · intro k r hk
              simp only [HashMap.getElem?_insert]
              split
              · next heq => simp only [beq_iff_eq] at heq; subst heq; rw [hr] at hk; cases hk
              · exact hk
            · rw [het] at ht; cases ht
              exact ⟨m, by simp, fun _ _ => .inl rfl⟩
            · rw [het] at ht; cases ht
            · rw [het] at ht; cases ht; exact absurd rfl (hna name)
            · intro k r hk
              simp only [HashMap.getElem?_insert] at hk
              split at hk
              · next heq =>
                simp only [beq_iff_eq] at heq; subst heq; cases hk
                rw [term?_of he, het, atom_args hS he het]
              · exact hA1 k r hk
        · next name s ts0 het =>
          obtain ⟨q1, q2, q3, q4, q5⟩ := pushNew_spec p.1.seen p.2 (kidsOf V full e)
          refine fin { p.1 with seen := (pushNew p.1.seen p.2 (kidsOf V full e)).1, apps := p.1.apps.push m } _
            ⟨fun d hd => hd, q1, fun _ _ h => h, fun d hd => by simp [hd]⟩
            ⟨e, he, fun name' s' ts' ht => ?_, fun name' s' ts' ht => ?_, fun o' s' ts' ht hna hnp => ?_⟩
            hA1 q3 q4 q5 h
          · rw [het] at ht; cases ht
          · exact ⟨by simp, q2⟩
          · rw [het] at ht; cases ht; exact absurd rfl (hnp name)
        · next o s ts hna hnp het =>
          split at h
          · next c hc =>
            obtain ⟨q1, q2, q3, q4, q5⟩ := pushNew_spec p.1.seen p.2 (kidsOf V full e)
            refine fin { p.1 with seen := (pushNew p.1.seen p.2 (kidsOf V full e)).1, cs := p.1.cs.push c } _
              ⟨fun d hd => by simp [hd], q1, fun _ _ h => h, fun _ h => h⟩
              ⟨e, he, fun name' s' ts' ht => ?_, fun name' s' ts' ht => ?_, fun o' s' ts' ht hna' hnp' C hC => ?_⟩
              hA1 q3 q4 q5 h
            · rw [het] at ht; cases ht; exact absurd rfl (hna name')
            · rw [het] at ht; cases ht; exact absurd rfl (hnp name')
            · rw [het] at ht; cases ht
              rw [← nodeC_empty, hc] at hC; cases hC
              exact ⟨by simp, q2⟩
          · next hc =>
            split at h
            · -- an array operator: its arguments are visited, the node recorded
              obtain ⟨q1, q2, q3, q4, q5⟩ := pushNew_spec p.1.seen p.2 (kidsOf V full e)
              refine fin { p.1 with seen := (pushNew p.1.seen p.2 (kidsOf V full e)).1, apps := p.1.apps.push m } _
                ⟨fun d hd => hd, q1, fun _ _ h => h, fun d hd => by simp [hd]⟩
                ⟨e, he, fun name' s' ts' ht => ?_, fun name' s' ts' ht => ?_, fun o' s' ts' ht hna' hnp' C hC => ?_⟩
                hA1 q3 q4 q5 h
              · rw [het] at ht; cases ht; exact absurd rfl (hna name')
              · rw [het] at ht; cases ht; exact absurd rfl (hnp name')
              · rw [het] at ht; cases ht
                rw [← nodeC_empty, hc] at hC; cases hC
            · refine fin _ _ (GLe.refl _) ⟨e, he, fun name' s' ts' ht => ?_, fun name' s' ts' ht => ?_,
                  fun o' s' ts' ht hna' hnp' C hC => ?_⟩
                hA1 (fun _ h => h) (fun k hk => .inl hk) (fun k hk => .inl hk) h
              · rw [het] at ht; cases ht; exact absurd rfl (hna name')
              · rw [het] at ht; cases ht; exact absurd rfl (hnp name')
              · rw [het] at ht; cases ht
                rw [← nodeC_empty, hc] at hC; cases hC

/-! ## An assignment that satisfies the constraints is an interpretation -/

/-- The value of node r's variable at sort s (sort `other`: width K). -/
def valAt (K : Nat) (A : BVExpr.Assignment) (r : Nat) : (s : Srt) → s.Val (BitVec K)
  | .bool => bitOf A r
  | .bv w => bvOf A r w
  | .other => bvOf A r K
  | .array _ _ => fun _ => 0

/-- An argument (node, sort) as the value of its variable. -/
def argOf (K : Nat) (A : BVExpr.Assignment) (k : Nat × Srt) : Arg (BitVec K) := ⟨k.2, valAt K A k.1 k.2⟩

/-- The foreign function of an assignment: at the arguments `as`, the
variable of the first recorded foreign node of the symbol whose
arguments' variables hold `as`; any value at other arguments. -/
def fnOf (K : Nat) (A : BVExpr.Assignment) (rs : List AppR) (name : String) (r : Srt)
    (as : List (Arg (BitVec K))) : r.Val (BitVec K) :=
  match rs.find? (fun p => p.2.1 == name && decide (p.2.2.1 = r) && decide (p.2.2.2.map (argOf K A) = as)) with
  | some p => valAt K A p.1 r
  | none => default

/-- The interpretation of an assignment: the carrier of `other` is the
bit-vectors of width K, an atom is its first node's variable, a foreign
function is `fnOf` over the foreign nodes collected. -/
@[reducible] def interpOf (S : Store) (V : View) (g : GS) (A : BVExpr.Assignment) : Interp where
  U := BitVec (kOf S)
  elem := 0
  deq := inferInstance
  atom := fun name s => match g.atoms[(name, s)]? with
    | some r => valAt (kOf S) A r s
    | none => default
  fn := fnOf (kOf S) A (g.apps.toList.filterMap (appOf S V true))

theorem agree_valAt (K : Nat) (A : BVExpr.Assignment) (r : Nat) (s : Srt) :
    Agree (id : BitVec K → BitVec K) A r (⟨s, valAt K A r s⟩ : Arg (BitVec K)) := by
  cases s <;> first | rfl | trivial

theorem agree_eq {K : Nat} {A : BVExpr.Assignment} {k : Nat} {v : Arg (BitVec K)}
    (h : Agree (id : BitVec K → BitVec K) A k v) (hv : v.1.hasVar = true) : v = argOf K A (k, v.1) := by
  rcases v with ⟨s, x⟩
  cases s <;> simp only [Agree] at h <;> simp [argOf, valAt, h] <;> first | rfl | simp [Srt.hasVar] at hv

theorem sameT_valAt (K : Nat) (A : BVExpr.Assignment) (m h : Nat) (s : Srt) :
    (sameT K m h s).eval A = true ↔ valAt K A m s = valAt K A h s := by
  cases s <;> simp [sameT, valAt] <;> first | exact Iff.rfl | rfl

theorem map_argOf {K : Nat} {A : BVExpr.Assignment} {ks : List (Nat × Srt)} {vs : List (Arg (BitVec K))}
    (hag : All2 (fun k v => Agree (id : BitVec K → BitVec K) A k.1 v) ks vs) (hs : ks.map (·.2) = vs.map (·.1))
    (hvar : ∀ k ∈ ks, k.2.hasVar = true) :
    vs = ks.map (argOf K A) := by
  induction hag with
  | nil => rfl
  | @cons k v ks vs h _ ih =>
    simp only [List.map_cons, List.cons.injEq] at hs ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at hvar
    refine ⟨?_, ih hs.2 hvar.2⟩
    rw [agree_eq h (by rw [← hs.1]; exact hvar.1), ← hs.1]

theorem ack_premise (K : Nat) (A : BVExpr.Assignment) :
    ∀ (ks ls : List (Nat × Srt)), ks.map (argOf K A) = ls.map (argOf K A) →
      ∀ c ∈ List.zipWith (fun k l => sameT K k.1 l.1 k.2) ks ls, c.eval A = true
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | k :: ks, l :: ls, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, ack_premise K A ks ls h2⟩
    obtain ⟨k1, ks1⟩ := k
    obtain ⟨l1, ls1⟩ := l
    simp only [argOf, Sigma.mk.injEq] at h1
    obtain ⟨hs, h1⟩ := h1
    subst hs
    rw [sameT_valAt]; exact eq_of_heq h1

theorem ackOne_some {K : Nat} {A : BVExpr.Assignment} {p q : AppR} (hn : p.2.1 = q.2.1) (hs : p.2.2.1 = q.2.2.1)
    (ha : p.2.2.2.map (argOf K A) = q.2.2.2.map (argOf K A))
    (hv1 : p.2.2.1.hasVar = true) (hv2 : p.2.2.2.all (·.2.hasVar) = true) : ∃ C, ackOne K p q = some C := by
  have hk : p.2.2.2.map (·.2) = q.2.2.2.map (·.2) := by
    have := congrArg (List.map Sigma.fst) ha
    simpa [List.map_map, Function.comp_def, argOf] using this
  unfold ackOne
  split
  · exact ⟨_, rfl⟩
  · next h =>
    exfalso; apply h
    simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨⟨hn, hs⟩, hk⟩, hv1⟩, hv2⟩

theorem ackOne_eval {K : Nat} {A : BVExpr.Assignment} {p q : AppR} {C : LE} (hC : ackOne K p q = some C)
    (hev : C.eval A = true) (ha : p.2.2.2.map (argOf K A) = q.2.2.2.map (argOf K A)) :
    valAt K A p.1 p.2.2.1 = valAt K A q.1 p.2.2.1 := by
  unfold ackOne at hC
  split at hC
  · simp only [Option.some.injEq] at hC; subst hC
    have hp := (eval_conjE A _).mpr (ack_premise K A _ _ ha)
    simp only [implE, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not, Gate.eval, hp] at hev
    simp only [Bool.not_true, Bool.false_or] at hev
    exact (sameT_valAt K A _ _ _).mp hev
  · simp at hC

theorem pairs_cases {α : Type} : ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l →
    x = y ∨ (x, y) ∈ pairs l ∨ (y, x) ∈ pairs l
  | [], _, _, hx, _ => by simp at hx
  | z :: zs, x, y, hx, hy => by
    simp only [List.mem_cons] at hx hy
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact .inl rfl
    · exact .inr (.inl (.inl ⟨y, hy, rfl, rfl⟩))
    · exact .inr (.inr (.inl ⟨x, hx, rfl, rfl⟩))
    · rcases pairs_cases hx hy with h | h | h
      · exact .inl h
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inr h))

theorem all2_agree {S : Store} {A : BVExpr.Assignment} {I : Interp} {K : Nat} {enc : I.U → BitVec K}
    {l : List Nat} {ts : List Term}
    (h : All2 (fun k t => S.term? k = some t) l ts)
    (P : ∀ k t, k ∈ l → t ∈ ts → S.term? k = some t → Agree enc A k (val I t)) :
    All2 (fun k v => Agree enc A k.1 v) (l.zip (ts.map Term.srt)) (ts.map (val I)) := by
  induction h with
  | nil => exact .nil
  | cons hkt _ ih =>
    exact .cons (P _ _ (by simp) (by simp) hkt)
      (ih fun k t hk ht hkt' => P k t (by simp [hk]) (by simp [ht]) hkt')

/-- Arguments whose variables hold their values are read by `axOf`. -/
theorem all2_argOk {S : Store} {A : BVExpr.Assignment} {I : Interp} {K : Nat} {enc : I.U → BitVec K}
    {l : List Nat} {ts : List Term} (h : All2 (fun k t => S.term? k = some t) l ts)
    (hag : All2 (fun k v => Agree enc A k.1 v) (l.zip (ts.map Term.srt)) (ts.map (val I))) :
    All2 (fun k v => ArgOk A enc (axOf S {}) k.1 v) (l.zip (ts.map Term.srt)) (ts.map (val I)) := by
  induction h with
  | nil => exact .nil
  | cons hkt _ ih =>
    simp only [List.map_cons, List.zip_cons_cons] at hag ⊢
    cases hag with
    | cons h1 h2 => exact .cons ⟨h1, axOf_ok hkt h1⟩ (ih h2)

/-- The sorts of a list of arguments, read off their `argOf` values. -/
theorem all_hasVar_of_argOf {K : Nat} {A : BVExpr.Assignment} {ks ls : List (Nat × Srt)}
    (h : ks.map (argOf K A) = ls.map (argOf K A)) (hl : ∀ k ∈ ls, k.2.hasVar = true) :
    ks.all (·.2.hasVar) = true := by
  have hk : ks.map (·.2) = ls.map (·.2) := by
    have := congrArg (List.map Sigma.fst) h
    simpa [List.map_map, Function.comp_def, argOf] using this
  refine List.all_eq_true.mpr fun k hk' => ?_
  have hm : k.2 ∈ ls.map (·.2) := by rw [← hk]; exact List.mem_map_of_mem hk'
  obtain ⟨l, hl', hlk⟩ := List.mem_map.mp hm
  rw [← hlk]; exact hl l hl'

/-- Under an assignment that satisfies every constraint collected (and
Ackermann's constraints of the foreign nodes), every node seen holds its
value under `interpOf`. -/
theorem node_agree {S : Store} {V : View} (hS : StoreOk S) (hAF : ArrayFree S) {g : GS} {A : BVExpr.Assignment}
    (hdone : ∀ m, g.seen.contains m = true → Done S V true g m)
    (hcs : ∀ c ∈ g.cs.toList ++ ackC S V true g.apps.toList, c.eval A = true) :
    ∀ (n : Nat) (t : Term) (m : Nat), sizeOf t < n → g.seen.contains m = true → S.term? m = some t →
      Agree (id : BitVec (kOf S) → BitVec (kOf S)) A m (val (interpOf S V g A) t) := by
  intro n
  induction n with
  | zero => intro t m h; omega
  | succ n ih =>
    intro t m hsz hm ht
    obtain ⟨e, he, hatom, happ, hop⟩ := hdone m hm
    have het : e.term = t := by rw [term?_of he] at ht; cases ht; rfl
    rcases t with ⟨o, s, ts⟩
    have hargs := StoreOk.args hS he
    rw [het] at hargs
    simp only [Term.args] at hargs
    have hlen := hargs.length
    have hsnd : ((e.args.toList).zip (ts.map Term.srt)).map (·.2) = ts.map Term.srt := by
      rw [List.map_snd_zip]; simp [hlen]
    have hsm : s.hasVar = true := hAF m _ ht
    have hvar : ∀ k ∈ (e.args.toList).zip (ts.map Term.srt), k.2.hasVar = true := by
      intro k hk
      have hm : k.2 ∈ ts.map Term.srt := by rw [← hsnd]; exact List.mem_map_of_mem hk
      obtain ⟨t', ht', hkt⟩ := List.mem_map.mp hm
      obtain ⟨k', -, hk'⟩ := hargs.mem_right ht'
      rw [← hkt]; exact hAF k' t' hk'
    -- the arguments hold their values (induction), when they are seen
    have hag : (∀ k ∈ e.args.toList, g.seen.contains k = true) →
        All2 (fun k v => Agree (id : BitVec (kOf S) → BitVec (kOf S)) A k.1 v)
          ((e.args.toList).zip (ts.map Term.srt)) (ts.map (val (interpOf S V g A))) := by
      intro hk
      have hsub : ∀ t' ∈ ts, sizeOf t' < n := by
        intro t' ht'
        have := List.sizeOf_lt_of_mem ht'
        simp only [Sem.Term.node.sizeOf_spec] at hsz
        omega
      exact all2_agree (I := interpOf S V g A) (enc := (id : BitVec (kOf S) → BitVec (kOf S))) hargs
        fun k t' hk' ht' hkt => ih t' k (hsub t' ht') (hk k hk') hkt
    by_cases hoa : ∃ name, o = .atom name
    · obtain ⟨name, rfl⟩ := hoa
      obtain ⟨r, hr, hc⟩ := hatom name s ts het
      have hv : val (interpOf S V g A) (.node (.atom name) s ts) = ⟨s, valAt (kOf S) A r s⟩ := by
        simp only [val, Term.srt, denote_node, Sem.evalOp, interpOf, hr]
      rw [hv]
      rcases hc (sameT (kOf S) m r s) (by simp [sameE, hsm]) with rfl | hCin
      · exact agree_valAt _ A _ s
      · have := (sameT_valAt (kOf S) A m r s).mp (hcs _ (List.mem_append_left _ hCin))
        rw [← this]; exact agree_valAt _ A m s
    by_cases hop' : ∃ name, o = .app name
    · obtain ⟨name, rfl⟩ := hop'
      obtain ⟨hmapp, hkids⟩ := happ name s ts het
      have hag' := hag (by simpa [kidsOf] using hkids)
      have hvs := map_argOf hag' (by rw [hsnd]; simp [List.map_map, Function.comp_def]) hvar
      have hrm : ((m, name, s, (e.args.toList).zip (ts.map Term.srt)) : AppR) ∈
          g.apps.toList.filterMap (appOf S V true) := by
        refine List.mem_filterMap.mpr ⟨m, hmapp, ?_⟩
        simp [appOf, he, het, kidsOf]
      have hval : val (interpOf S V g A) (.node (.app name) s ts) =
          ⟨s, fnOf (kOf S) A (g.apps.toList.filterMap (appOf S V true)) name s
            (((e.args.toList).zip (ts.map Term.srt)).map (argOf (kOf S) A))⟩ := by
        simp only [val, Term.srt, denote_node, Sem.evalOp]
        rw [← hvs]
      rw [hval]
      unfold fnOf
      split
      · next p hp =>
        have hpP := List.find?_some hp
        have hpm := List.mem_of_find?_eq_some hp
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpP
        obtain ⟨⟨hn, hs⟩, ha⟩ := hpP
        suffices h : valAt (kOf S) A p.1 s = valAt (kOf S) A m s by rw [h]; exact agree_valAt _ A m s
        rcases pairs_cases hpm hrm with h | h | h
        · rw [h]
        · obtain ⟨C, hC⟩ := ackOne_some (p := p) (q := (m, name, s, _)) hn hs ha (by rw [hs]; exact hsm)
            (all_hasVar_of_argOf ha hvar)
          have hev := hcs C (List.mem_append_right _ (by unfold ackC; exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h, hC⟩)))
          have := ackOne_eval hC hev ha
          rw [hs] at this; exact this
        · obtain ⟨C, hC⟩ := ackOne_some (q := p) (p := (m, name, s, _)) hn.symm hs.symm ha.symm hsm
            (List.all_eq_true.mpr hvar)
          have hev := hcs C (List.mem_append_right _ (by unfold ackC; exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h, hC⟩)))
          exact (ackOne_eval hC hev ha.symm).symm
      · next hn =>
        exfalso
        have := List.find?_eq_none.mp hn _ hrm
        simp at this
    · have hna : ∀ name, o ≠ .atom name := fun name h => hoa ⟨name, h⟩
      have hnp : ∀ name, o ≠ .app name := fun name h => hop' ⟨name, h⟩
      have hwf : (Term.node o s ts).wf = true := by rw [← het]; exact (hS m e he).1
      have hok : opOk o s (ts.map Term.srt) = true := by
        simp only [Term.wf, Bool.and_eq_true] at hwf; exact hwf.1
      obtain ⟨C, hC⟩ := opDef_some (kOf S) (axOf S {}) m o s ((e.args.toList).zip (ts.map Term.srt))
        (by rw [hsnd]; exact hok) hna hnp hsm hvar
      obtain ⟨hCin, hkids⟩ := hop o s ts het hna hnp C (by simpa [kidsOf] using hC)
      have hag' := all2_argOk (I := interpOf S V g A) (enc := (id : BitVec (kOf S) → BitVec (kOf S))) hargs (hag (by simpa [kidsOf] using hkids))
      have hiff := opDef_iff A (interpOf S V g A).atom (interpOf S V g A).fn m o s _
        (ts.map (val (interpOf S V g A)))
        (by simpa [List.map_map, Function.comp_def] using hok)
        (by rw [hsnd]; simp [List.map_map, Function.comp_def]) hag' (fun v _ u _ => injOn_id v u) hC
      have := hiff.mp (hcs C (List.mem_append_left _ hCin))
      have hv : val (interpOf S V g A) (.node o s ts) = ⟨s, Sem.evalOp (interpOf S V g A).atom
          (interpOf S V g A).fn o s (ts.map (val (interpOf S V g A)))⟩ :=
        congrArg (fun x => (⟨s, x⟩ : Arg (interpOf S V g A).U)) (denote_node (interpOf S V g A) o s ts)
      rw [hv]; exact this

/-! ## The fuel of the collection is enough -/

/-- The number of defined nodes not seen yet. -/
def unseen (S : Store) (seen : HashSet Nat) : Nat := (S.keys.filter fun k => !seen.contains k).length

def Defd (S : Store) (k : Nat) : Prop := (S.term? k).isSome = true

theorem filter_drop_one (l : List Nat) (hl : l.Nodup) (P : Nat → Bool) (k : Nat) (hk : k ∈ l) (hP : P k = true) :
    (l.filter fun j => P j && j != k).length + 1 = (l.filter P).length := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · have : (l.filter fun j => P j && j != k) = l.filter P :=
        List.filter_congr fun j hj => by
          have : j ≠ k := fun h => hl.1 (h ▸ hj)
          simp [this]
      simp [List.filter_cons, hP, this]
    · have hne : a ≠ k := fun h => hl.1 (h ▸ hk)
      have := ih hl.2 hk
      by_cases hPa : P a = true
      · simp [List.filter_cons, hPa, hne, this]
      · simp [List.filter_cons, hPa, this]

theorem unseen_insert {S : Store} {seen : HashSet Nat} {k : Nat} (hk : Defd S k) (hn : seen.contains k = false) :
    unseen S (seen.insert k) + 1 = unseen S seen := by
  unfold unseen
  have hmem : k ∈ S.keys := by
    rw [HashMap.mem_keys, HashMap.mem_iff_contains]
    simp only [Defd, Store.term?, Option.isSome_map] at hk
    exact HashMap.contains_eq_isSome_getElem?.trans hk
  have := filter_drop_one S.keys HashMap.nodup_keys (fun j => !seen.contains j) k hmem (by simp [hn])
  rw [← this]
  congr 2
  apply List.filter_congr
  intro j _
  simp only [HashSet.contains_insert, Bool.not_or, Bool.and_comm]
  cases h : (k == j) <;> cases h' : (j != k) <;> simp_all [bne_iff_ne, beq_iff_eq] <;> omega

/-- `pushNew` of defined nodes: the stack grows by the nodes the seen set
gains; the stack stays seen and without duplicates. -/
theorem pushNew_count {S : Store} (seen : HashSet Nat) (st l : List Nat) (hl : ∀ k ∈ l, Defd S k)
    (hst : ∀ k ∈ st, seen.contains k = true) (hnd : st.Nodup) :
    let p := pushNew seen st l
    p.2.length + unseen S p.1 = st.length + unseen S seen ∧ (∀ k ∈ p.2, p.1.contains k = true) ∧ p.2.Nodup ∧
      (∀ k ∈ p.2, k ∈ st ∨ k ∈ l) := by
  induction l generalizing seen st with
  | nil => exact ⟨rfl, hst, hnd, fun k hk => .inl hk⟩
  | cons k l ih =>
    simp only [pushNew]
    split
    · next hk =>
      obtain ⟨h1, h2, h3, h4⟩ := ih seen st (fun j hj => hl j (by simp [hj])) hst hnd
      exact ⟨h1, h2, h3, fun j hj => (h4 j hj).imp_right fun h => by simp [h]⟩
    · next hk =>
      simp only [Bool.not_eq_true] at hk
      have hst' : ∀ j ∈ k :: st, (seen.insert k).contains j = true := by
        intro j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · simp [HashSet.contains_insert]
        · simp [HashSet.contains_insert, hst j hj]
      have hnd' : (k :: st).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h => ?_, hnd⟩
        rw [hst k h] at hk; cases hk
      obtain ⟨h1, h2, h3, h4⟩ := ih (seen.insert k) (k :: st) (fun j hj => hl j (by simp [hj])) hst' hnd'
      refine ⟨?_, h2, h3, fun j hj => ?_⟩
      · rw [h1]
        have := unseen_insert (hl k (by simp)) hk
        simp only [List.length_cons]; omega
      · rcases h4 j hj with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inr (by simp)
          · exact .inl h
        · exact .inr (by simp [h])

theorem viewStep_count {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (K : Nat) {m : Nat} {e : Node}
    (he : S[m]? = some e) (g : GS) (st : List Nat) (hst : ∀ k ∈ st, g.seen.contains k = true) (hnd : st.Nodup)
    (hd : ∀ k ∈ st, Defd S k) :
    let p := viewStep K V m e g st
    p.2.length + unseen S p.1.seen = st.length + unseen S g.seen ∧ (∀ k ∈ p.2, p.1.seen.contains k = true) ∧
      p.2.Nodup ∧ (∀ k ∈ p.2, Defd S k) := by
  unfold viewStep
  split
  · next h hh =>
    have hdh : Defd S h := by
      obtain ⟨_, th, _, hh', _⟩ := hV m h hh
      simp [Defd, hh']
    obtain ⟨h1, h2, h3, h4⟩ := pushNew_count (S := S) g.seen st [h] (by simpa using hdh) hst hnd
    refine ⟨h1, h2, h3, fun k hk => ?_⟩
    rcases h4 k hk with h' | h'
    · exact hd k h'
    · simp at h'; subst h'; exact hdh
  · exact ⟨rfl, hst, hnd, hd⟩

/-- The collection of the third try ends (returns a formula) when it
starts with enough fuel: one more than the stack and the defined nodes
not seen. -/
theorem gather_some {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) :
    ∀ (fuel : Nat) (st : List Nat) (g : GS), (∀ k ∈ st, Defd S k) → st.Nodup →
      (∀ k ∈ st, g.seen.contains k = true) → st.length + unseen S g.seen < fuel →
      (gather S {} V true {} fuel st g).isSome = true := by
  intro fuel
  induction fuel with
  | zero => intro st g _ _ _ h; omega
  | succ fuel ih =>
    intro st g hd hnd hst hlt
    cases st with
    | nil => simp [gather]
    | cons m st =>
      simp only [gather, HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte]
      have hm := hd m (by simp)
      simp only [Defd, Store.term?, Option.isSome_map] at hm
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
      rw [he]
      simp only
      have hnd' := (List.nodup_cons.mp hnd).2
      obtain ⟨c1, c2, c3, c4⟩ := viewStep_count hS hV (kOf S) he g st (fun k hk => hst k (by simp [hk])) hnd'
        (fun k hk => hd k (by simp [hk]))
      generalize viewStep (kOf S) V m e g st = p at c1 c2 c3 c4
      have hlt' : p.2.length + unseen S p.1.seen < fuel := by
        simp only [List.length_cons] at hlt; omega
      have add_seen : ∀ (g : GS) (c : Option LE), (g.add c).seen = g.seen := by
        intro g c; cases c <;> rfl
      split
      · split
        · split
          · exact ih _ _ c4 c3 (by rw [add_seen]; exact c2) (by rw [add_seen]; exact hlt')
          · exact ih _ _ c4 c3 c2 hlt'
        · exact ih _ _ c4 c3 c2 hlt'
      · have hkd : ∀ k ∈ kidsOf V true e, Defd S k := by
          intro k hk
          obtain ⟨t, -, ht⟩ := (StoreOk.args hS he).mem_left (by simpa [kidsOf] using hk)
          simp [Defd, ht]
        obtain ⟨d1, d2, d3, d4⟩ := pushNew_count (S := S) p.1.seen p.2 (kidsOf V true e) hkd c2 c3
        refine ih _ _ (fun k hk => ?_) d3 d2 (by simp only at d1 ⊢; omega)
        rcases d4 k hk with h | h
        · exact c4 k h
        · exact hkd k h
      · split
        · rename_i c hc
          have hkd : ∀ k ∈ kidsOf V true e, Defd S k := by
            intro k hk
            obtain ⟨t, -, ht⟩ := (StoreOk.args hS he).mem_left (by simpa [kidsOf] using hk)
            simp [Defd, ht]
          obtain ⟨d1, d2, d3, d4⟩ := pushNew_count (S := S) p.1.seen p.2 (kidsOf V true e) hkd c2 c3
          refine ih _ _ (fun k hk => ?_) d3 d2 (by simp only at d1 ⊢; omega)
          rcases d4 k hk with h | h
          · exact c4 k h
          · exact hkd k h
        · split
          · have hkd : ∀ k ∈ kidsOf V true e, Defd S k := by
              intro k hk
              obtain ⟨t, -, ht⟩ := (StoreOk.args hS he).mem_left (by simpa [kidsOf] using hk)
              simp [Defd, ht]
            obtain ⟨d1, d2, d3, d4⟩ := pushNew_count (S := S) p.1.seen p.2 (kidsOf V true e) hkd c2 c3
            refine ih _ _ (fun k hk => ?_) d3 d2 (by simp only at d1 ⊢; omega)
            rcases d4 k hk with h | h
            · exact c4 k h
            · exact hkd k h
          · exact ih _ _ c4 c3 c2 hlt'

theorem factC_nodes {S : Store} {f : Fact} (hf : FactOk S f) : ∀ k ∈ (factC S f).2, Defd S k := by
  have hall : ∀ {args : Array Nat} {ts : List Term}, termsOf S args.toList = some ts → ∀ k ∈ args.toList, Defd S k := by
    intro args ts h k hk
    obtain ⟨t, -, ht⟩ := (termsOf_all2 h).mem_left hk
    simp [Defd, ht]
  cases f with
  | weak _ _ _ _ => simp [factC]
  | eq p q =>
    obtain ⟨tp, tq, hp, hq, -⟩ := hf
    intro k hk
    simp only [factC, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · simp [Defd, hp]
    · simp [Defd, hq]
  | atom k args ints =>
    obtain ⟨ts, hts, -⟩ := hf
    have hd := hall hts
    intro j hj
    cases k <;> simp only [factC] at hj <;> split at hj <;> (try split at hj) <;> (try split at hj) <;>
      simp_all <;> rcases hj with rfl | rfl <;> simp_all

/-- The third try always builds its formula on a well-formed state:
sides defined, of one sort that is not `other`. -/
theorem formula_some (x : ClassIn) (hS : StoreOk x.store) (hAF : ArrayFree x.store) (hF : FactsOk x.store x.facts)
    (hV : ViewOk x.store x.view)
    (hab : ∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧ ea.term.srt = eb.term.srt) :
    (formula x true {}).isSome = true := by
  obtain ⟨ea, eb, ha, hb, -⟩ := hab
  have hsa : srtOf x.store x.a = some ea.term.srt := by simp [srtOf, term?_of ha]
  obtain ⟨goal, hgoal⟩ : ∃ C, sameE (kOf x.store) x.a x.b ea.term.srt = some C :=
    ⟨sameT (kOf x.store) x.a x.b ea.term.srt, by simp [sameE, hAF _ _ (term?_of ha)]⟩
  have hroots : ∀ k ∈ x.a :: x.b :: ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2),
      Defd x.store k := by
    intro k hk
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_filterMap] at hk
    rcases hk with rfl | rfl | ⟨_, ⟨f, ⟨h, -, hfh⟩, rfl⟩, hk⟩
    · simp [Defd, term?_of ha]
    · simp [Defd, term?_of hb]
    · exact factC_nodes (hF h f hfh) k hk
  obtain ⟨d1, d2, d3, d4⟩ := pushNew_count (S := x.store) {} [] _ hroots (by simp) List.nodup_nil
  have hun : unseen x.store {} = x.store.size := by
    have ft : ∀ l : List Nat, (l.filter fun _ => true) = l := fun l => by
      induction l <;> simp_all [List.filter_cons]
    simp [unseen, HashSet.contains_empty, HashMap.length_keys, ft]
  have hsome := gather_some hS hV (x.store.size + 1) _
    { seen := (pushNew {} [] (x.a :: x.b :: ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))).1,
      cs := (((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).filterMap (·.1)).toArray }
    (fun k hk => (d4 k hk).elim (fun h => absurd h (by simp)) (hroots k)) d3 d2
    (by simp only at d1 ⊢; rw [hun] at d1; simp at d1; omega)
  have hv := hAF _ _ (term?_of ha)
  have hga : goalOf x.store x.a x.b ea.term.srt = some goal := by
    revert hv hgoal; cases ea.term.srt <;> simp [goalOf, Srt.hasVar]
  have hG0 : goalG x.a x.b ea.term.srt = [] := by
    revert hv; cases ea.term.srt <;> simp [goalG, Srt.hasVar]
  unfold formula formulaAB
  simp only [↓reduceIte, hsa, hga, hG0, List.all_nil, Bool.not_true, Bool.false_eq_true]
  split
  · rfl
  · next h => rw [h] at hsome; cases hsome

/-! ## Completeness -/

/-- A true step: the formula of the third try is unsatisfiable. -/
theorem formula_complete (x : ClassIn) (hS : StoreOk x.store) (hAF : ArrayFree x.store) (heq : EqN x.store x.a x.b)
    {φ : LE} (hφ : formula x true {} = some φ) : φ.Unsat := by
  obtain ⟨ta, tb, hta, htb, hab⟩ := heq
  unfold formula at hφ
  simp only [↓reduceIte] at hφ
  unfold formulaAB at hφ
  split at hφ
  · simp at hφ
  · next s hsa =>
    obtain ⟨ta', hta', hts⟩ := srtOf_some hsa
    rw [hta] at hta'; cases hta'
    split at hφ
    · simp at hφ
    · next goal hgoal' =>
      have hv := hAF _ _ hta
      have hgoal : sameE (kOf x.store) x.a x.b s = some goal := by
        rw [← hts]; rw [← hts] at hgoal'; revert hv hgoal'; cases ta.srt <;> simp [goalOf, Srt.hasVar]
      dsimp only at hφ
      split at hφ
      · simp at hφ
      split at hφ
      · next g hgat =>
        simp only [Option.some.injEq] at hφ; subst hφ
        obtain ⟨q1, q2, q3, q4, q5⟩ := pushNew_spec {} [] (x.a :: x.b ::
          ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))
        have hI : GInv x.store x.view true (pushNew {} [] (x.a :: x.b ::
            ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))).2
            { seen := (pushNew {} [] (x.a :: x.b ::
              ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))).1,
              cs := (((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).filterMap (·.1)).toArray } := by
          refine ⟨fun k hk => ?_, fun k hk hn => ?_, fun k r hk => by simp at hk⟩
          · rcases q5 k hk with h | h
            · simp at h
            · exact h
          · rcases q4 k hk with h | h
            · simp at h
            · exact absurd h hn
        obtain ⟨hdone, -, hle⟩ := gather_done hS true _ _ _ _ hgat hI
        have ha : g.seen.contains x.a = true := hle.2.1 _ (q2 _ (by simp))
        have hb : g.seen.contains x.b = true := hle.2.1 _ (q2 _ (by simp))
        intro A
        simp only [eval_andE, BVLogicalExpr.eval_not]
        by_cases hc : (conjE (g.cs.toList ++ ackC x.store x.view true g.apps.toList ++
            extOf x.store x.view true (goalG x.a x.b s) g.apps.toList)).eval A = true
        · have hcs' := (eval_conjE A _).mp hc
          have hcs : ∀ c ∈ g.cs.toList ++ ackC x.store x.view true g.apps.toList, c.eval A = true :=
            fun c h => hcs' c (List.mem_append_left _ h)
          have aa := node_agree hS hAF hdone hcs _ ta x.a (Nat.lt_succ_self _) ha hta
          have ab := node_agree hS hAF hdone hcs _ tb x.b (Nat.lt_succ_self _) hb htb
          have hsb : tb.srt = s := by rw [← hts]; exact (EqT.srt hab).symm
          have := (sameE_iff A aa ab hts hsb (injOn_id _ _) hgoal).mpr (hab _)
          simp only [List.append_assoc] at hc
          simp [hc, this]
        · simp only [Bool.not_eq_true, List.append_assoc] at hc
          simp [hc]
      · simp at hφ

/-- A complete oracle: every unsatisfiable formula is refuted (the
bit-blaster, the SAT solver and the LRAT checker together). -/
def OracleComplete (sat : SatOracle) : Prop := ∀ φ : LE, φ.Unsat → refutes sat φ = true

/-- The fallback is complete: on a well-formed state, with a complete
oracle, a true step is
accepted. -/
theorem fallback_complete (sat : SatOracle) (hO : OracleComplete sat) (x : ClassIn)
    (hS : StoreOk x.store) (hAF : ArrayFree x.store) (hF : FactsOk x.store x.facts) (hV : ViewOk x.store x.view)
    (heq : EqN x.store x.a x.b) : fallback sat x = true := by
  have hb : (formula x true {}).isSome = true := by
    obtain ⟨ta, tb, hta, htb, e⟩ := heq
    simp only [Store.term?, Option.map_eq_some_iff] at hta htb
    obtain ⟨ea, ha, rfl⟩ := hta
    obtain ⟨eb, hb, rfl⟩ := htb
    exact formula_some x hS hAF hF hV ⟨ea, eb, ha, hb, EqT.srt e⟩
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp hb
  simp only [fallback, Bool.or_eq_true]
  refine .inr ?_
  simp only [tryF, hφ]
  exact hO φ (formula_complete x hS hAF heq hφ)

/-! ## Completeness of the fallback of f steps -/

/-- The constraint of an atom holds under an assignment whose variables of
the atom's nodes hold their values under an interpretation where the atom
holds. -/
theorem factC_eval {S : Store} {k : AtomK} {args : Array Nat} {ints : Array Int} {C : LE}
    (hC : (factC S (.atom k args ints)).1 = some C) {ts : List Term} (hts : termsOf S args.toList = some ts)
    (I : Interp) (hm : atomMeaning I k ts ints.toList) (A : BVExpr.Assignment) (enc : I.U → BitVec (kOf S))
    (hinj : ∀ v u : Arg I.U, InjOn enc v u)
    (hA : ∀ n ∈ args.toList, ∀ t, S.term? n = some t → Agree enc A n (val I t)) : C.eval A = true := by
  cases k with
  | ne =>
    simp only [factC] at hC
    split at hC
    · next p q hargs hints =>
      simp only [Option.bind_eq_some_iff] at hC
      obtain ⟨s, hs, hC⟩ := hC
      split at hC
      · next hq =>
        simp only [Option.map_eq_some_iff] at hC
        obtain ⟨C', hC', rfl⟩ := hC
        rw [hargs] at hts hA
        obtain ⟨tp, tq, rfl, hp, hq'⟩ := termsOf_pair hts
        obtain ⟨tp', hp', hs'⟩ := srtOf_some hs
        rw [hp] at hp'; cases hp'
        have hqs : srtOf S q = some s := by simpa using hq
        obtain ⟨tq', hq'', hsq⟩ := srtOf_some hqs
        rw [hq'] at hq''; cases hq''
        rw [hints] at hm
        simp only [atomMeaning] at hm
        simp only [BVLogicalExpr.eval_not, Bool.not_eq_eq_eq_not, Bool.not_true]
        have := sameE_iff A (hA p (by simp) tp hp) (hA q (by simp) tq hq') hs' hsq (hinj _ _) hC'
        cases hev : BVLogicalExpr.eval A C'
        · rfl
        · exact absurd (this.mp hev) hm
      · simp at hC
    · simp at hC
  | diff =>
    simp only [factC] at hC
    split at hC
    · next p q c hargs hints =>
      split at hC
      · next w w' hps hqs =>
        split at hC
        · next hw =>
          subst hw
          simp only [Option.some.injEq] at hC; subst hC
          rw [hargs] at hts hA
          obtain ⟨tp, tq, rfl, hp, hq⟩ := termsOf_pair hts
          obtain ⟨tp', hp', hs'⟩ := srtOf_some hps
          rw [hp] at hp'; cases hp'
          obtain ⟨tq', hq', hsq⟩ := srtOf_some hqs
          rw [hq] at hq'; cases hq'
          rw [hints] at hm
          simp only [atomMeaning] at hm
          obtain ⟨w2, h1, _, h3⟩ := hm
          rw [hs'] at h1; cases h1
          have ap := agree_bv A (hA p (by simp) tp hp) (show (val I tp).1 = .bv w from hs')
          have aq := agree_bv A (hA q (by simp) tq hq) (show (val I tq).1 = .bv w from hsq)
          simp only [eval_eqE, BVExpr.eval_bin, BVBinOp.eval_add, eval_negE, eval_vE, BVExpr.eval_const,
            ap, aq, ← BitVec.sub_eq_add_neg, h3, beq_self_eq_true]
        · simp at hC
      · simp at hC
    · simp at hC
  | range =>
    simp only [factC] at hC
    split at hC
    · next p lo hi hargs hints =>
      split at hC
      · next w hps =>
        simp only [Option.some.injEq] at hC; subst hC
        rw [hargs] at hts hA
        obtain ⟨tp, rfl, hp⟩ := termsOf_single hts
        obtain ⟨tp', hp', hs'⟩ := srtOf_some hps
        rw [hp] at hp'; cases hp'
        rw [hints] at hm
        simp only [atomMeaning] at hm
        obtain ⟨w2, h1, hlo, hhi⟩ := hm
        rw [hs'] at h1; cases h1
        have ap := agree_bv A (hA p (by simp) tp hp) (show (val I tp).1 = .bv w from hs')
        generalize Arg.bv w (val I tp) = X at ap hlo hhi
        have hX := X.isLt
        have hc : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
        simp only [eval_andE, Bool.and_eq_true]
        constructor
        · split
          · rfl
          · split
            · next h0 h1 =>
              simp only [BVLogicalExpr.eval_not, eval_ultE, eval_vE, ap, BVExpr.eval_const,
                Bool.not_eq_eq_eq_not, Bool.not_true]
              cases hu : X.ult (BitVec.ofNat w lo.toNat)
              · rfl
              · have hl : lo.toNat < 2 ^ w := by omega
                rw [toNat_lt_of_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at hu
                omega
            · next h0 h1 => exfalso; omega
        · split
          · next h0 => exfalso; omega
          · split
            · next h0 h1 =>
              simp only [BVLogicalExpr.eval_not, eval_ultE, eval_vE, ap, BVExpr.eval_const,
                Bool.not_eq_eq_eq_not, Bool.not_true]
              cases hu : (BitVec.ofNat w hi.toNat).ult X
              · rfl
              · have hl : hi.toNat < 2 ^ w := by omega
                rw [toNat_lt_of_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at hu
                omega
            · rfl
      · simp at hC
    · simp at hC

/-- An atom of the right shape over bit-vectors of one width has a
constraint. -/
theorem factC_atom_some {S : Store} {k : AtomK} {args : Array Nat} {ints : Array Int}
    (hsh : (args.size, ints.size) = atomShape k) (hw : bvOneWidth S args.toList = true) :
    ((factC S (.atom k args ints)).1).isSome = true := by
  obtain ⟨al⟩ := args
  obtain ⟨il⟩ := ints
  cases k <;> simp only [atomShape, List.size_toArray, Prod.mk.injEq] at hsh <;>
    rcases al with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;> simp at hsh <;>
    rcases il with _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩ <;> simp at hsh <;>
    simp only [bvOneWidth, List.map_cons, List.map_nil] at hw <;>
    simp only [factC, srtOf] <;>
    generalize Option.map Term.srt (S.term? p) = sp at hw ⊢ <;>
    (try generalize Option.map Term.srt (S.term? q) = sq at hw ⊢) <;>
    rcases sp with _ | ⟨_ | w | _ | _⟩ <;> simp at hw <;> (try rcases sq with _ | ⟨_ | w' | _ | _⟩) <;>
    simp_all [sameE, Srt.hasVar]

/-- A true f step: the formula of the second try is unsatisfiable. -/
theorem factFormula_complete (x : FactIn) (hS : StoreOk x.store) (hAF : ArrayFree x.store) (hh : AtomHolds x.store x.k x.args x.ints)
    {φ : LE} (hφ : factFormula x true = some φ) : φ.Unsat := by
  obtain ⟨ts, hts, hm⟩ := hh
  unfold factFormula at hφ
  split at hφ
  · simp at hφ
  · next goal hgoal =>
    simp only at hφ
    split at hφ
    · next g hgat =>
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨q1, q2, q3, q4, q5⟩ := pushNew_spec {} [] (x.args.toList ++
        ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))
      have hI : GInv x.store x.view true (pushNew {} [] (x.args.toList ++
          ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))).2
          { seen := (pushNew {} [] (x.args.toList ++
            ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))).1,
            cs := (((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).filterMap (·.1)).toArray } := by
        refine ⟨fun k hk => ?_, fun k hk hn => ?_, fun k r hk => by simp at hk⟩
        · rcases q5 k hk with h | h
          · simp at h
          · exact h
        · rcases q4 k hk with h | h
          · simp at h
          · exact absurd h hn
      obtain ⟨hdone, -, hle⟩ := gather_done hS true _ _ _ _ hgat hI
      intro A
      simp only [eval_andE, BVLogicalExpr.eval_not]
      by_cases hc : (conjE (g.cs.toList ++ ackC x.store x.view true g.apps.toList)).eval A = true
      · have hcs := (eval_conjE A _).mp hc
        have hA : ∀ n ∈ x.args.toList, ∀ t, x.store.term? n = some t →
            Agree (id : BitVec (kOf x.store) → BitVec (kOf x.store)) A n (val (interpOf x.store x.view g A) t) :=
          fun n hn t ht => node_agree hS hAF hdone hcs _ t n (Nat.lt_succ_self _)
            (hle.2.1 _ (q2 _ (by simp [hn]))) ht
        have := factC_eval hgoal hts (interpOf x.store x.view g A) (hm _) A id injOn_id hA
        simp [hc, this]
      · simp only [Bool.not_eq_true] at hc
        simp [hc]
    · simp at hφ

/-- The second try builds its formula when the atom has a constraint and
its nodes are defined. -/
theorem factFormula_some (x : FactIn) (hS : StoreOk x.store) (hF : FactsOk x.store x.facts)
    (hV : ViewOk x.store x.view) (hargs : ∀ n ∈ x.args.toList, Defd x.store n)
    (hg : ((factC x.store (.atom x.k x.args x.ints)).1).isSome = true) :
    (factFormula x true).isSome = true := by
  obtain ⟨goal, hgoal⟩ := Option.isSome_iff_exists.mp hg
  have hroots : ∀ k ∈ x.args.toList ++
      ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2), Defd x.store k := by
    intro k hk
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap] at hk
    rcases hk with hk | ⟨_, ⟨f, ⟨h, -, hfh⟩, rfl⟩, hk⟩
    · exact hargs k hk
    · exact factC_nodes (hF h f hfh) k hk
  obtain ⟨d1, d2, d3, d4⟩ := pushNew_count (S := x.store) {} [] _ hroots (by simp) List.nodup_nil
  have hun : unseen x.store {} = x.store.size := by
    have ft : ∀ l : List Nat, (l.filter fun _ => true) = l := fun l => by
      induction l <;> simp_all
    simp [unseen, HashSet.contains_empty, HashMap.length_keys, ft]
  have hsome := gather_some hS hV (x.store.size + 1) _
    { seen := (pushNew {} [] (x.args.toList ++
        ((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).flatMap (·.2))).1,
      cs := (((x.hints.toList.filterMap fun h => x.facts[h]?).map (factC x.store)).filterMap (·.1)).toArray }
    (fun k hk => (d4 k hk).elim (fun h => absurd h (by simp)) (hroots k)) d3 d2
    (by simp only at d1 ⊢; rw [hun] at d1; simp at d1; omega)
  unfold factFormula
  simp only [hgoal]
  split
  · rfl
  · next h => rw [h] at hsome; cases hsome

/-- The fallback of f steps is complete: on a well-formed state, with a
complete oracle, a true atom of the right shape over bit-vectors of one
width is accepted (by the second try). -/
theorem fallbackF_complete (sat : SatOracle) (hO : OracleComplete sat) (x : FactIn)
    (hS : StoreOk x.store) (hAF : ArrayFree x.store) (hF : FactsOk x.store x.facts) (hV : ViewOk x.store x.view)
    (hsh : (x.args.size, x.ints.size) = atomShape x.k) (hw : bvOneWidth x.store x.args.toList = true)
    (hh : AtomHolds x.store x.k x.args x.ints) : fallbackF sat x = true := by
  have hb : (factFormula x true).isSome = true := by
    obtain ⟨ts, hts, -⟩ := hh
    refine factFormula_some x hS hF hV (fun n hn => ?_) (factC_atom_some hsh hw)
    obtain ⟨t, -, ht⟩ := (termsOf_all2 hts).mem_left hn
    simp [Defd, ht]
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp hb
  simp only [fallbackF, Bool.or_eq_true]
  refine .inr ?_
  simp only [tryF, hφ]
  exact hO φ (factFormula_complete x hS hAF hh hφ)

/-! ## The procedures of `sea-arena-vcheck` -/

/-- With the fallback on and complete oracles, every procedure of
`Procs.vcheckWith` accepts every true step on a well-formed state: an e
step of any class (ac(op), lin, slice, bool, subst, cmp, and eval, whose steps the
evaluator rejects go to `eval`) and an f step of the right shape over
bit-vectors of one width. The class procedures in front and their
configuration (`fast`, `boolDepth`) do not matter. -/
theorem vcheckWith_complete (sat : String → SatOracle) (hO : ∀ k, OracleComplete (sat k)) (cfg : FbCfg)
    (hfb : cfg.fallback = true) :
    (∀ x : ClassIn, StoreOk x.store → ArrayFree x.store → FactsOk x.store x.facts → ViewOk x.store x.view →
      EqN x.store x.a x.b →
      (∀ o, (Procs.vcheckWith sat cfg).ac o x = true) ∧ (Procs.vcheckWith sat cfg).lin x = true ∧
      (Procs.vcheckWith sat cfg).slice x = true ∧ (Procs.vcheckWith sat cfg).bool x = true ∧
      (Procs.vcheckWith sat cfg).eval x = true ∧ (Procs.vcheckWith sat cfg).subst x = true ∧
      (Procs.vcheckWith sat cfg).cmp x = true ∧ ((Procs.vcheckWith sat cfg).array x).isSome = true) ∧
    (∀ x : FactIn, StoreOk x.store → ArrayFree x.store → FactsOk x.store x.facts → ViewOk x.store x.view →
      (x.args.size, x.ints.size) = atomShape x.k → bvOneWidth x.store x.args.toList = true →
      AtomHolds x.store x.k x.args x.ints → (Procs.vcheckWith sat cfg).linF x = true) := by
  refine ⟨fun x hS hAF hF hV heq => ?_, fun x hS hAF hF hV hsh hw hh => ?_⟩
  · have h := fun k => fallback_complete (sat k) (hO k) x hS hAF hF hV heq
    simp [Procs.vcheckWith, hfb, h]
    split <;> rfl
  · have h := fallbackF_complete (sat "fact") (hO _) x hS hAF hF hV hsh hw hh
    simp [Procs.vcheckWith, hfb, h]

/-- The checker's e steps are complete (with the fallback on and complete
oracles): a true e step of any class (eval too) whose certificate is
well-formed (sides defined and of one sort, hints earlier facts, a view
that `readView` accepts) is accepted. -/
theorem step_e_complete (sat : String → SatOracle) (hO : ∀ k, OracleComplete (sat k)) (cfg : FbCfg)
    (hfb : cfg.fallback = true) {c : CS} (hc : Inv c) (hAF : ArrayFree c.store) (hq : c.query = false)
    {line a b : Nat} {cls : EClass} {rule : String} {hints adv : Array Int} {view : Array (Nat × Nat × Int)}
    {ea eb : Node} {V : View} (ha : c.store[a]? = some ea) (hb : c.store[b]? = some eb)
    (hs : ea.term.srt = eb.term.srt) (hh : hintsOk c.facts hints = true)
    (hV : readView c.store c.facts line view.toList {} = .ok V) (heq : EqN c.store a b) :
    ∃ c', step (Procs.vcheckWith sat cfg) c (line, .e a b cls rule hints adv view) = .ok c' := by
  have hVok := readView_ok hc.facts (ViewOk.empty _) hV
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := (vcheckWith_complete sat hO cfg hfb).1
    ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hAF hc.facts hVok heq
  unfold step
  simp only [hq, Bool.false_eq_true, ↓reduceIte, CS.node, ha, hb, hs, bne_self_eq_false, hh,
    Bool.not_true, hV]
  cases cls with
  | eval =>
    repeat' split
    all_goals first | exact ⟨_, rfl⟩ | simp_all
  | ac o => simp [hc1 o]
  | lin => simp [hc2]
  | slice => simp [hc3]
  | bool => simp [hc4]
  | subst => simp [hc6]
  | cmp => simp [hc7]
  | array => simp [hc8]

end ArenaReplay.V
