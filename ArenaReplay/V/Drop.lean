-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The w step (drop-def, docs/Proof.md "Drops"): soundness of its check
(`dropCheck`), and the checker's theorem with it.

The w step's walk (`pw`) relates a and b: b is a with the definition E
(`x = t`, x an atom whose symbol is not in t) replaced by `true` at
positive positions. Its invariant per pair (u, v) at polarity pos
(`PWOk`): v has no occurrence of x; under every I, u implies v (pos) or v
implies u (negative); and wherever E holds, u and v have one value. The
operators the walk passes are monotone in their positive arguments and
antitone in their negative ones (`holds_and`, `holds_or`, `holds_not`,
`holds_implies`, `holds_ite`, used by `pw_ok`); an `and` that loses the
argument E is the case E replaced by `true`. So a implies b, and an
interpretation of b extended by x := t makes E true and keeps b, hence
satisfies a (`drop_sound`): `WeakT a b [x]`.
-/
import ArenaReplay.V.Subst
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## Boolean operators on `holds` -/

theorem foldl_and_iff (l : List Bool) : ∀ x : Bool, l.foldl (· && ·) x = true ↔ x = true ∧ ∀ b ∈ l, b = true := by
  induction l with
  | nil => intro x; simp
  | cons y l ih => intro x; simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem foldl_or_iff (l : List Bool) : ∀ x : Bool, l.foldl (· || ·) x = true ↔ x = true ∨ ∃ b ∈ l, b = true := by
  induction l with
  | nil => intro x; simp
  | cons y l ih => intro x; simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]

theorem holds_node_bool (I : Interp) (o : Op) (ts : List Term) :
    holds I (.node o .bool ts) = Sem.evalOp I.atom I.fn o .bool (ts.map (val I)) := by
  show Arg.bool (val I (.node o .bool ts)) = _
  rw [val_node]; rfl

theorem holds_and (I : Interp) (ts : List Term) (hne : ts ≠ []) :
    holds I (.node .and .bool ts) = true ↔ ∀ t ∈ ts, holds I t = true := by
  rw [holds_node_bool]
  cases ts with
  | nil => exact absurd rfl hne
  | cons t ts =>
    show List.foldl _ _ _ = true ↔ _
    simp only [List.map_map, foldl_and_iff, List.mem_cons, forall_eq_or_imp, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu => h2 _ ⟨u, hu, rfl⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun b ⟨u, hu, e⟩ => e ▸ h2 u hu⟩

theorem holds_or (I : Interp) (ts : List Term) (hne : ts ≠ []) :
    holds I (.node .or .bool ts) = true ↔ ∃ t ∈ ts, holds I t = true := by
  rw [holds_node_bool]
  cases ts with
  | nil => exact absurd rfl hne
  | cons t ts =>
    show List.foldl _ _ _ = true ↔ _
    simp only [List.map_map, foldl_or_iff, List.mem_cons, exists_eq_or_imp, List.mem_map]
    constructor
    · rintro (h | ⟨b, ⟨u, hu, rfl⟩, h⟩)
      · exact .inl h
      · exact .inr ⟨u, hu, h⟩
    · rintro (h | ⟨u, hu, h⟩)
      · exact .inl h
      · exact .inr ⟨_, ⟨u, hu, rfl⟩, h⟩

theorem holds_not (I : Interp) (t : Term) : holds I (.node .not .bool [t]) = !holds I t := by
  rw [holds_node_bool]; rfl

theorem holds_implies (I : Interp) (p q : Term) :
    holds I (.node .implies .bool [p, q]) = (!holds I p || holds I q) := by
  rw [holds_node_bool]; rfl

theorem holds_ite (I : Interp) (c x y : Term) :
    holds I (.node .ite .bool [c, x, y]) = if holds I c then holds I x else holds I y := by
  rw [holds_node_bool]
  show (if Arg.bool (val I c) then (val I x).as .bool else (val I y).as .bool) = _
  rfl

/-! ## Occurrence -/

/-- t does not depend on the symbols xs (`Indep`). -/
abbrev FreeOf (xs : HashSet Sym) (t : Term) : Prop := Indep (fun y => xs.contains y = true) t

/-! ## The positive walk -/

/-- The invariant of a pair (u, v) at polarity pos: v free of x; u implies
v (pos) or v implies u; one value where E (term HE) holds. -/
def PWOk (S : Store) (x : HashSet Sym) (HE : Interp → Prop) (pos : Bool) (u v : Nat) : Prop :=
  ∃ tu tv, S.term? u = some tu ∧ S.term? v = some tv ∧ FreeOf x tv ∧
    ∀ I : Interp, (pos = true → holds I tu = true → holds I tv = true) ∧
      (pos = false → holds I tv = true → holds I tu = true) ∧
      (HE I → val I tu = val I tv)

def PStOk (S : Store) (x : HashSet Sym) (HE : Interp → Prop) (st : PState) : Prop :=
  (∀ p : Nat × Nat × Bool, st.1.contains p = true → PWOk S x HE p.2.2 p.1 p.2.1) ∧ FreeV S x st.2

def PwClaim (S : Store) (V : View) (x : HashSet Sym) (E : HashSet Nat) (HE : Interp → Prop) (fuel : Nat) : Prop :=
  ∀ (st st' : PState) (pos : Bool) (u v : Nat), PStOk S x HE st → pw S V x E fuel st pos u v = some st' →
    PStOk S x HE st' ∧ PWOk S x HE pos u v

section
variable {S : Store} {V : View} {x : HashSet Sym} {E : HashSet Nat} {HE : Interp → Prop}

theorem pwList_ok {fuel : Nat} (ih : PwClaim S V x E HE fuel) :
    ∀ (us vs : List Nat) (st st' : PState) (pos : Bool), PStOk S x HE st → pwList S V x E fuel st pos us vs = some st' →
      PStOk S x HE st' ∧ All2 (PWOk S x HE pos) us vs := by
  intro us
  induction us with
  | nil =>
    intro vs st st' pos hst h
    match vs with
    | [] => simp only [pwList, Option.some.injEq] at h; subst h; exact ⟨hst, .nil⟩
    | _ :: _ => simp [pwList] at h
  | cons u us ihl =>
    intro vs st st' pos hst h
    match vs with
    | [] => simp [pwList] at h
    | v :: vs =>
      simp only [pwList] at h
      split at h
      · next st1 h1 =>
        obtain ⟨hst1, huv⟩ := ih _ _ _ _ _ hst h1
        obtain ⟨hst2, hr⟩ := ihl _ _ _ _ hst1 h
        exact ⟨hst2, .cons huv hr⟩
      · simp at h

/-- A Boolean node's value is its truth. -/
theorem val_eq_of_holds {I : Interp} {t u : Term} (ht : t.srt = .bool) (hu : u.srt = .bool)
    (h : holds I t = holds I u) : val I t = val I u := by
  rw [val_bool ht, val_bool hu]
  exact congrArg _ h

theorem holds_eq_of_val {I : Interp} {t u : Term} (h : val I t = val I u) : holds I t = holds I u :=
  congrArg Arg.bool h

theorem all2_terms_eq {us : List Nat} {ts ts' : List Term} (h1 : All2 (fun n t => S.term? n = some t) us ts)
    (h2 : All2 (fun n t => S.term? n = some t) us ts') : ts = ts' := by
  induction h1 generalizing ts' with
  | nil => cases h2; rfl
  | cons ha _ ih => cases h2 with
    | cons hb hr => rw [ha] at hb; cases hb; rw [ih hr]

/-- The pairs of a list relation as term pairs. -/
theorem all2_pw_terms {pos : Bool} {us vs : List Nat} (h : All2 (PWOk S x HE pos) us vs)
    {uts vts : List Term} (hu : All2 (fun n t => S.term? n = some t) us uts)
    (hv : All2 (fun n t => S.term? n = some t) vs vts) :
    All2 (fun tu tv => FreeOf x tv ∧ ∀ I : Interp, (pos = true → holds I tu = true → holds I tv = true) ∧
      (pos = false → holds I tv = true → holds I tu = true) ∧ (HE I → val I tu = val I tv)) uts vts := by
  induction h generalizing uts vts with
  | nil => cases hu; cases hv; exact .nil
  | cons hp _ ih =>
    cases hu with
    | cons hu1 hur => cases hv with
      | cons hv1 hvr =>
        obtain ⟨tu, tv, h1, h2, hf, hr⟩ := hp
        rw [h1] at hu1; cases hu1; rw [h2] at hv1; cases hv1
        exact .cons ⟨hf, hr⟩ (ih hur hvr)

theorem pw_ok (hS : StoreOk S) (hV : ViewOk S V)
    (hE : ∀ e, E.contains e = true → ∃ tE, S.term? e = some tE ∧ tE.srt = .bool ∧ ∀ I, HE I → holds I tE = true) :
    ∀ fuel, PwClaim S V x E HE fuel := by
  intro fuel
  induction fuel with
  | zero => intro st st' pos u v _ h; unfold pw at h; simp at h
  | succ fuel ih =>
    intro st st' pos u v hst h
    unfold pw at h
    split at h
    · next hc => simp only [Option.some.injEq] at h; subst h; exact ⟨hst, hst.1 _ hc⟩
    split at h
    · -- one node, free of x
      next huv =>
      simp only [beq_iff_eq] at huv; subst huv
      split at h
      · next vis hn =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hv, t, ht, hf⟩ := noOcc_ok hS hV x fuel _ _ _ hst.2 hn
        exact ⟨⟨hst.1, hv⟩, t, t, ht, ht, hf, fun I => ⟨fun _ h => h, fun _ h => h, fun _ => rfl⟩⟩
      · simp at h
    split at h
    · -- E against true at a positive position
      next hd =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hd
      obtain ⟨⟨hpos, hu⟩, ht⟩ := hd
      obtain ⟨tE, hE1, hEb, hEh⟩ := hE u hu
      unfold isTrueLit at ht
      split at ht
      · next ev hev =>
        simp only [beq_iff_eq] at ht
        have hwf := wf_of hS hev
        rcases htv : ev.term with ⟨o, s, ts⟩
        rw [htv] at ht hwf; simp only [Term.op] at ht; subst ht
        obtain ⟨rfl, rfl⟩ := node_srt_bool (e := ⟨.node .true_ s ts, ev.args⟩) hwf (.inl rfl)
        have hT : ∀ I : Interp, holds I (.node .true_ .bool []) = true := fun I => by rw [holds_node_bool]; rfl
        obtain ⟨tv, htv0, ev0⟩ := rd_eqN' hV hev
        rw [htv] at ev0
        have hTv : ∀ I : Interp, holds I tv = true := fun I => by rw [holds_eq_of_val (ev0 I)]; exact hT I
        refine ⟨hst, tE, tv, hE1, htv0,
          Indep.ofEqT ev0 (Indep.node (fun _ h => by cases h) (by simp)), fun I => ⟨?_, ?_, ?_⟩⟩
        · intro _ _; exact hTv I
        · intro hp; rw [hpos] at hp; cases hp
        · intro hEI; exact val_eq_of_holds hEb (by rw [ev0.srt]; rfl) (by rw [hEh I hEI, hTv I])
      · simp at ht
    split at h
    · next eu ev heu hev =>
      split at h
      · simp at h
      next hhead =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hhead
      obtain ⟨hop, hsrt⟩ := hhead
      have hwu := wf_of hS heu
      have hwv := wf_of hS hev
      have hau := hS.args heu
      have hav := hS.args hev
      rcases htu : eu.term with ⟨o, s, uts⟩
      rcases htv : ev.term with ⟨o', s', vts⟩
      rw [htu, htv] at hop hsrt; simp only [Term.op, Term.srt] at hop hsrt; subst hop; subst hsrt
      rw [htu] at hwu hau; rw [htv] at hwv hav
      simp only [Term.args] at hau hav
      have hokU := opOk_of_wf hwu
      have hokV := opOk_of_wf hwv
      have hwlU := (wfList_iff _).mp (by simp only [Term.wf, Bool.and_eq_true] at hwu; exact hwu.2)
      -- the node pair from its argument relation
      have fin : (∀ n, o ≠ .atom n) → ∀ st1 : PState, PStOk S x HE st1 → (∀ t ∈ vts, FreeOf x t) →
          (∀ I : Interp, (pos = true → holds I (.node o s uts) = true → holds I (.node o s vts) = true) ∧
            (pos = false → holds I (.node o s vts) = true → holds I (.node o s uts) = true) ∧
            (HE I → val I (.node o s uts) = val I (.node o s vts))) →
          some (st1.1.insert (u, v, pos), st1.2) = some st' → PStOk S x HE st' ∧ PWOk S x HE pos u v := by
        intro hno st1 hst1 hfree hrel he
        simp only [Option.some.injEq] at he; subst he
        have hpw : PWOk S x HE pos u v := by
          obtain ⟨tu0, htu0, eu0⟩ := rd_eqN' hV heu
          obtain ⟨tv0, htv0, ev0⟩ := rd_eqN' hV hev
          rw [htu] at eu0; rw [htv] at ev0
          refine ⟨tu0, tv0, htu0, htv0,
            Indep.ofEqT ev0 (Indep.node (fun n h => absurd h (hno n)) hfree), fun I => ⟨?_, ?_, ?_⟩⟩
          · intro hp ha
            rw [holds_eq_of_val (ev0 I)]; rw [holds_eq_of_val (eu0 I)] at ha; exact (hrel I).1 hp ha
          · intro hp hb
            rw [holds_eq_of_val (eu0 I)]; rw [holds_eq_of_val (ev0 I)] at hb; exact (hrel I).2.1 hp hb
          · intro hEI; rw [eu0 I, ev0 I]; exact (hrel I).2.2 hEI
        refine ⟨⟨fun p hp => ?_, hst1.2⟩, hpw⟩
        rw [HashSet.contains_insert] at hp
        simp only [Bool.or_eq_true, beq_iff_eq] at hp
        rcases hp with rfl | hp
        · exact hpw
        · exact hst1.1 p hp
      -- pairwise arguments: free, and one value where E holds
      have pairs : ∀ {p : Bool}, All2 (PWOk S x HE p) eu.args.toList ev.args.toList →
          All2 (fun tu tv => FreeOf x tv ∧ ∀ I : Interp, (p = true → holds I tu = true → holds I tv = true) ∧
            (p = false → holds I tv = true → holds I tu = true) ∧ (HE I → val I tu = val I tv)) uts vts ∧
          (∀ t ∈ vts, FreeOf x t) ∧
          ∀ I : Interp, HE I → val I (.node o s uts) = val I (.node o s vts) := by
        intro p hp
        have ht := all2_pw_terms hp hau hav
        refine ⟨ht, ?_, fun I hEI => ?_⟩
        · intro t htv
          obtain ⟨_, _, h⟩ := ht.mem_right htv
          exact h.1
        · rw [val_node, val_node, All2.map_eq (ht.imp fun _ _ h => (h.2 I).2.2 hEI)]
      split at h
      · -- and
        next _ _ _ hou =>
        rw [htu] at hou; simp only [Term.op] at hou; subst hou
        dsimp only at h
        split at h
        · next st1 h1 =>
          obtain ⟨hst1, hall⟩ := pwList_ok ih _ _ _ _ _ hst h1
          obtain ⟨ht, hfree, hval⟩ := pairs hall
          have hs : s = .bool := by cases s <;> simp_all [opOk]
          subst hs
          have hneU := (boolArgs_ok (.inl rfl) _ hokU).1
          have hneV := (boolArgs_ok (.inl rfl) _ hokV).1
          refine fin (fun _ h => by cases h) st1 hst1 hfree (fun I => ⟨?_, ?_, hval I⟩) h
          · intro hp ha
            refine (holds_and I _ hneV).mpr fun t htm => ?_
            obtain ⟨t', ht'm, hr⟩ := ht.mem_right htm
            exact (hr.2 I).1 hp ((holds_and I _ hneU).mp ha t' ht'm)
          · intro hp hb
            refine (holds_and I _ hneU).mpr fun t htm => ?_
            obtain ⟨t', ht'm, hr⟩ := ht.mem_left htm
            exact (hr.2 I).2.1 hp ((holds_and I _ hneV).mp hb t' ht'm)
        · simp at h
      · -- or
        next _ _ _ hou =>
        rw [htu] at hou; simp only [Term.op] at hou; subst hou
        dsimp only at h
        split at h
        · next st1 h1 =>
          obtain ⟨hst1, hall⟩ := pwList_ok ih _ _ _ _ _ hst h1
          obtain ⟨ht, hfree, hval⟩ := pairs hall
          have hs : s = .bool := by cases s <;> simp_all [opOk]
          subst hs
          have hneU := (boolArgs_ok (.inr (.inl rfl)) _ hokU).1
          have hneV := (boolArgs_ok (.inr (.inl rfl)) _ hokV).1
          refine fin (fun _ h => by cases h) st1 hst1 hfree (fun I => ⟨?_, ?_, hval I⟩) h
          · intro hp ha
            obtain ⟨t, htm, hth⟩ := (holds_or I _ hneU).mp ha
            obtain ⟨t', ht'm, hr⟩ := ht.mem_left htm
            exact (holds_or I _ hneV).mpr ⟨t', ht'm, (hr.2 I).1 hp hth⟩
          · intro hp hb
            obtain ⟨t, htm, hth⟩ := (holds_or I _ hneV).mp hb
            obtain ⟨t', ht'm, hr⟩ := ht.mem_right htm
            exact (holds_or I _ hneU).mpr ⟨t', ht'm, (hr.2 I).2.1 hp hth⟩
        · simp at h
      · -- not
        next u1 v1 hou heq1 heq2 =>
        rw [htu] at hou; simp only [Term.op] at hou; subst hou
        dsimp only at h
        split at h
        · next st1 h1 =>
          obtain ⟨hst1, tu1, tv1, hu1, hv1, hf1, hr1⟩ := ih _ _ _ _ _ hst h1
          have hs : s = .bool := by cases s <;> simp_all [opOk]
          subst hs
          rw [heq1] at hau; rw [heq2] at hav
          have e1 : uts = [tu1] := all2_terms_eq hau (.cons hu1 .nil)
          have e2 : vts = [tv1] := all2_terms_eq hav (.cons hv1 .nil)
          subst e1; subst e2
          refine fin (fun _ h => by cases h) st1 hst1 (by simp [hf1]) (fun I => ⟨?_, ?_, ?_⟩) h
          · intro hp ha
            rw [holds_not] at ha ⊢
            cases hb : holds I tv1
            · rfl
            · have := (hr1 I).2.1 (by simp [hp]) hb; simp_all
          · intro hp hb
            rw [holds_not] at hb ⊢
            cases ha : holds I tu1
            · rfl
            · have := (hr1 I).1 (by simp [hp]) ha; simp_all
          · intro hEI
            rw [val_node, val_node]
            simp only [List.map_cons, List.map_nil, (hr1 I).2.2 hEI]
        · simp at h
      · -- implies
        next p1 q1 p2 q2 hou heq1 heq2 =>
        rw [htu] at hou; simp only [Term.op] at hou; subst hou
        dsimp only at h
        split at h
        · next st2 h2 =>
          split at h2
          · next st1 h1 =>
            obtain ⟨hst1, tp1, tp2, hp1u, hp1v, hfp, hrp⟩ := ih _ _ _ _ _ hst h1
            obtain ⟨hst2, tq1, tq2, hq1u, hq1v, hfq, hrq⟩ := ih _ _ _ _ _ hst1 h2
            have hs : s = .bool := by cases s <;> simp_all [opOk]
            subst hs
            rw [heq1] at hau; rw [heq2] at hav
            have e1 : uts = [tp1, tq1] := all2_terms_eq hau (.cons hp1u (.cons hq1u .nil))
            have e2 : vts = [tp2, tq2] := all2_terms_eq hav (.cons hp1v (.cons hq1v .nil))
            subst e1; subst e2
            refine fin (fun _ h => by cases h) st2 hst2 (by simp [hfp, hfq]) (fun I => ⟨?_, ?_, ?_⟩) h
            · intro hp ha
              rw [holds_implies] at ha ⊢
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at ha ⊢
              rcases ha with ha | ha
              · left; cases hb : holds I tp2
                · rfl
                · have := (hrp I).2.1 (by simp [hp]) hb; simp_all
              · right; exact (hrq I).1 hp ha
            · intro hp hb
              rw [holds_implies] at hb ⊢
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hb ⊢
              rcases hb with hb | hb
              · left; cases ha : holds I tp1
                · rfl
                · have := (hrp I).1 (by simp [hp]) ha; simp_all
              · right; exact (hrq I).2.1 hp hb
            · intro hEI
              rw [val_node, val_node]
              simp only [List.map_cons, List.map_nil, (hrp I).2.2 hEI, (hrq I).2.2 hEI]
          · simp at h2
        · simp at h
      · -- ite over a Boolean sort
        next c1 x1 y1 c2 x2 y2 hou heq1 heq2 =>
        rw [htu] at hou; simp only [Term.op] at hou; subst hou
        dsimp only at h
        split at h
        · next st2 h2 =>
          split at h2
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, hsb⟩ := hc
            rw [htu] at hsb; simp only [Term.srt] at hsb; subst hsb
            split at h2
            · next vis hn =>
              obtain ⟨hv1, tc, htc, hfc⟩ := noOcc_ok hS hV x fuel _ _ _ hst.2 hn
              split at h2
              · next st1 h1 =>
                obtain ⟨hst1, tx1, tx2, hx1u, hx1v, hfx, hrx⟩ := ih (st.1, vis) _ _ _ _ ⟨hst.1, hv1⟩ h1
                obtain ⟨hst2, ty1, ty2, hy1u, hy1v, hfy, hry⟩ := ih _ _ _ _ _ hst1 h2
                rw [heq1] at hau; rw [heq2] at hav
                have e1 : uts = [tc, tx1, ty1] := all2_terms_eq hau (.cons htc (.cons hx1u (.cons hy1u .nil)))
                have e2 : vts = [tc, tx2, ty2] := all2_terms_eq hav (.cons htc (.cons hx1v (.cons hy1v .nil)))
                subst e1; subst e2
                refine fin (fun _ h => by cases h) st2 hst2 (by simp [hfc, hfx, hfy]) (fun I => ⟨?_, ?_, ?_⟩) h
                · intro hp ha
                  rw [holds_ite] at ha ⊢
                  cases hc : holds I tc <;> simp only [hc] at ha ⊢
                  · exact (hry I).1 hp ha
                  · exact (hrx I).1 hp ha
                · intro hp hb
                  rw [holds_ite] at hb ⊢
                  cases hc : holds I tc <;> simp only [hc] at hb ⊢
                  · exact (hry I).2.1 hp hb
                  · exact (hrx I).2.1 hp hb
                · intro hEI
                  rw [val_node, val_node]
                  simp only [List.map_cons, List.map_nil, (hrx I).2.2 hEI, (hry I).2.2 hEI]
              · simp at h2
            · simp at h2
          · simp at h2
        · simp at h
      · simp at h
    · simp at h

end

/-! ## The w step -/

/-- An equation (or `iff`) of two arguments with one value holds. -/
theorem holds_eq_same (I : Interp) {oE : Op} (hoE : oE = .eq ∨ oE = .iff) (a1 a2 : Term)
    (h : val I a1 = val I a2) (hb : oE = .iff → a1.srt = .bool ∧ a2.srt = .bool) :
    holds I (.node oE .bool [a1, a2]) = true := by
  rw [holds_node_bool]
  rcases hoE with rfl | rfl
  · exact (Arg.beq_iff _ _).mpr h
  · obtain ⟨h1, h2⟩ := hb rfl
    simp only [List.map_cons, List.map_nil]
    rw [evalOp_iff_eq I.atom I.fn _ _ h1 h2]
    exact (Arg.beq_iff _ _).mpr h

/-- One definition: E is `= x t`, `= t x` or `iff` alike, x an atom of
symbol y and t of y's sort. -/
theorem defOf_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {E x t : Nat} {y : Sym}
    (h : defOf S V E x = .ok (t, y)) :
    ∃ oE tp tq tt axs, (∃ tE, S.term? E = some tE ∧ EqT tE (.node oE .bool [tp, tq])) ∧ (oE = .eq ∨ oE = .iff) ∧
      (oE = .iff → tp.srt = .bool ∧ tq.srt = .bool) ∧ S.term? t = some tt ∧ tt.srt = y.2 ∧
      ((tp = .node (.atom y.1) y.2 axs ∧ tq = tt) ∨ (tq = .node (.atom y.1) y.2 axs ∧ tp = tt)) := by
  unfold defOf at h
  split at h
  · next ex ed hx hE =>
    split at h
    · simp at h
    · next y' hsym =>
      have hwE := wf_of hS hE
      have haE := hS.args hE
      have main : ∀ p q, ed.args.toList = [p, q] → (ed.term.op = .eq ∨ ed.term.op = .iff) →
          (if (p != x && q != x) = true then (Except.error ("w.def", s!"node {E} is not = / iff with the atom {x}") : Except (String × String) (Nat × Sym))
            else .ok (if p == x then q else p, y')) = .ok (t, y) →
          ∃ oE tp tq tt axs, (∃ tE, S.term? E = some tE ∧ EqT tE (.node oE .bool [tp, tq])) ∧ (oE = .eq ∨ oE = .iff) ∧
            (oE = .iff → tp.srt = .bool ∧ tq.srt = .bool) ∧ S.term? t = some tt ∧ tt.srt = y.2 ∧
            ((tp = .node (.atom y.1) y.2 axs ∧ tq = tt) ∨ (tq = .node (.atom y.1) y.2 axs ∧ tp = tt)) := by
        intro p q hpq hoE hc
        split at hc
        · simp at hc
        next hpx =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rcases htE : ed.term with ⟨oE, sE, tsE⟩
        rw [htE] at hwE haE hoE
        simp only [Term.op] at hoE
        simp only [Term.args] at haE
        rw [hpq] at haE
        obtain ⟨tp, tq, htp, htq, rfl⟩ : ∃ tp tq, S.term? p = some tp ∧ S.term? q = some tq ∧ tsE = [tp, tq] := by
          cases haE with | cons h1 h2 => cases h2 with | cons h3 h4 => cases h4; exact ⟨_, _, h1, h3, rfl⟩
        have hok := opOk_of_wf hwE
        have hsE : sE = .bool := by rcases hoE with rfl | rfl <;> cases sE <;> simp_all [opOk]
        subst hsE
        have hsrt : tp.srt = tq.srt := by rcases hoE with rfl | rfl <;> simp_all [opOk]
        have hiff : oE = .iff → tp.srt = .bool ∧ tq.srt = .bool := by
          rintro rfl; simp_all [opOk]
        rcases htx : ex.term with ⟨ox, sx, xs⟩
        rw [htx] at hsym
        obtain ⟨nx, rfl⟩ : ∃ nx, ox = .atom nx := by
          cases ox <;> simp [atomSym?] at hsym; exact ⟨_, rfl⟩
        simp only [atomSym?, Option.some.injEq] at hsym; subst hsym
        have htxS : S.term? x = some (.node (.atom nx) sx xs) := by rw [term?_of hx, htx]
        have hEt : ∃ tE, S.term? E = some tE ∧ EqT tE (.node oE .bool [tp, tq]) := by
          obtain ⟨tE, h1, h2⟩ := rd_eqN' hV hE
          rw [htE] at h2; exact ⟨tE, h1, h2⟩
        refine ⟨oE, tp, tq, ?_⟩
        by_cases hp : p = x
        · subst hp; simp only [beq_self_eq_true, ite_true]
          rw [htxS] at htp; cases htp
          exact ⟨tq, xs, hEt, hoE, hiff, htq, hsrt.symm, .inl ⟨rfl, rfl⟩⟩
        · simp only [beq_iff_eq, hp, ite_false]
          simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq, not_and, Decidable.not_not] at hpx
          have hq := hpx hp; subst hq
          rw [htxS] at htq; cases htq
          exact ⟨tp, xs, hEt, hoE, hiff, htp, hsrt, .inr ⟨rfl, rfl⟩⟩
      split at h
      · next p q hoE hpq => exact main p q hpq (.inl hoE) h
      · next p q hoE hpq => exact main p q hpq (.inr hoE) h
      · simp at h
  · simp at h

theorem defsOf_ok {S : Store} {V : View} : ∀ (defs : List (Nat × Nat)) (ds : List (Nat × Nat × Sym)),
    defsOf S V defs = .ok ds → ∀ d ∈ ds, ∃ x, defOf S V d.1 x = .ok (d.2.1, d.2.2) := by
  intro defs
  induction defs with
  | nil => intro ds h; simp only [defsOf, Except.ok.injEq] at h; subst h; simp
  | cons p defs ih =>
    intro ds h
    obtain ⟨E, x⟩ := p
    simp only [defsOf] at h
    split at h
    · next t y l h1 h2 =>
      simp only [Except.ok.injEq] at h; subst h
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨x, h1⟩
      · exact ih l h2 d hd
    · simp at h
    · simp at h

theorem distinctSyms_ok : ∀ (l : List Sym) (seen : HashSet Sym), distinctSyms l seen = true →
    l.Nodup ∧ ∀ y ∈ l, seen.contains y = false := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons y l ih =>
    intro seen h
    simp only [distinctSyms, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hr⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hn⟩, fun z hz => ?_⟩
    · have := hr y hm; simp at this
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h.1
      · have := hr z hz
        rw [HashSet.contains_insert] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.2

theorem find?_key {ds : List (Nat × Nat × Sym)} (hn : (ds.map (·.2.2)).Nodup) {d : Nat × Nat × Sym}
    (hd : d ∈ ds) : ds.find? (fun e => e.2.2 == d.2.2) = some d := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.find?_cons]
    by_cases he : e.2.2 = d.2.2
    · simp only [he, beq_self_eq_true]
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · rfl
      · exact absurd ⟨d, hd, he.symm⟩ hn.1
    · have hf : (e.2.2 == d.2.2) = false := by simp [he]
      simp only [hf]
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact absurd rfl he
      · exact ih hn.2 hd

/-- The interpretation of the model extension: each dropped atom x_j gets
the value of its term t_j under I. -/
def updAtoms (I : Interp) (S : Store) (ds : List (Nat × Nat × Sym)) : String → (s : Srt) → s.Val I.U :=
  fun n s => match ds.find? (fun d => d.2.2 == (n, s)) with
    | some d => (val I (tm S d.2.1)).as s
    | none => I.atom n s

theorem updAtoms_agree (I : Interp) (S : Store) (ds : List (Nat × Nat × Sym)) :
    ∀ n s, (n, s) ∉ ds.map (·.2.2) → updAtoms I S ds n s = I.atom n s := by
  intro n s hn
  unfold updAtoms
  split
  · next d hd =>
    exfalso
    have hm := List.mem_of_find?_eq_some hd
    have hk := List.find?_some hd
    simp only [beq_iff_eq] at hk
    exact hn (List.mem_map.mpr ⟨d, hm, hk⟩)
  · rfl

/-- The w step's check is sound: b is a with the definitions replaced by
`true` at positive positions, so `WeakT a b xs` for their symbols xs. -/
theorem drop_sound : DropSound := by
  intro S V a b defs syms ea eb hS hV ha hb h
  unfold dropCheck at h
  split at h
  · simp at h
  next ds hds =>
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  next hdist =>
  split at h
  · simp at h
  next vis hnt =>
  split at h
  · next st hpw =>
    simp only [Except.ok.injEq] at h; subst h
    have hnd := (distinctSyms_ok _ _ (by simpa using hdist)).1
    have hdef := defsOf_ok _ _ hds
    have hxs : ∀ y, (HashSet.ofList (ds.map (·.2.2))).contains y = true ↔ y ∈ ds.map (·.2.2) := by
      intro y; simp [HashSet.contains_ofList]
    obtain ⟨-, hts⟩ := noOccList_ok (noOcc_ok hS hV _ _) _ _ _ (FreeV.empty _ _) hnt
    -- the definitions hold where the hypothesis HE does
    let HE : Interp → Prop := fun I => ∀ d ∈ ds, holds I (tm S d.1) = true
    have hE : ∀ e, (HashSet.ofList (ds.map (·.1))).contains e = true →
        ∃ tE, S.term? e = some tE ∧ tE.srt = .bool ∧ ∀ I, HE I → holds I tE = true := by
      intro e he
      simp only [HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he
      obtain ⟨x, hx⟩ := hdef d hd
      obtain ⟨oE, tp, tq, tt, axs, ⟨tE, hE1, eE⟩, -⟩ := defOf_ok hS hV hx
      exact ⟨tE, hE1, by rw [eE.srt]; rfl, fun I hI => by have := hI d hd; rwa [tm_of hE1] at this⟩
    obtain ⟨ta, tb, hta, htb, hfb, hr⟩ :=
      (pw_ok hS hV hE _ _ _ _ _ _ ⟨fun p hp => by simp at hp, FreeV.empty _ _⟩ hpw).2
    refine ⟨ta, tb, hta, htb, fun I => ⟨fun h => (hr I).1 rfl h, fun hbI => ?_⟩⟩
    refine ⟨updAtoms I S ds, updAtoms_agree I S ds, ?_⟩
    let I' : Interp := { I with atom := updAtoms I S ds }
    -- a term free of the dropped atoms keeps its value
    have hkeep : ∀ t, FreeOf (HashSet.ofList (ds.map (·.2.2))) t → val I' t = val I t := by
      intro t ht
      exact ht I _ fun n s hn => updAtoms_agree I S ds n s fun hm => hn ((hxs _).mpr hm)
    have hEI : HE I' := by
      intro d hd
      obtain ⟨x, hx⟩ := hdef d hd
      obtain ⟨oE, tp, tq, tt, axs, ⟨tE, hE1, eE⟩, hoE, hiff, htt, httsrt, hside⟩ := defOf_ok hS hV hx
      rw [tm_of hE1, holds_eq_of_val (eE I')]
      obtain ⟨t', ht', hft⟩ := hts d.2.1 (List.mem_map.mpr ⟨d, hd, rfl⟩)
      rw [htt] at ht'; cases ht'
      have hvt : val I' tt = val I tt := hkeep tt hft
      have hvx : val I' (.node (.atom d.2.2.1) d.2.2.2 axs) = val I tt := by
        show (⟨d.2.2.2, updAtoms I S ds d.2.2.1 d.2.2.2⟩ : Arg I.U) = _
        have hf : ds.find? (fun e => e.2.2 == (d.2.2.1, d.2.2.2)) = some d := find?_key hnd hd
        simp only [updAtoms, hf, tm_of htt]
        exact sigma_as _ httsrt
      apply holds_eq_same _ hoE _ _ _ hiff
      rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hvx, hvt]
      · rw [hvx, hvt]
    have hbI' : holds I' tb = true := by
      rw [show holds I' tb = holds I tb from congrArg Arg.bool (hkeep tb hfb)]; exact hbI
    rw [holds_eq_of_val ((hr I').2.2 hEI)]; exact hbI'
  · simp at h

/-! ## The theorem -/

/-- Soundness of the checker (docs/Proof.md, "The theorem"). If `check`
accepts an elaborated log against the term files `F` (as `Terms.read`
reads them), and the class procedures `P` are sound, then the files'
terms (`Sem.ofFile`) are well-sorted and the input file is equivalent to
the output file up to the hidden atoms `r.hidden` (`ClaimUpTo`: output <=>
exists hidden . input); with none hidden (a log without w steps at q),
`Claim`: equivalence under every interpretation (`check_sound_claim`). -/
theorem check_sound (P : Procs) (hP : P.Sound) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep))
    (r : Result) (h : check P F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo tin tout r.hidden :=
  check_sound_of P hP drop_sound F byRef log r h tin tout hin hout

/-- With no hidden atom the claim is equivalence. -/
theorem check_sound_claim (P : Procs) (hP : P.Sound) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep))
    (r : Result) (h : check P F byRef log = .ok r) (hh : r.hidden = []) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ Claim tin tout := by
  obtain ⟨h1, h2, h3⟩ := check_sound P hP F byRef log r h tin tout hin hout
  rw [hh] at h3
  exact ⟨h1, h2, claim_of_claimUpTo h3⟩

/-- Without class procedures (`Procs.none`: every class step rejected)
the theorem has no hypothesis. -/
theorem check_sound_none (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep)) (r : Result)
    (h : check Procs.none F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo tin tout r.hidden :=
  check_sound Procs.none Procs.none_sound F byRef log r h tin tout hin hout

end ArenaReplay.V
