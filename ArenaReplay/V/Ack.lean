-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The ack step (the Ackermann reduction of base arrays, docs/Proof.md
"Ackermann"): soundness of its check (`ackCheck`) under a sound index
decision, and the index decision by linear forms (`linDecide`).

The decision (arena_arrays.py `decide`, `_lin`): the form of x - y
(`fdiff`, pointer index operators read by their definitions); equal when
it is 0, distinct when its constant has a one in the low t bits, t the
least trailing-zero count of its coefficients.
-/
import ArenaReplay.V.Drop
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-- The index decision by linear forms, reading through view V (the
class array reads its indices through the step's view). -/
def linDecideV (S : Store) (V : View) (x y : Nat) : Option Bool :=
  if !((S.term? x).isSome && (S.term? y).isSome) then none else
  match fdiff S V x y with
  | some ⟨w, d⟩ =>
    if d.isZero then some true
    else if d.const.toNat % 2 ^ (zMinT w (fun m _ => (0, m)) d.terms {}).1 != 0 then some false
    else none
  | none => none

theorem bv_val_eq {I : Interp} {t u : Term} {w : Nat} (ht : t.srt = .bv w) (hu : u.srt = .bv w) :
    val I t = val I u ↔ Arg.bv w (val I t) = Arg.bv w (val I u) := by
  constructor
  · intro h; rw [h]
  · intro h
    rw [← sigma_as (val I t) ht, ← sigma_as (val I u) hu]
    simp only [Arg.bv] at h
    rw [h]

/-- Some true only for nodes of one value under every interpretation,
some false only for nodes of two values under every one. -/
theorem linDecideV_sound {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {x y : Nat} {b : Bool}
    (h : linDecideV S V x y = some b) :
    ∃ tx ty, S.term? x = some tx ∧ S.term? y = some ty ∧ tx.srt = ty.srt ∧ ∀ I, (val I tx = val I ty ↔ b = true) := by
  unfold linDecideV at h
  by_cases hxy : ((S.term? x).isSome && (S.term? y).isSome) = true
  · simp only [hxy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hxy
    obtain ⟨hx, hy⟩ := hxy
    split at h
    · next w d hd =>
      obtain ⟨tx, ty, htx, hty, hsx, hsy, hv⟩ := fdiff_ok hS hV hd hx hy
      refine ⟨tx, ty, htx, hty, by rw [hsx, hsy], fun I => ?_⟩
      rw [bv_val_eq hsx hsy]
      split at h
      · next hz =>
        simp only [Option.some.injEq] at h; subst h
        have := LForm.eval_isZero (S := S) (I := I) hz
        rw [hv I] at this
        simp only [iff_true]
        have e := congrArg (· + Arg.bv w (val I ty)) this
        simp only [BitVec.sub_add_cancel] at e
        rw [e]; exact BitVec.zero_add _
      · split at h
        · next hc =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.false_eq_true, iff_false]
          intro heq
          simp only [bne_iff_ne, ne_eq] at hc
          have hz := (zMinT_ok (S := S) (w := w) (rec := fun m _ => (0, m))
            (fun m y hm => ⟨hm, fun I => ZL_zero_bits _⟩) d.terms {} (fun n z hn => by simp at hn)).2 I
          apply ZL_refute hz hc
          have : d.eval S I = 0 := by rw [hv I, heq]; simp
          simpa [LForm.eval] using this
        · simp at h
    · simp at h
  · simp only [Bool.not_eq_true] at hxy
    simp [hxy] at h

/-- The index decision of ack steps by linear forms (no view). -/
def linDecide (S : Store) (x y : Nat) : Option Bool := linDecideV S {} x y

theorem linDecide_sound : DecideSound linDecide :=
  fun _ _ _ _ hS h => linDecideV_sound hS (ViewOk.empty _) h

/-! ## The walk: the pairs it relates -/

/-- A pair (u, v) of the walk: u a listed read and v its value atom, with
(index, J) related; or u no read, no atom of ms or vs, and v of u's
operator and sort over related arguments. -/
def WStep (S : Store) (R : ReadTab) (ms vs : HashSet Sym) (seen : HashSet (Nat × Nat)) (u v : Nat) : Prop :=
  (∃ y i j, R[u]? = some (y, i, j) ∧ (∃ tv, S.term? v = some tv ∧ atomSym? tv = some y) ∧
      seen.contains (i, j) = true) ∨
    (R[u]? = none ∧ ∃ eu ev, S[u]? = some eu ∧ S[v]? = some ev ∧ symIn ms eu.term = false ∧
      symIn vs eu.term = false ∧ eu.term.op = ev.term.op ∧ eu.term.srt = ev.term.srt ∧
      All2 (fun a b => seen.contains (a, b) = true) eu.args.toList ev.args.toList)

/-- Every pair of the set is a pair of the walk over the set. -/
def WClosed (S : Store) (R : ReadTab) (ms vs : HashSet Sym) (seen : HashSet (Nat × Nat)) : Prop :=
  ∀ u v, seen.contains (u, v) = true → WStep S R ms vs seen u v

abbrev PSub (s s' : HashSet (Nat × Nat)) : Prop := ∀ p, s.contains p = true → s'.contains p = true

theorem WStep.mono {S : Store} {R : ReadTab} {ms vs : HashSet Sym} {s s' : HashSet (Nat × Nat)} (h : PSub s s')
    {u v : Nat} (hw : WStep S R ms vs s u v) : WStep S R ms vs s' u v := by
  rcases hw with ⟨y, i, j, h1, h2, h3⟩ | ⟨h0, eu, ev, h1, h2, h3, h4, h5, h6, h7⟩
  · exact .inl ⟨y, i, j, h1, h2, h _ h3⟩
  · exact .inr ⟨h0, eu, ev, h1, h2, h3, h4, h5, h6, h7.imp fun _ _ e => h _ e⟩

theorem WClosed.empty (S : Store) (R : ReadTab) (ms vs : HashSet Sym) : WClosed S R ms vs {} := by
  intro u v h; simp at h

/-- Inserting a pair of the walk keeps the set closed. -/
theorem WClosed.insert {S : Store} {R : ReadTab} {ms vs : HashSet Sym} {s : HashSet (Nat × Nat)}
    (hs : WClosed S R ms vs s) {u v : Nat} (hw : WStep S R ms vs s u v) : WClosed S R ms vs (s.insert (u, v)) := by
  have hsub : PSub s (s.insert (u, v)) := fun p hp => by simp [HashSet.contains_insert, hp]
  intro u' v' h
  simp only [HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | h
  · exact hw.mono hsub
  · exact (hs u' v' h).mono hsub

def AWClaim (S : Store) (R : ReadTab) (ms vs : HashSet Sym) (fuel : Nat) : Prop :=
  ∀ (seen seen' : HashSet (Nat × Nat)) (u v : Nat), WClosed S R ms vs seen →
    ackWalk S R ms vs fuel seen u v = some seen' →
    WClosed S R ms vs seen' ∧ PSub seen seen' ∧ seen'.contains (u, v) = true

theorem ackWalkList_ok {S : Store} {R : ReadTab} {ms vs : HashSet Sym} {fuel : Nat} (ih : AWClaim S R ms vs fuel) :
    ∀ (us vs' : List Nat) (seen seen' : HashSet (Nat × Nat)), WClosed S R ms vs seen →
      ackWalkList S R ms vs fuel seen us vs' = some seen' →
      WClosed S R ms vs seen' ∧ PSub seen seen' ∧ All2 (fun a b => seen'.contains (a, b) = true) us vs' := by
  intro us
  induction us with
  | nil =>
    intro vs' seen seen' hs h
    cases vs' with
    | nil => simp only [ackWalkList, Option.some.injEq] at h; subst h; exact ⟨hs, fun _ h => h, .nil⟩
    | cons _ _ => simp [ackWalkList] at h
  | cons u us ihl =>
    intro vs' seen seen' hs h
    cases vs' with
    | nil => simp [ackWalkList] at h
    | cons v vs' =>
      simp only [ackWalkList] at h
      split at h
      · next s1 h1 =>
        obtain ⟨hs1, hsub1, hc1⟩ := ih _ _ _ _ hs h1
        obtain ⟨hs2, hsub2, hall⟩ := ihl _ _ _ hs1 h
        exact ⟨hs2, fun p hp => hsub2 p (hsub1 p hp), .cons (hsub2 _ hc1) hall⟩
      · simp at h

theorem ackWalk_ok (S : Store) (R : ReadTab) (ms vs : HashSet Sym) : ∀ fuel, AWClaim S R ms vs fuel := by
  intro fuel
  induction fuel with
  | zero => intro seen seen' u v _ h; unfold ackWalk at h; simp at h
  | succ fuel ih =>
    intro seen seen' u v hs h
    unfold ackWalk at h
    split at h
    · next hc => simp only [Option.some.injEq] at h; subst h; exact ⟨hs, fun _ h => h, hc⟩
    · split at h
      · next y i j hR =>
        split at h
        · next tv htv =>
          split at h
          · next hy =>
            cases h1 : ackWalk S R ms vs fuel seen i j with
            | none => rw [h1] at h; simp at h
            | some s1 =>
              rw [h1] at h
              simp only [Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨hs1, hsub1, hc1⟩ := ih _ _ _ _ hs h1
              refine ⟨hs1.insert (.inl ⟨y, i, j, hR, ⟨tv, htv, by simpa using hy⟩, hc1⟩), fun p hp => ?_, ?_⟩
              · simp [HashSet.contains_insert, hsub1 p hp]
              · simp [HashSet.contains_insert]
          · simp at h
        · simp at h
      · next hR =>
        split at h
        · next eu ev heu hev =>
          split at h
          · simp at h
          · next hsym =>
            split at h
            · simp at h
            · next hop =>
              cases h1 : ackWalkList S R ms vs fuel seen eu.args.toList ev.args.toList with
              | none => rw [h1] at h; simp at h
              | some s1 =>
                rw [h1] at h
                simp only [Option.map_some, Option.some.injEq] at h; subst h
                obtain ⟨hs1, hsub1, hall⟩ := ackWalkList_ok ih _ _ _ _ hs h1
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hsym
                have hop' : eu.term.op = ev.term.op ∧ eu.term.srt = ev.term.srt := by
                  simpa only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] using hop
                refine ⟨hs1.insert (.inr ⟨hR, eu, ev, heu, hev, hsym.1, hsym.2, hop'.1, hop'.2, hall⟩),
                  fun p hp => ?_, ?_⟩
                · simp [HashSet.contains_insert, hsub1 p hp]
                · simp [HashSet.contains_insert]
        · simp at h

/-! ## The walk: what it means -/

abbrev Atoms (I : Interp) := String → (s : Srt) → s.Val I.U

/-- The size of a node's term (0 when undefined): the measure of the
induction over the walk. -/
noncomputable def sz (S : Store) (u : Nat) : Nat := ((S.term? u).map sizeOf).getD 0

/-- u under the atoms a1 has the value of v under a2. -/
def ARel (S : Store) (I : Interp) (a1 a2 : Atoms I) (u v : Nat) : Prop :=
  ∃ tu tv, S.term? u = some tu ∧ S.term? v = some tv ∧ val { I with atom := a1 } tu = val { I with atom := a2 } tv

theorem sz_of {S : Store} {u : Nat} {t : Term} (h : S.term? u = some t) : sz S u = sizeOf t := by
  simp [sz, h]

theorem map_val_of_rel {S : Store} {I : Interp} {a1 a2 : Atoms I} {seen : HashSet (Nat × Nat)}
    {P : Nat → Prop} (hr : ∀ u' v', seen.contains (u', v') = true → P u' → ARel S I a1 a2 u' v') :
    ∀ {us vs : List Nat} {ts ts' : List Term}, All2 (fun a b => seen.contains (a, b) = true) us vs →
      All2 (fun a t => S.term? a = some t) us ts → All2 (fun a t => S.term? a = some t) vs ts' →
      (∀ a ∈ us, P a) →
      ts.map (val { I with atom := a1 }) = ts'.map (val { I with atom := a2 }) := by
  intro us vs ts ts' h h1 h2 hP
  induction h generalizing ts ts' with
  | nil => cases h1; cases h2; rfl
  | cons hab _ ih =>
    cases h1 with
    | cons hta h1 =>
    cases h2 with
    | cons htb h2 =>
    obtain ⟨tu, tv, hu, hv, e⟩ := hr _ _ hab (hP _ (by simp))
    rw [hu] at hta; cases hta
    rw [hv] at htb; cases htb
    simp only [List.map_cons, e, ih h1 h2 (fun a ha => hP a (by simp [ha]))]

/-- The relation of the walk: every pair of a closed set, given the reads. -/
theorem arel_closed {S : Store} {R : ReadTab} {ms vs : HashSet Sym} {seen : HashSet (Nat × Nat)}
    (hS : StoreOk S) (hc : WClosed S R ms vs seen) (I : Interp) (a1 a2 : Atoms I)
    (hat : ∀ n s, ms.contains (n, s) = false → vs.contains (n, s) = false → a1 n s = a2 n s)
    (hread : ∀ u v, (∀ u' v', seen.contains (u', v') = true → sz S u' < sz S u → ARel S I a1 a2 u' v') →
      seen.contains (u, v) = true → R[u]?.isSome = true → ARel S I a1 a2 u v) :
    ∀ u v, seen.contains (u, v) = true → ARel S I a1 a2 u v := by
  suffices h : ∀ k u v, sz S u = k → seen.contains (u, v) = true → ARel S I a1 a2 u v from
    fun u v => h _ u v rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro u v hk huv
  have ih' : ∀ u' v', seen.contains (u', v') = true → sz S u' < sz S u → ARel S I a1 a2 u' v' :=
    fun u' v' h hl => ih _ (hk ▸ hl) u' v' rfl h
  rcases hc u v huv with ⟨y, i, j, hR, -, -⟩ | ⟨hR, eu, ev, heu, hev, hms, hvs, hop, hsrt, hall⟩
  · exact hread u v ih' huv (by simp [hR])
  · have hu := StoreOk.args hS heu
    have hv := StoreOk.args hS hev
    rcases htu : eu.term with ⟨o, s, ts⟩
    rcases htv : ev.term with ⟨o', s', ts'⟩
    rw [htu] at hu hms hvs hop hsrt
    rw [htv] at hv hop hsrt
    simp only [Term.op, Term.srt] at hop hsrt
    simp only [Term.args] at hu hv
    subst hop hsrt
    have hm := map_val_of_rel (P := fun a => sz S a < sz S u) ih' hall hu hv (fun a ha => by
      obtain ⟨t, ht, hat'⟩ := hu.mem_left ha
      rw [sz_of hat', sz_of (by rw [term?_of heu, htu])]
      have := List.sizeOf_lt_of_mem ht
      simp only [Term.node.sizeOf_spec]; omega)
    refine ⟨_, _, by rw [term?_of heu, htu], by rw [term?_of hev, htv], ?_⟩
    rw [val_node, val_node, hm]
    congr 1
    refine (evalOp_atoms _ _ _ _ _ _ fun n hn => ?_).symm
    subst hn
    exact Eq.symm <| hat n s (by simpa [symIn, atomSym?] using hms) (by simpa [symIn, atomSym?] using hvs)

/-! ## The reads -/

/-- The read table and the cells after the reads of L: every entry a read
of L, its value a cell of its array at a J one with the cell's; every
cell the value of a read at the cell's J; one cell per value. -/
structure ReadsInv (dec : Store → Nat → Nat → Option Bool) (S : Store) (ms : HashSet Sym)
    (L : List (Nat × Nat × Nat)) (R : ReadTab) (cells : Cells) : Prop where
  nd : (cells.map (·.1)).Nodup
  rd : ∀ x y i j, R[x]? = some (y, i, j) → ∃ v my, (x, v, j) ∈ L ∧ readOf S ms x v j = some (my, y, i) ∧
    ∃ c ∈ cells, c.1 = y ∧ c.2.1 = my ∧ sameIdx dec S c.2.2 j = true
  cl : ∀ c ∈ cells, ∃ (x i : Nat), R[x]? = some (c.1, i, c.2.2)

theorem sameIdx_refl (dec : Store → Nat → Nat → Option Bool) (S : Store) (x : Nat) : sameIdx dec S x x = true := by
  simp [sameIdx]

theorem ackReads_ok {dec : Store → Nat → Nat → Option Bool} {S : Store} {ms : HashSet Sym}
    {L : List (Nat × Nat × Nat)} :
    ∀ (rest : List (Nat × Nat × Nat)) (R R' : ReadTab) (cells cells' : Cells), (∀ e ∈ rest, e ∈ L) →
      ReadsInv dec S ms L R cells → ackReads dec S ms rest R cells = .ok (R', cells') →
      ReadsInv dec S ms L R' cells' := by
  intro rest
  induction rest with
  | nil =>
    intro R R' cells cells' _ hI h
    simp only [ackReads, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hI
  | cons e rest ih =>
    obtain ⟨x, v, j⟩ := e
    intro R R' cells cells' hL hI h
    have hL' : ∀ e ∈ rest, e ∈ L := fun e he => hL e (by simp [he])
    have hx : (x, v, j) ∈ L := hL _ (by simp)
    simp only [ackReads] at h
    split at h
    · simp at h
    next my y i hrd =>
    split at h
    · simp at h
    next hcont =>
    have hRx : R[x]? = none := by
      rw [HashMap.contains_eq_isSome_getElem?] at hcont; simpa using hcont
    have hget : ∀ (x' : Nat) (e' : Sym × Nat × Nat), (R.insert x (y, i, j))[x']? = some e' → x' = x ∧ e' = (y, i, j) ∨ R[x']? = some e' := by
      intro x' e' he'
      rw [HashMap.getElem?_insert] at he'
      split at he'
      · next hb => simp only [beq_iff_eq] at hb; subst hb; simp only [Option.some.injEq] at he'; exact .inl ⟨rfl, he'.symm⟩
      · exact .inr he'
    have hnew : (R.insert x (y, i, j))[x]? = some (y, i, j) := by simp
    have hold : ∀ (x' : Nat) (e' : Sym × Nat × Nat), R[x']? = some e' → (R.insert x (y, i, j))[x']? = some e' := by
      intro x' e' he'
      have : x ≠ x' := by rintro rfl; rw [hRx] at he'; cases he'
      rw [HashMap.getElem?_insert]; simp [this, he']
    split at h
    · next y' my' j0 hf =>
      split at h
      · simp at h
      next hmy =>
      split at h
      · simp at h
      next hdec =>
      have hmy' : my' = my := by simpa using hmy
      have hdec' : sameIdx dec S j0 j = true := by simpa using hdec
      have hc : (y', my', j0) ∈ cells := List.mem_of_find?_eq_some hf
      have hy : y' = y := by simpa using List.find?_some hf
      refine ih _ _ _ _ hL' ⟨hI.nd, fun x' y2 i2 j2 he => ?_, fun c hc' => ?_⟩ h
      · rcases hget _ _ he with ⟨rfl, he'⟩ | he
        · simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl, rfl⟩ := he'
          exact ⟨v, my, hx, hrd, _, hc, hy, hmy', hdec'⟩
        · exact hI.rd _ _ _ _ he
      · obtain ⟨x2, i2, he⟩ := hI.cl c hc'
        exact ⟨x2, i2, hold _ _ he⟩
    · next hf =>
      have hnot : y ∉ cells.map (·.1) := by
        intro hm
        obtain ⟨c, hc, hcy⟩ := List.mem_map.mp hm
        exact (List.find?_eq_none.mp hf) c hc (by simp [hcy])
      refine ih _ _ _ _ hL' ⟨?_, fun x' y2 i2 j2 he => ?_, fun c hc' => ?_⟩ h
      · rw [List.map_append, List.nodup_append]
        refine ⟨hI.nd, by simp, fun a ha b hb => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb; rintro rfl; exact hnot ha
      · rcases hget _ _ he with ⟨rfl, he'⟩ | he
        · simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl, rfl⟩ := he'
          exact ⟨v, my, hx, hrd, (_, my, _), by simp, rfl, rfl, sameIdx_refl _ _ _⟩
        · obtain ⟨v2, my2, h1, h2, c, hc, h3⟩ := hI.rd _ _ _ _ he
          exact ⟨v2, my2, h1, h2, c, List.mem_append_left _ hc, h3⟩
      · rcases List.mem_append.mp hc' with hc' | hc'
        · obtain ⟨x2, i2, he⟩ := hI.cl c hc'
          exact ⟨x2, i2, hold _ _ he⟩
        · simp only [List.mem_singleton] at hc'; subst hc'
          exact ⟨x, i, hnew⟩

theorem ackReadsWalk_ok {S : Store} {R : ReadTab} {ms vs : HashSet Sym} {fuel : Nat} :
    ∀ (rest : List (Nat × Nat × Nat)) (seen seen' : HashSet (Nat × Nat)), WClosed S R ms vs seen →
      ackReadsWalk S R ms vs fuel seen rest = .ok seen' →
      WClosed S R ms vs seen' ∧ PSub seen seen' ∧ ∀ e ∈ rest, seen'.contains (e.1, e.2.1) = true := by
  intro rest
  induction rest with
  | nil =>
    intro seen seen' hs h
    simp only [ackReadsWalk, Except.ok.injEq] at h; subst h
    exact ⟨hs, fun _ h => h, by simp⟩
  | cons e rest ih =>
    obtain ⟨x, v, j⟩ := e
    intro seen seen' hs h
    simp only [ackReadsWalk] at h
    split at h
    · next s1 h1 =>
      obtain ⟨hs1, hsub1, hc1⟩ := ackWalk_ok S R ms vs fuel _ _ _ _ hs h1
      obtain ⟨hs2, hsub2, hall⟩ := ih _ _ hs1 h
      refine ⟨hs2, fun p hp => hsub2 p (hsub1 p hp), fun e he => ?_⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hsub2 _ hc1
      · exact hall e he
    · simp at h

/-! ## The lemmas and the pairs -/

/-- The lemmas checked: each relates two distinct cells of one array, at
indices one with the cells'. -/
def LemmaOk (dec : Store → Nat → Nat → Option Bool) (S : Store) (cells : Cells) (n : Nat) (yc yd : Sym) : Prop :=
  ∃ p q mc jc jd, lemmaOf S n = some ((p, q), (yc, yd)) ∧ (yc, mc, jc) ∈ cells ∧ (yd, mc, jd) ∈ cells ∧
    yc ≠ yd ∧ ((sameIdx dec S p jc = true ∧ sameIdx dec S q jd = true) ∨
      (sameIdx dec S p jd = true ∧ sameIdx dec S q jc = true))

theorem ackLemmas_ok {dec : Store → Nat → Nat → Option Bool} {S : Store} {cells : Cells} :
    ∀ (ls : List Nat) (cov cov' : List (Sym × Sym)), ackLemmas dec S cells ls cov = .ok cov' →
      (∀ n ∈ ls, ∃ yc yd, LemmaOk dec S cells n yc yd) ∧
      ∀ pr ∈ cov', pr ∈ cov ∨ ∃ n ∈ ls, LemmaOk dec S cells n pr.1 pr.2 := by
  intro ls
  induction ls with
  | nil =>
    intro cov cov' h
    simp only [ackLemmas, Except.ok.injEq] at h; subst h
    exact ⟨by simp, fun pr h => .inl h⟩
  | cons n ls ih =>
    intro cov cov' h
    simp only [ackLemmas] at h
    split at h
    · simp at h
    next p q yc yd hl =>
    split at h
    · next yc' mc jc yd' md jd hfc hfd =>
      split at h
      · simp at h
      next hne =>
      split at h
      · simp at h
      next hsame =>
      have hyc : yc' = yc := by simpa using List.find?_some hfc
      have hyd : yd' = yd := by simpa using List.find?_some hfd
      subst hyc hyd
      have hc := List.mem_of_find?_eq_some hfc
      have hd := List.mem_of_find?_eq_some hfd
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hne
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true] at hsame
      have hok : LemmaOk dec S cells n yc' yd' :=
        ⟨p, q, mc, jc, jd, hl, hc, by rw [hne.2]; exact hd, hne.1, hsame⟩
      obtain ⟨h1, h2⟩ := ih _ _ h
      refine ⟨fun m hm => ?_, fun pr hpr => ?_⟩
      · simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact ⟨_, _, hok⟩
        · exact h1 m hm
      · rcases h2 pr hpr with h | ⟨m, hm, hk⟩
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inr ⟨n, by simp, hok⟩
          · exact .inl h
        · exact .inr ⟨m, by simp [hm], hk⟩
    · simp at h

theorem ackPairs_ok {dec : Store → Nat → Nat → Option Bool} {S : Store} {cov : List (Sym × Sym)} :
    ∀ (ps : List ((Sym × Sym × Nat) × (Sym × Sym × Nat))), ackPairs dec S cov ps = .ok () →
      ∀ cd ∈ ps, cd.1.2.1 = cd.2.2.1 → (cd.1.1, cd.2.1) ∉ cov → (cd.2.1, cd.1.1) ∉ cov →
        dec S cd.1.2.2 cd.2.2.2 = some false := by
  intro ps
  induction ps with
  | nil => intro _ cd h; simp at h
  | cons cd ps ih =>
    intro h cd' hm hm1 hc1 hc2
    simp only [ackPairs] at h
    split at h
    · simp at h
    next hok =>
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
        List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hok
      exact hok ⟨hm1, hc1, hc2⟩
    · exact ih h cd' hm hm1 hc1 hc2

/-- The unordered pairs of a list: two distinct members, in one order. -/
theorem pairsOf_mem {α : Type} : ∀ (l : List α) (a b : α), a ∈ l → b ∈ l → a ≠ b →
    (a, b) ∈ pairsOf l ∨ (b, a) ∈ pairsOf l := by
  intro l
  induction l with
  | nil => intro a b ha; simp at ha
  | cons x l ih =>
    intro a b ha hb hne
    simp only [List.mem_cons] at ha hb
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact .inl (.inl ⟨b, hb, rfl, rfl⟩)
    · exact .inr (.inl ⟨a, ha, rfl, rfl⟩)
    · rcases ih a b ha hb hne with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

/-! ## Terms of the step -/

theorem readOf_spec {S : Store} (hS : StoreOk S) {ms : HashSet Sym} {x v j i : Nat} {my y : Sym}
    (h : readOf S ms x v j = some (my, y, i)) :
    ∃ mn ii e ti tv tj, S.term? x = some (.node .select (.bv e) [.node (.atom mn) (.array ii e) [], ti]) ∧
      S.term? i = some ti ∧ ms.contains (mn, .array ii e) = true ∧ my = (mn, .array ii e) ∧
      S.term? v = some tv ∧ atomSym? tv = some y ∧ y.2 = .bv e ∧ S.term? j = some tj ∧ tj.srt = .bv ii := by
  unfold readOf at h
  split at h
  · next ex hex =>
    split at h
    · next e mn ii ee ti m0 i' hte hargs =>
      split at h
      · next hc =>
        split at h
        · next tv tj htv htj =>
          split at h
          · next y' hy' =>
            split at h
            · next hok =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq] at hc hok
              obtain ⟨hc, rfl⟩ := hc
              have hall := StoreOk.args hS hex
              rw [hargs, hte] at hall
              simp only [Term.args] at hall
              cases hall with
              | cons _ hall =>
              cases hall with
              | cons hi _ =>
              exact ⟨mn, ii, ee, ti, tv, tj, by rw [term?_of hex, hte], hi, hc, rfl, htv, hy', hok.1, htj, hok.2⟩
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem arrOp_select {U : Type} [Inhabited U] [DecidableEq U] (e ii : Nat) (f : BitVec ii → BitVec e) (j : Arg U) :
    Sem.arrOp .select (.bv e) [⟨Srt.array ii e, f⟩, j] = castBv e (f (j.bv ii)) := by
  unfold Sem.arrOp
  simp only [Arg.as]
  simp
  rfl

theorem val_read (I : Interp) (a : Atoms I) (mn : String) (ii e : Nat) (ti : Term) :
    val { I with atom := a } (.node .select (.bv e) [.node (.atom mn) (.array ii e) [], ti]) =
      ⟨.bv e, castBv e (a mn (.array ii e) ((val { I with atom := a } ti).bv ii))⟩ := by
  rw [val_node]
  simp only [List.map_cons, List.map_nil, val_node]
  exact congrArg (Sigma.mk _) (arrOp_select (U := I.U) e ii (a mn (.array ii e)) _)

theorem val_atomT (I : Interp) {t : Term} {y : Sym} (h : atomSym? t = some y) : val I t = ⟨y.2, I.atom y.1 y.2⟩ := by
  rcases t with ⟨o, s, ts⟩
  cases o <;> simp [atomSym?] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [val_node]; rfl

theorem castBv_self {w : Nat} (x : BitVec w) : castBv w x = x := by simp [castBv]

theorem sameIdx_val {dec : Store → Nat → Nat → Option Bool} (hd : DecideSound dec) {S : Store} (hS : StoreOk S)
    {x y : Nat} {ty : Term} (h : sameIdx dec S x y = true) (hy : S.term? y = some ty) :
    ∃ tx, S.term? x = some tx ∧ ∀ I, val I tx = val I ty := by
  simp only [sameIdx, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ⟨ty, hy, fun _ => rfl⟩
  · obtain ⟨tx, ty', hx, hy', -, hv⟩ := hd S x y true hS (by simpa using h)
    rw [hy] at hy'; cases hy'
    exact ⟨tx, hx, fun I => (hv I).mpr rfl⟩

theorem nodup_fst {α β : Type} : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ {c c' : α × β}, c ∈ l → c' ∈ l →
    c.1 = c'.1 → c = c' := by
  intro l
  induction l with
  | nil => intro _ c c' h; simp at h
  | cons x l ih =>
    intro hn c c' hc hc' he
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons] at hc hc'
    rcases hc with rfl | hc <;> rcases hc' with rfl | hc'
    · rfl
    · exact absurd ⟨c', hc', he.symm⟩ hn.1
    · exact absurd ⟨c, hc, he⟩ hn.1
    · exact ih hn.2 hc hc' he

theorem exists_min {α : Type} (P : α → Prop) (m : α → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ x', P x' → m x ≤ m x' := by
  obtain ⟨x, hx⟩ := h
  suffices H : ∀ n x, m x = n → P x → ∃ x, P x ∧ ∀ x', P x' → m x ≤ m x' from H _ x rfl hx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x hm hx
  rcases Classical.em (∀ x', P x' → m x ≤ m x') with hall | hall
  · exact ⟨x, hx, hall⟩
  · simp only [Classical.not_forall, Nat.not_le] at hall
    obtain ⟨x', hx', hlt⟩ := hall
    exact ih (m x') (hm ▸ hlt) x' rfl hx'

/-- E of a lemma: an equation (or ptr-eq) of p and q, a Boolean term that
holds when p and q are equal (of one bit-vector sort: iff). -/
theorem eqE_spec {S : Store} (hS : StoreOk S) {x p q : Nat} {ex : Node} (hx : S[x]? = some ex)
    (h : (ex.term.op = .eq ∨ ∃ ints, ex.term.op = .ptr .eq ints) ∧ ex.args.toList = [p, q]) :
    ∃ tp tq, S.term? p = some tp ∧ S.term? q = some tq ∧ ex.term.srt = .bool ∧
      ∀ (J : Interp) (w : Nat), tp.srt = .bv w → tq.srt = .bv w → (holds J ex.term = true ↔ val J tp = val J tq) := by
  obtain ⟨ho, ha⟩ := h
  have hall := StoreOk.args hS hx
  have hwf := StoreOk.wf hS (term?_of hx)
  rcases hte : ex.term with ⟨o, s, ts⟩
  rw [hte] at hall hwf ho
  rw [ha] at hall
  simp only [Term.args] at hall
  cases hall with
  | cons hp hall =>
  cases hall with
  | cons hq hall =>
  cases hall
  rename_i tp tq
  simp only [Term.op] at ho
  simp only [Term.wf, Bool.and_eq_true] at hwf
  rcases ho with rfl | ⟨ints, rfl⟩
  · have hs : s = .bool := by
      have := hwf.1; simp [opOk] at this; exact this.2.1
    subst hs
    refine ⟨tp, tq, hp, hq, rfl, fun J w _ _ => ?_⟩
    rw [holds_node_bool]
    exact Arg.beq_iff _ _
  · have hs : s = .bool := by
      have := hwf.1; simp [opOk, ptrOk] at this; exact this.2.1.1
    subst hs
    refine ⟨tp, tq, hp, hq, rfl, fun J w hpw hqw => ?_⟩
    rw [holds_node_bool]
    show decide ((val J tp).bv (val J tp).1.width = (val J tq).bv (val J tp).1.width) = true ↔ _
    have hw : (val J tp).1.width = w := by simp [hpw, Srt.width]
    rw [hw, decide_eq_true_iff]
    exact (bv_val_eq hpw hqw).symm

theorem All2_two {α β : Type} {R : α → β → Prop} {a b : α} {ts : List β} (h : All2 R [a, b] ts) :
    ∃ t1 t2, ts = [t1, t2] ∧ R a t1 ∧ R b t2 := by
  cases h with
  | cons h1 h => cases h with
    | cons h2 h => cases h; exact ⟨_, _, rfl, h1, h2⟩

theorem All2_one {α β : Type} {R : α → β → Prop} {a : α} {ts : List β} (h : All2 R [a] ts) :
    ∃ t1, ts = [t1] ∧ R a t1 := by
  cases h with
  | cons h1 h => cases h; exact ⟨_, rfl, h1⟩

theorem eqArgs_spec {S : Store} {x p q : Nat}
    (h : (match S[x]? with
      | some ex => match ex.term.op, ex.args.toList with
        | .eq, [p, q] | .ptr .eq _, [p, q] => some (p, q)
        | _, _ => none
      | none => none) = some (p, q)) :
    ∃ ex, S[x]? = some ex ∧ (ex.term.op = .eq ∨ ∃ ints, ex.term.op = .ptr .eq ints) ∧ ex.args.toList = [p, q] := by
  split at h
  · next ex hx =>
    split at h
    · next p' q' ho ha => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ex, hx, .inl ho, ha⟩
    · next ints p' q' ho ha => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ex, hx, .inr ⟨ints, ho⟩, ha⟩
    · simp at h
  · simp at h

/-- A lemma: it holds exactly when E (p = q) implies F (its cells' values
equal), for p and q of one bit-vector sort. -/
theorem lemma_spec {S : Store} (hS : StoreOk S) {n p q : Nat} {yc yd : Sym}
    (h : lemmaOf S n = some ((p, q), (yc, yd))) :
    ∃ tn tp tq tc td, S.term? n = some tn ∧ S.term? p = some tp ∧ S.term? q = some tq ∧ atomSym? tc = some yc ∧
      atomSym? td = some yd ∧ ∀ (J : Interp) (w : Nat), tp.srt = .bv w → tq.srt = .bv w →
        (holds J tn = true ↔ (val J tp = val J tq → val J tc = val J td)) := by
  unfold lemmaOf at h
  simp only at h
  split at h
  · next e f hef =>
    split at h
    · next pq ef' heq hf =>
      split at h
      · next tc td htf =>
        split at h
        · next yc' yd' hyc hyd =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨ex, hex, hop, hargs⟩ := eqArgs_spec heq
          obtain ⟨tp, tq, hp, hq, hEs, hE⟩ := eqE_spec hS hex ⟨hop, hargs⟩
          have hF : ∀ J : Interp, holds J ef'.term = true ↔ val J tc = val J td := by
            intro J; rw [htf, holds_node_bool]; exact Arg.beq_iff _ _
          have hFs : ef'.term.srt = .bool := by rw [htf]; rfl
          -- the shape of n: or(not(E), F) or E => F
          split at hef
          · next en hen =>
            have hall := StoreOk.args hS hen
            have hwf := StoreOk.wf hS (term?_of hen)
            split at hef
            · next ne f' ho ha =>
              split at hef
              · next ee hee =>
                split at hef
                · next e' ho' ha' =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hef
                  obtain ⟨rfl, rfl⟩ := hef
                  rcases hte : en.term with ⟨o, s, ts⟩
                  rw [hte] at hall hwf ho; simp only [Term.op] at ho; subst ho
                  rw [ha] at hall; simp only [Term.args] at hall
                  obtain ⟨tne, tf, rfl, hne, hf'⟩ := All2_two hall
                  rw [term?_of hee] at hne; cases hne
                  rw [term?_of hf] at hf'; cases hf'
                  have hall2 := StoreOk.args hS hee
                  have hwf2 := StoreOk.wf hS (term?_of hee)
                  rcases hte2 : ee.term with ⟨o2, s2, ts2⟩
                  rw [hte2] at hall2 hwf2 ho'; simp only [Term.op] at ho'; subst ho'
                  rw [ha'] at hall2; simp only [Term.args] at hall2
                  obtain ⟨tE, rfl, hE'⟩ := All2_one hall2
                  rw [term?_of hex] at hE'; cases hE'
                  simp only [Term.wf, Bool.and_eq_true, wfList_iff] at hwf hwf2
                  have hs : s = .bool := by have := hwf.1; simp [opOk] at this; exact this.2.1
                  have hs2 : s2 = .bool := by have := hwf2.1; simp [opOk] at this; exact this.2.1
                  subst hs hs2
                  refine ⟨_, tp, tq, tc, td, by rw [term?_of hen, hte], hp, hq, hyc, hyd, fun J w hpw hqw => ?_⟩
                  rw [hte2] at *
                  rw [holds_or J _ (by simp)]
                  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
                  rw [holds_not, hF J]
                  have := hE J w hpw hqw
                  constructor
                  · rintro (h1 | h1) h2
                    · simp only [Bool.not_eq_true'] at h1
                      rw [← this] at h2; rw [h2] at h1; cases h1
                    · exact h1
                  · intro h1
                    rcases Classical.em (val J tp = val J tq) with h2 | h2
                    · exact .inr (h1 h2)
                    · left; simp only [Bool.not_eq_true']
                      cases h3 : holds J ex.term
                      · rfl
                      · exact absurd (this.mp h3) h2
                · simp at hef
              · simp at hef
            · next e' f' ho ha =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hef
              obtain ⟨rfl, rfl⟩ := hef
              rcases hte : en.term with ⟨o, s, ts⟩
              rw [hte] at hall hwf ho; simp only [Term.op] at ho; subst ho
              rw [ha] at hall; simp only [Term.args] at hall
              obtain ⟨tE, tf, rfl, hE', hf'⟩ := All2_two hall
              rw [term?_of hex] at hE'; cases hE'
              rw [term?_of hf] at hf'; cases hf'
              simp only [Term.wf, Bool.and_eq_true] at hwf
              have hs : s = .bool := by have := hwf.1; simp [opOk] at this; exact this.2.1
              subst hs
              refine ⟨_, tp, tq, tc, td, by rw [term?_of hen, hte], hp, hq, hyc, hyd, fun J w hpw hqw => ?_⟩
              rw [holds_implies, ← hE J w hpw hqw, ← hF J]
              cases holds J ex.term <;> cases holds J ef'.term <;> simp
            · simp at hef
          · simp at hef
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-! ## What the check establishes -/

/-- The facts of an accepted ack step. -/
structure AckOk (dec : Store → Nat → Nat → Option Bool) (S : Store) (a b body : Nat)
    (reads : List (Nat × Nat × Nat)) (lemmas : List Nat) (msl : List Sym) (R : ReadTab) (cells : Cells)
    (seen : HashSet (Nat × Nat)) : Prop where
  rinv : ReadsInv dec S (HashSet.ofList msl) reads R cells
  closed : WClosed S R (HashSet.ofList msl) (HashSet.ofList (cells.map (·.1))) seen
  top : seen.contains (a, body) = true
  rwalk : ∀ e ∈ reads, seen.contains (e.1, e.2.1) = true
  btop : (lemmas = [] ∧ b = body) ∨ ∃ eb, S[b]? = some eb ∧ eb.term.op = .and ∧ eb.args.toList = body :: lemmas
  lem : ∀ n ∈ lemmas, ∃ yc yd, LemmaOk dec S cells n yc yd
  pairs : ∀ c ∈ cells, ∀ d ∈ cells, c ≠ d → c.2.1 = d.2.1 →
    (∃ n ∈ lemmas, LemmaOk dec S cells n c.1 d.1 ∨ LemmaOk dec S cells n d.1 c.1) ∨
      dec S c.2.2 d.2.2 = some false ∨ dec S d.2.2 c.2.2 = some false

theorem ackTop_ok {S : Store} {b body : Nat} {lemmas : List Nat} (h : ackTop S b body lemmas = .ok ()) :
    (lemmas = [] ∧ b = body) ∨ ∃ eb, S[b]? = some eb ∧ eb.term.op = .and ∧ eb.args.toList = body :: lemmas := by
  unfold ackTop at h
  split at h
  · next hl =>
    split at h
    · simp at h
    · next hb => exact .inl ⟨List.isEmpty_iff.mp hl, by simpa using hb⟩
  · split at h
    · next eb heb =>
      split at h
      · simp at h
      · next hok =>
        have hok' : eb.term.op = .and ∧ eb.args.toList = body :: lemmas := by
          simpa only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] using hok
        exact .inr ⟨eb, heb, hok'⟩
    · simp at h

theorem ackCheck_spec {dec : Store → Nat → Nat → Option Bool} {S : Store} {a b body : Nat} {arrays : List Nat}
    {reads : List (Nat × Nat × Nat)} {lemmas : List Nat} {xs ys : List Sym}
    (h : ackCheck dec S a b body arrays reads lemmas = .ok (xs, ys)) :
    ∃ R cells seen, ys = cells.map (·.1) ∧ AckOk dec S a b body reads lemmas xs R cells seen := by
  unfold ackCheck at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · next msl hmsl =>
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · simp at h
      · next v hr =>
        obtain ⟨R, cells⟩ := v
        split at h
        · next seen hw =>
          split at h
          · simp at h
          · next seen2 hrw =>
            split at h
            · simp at h
            · next u2 ht =>
              split at h
              · simp at h
              · next cov hl =>
                split at h
                · simp at h
                · next u4 hp =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hI := ackReads_ok reads _ _ _ _ (fun e he => he)
                    ⟨by simp, fun x y i j h => by simp at h, fun c hc => by simp at hc⟩ hr
                  obtain ⟨hc1, hsub1, htop⟩ := ackWalk_ok S R _ _ _ _ _ _ _ (WClosed.empty _ _ _ _) hw
                  obtain ⟨hc2, hsub2, hrw'⟩ := ackReadsWalk_ok _ _ _ hc1 hrw
                  obtain ⟨hlem, hcov⟩ := ackLemmas_ok _ _ _ hl
                  have hpairs := ackPairs_ok _ (by cases u4; exact hp)
                  refine ⟨R, cells, seen2, rfl, ⟨hI, hc2, hsub2 _ htop, hrw', ackTop_ok (by cases u2; exact ht), hlem,
                    fun c hc d hd hne hm => ?_⟩⟩
                  have hcovL : ∀ pr ∈ cov, ∃ n ∈ lemmas, LemmaOk dec S cells n pr.1 pr.2 := by
                    intro pr hpr
                    rcases hcov pr hpr with h | h
                    · simp at h
                    · exact h
                  rcases Classical.em ((c.1, d.1) ∈ cov) with h1 | h1
                  · obtain ⟨n, hn, hk⟩ := hcovL _ h1; exact .inl ⟨n, hn, .inl hk⟩
                  rcases Classical.em ((d.1, c.1) ∈ cov) with h2 | h2
                  · obtain ⟨n, hn, hk⟩ := hcovL _ h2; exact .inl ⟨n, hn, .inr hk⟩
                  right
                  rcases pairsOf_mem cells c d hc hd hne with hcd | hdc
                  · exact .inl (hpairs (c, d) hcd hm h1 h2)
                  · exact .inr (hpairs (d, c) hdc hm.symm h2 h1)
        · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Reads, cells and lemmas of an accepted step -/

/-- The value of a node (a default when undefined). -/
def jv (S : Store) (I : Interp) (n : Nat) : Arg I.U :=
  match S.term? n with
  | some t => val I t
  | none => ⟨.bool, false⟩

theorem jv_of {S : Store} {I : Interp} {n : Nat} {t : Term} (h : S.term? n = some t) : jv S I n = val I t := by
  simp [jv, h]

section
variable {dec : Store → Nat → Nat → Option Bool} {S : Store} {a b body : Nat} {reads : List (Nat × Nat × Nat)}
  {lemmas : List Nat} {msl : List Sym} {R : ReadTab} {cells : Cells} {seen : HashSet (Nat × Nat)}

/-- An entry of the read table: a read of its cell's array, its J one with
the cell's. -/
theorem AckOk.read (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S) {x i j : Nat} {y : Sym}
    (hR : R[x]? = some (y, i, j)) :
    ∃ c mn ii e ti tj, c ∈ cells ∧ c.1 = y ∧ c.2.1 = (mn, .array ii e) ∧ sameIdx dec S c.2.2 j = true ∧
      S.term? x = some (.node .select (.bv e) [.node (.atom mn) (.array ii e) [], ti]) ∧ S.term? i = some ti ∧
      y.2 = .bv e ∧ S.term? j = some tj ∧ tj.srt = .bv ii ∧ seen.contains (i, j) = true := by
  obtain ⟨v, my, hmem, hrd, c, hc, hc1, hc2, hsame⟩ := hA.rinv.rd _ _ _ _ hR
  obtain ⟨mn, ii, e, ti, tv, tj, hx, hi, -, rfl, -, -, hy, hj, hjs⟩ := readOf_spec hS hrd
  have hw := hA.rwalk _ hmem
  rcases hA.closed x v hw with ⟨y', i', j', hR', -, hij⟩ | ⟨hR', -⟩
  · rw [hR] at hR'; simp only [Option.some.injEq, Prod.mk.injEq] at hR'
    obtain ⟨rfl, rfl, rfl⟩ := hR'
    exact ⟨c, mn, ii, e, ti, tj, hc, hc1, hc2, hsame, hx, hi, hy, hj, hjs, hij⟩
  · rw [hR] at hR'; cases hR'

/-- A cell: a read of it at its J. -/
theorem AckOk.cell (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S) {c : Sym × Sym × Nat}
    (hc : c ∈ cells) :
    ∃ (x i : Nat) (mn : String) (ii e : Nat) (tj : Term), R[x]? = some (c.1, i, c.2.2) ∧ c.2.1 = (mn, .array ii e) ∧ c.1.2 = .bv e ∧
      S.term? c.2.2 = some tj ∧ tj.srt = .bv ii := by
  obtain ⟨x, i, hR⟩ := hA.rinv.cl c hc
  obtain ⟨c', mn, ii, e, ti, tj, hc', hc'1, hc'2, -, -, -, hy, hj, hjs, -⟩ := hA.read hS hR
  have := nodup_fst hA.rinv.nd hc' hc hc'1
  subst this
  exact ⟨x, i, mn, ii, e, tj, hR, hc'2, hy, hj, hjs⟩

/-- The body and the lemmas hold where b holds. -/
theorem AckOk.holds_b (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S) {tb : Term}
    (hb : S.term? b = some tb) (J : Interp) :
    (∃ tbody, S.term? body = some tbody ∧ (holds J tb = true ↔ holds J tbody = true ∧
      ∀ n ∈ lemmas, ∃ tn, S.term? n = some tn ∧ holds J tn = true)) := by
  rcases hA.btop with ⟨rfl, rfl⟩ | ⟨eb, heb, hop, hargs⟩
  · exact ⟨tb, hb, by simp⟩
  · have hall := StoreOk.args hS heb
    have hwf := StoreOk.wf hS (term?_of heb)
    rw [term?_of heb] at hb; cases hb
    rcases hte : eb.term with ⟨o, s, ts⟩
    rw [hte] at hall hwf hop
    simp only [Term.op] at hop; subst hop
    rw [hargs] at hall; simp only [Term.args] at hall
    cases hall with
    | cons hbody hall =>
    rename_i tbody tls
    have hs : s = .bool := by
      simp only [Term.wf, Bool.and_eq_true] at hwf; have := hwf.1; simp [opOk] at this; exact this.2.1
    subst hs
    refine ⟨tbody, hbody, ?_⟩
    rw [holds_and J _ (by simp)]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun n hn => ?_⟩
      obtain ⟨t, ht, hnt⟩ := hall.mem_left hn
      exact ⟨t, hnt, h2 t ht⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun t ht => ?_⟩
      obtain ⟨n, hn, hnt⟩ := hall.mem_right ht
      obtain ⟨t', ht', h3⟩ := h2 n hn
      rw [hnt] at ht'; cases ht'; exact h3

/-- A lemma's equation is of its cells' J. -/
theorem AckOk.lemma (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S) (hd : DecideSound dec)
    {n : Nat} {c d : Sym × Sym × Nat} (hc : c ∈ cells) (hd' : d ∈ cells) (hk : LemmaOk dec S cells n c.1 d.1) :
    ∃ tn tjc tjd tc td, S.term? n = some tn ∧ S.term? c.2.2 = some tjc ∧ S.term? d.2.2 = some tjd ∧
      atomSym? tc = some c.1 ∧ atomSym? td = some d.1 ∧
      ∀ J : Interp, holds J tn = true ↔ (val J tjc = val J tjd → val J tc = val J td) := by
  obtain ⟨p, q, mc, jc, jd, hl, hc', hd'', -, hsame⟩ := hk
  have e1 := nodup_fst hA.rinv.nd hc' hc rfl
  have e2 := nodup_fst hA.rinv.nd hd'' hd' rfl
  have ejc : jc = c.2.2 := by rw [← e1]
  have ejd : jd = d.2.2 := by rw [← e2]
  subst ejc ejd
  obtain ⟨tn, tp, tq, tc, td, hn, hp, hq, htc, htd, hsem⟩ := lemma_spec hS hl
  obtain ⟨_, _, mn1, ii, e1', tjc, _, hm1, _, hjc, hjcs⟩ := hA.cell hS hc
  obtain ⟨_, _, mn2, ii', e2', tjd, _, hm2, _, hjd, hjds⟩ := hA.cell hS hd'
  have hm3 : (mn1, Srt.array ii e1') = (mn2, Srt.array ii' e2') := by
    rw [← hm1, ← hm2]; rw [← e1, ← e2]
  simp only [Prod.mk.injEq, Srt.array.injEq] at hm3
  obtain ⟨-, rfl, -⟩ := hm3
  have srt_of : ∀ {t u : Term}, (∀ J, val J t = val J u) → t.srt = u.srt := fun h =>
    congrArg Sigma.fst (h ⟨Unit, (), inferInstance, fun _ _ => default, fun _ _ _ => default⟩)
  refine ⟨tn, tjc, tjd, tc, td, hn, hjc, hjd, htc, htd, fun J => ?_⟩
  rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨tp', hp', e1⟩ := sameIdx_val hd hS h1 hjc
    obtain ⟨tq', hq', e2⟩ := sameIdx_val hd hS h2 hjd
    rw [hp] at hp'; cases hp'; rw [hq] at hq'; cases hq'
    rw [hsem J ii (by rw [srt_of e1, hjcs]) (by rw [srt_of e2, hjds]), e1, e2]
  · obtain ⟨tp', hp', e1⟩ := sameIdx_val hd hS h1 hjd
    obtain ⟨tq', hq', e2⟩ := sameIdx_val hd hS h2 hjc
    rw [hp] at hp'; cases hp'; rw [hq] at hq'; cases hq'
    rw [hsem J ii (by rw [srt_of e1, hjds]) (by rw [srt_of e2, hjcs]), e1, e2]
    exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

end

/-! ## Input to output: the cell values from the arrays -/

/-- The reads of cell y. -/
def ReadOfCell (R : ReadTab) (y : Sym) (x : Nat) : Prop := ∃ i j, R[x]? = some (y, i, j)

open Classical in
/-- The atoms of the output side: each cell value the value of a read of
the cell of least size (the induction of `fwd_rel` needs its index
smaller than the read at hand), every other atom as in I. -/
noncomputable def fwdAtoms (S : Store) (R : ReadTab) (cells : Cells) (I : Interp) : Atoms I := fun n s =>
  if h : (n, s) ∈ cells.map (·.1) ∧ ∃ x, ReadOfCell R (n, s) x then
    (jv S I (Classical.choose (exists_min (ReadOfCell R (n, s)) (sz S) h.2))).as s
  else I.atom n s

theorem fwdAtoms_off {S : Store} {R : ReadTab} {cells : Cells} {I : Interp} {n : String} {s : Srt}
    (h : (n, s) ∉ cells.map (·.1)) : fwdAtoms S R cells I n s = I.atom n s := by
  unfold fwdAtoms
  rw [dite_eq_right_of_eq_false (eq_false (fun h' => h h'.1))]

section
variable {dec : Store → Nat → Nat → Option Bool} {S : Store} {a b body : Nat} {reads : List (Nat × Nat × Nat)}
  {lemmas : List Nat} {msl : List Sym} {R : ReadTab} {cells : Cells} {seen : HashSet (Nat × Nat)}

/-- A cell's value on the output side: its array at its J. -/
theorem AckOk.fwd_cell (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S)
    (hd : DecideSound dec) (I : Interp) {c : Sym × Sym × Nat} (hc : c ∈ cells) {u0 : Nat}
    (hu0 : ReadOfCell R c.1 u0)
    (hrel : ∀ u' v', seen.contains (u', v') = true → sz S u' < sz S u0 →
      ARel S I I.atom (fwdAtoms S R cells I) u' v') :
    ∃ mn ii e tj, c.2.1 = (mn, .array ii e) ∧ S.term? c.2.2 = some tj ∧
      (⟨c.1.2, fwdAtoms S R cells I c.1.1 c.1.2⟩ : Arg I.U) =
        ⟨.bv e, castBv e (I.atom mn (.array ii e) ((val { I with atom := fwdAtoms S R cells I } tj).bv ii))⟩ := by
  have hex : ∃ x, ReadOfCell R (c.1.1, c.1.2) x := ⟨u0, hu0⟩
  have hmem : (c.1.1, c.1.2) ∈ cells.map (·.1) := List.mem_map.mpr ⟨c, hc, rfl⟩
  obtain ⟨⟨ir, jr, hRr⟩, hmin⟩ := Classical.choose_spec (exists_min (ReadOfCell R (c.1.1, c.1.2)) (sz S) hex)
  have hval : fwdAtoms S R cells I c.1.1 c.1.2 =
      (jv S I (Classical.choose (exists_min (ReadOfCell R (c.1.1, c.1.2)) (sz S) hex))).as c.1.2 := by
    unfold fwdAtoms; rw [dite_eq_left_of_eq_true (eq_true ⟨hmem, hex⟩)]
  generalize Classical.choose (exists_min (ReadOfCell R (c.1.1, c.1.2)) (sz S) hex) = xr at hRr hmin hval
  have hle : sz S xr ≤ sz S u0 := hmin u0 hu0
  obtain ⟨c', mn, ii, e, ti, tj, hc', hc'1, hc'2, hsame, hx, hi, hy, hj, hjs, hij⟩ := hA.read hS hRr
  have := nodup_fst hA.rinv.nd hc' hc hc'1
  subst this
  obtain ⟨tjc, hjc, ejc⟩ := sameIdx_val hd hS hsame hj
  refine ⟨mn, ii, e, tjc, hc'2, hjc, ?_⟩
  -- the index of the least read is below u0
  have hlt : sz S ir < sz S xr := by
    rw [sz_of hi, sz_of hx]
    have : sizeOf ti < sizeOf [Term.node (.atom mn) (.array ii e) [], ti] := List.sizeOf_lt_of_mem (by simp)
    simp only [Term.node.sizeOf_spec] at this ⊢; omega
  obtain ⟨ti', tj', hi', hj', hv⟩ := hrel ir jr hij (by omega)
  rw [hi] at hi'; cases hi'; rw [hj] at hj'; cases hj'
  rw [hval, jv_of hx]
  rw [show (⟨c'.1.2, (val I (.node .select (.bv e) [.node (.atom mn) (.array ii e) [], ti])).as c'.1.2⟩ : Arg I.U) =
      val I (.node .select (.bv e) [.node (.atom mn) (.array ii e) [], ti]) from sigma_as _ (by rw [hy]; rfl)]
  rw [show val I (.node .select (.bv e) [.node (.atom mn) (.array ii e) [], ti]) =
      val { I with atom := I.atom } (.node .select (.bv e) [.node (.atom mn) (.array ii e) [], ti]) from rfl,
    val_read]
  simp only
  rw [hv, ejc]

/-- The walk on the output side: every related pair, input under I, output
under the cell values. -/
theorem AckOk.fwd_rel (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S)
    (hd : DecideSound dec) (I : Interp) :
    ∀ u v, seen.contains (u, v) = true → ARel S I I.atom (fwdAtoms S R cells I) u v := by
  refine arel_closed hS hA.closed I _ _ (fun n s _ hvs => ?_) (fun u v ih huv hR => ?_)
  · rw [fwdAtoms_off]
    intro hm
    rw [HashSet.contains_ofList] at hvs
    simp [hm] at hvs
  · obtain ⟨⟨y, i, j⟩, hR'⟩ := Option.isSome_iff_exists.mp hR
    obtain ⟨c, mn, ii, e, ti, tj, hc, hc1, hc2, hsame, hx, hi, hy, hj, hjs, hij⟩ := hA.read hS hR'
    obtain ⟨mn', ii', e', tjc, hc2', hjc, hcell⟩ :=
      hA.fwd_cell hS hd I hc (u0 := u) ⟨i, j, by rw [hc1]; exact hR'⟩ ih
    rw [hc2] at hc2'; simp only [Prod.mk.injEq, Srt.array.injEq] at hc2'
    obtain ⟨rfl, rfl, rfl⟩ := hc2'
    rcases hA.closed u v huv with ⟨y', i', j', hR'', ⟨tv, htv, hav⟩, -⟩ | ⟨hR'', -⟩
    · rw [hR'] at hR''; simp only [Option.some.injEq, Prod.mk.injEq] at hR''
      obtain ⟨rfl, rfl, rfl⟩ := hR''
      have hlt : sz S i < sz S u := by
        rw [sz_of hi, sz_of hx]
        have : sizeOf ti < sizeOf [Term.node (.atom mn) (.array ii e) [], ti] := List.sizeOf_lt_of_mem (by simp)
        simp only [Term.node.sizeOf_spec] at this ⊢; omega
      obtain ⟨ti', tj', hi', hj', hv⟩ := ih i j hij hlt
      rw [hi] at hi'; cases hi'; rw [hj] at hj'; cases hj'
      obtain ⟨tjc', hjc', ejc⟩ := sameIdx_val hd hS hsame hj
      rw [hjc] at hjc'; cases hjc'
      refine ⟨_, tv, hx, htv, ?_⟩
      rw [val_read, val_atomT _ hav]
      subst hc1
      simp only at hcell ⊢
      rw [hcell, hv, ejc]
    · rw [hR'] at hR''; cases hR''

end

/-! ## Output to input: the arrays from the cell values -/

/-- The value of cell c, its atom under I. -/
def cellArg (I : Interp) (c : Sym × Sym × Nat) : Arg I.U := ⟨c.1.2, I.atom c.1.1 c.1.2⟩

open Classical in
/-- The atoms of the input side: a listed array maps the J value of each
of its cells to the cell's value, every other index and atom as in I. -/
noncomputable def bwdAtoms (S : Store) (ms : HashSet Sym) (cells : Cells) (I : Interp) : Atoms I := fun n s =>
  match s with
  | .array ii ee => (fun k =>
    if h : ms.contains (n, .array ii ee) = true ∧
        ∃ c ∈ cells, c.2.1 = (n, Srt.array ii ee) ∧ (jv S I c.2.2).bv ii = k then
      (cellArg I (Classical.choose h.2)).bv ee
    else I.atom n (.array ii ee) k : BitVec ii → BitVec ee)
  | .bool => I.atom n .bool
  | .bv w => I.atom n (.bv w)
  | .other => I.atom n .other

theorem bwdAtoms_off {S : Store} {ms : HashSet Sym} {cells : Cells} {I : Interp} {n : String} {s : Srt}
    (h : ms.contains (n, s) = false) : bwdAtoms S ms cells I n s = I.atom n s := by
  cases s with
  | array ii ee =>
    funext k
    show (if h' : _ then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false (by simp [h]))]
  | _ => rfl

section
variable {dec : Store → Nat → Nat → Option Bool} {S : Store} {a b body : Nat} {reads : List (Nat × Nat × Nat)}
  {lemmas : List Nat} {msl : List Sym} {R : ReadTab} {cells : Cells} {seen : HashSet (Nat × Nat)}

/-- Two cells of one array at equal J have equal values where the lemmas
hold. -/
theorem AckOk.cells_agree (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S)
    (hd : DecideSound dec) (I : Interp) (hlem : ∀ n ∈ lemmas, ∃ tn, S.term? n = some tn ∧ holds I tn = true)
    {c d : Sym × Sym × Nat} (hc : c ∈ cells) (hd' : d ∈ cells) (hm : c.2.1 = d.2.1) {tc td : Term}
    (htc : S.term? c.2.2 = some tc) (htd : S.term? d.2.2 = some td) (he : val I tc = val I td) :
    cellArg I c = cellArg I d := by
  rcases Classical.em (c = d) with rfl | hne
  · rfl
  have lemma_case : ∀ {c d : Sym × Sym × Nat}, c ∈ cells → d ∈ cells → ∀ {tc td : Term},
      S.term? c.2.2 = some tc → S.term? d.2.2 = some td → val I tc = val I td →
      ∀ n ∈ lemmas, LemmaOk dec S cells n c.1 d.1 → cellArg I c = cellArg I d := by
    intro c d hc hd' tc td htc htd he n hn hk
    obtain ⟨tn, tjc, tjd, tc', td', hn', hjc, hjd, hac, had, hsem⟩ := hA.lemma hS hd hc hd' hk
    rw [htc] at hjc; cases hjc; rw [htd] at hjd; cases hjd
    obtain ⟨tn', hn'', hh⟩ := hlem n hn
    rw [hn'] at hn''; cases hn''
    have := (hsem I).mp hh he
    rw [val_atomT I hac, val_atomT I had] at this
    exact this
  rcases hA.pairs c hc d hd' hne hm with ⟨n, hn, hk | hk⟩ | hdec | hdec
  · exact lemma_case hc hd' htc htd he n hn hk
  · exact (lemma_case hd' hc htd htc he.symm n hn hk).symm
  · obtain ⟨tx, ty, hx, hy, -, hv⟩ := hd S _ _ false hS hdec
    rw [htc] at hx; cases hx; rw [htd] at hy; cases hy
    exact absurd ((hv I).mp he) (by simp)
  · obtain ⟨tx, ty, hx, hy, -, hv⟩ := hd S _ _ false hS hdec
    rw [htd] at hx; cases hx; rw [htc] at hy; cases hy
    exact absurd ((hv I).mp he.symm) (by simp)

/-- The walk on the input side: every related pair, input under the
arrays of the cells, output under I. -/
theorem AckOk.bwd_rel (hA : AckOk dec S a b body reads lemmas msl R cells seen) (hS : StoreOk S)
    (hd : DecideSound dec) (I : Interp) (hlem : ∀ n ∈ lemmas, ∃ tn, S.term? n = some tn ∧ holds I tn = true) :
    ∀ u v, seen.contains (u, v) = true → ARel S I (bwdAtoms S (HashSet.ofList msl) cells I) I.atom u v := by
  refine arel_closed hS hA.closed I _ _ (fun n s hms _ => bwdAtoms_off hms) (fun u v ih huv hR => ?_)
  obtain ⟨⟨y, i, j⟩, hR'⟩ := Option.isSome_iff_exists.mp hR
  obtain ⟨c, mn, ii, e, ti, tj, hc, hc1, hc2, hsame, hx, hi, hy, hj, hjs, hij⟩ := hA.read hS hR'
  rcases hA.closed u v huv with ⟨y', i', j', hR'', ⟨tv, htv, hav⟩, -⟩ | ⟨hR'', -⟩
  · rw [hR'] at hR''; simp only [Option.some.injEq, Prod.mk.injEq] at hR''
    obtain ⟨rfl, rfl, rfl⟩ := hR''
    have hlt : sz S i < sz S u := by
      rw [sz_of hi, sz_of hx]
      have : sizeOf ti < sizeOf [Term.node (.atom mn) (.array ii e) [], ti] := List.sizeOf_lt_of_mem (by simp)
      simp only [Term.node.sizeOf_spec] at this ⊢; omega
    obtain ⟨ti', tj', hi', hj', hv⟩ := ih i j hij hlt
    rw [hi] at hi'; cases hi'; rw [hj] at hj'; cases hj'
    obtain ⟨tjc, hjc, ejc⟩ := sameIdx_val hd hS hsame hj
    refine ⟨_, tv, hx, htv, ?_⟩
    rw [val_read, val_atomT _ hav, hv]
    -- the read's array is listed
    obtain ⟨v1, my, -, hrd, -⟩ := hA.rinv.rd _ _ _ _ hR'
    obtain ⟨mn2, ii2, e2, ti2, -, -, hx2, -, hms, rfl, -⟩ := readOf_spec hS hrd
    rw [hx] at hx2; simp only [Option.some.injEq, Term.node.injEq, Srt.bv.injEq, List.cons.injEq, Sem.Op.atom.injEq,
      Srt.array.injEq] at hx2
    obtain ⟨-, rfl, ⟨rfl, ⟨rfl, -⟩, -⟩, -⟩ := hx2
    have hex : ∃ c ∈ cells, c.2.1 = (mn, Srt.array ii e) ∧
        (jv S I c.2.2).bv ii = (val { I with atom := I.atom } tj).bv ii :=
      ⟨c, hc, hc2, by rw [jv_of hjc, ejc]⟩
    have hb : bwdAtoms S (HashSet.ofList msl) cells I mn (.array ii e) ((val { I with atom := I.atom } tj).bv ii) =
        (cellArg I (Classical.choose hex)).bv e := by
      show (if h' : _ then _ else _) = _
      rw [dite_eq_left_of_eq_true (eq_true ⟨hms, hex⟩)]
    simp only
    rw [hb]
    obtain ⟨hc', hc'2, hc'j⟩ := Classical.choose_spec hex
    generalize Classical.choose hex = c' at hc' hc'2 hc'j
    obtain ⟨_, _, mn', ii', e', tjc', _, hm', _, hjc', hjcs'⟩ := hA.cell hS hc'
    rw [hc'2] at hm'; simp only [Prod.mk.injEq, Srt.array.injEq] at hm'
    obtain ⟨rfl, rfl, rfl⟩ := hm'
    have hjs' : tjc.srt = .bv ii := by
      exact (congrArg Sigma.fst (ejc I)).trans hjs
    have heq : val I tjc' = val I tjc := by
      rw [bv_val_eq hjcs' hjs', ← jv_of hjc', hc'j, ejc]
    have hag := hA.cells_agree hS hd I hlem hc' hc (by rw [hc'2, hc2]) hjc' hjc heq
    rw [hag]
    simp only [cellArg]
    rw [hc1, castBv_self]
    exact sigma_as (⟨y.2, I.atom y.1 y.2⟩ : Arg I.U) hy
  · rw [hR'] at hR''; cases hR''

end

/-- The ack step's check is sound under a sound index decision. -/
theorem ack_sound (dec : Store → Nat → Nat → Option Bool) (hd : DecideSound dec) : AckSound dec := by
  intro S a b body arrays reads lemmas xs ys hS h
  obtain ⟨R, cells, seen, rfl, hA⟩ := ackCheck_spec h
  let I0 : Interp := ⟨Unit, (), inferInstance, fun _ _ => default, fun _ _ _ => default⟩
  obtain ⟨ta, tbody, ha, hbody, -⟩ := hA.fwd_rel hS hd I0 a body hA.top
  obtain ⟨tb, hb⟩ : ∃ tb, S.term? b = some tb := by
    rcases hA.btop with ⟨-, rfl⟩ | ⟨eb, heb, -⟩
    · exact ⟨tbody, hbody⟩
    · exact ⟨eb.term, term?_of heb⟩
  refine ⟨ta, tb, ha, hb, fun I => ⟨fun hta => ?_, fun htb => ?_⟩⟩
  · -- the cell values: the arrays at the J
    refine ⟨fwdAtoms S R cells I, fun n s hn => fwdAtoms_off hn, ?_⟩
    let J : Interp := { I with atom := fwdAtoms S R cells I }
    have hrel := hA.fwd_rel hS hd I
    obtain ⟨tbody', hbody', hiff⟩ := hA.holds_b hS hb J
    rw [hbody] at hbody'; cases hbody'
    refine hiff.mpr ⟨?_, fun n hn => ?_⟩
    · obtain ⟨ta', tbody'', ha', hbody'', hv⟩ := hrel a body hA.top
      rw [ha] at ha'; cases ha'; rw [hbody] at hbody''; cases hbody''
      show Arg.bool (val J tbody) = true
      rw [← hv]; exact hta
    · obtain ⟨yc, yd, hk⟩ := hA.lem n hn
      obtain ⟨p, q, mc, jc, jd, hl, hc, hd', hne, hsame⟩ := hk
      have hk' : LemmaOk dec S cells n (yc, mc, jc).1 (yd, mc, jd).1 := ⟨p, q, mc, jc, jd, hl, hc, hd', hne, hsame⟩
      obtain ⟨tn, tjc, tjd, tc, td, hn', hjc, hjd, hac, had, hsem⟩ := hA.lemma hS hd hc hd' hk'
      refine ⟨tn, hn', (hsem J).mpr fun he => ?_⟩
      have cellv : ∀ {c : Sym × Sym × Nat}, c ∈ cells → c.2.1 = mc → ∀ {tj : Term}, S.term? c.2.2 = some tj →
          ∃ mn ii e, mc = (mn, .array ii e) ∧ (⟨c.1.2, fwdAtoms S R cells I c.1.1 c.1.2⟩ : Arg I.U) =
            ⟨.bv e, castBv e (I.atom mn (.array ii e) ((val J tj).bv ii))⟩ := by
        intro c hc hcm tj htj
        obtain ⟨x, i, hR⟩ := hA.rinv.cl c hc
        obtain ⟨mn, ii, e, tj', hm, htj', hv⟩ := hA.fwd_cell hS hd I hc (u0 := x) ⟨i, c.2.2, hR⟩
          (fun u' v' h _ => hrel u' v' h)
        rw [htj] at htj'; cases htj'
        exact ⟨mn, ii, e, hcm ▸ hm, hv⟩
      obtain ⟨mn, ii, e, hm, hvc⟩ := cellv hc rfl hjc
      obtain ⟨mn', ii', e', hm', hvd⟩ := cellv hd' rfl hjd
      rw [hm] at hm'; simp only [Prod.mk.injEq, Srt.array.injEq] at hm'
      obtain ⟨rfl, rfl, rfl⟩ := hm'
      rw [val_atomT J hac, val_atomT J had]
      exact hvc.trans (he ▸ hvd.symm)
  · -- the arrays: the cell values at the J
    obtain ⟨tbody', hbody', hiff⟩ := hA.holds_b hS hb I
    rw [hbody] at hbody'; cases hbody'
    obtain ⟨hbI, hlem⟩ := hiff.mp htb
    refine ⟨bwdAtoms S (HashSet.ofList xs) cells I, fun n s hn => bwdAtoms_off ?_, ?_⟩
    · rw [HashSet.contains_ofList]; simpa using hn
    · obtain ⟨ta', tbody'', ha', hbody'', hv⟩ := hA.bwd_rel hS hd I hlem a body hA.top
      rw [ha] at ha'; cases ha'; rw [hbody] at hbody''; cases hbody''
      show Arg.bool (val _ ta) = true
      rw [hv]; exact hbI

/-! ## The theorem -/

/-- Soundness of the checker (docs/Proof.md, "The theorem"). If `check`
accepts an elaborated log against the term files `F` (as `Terms.read`
reads them), and the class procedures `P` are sound, then the files'
terms (`Sem.ofFile`) are well-sorted and the input file is equivalent to
the output file up to the hidden atoms `r.hidden` on the input side and
`r.hiddenOut` on the output side (`ClaimUpTo2`: exists hidden-out . output
<=> exists hidden . input); with none on the output side (a log without
ack steps) `ClaimUpTo` (`check_sound_upTo`), with none at all `Claim`:
equivalence under every interpretation (`check_sound_claim`). -/
theorem check_sound (P : Procs) (hP : P.Sound) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep))
    (r : Result) (h : check P F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut :=
  check_sound_of P hP drop_sound (ack_sound _ hP.2.2.2.2.2.2.2.2.2) F byRef log r h tin tout hin hout

/-- With no output-side hidden atom (no ack step) the claim is `ClaimUpTo`. -/
theorem check_sound_upTo (P : Procs) (hP : P.Sound) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep))
    (r : Result) (h : check P F byRef log = .ok r) (hh : r.hiddenOut = []) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo tin tout r.hidden := by
  obtain ⟨h1, h2, h3⟩ := check_sound P hP F byRef log r h tin tout hin hout
  rw [hh] at h3
  exact ⟨h1, h2, claimUpTo_of_claimUpTo2 h3⟩

/-- With no hidden atom the claim is equivalence. -/
theorem check_sound_claim (P : Procs) (hP : P.Sound) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep))
    (r : Result) (h : check P F byRef log = .ok r) (hh : r.hidden = []) (hh' : r.hiddenOut = [])
    (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ Claim tin tout := by
  obtain ⟨h1, h2, h3⟩ := check_sound_upTo P hP F byRef log r h hh' tin tout hin hout
  rw [hh] at h3
  exact ⟨h1, h2, claim_of_claimUpTo h3⟩

/-- Without class procedures (`Procs.none`: every class step rejected)
the theorem has no hypothesis. -/
theorem check_sound_none (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep)) (r : Result)
    (h : check Procs.none F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut :=
  check_sound Procs.none Procs.none_sound F byRef log r h tin tout hin hout

end ArenaReplay.V
