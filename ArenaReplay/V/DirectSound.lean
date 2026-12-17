-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Soundness of the direct checker (`V/Direct.lean`; docs/Proof.md, "Direct
checking"): the invariant `DInv` (store, facts, view, memo, forward edges,
claimed pairs: each entry a proved equality) holds after every line, and
`checkD_sound` connects an accepted log to the claim of the term files,
as `check_sound` does for elaborated logs. The class procedures are the
same parameters with the same contract (`Procs.Sound`); they read the
current structure through the view.
-/
import ArenaReplay.V.Direct
import ArenaReplay.V.Sound
import ArenaReplay.V.Procs
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-- Every forward edge is a proved equality. -/
def FwdOk (S : Store) (fwd : Fwd) : Prop := ∀ a bs, fwd[a]? = some bs → ∀ b ∈ bs, EqN S a b

theorem All2.imp_mem' {α β : Type} {R R' : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l')
    (f : ∀ a ∈ l, ∀ b, R a b → R' a b) : All2 R' l l' := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (f _ (by simp) _ hab) (ih fun a ha b hr => f a (by simp [ha]) b hr)

/-- Every node's arguments are log nodes (below the version ids): no node
refers to a version node, so a version can be replaced. -/
abbrev Low (S : Store) : Prop := ∀ (n : Nat) (e : Node), S[n]? = some e → ∀ x ∈ e.args.toList, x < VBASE

/-- A fact names log nodes only. -/
def FactLow : Fact → Prop
  | .eq a b => a < VBASE ∧ b < VBASE
  | .atom _ args _ => ∀ x ∈ args.toList, x < VBASE
  | .weak a b _ _ => a < VBASE ∧ b < VBASE

/-- S' keeps the log nodes of S (version nodes may be replaced). -/
def SubO (S S' : Store) : Prop := ∀ n e, n < VBASE → S[n]? = some e → S'[n]? = some e

/-- The invariant of the direct checker's state: each entry a proved
equality; facts, forward edges and claimed pairs name log nodes; the view
maps a log node u to its version node `VBASE + u`. -/
structure DInv (c : DS) : Prop where
  store : StoreOk c.store
  low : Low c.store
  facts : FactsOk c.store c.facts
  factsLow : ∀ (i : Nat) (f : Fact), c.facts[i]? = some f → FactLow f
  view : ViewOk c.store c.view
  vshape : ∀ u h, c.view[u]? = some h → u < VBASE ∧ h = VBASE + u
  memo : MemoOk c.store c.memo
  fwd : FwdOk c.store c.fwd
  fwdLow : ∀ a bs, c.fwd[a]? = some bs → a < VBASE ∧ ∀ b ∈ bs, b < VBASE
  qs : All2 (fun p X => WeakN c.store p.1 p.2 X) c.qs c.qx
  qsLow : ∀ p ∈ c.qs, p.1 < VBASE ∧ p.2 < VBASE
  weak : ∀ w ∈ c.weak, WeakN c.store w.1 w.2.1 w.2.2
  weakLow : ∀ w ∈ c.weak, w.1 < VBASE ∧ w.2.1 < VBASE

theorem SubO.refl (S : Store) : SubO S S := fun _ _ _ h => h
theorem SubO.trans {S S' S'' : Store} (h : SubO S S') (h' : SubO S' S'') : SubO S S'' :=
  fun n e hn he => h' n e hn (h n e hn he)
theorem SubO.of_sub {S S' : Store} (h : Sub S S') : SubO S S' := fun n e _ he => h n e he

theorem SubO.term? {S S' : Store} (h : SubO S S') {n : Nat} (hn : n < VBASE) {t : Term} (ht : S.term? n = some t) :
    S'.term? n = some t := by
  simp only [Store.term?, Option.map_eq_some_iff] at ht ⊢
  obtain ⟨e, he, rfl⟩ := ht
  exact ⟨e, h n e hn he, rfl⟩

theorem EqN.monoO {S S' : Store} (h : SubO S S') {a b : Nat} (ha : a < VBASE) (hb : b < VBASE) (hab : EqN S a b) :
    EqN S' a b := by
  obtain ⟨ta, tb, h1, h2, e⟩ := hab
  exact ⟨ta, tb, h.term? ha h1, h.term? hb h2, e⟩

theorem FactsOk.push_low {c : DS} (hc : ∀ (i : Nat) (f : Fact), c.facts[i]? = some f → FactLow f) {f : Fact}
    (hf : FactLow f) : ∀ (i : Nat) (g : Fact), (c.facts.push f)[i]? = some g → FactLow g := by
  intro i g hg
  rw [Array.getElem?_push] at hg
  split at hg
  · simp only [Option.some.injEq] at hg; subst hg; exact hf
  · exact hc i g hg

theorem ViewOk.mono {S S' : Store} (h : Sub S S') {V : View} (hV : ViewOk S V) : ViewOk S' V :=
  fun n k hk => (hV n k hk).mono h

theorem FwdOk.mono {S S' : Store} (h : Sub S S') {fwd : Fwd} (hf : FwdOk S fwd) : FwdOk S' fwd :=
  fun a bs hb b hbs => (hf a bs hb b hbs).mono h

theorem fwd_getD {S : Store} {fwd : Fwd} (hf : FwdOk S fwd) {z b : Nat} (hb : b ∈ (fwd.getD z #[]).toList) :
    EqN S z b := by
  rw [HashMap.getD_eq_getD_getElem?] at hb
  cases h : fwd[z]? with
  | none => rw [h] at hb; simp at hb
  | some bs => rw [h] at hb; exact hf z bs h b (by simpa using hb)

theorem reachSet_ok {S : Store} {fwd : Fwd} (hf : FwdOk S fwd) {x : Nat} :
    ∀ (k : Nat) (st : List Nat) (seen : HashSet Nat), (∀ z ∈ st, EqN S x z) →
      (∀ z, seen.contains z = true → EqN S x z) → ∀ z, (reachSet fwd k st seen).contains z = true → EqN S x z
  | 0, _, seen, _, hs => by simpa [reachSet] using hs
  | _ + 1, [], seen, _, hs => by simpa [reachSet] using hs
  | k + 1, y :: st, seen, hst, hs => by
    simp only [reachSet]
    split
    · exact reachSet_ok hf k st seen (fun z hz => hst z (by simp [hz])) hs
    · have hy := hst y (by simp)
      refine reachSet_ok hf k _ _ ?_ ?_
      · intro z hz
        simp only [List.mem_append] at hz
        rcases hz with hz | hz
        · exact hy.trans (fwd_getD hf hz)
        · exact hst z (by simp [hz])
      · intro z hz
        rw [HashSet.contains_insert] at hz
        simp only [Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with rfl | hz
        · exact hy
        · exact hs z hz

theorem hits_ok {S : Store} {fwd : Fwd} (hf : FwdOk S fwd) {R : HashSet Nat} {y : Nat} :
    ∀ (k : Nat) (st : List Nat) (seen : HashSet Nat), (∀ z ∈ st, EqN S y z) →
      hits fwd R k st seen = true → ∃ z, EqN S y z ∧ R.contains z = true
  | 0, _, _, _, h => by simp [hits] at h
  | _ + 1, [], _, _, h => by simp [hits] at h
  | k + 1, z :: st, seen, hst, h => by
    simp only [hits] at h
    split at h
    · next hz => exact ⟨z, hst z (by simp), hz⟩
    · split at h
      · exact hits_ok hf k st seen (fun w hw => hst w (by simp [hw])) h
      · have hz := hst z (by simp)
        refine hits_ok hf k _ _ ?_ h
        intro w hw
        simp only [List.mem_append] at hw
        rcases hw with hw | hw
        · exact hz.trans (fwd_getD hf hw)
        · exact hst w (by simp [hw])

abbrev DefN (S : Store) (x : Nat) : Prop := ∃ t, S.term? x = some t

theorem DS.joined_ok {c : DS} (hf : FwdOk c.store c.fwd) {x y : Nat} (hx : DefN c.store x)
    (hy : DefN c.store y) (h : c.joined x y = true) : EqN c.store x y := by
  obtain ⟨tx, hx⟩ := hx
  obtain ⟨ty, hy⟩ := hy
  simp only [DS.joined, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact EqN.refl hx
  · obtain ⟨z, hyz, hz⟩ := hits_ok hf _ _ _ (by simpa using EqN.refl hy) h
    have hxz := reachSet_ok hf _ [x] {} (by simpa using EqN.refl hx) (by simp) z hz
    exact hxz.trans hyz.symm

theorem DS.allJoined_ok {c : DS} (hf : FwdOk c.store c.fwd) :
    ∀ (xs ys : List Nat), (∀ x ∈ xs, DefN c.store x) → (∀ y ∈ ys, DefN c.store y) →
      c.allJoined xs ys = true → All2 (EqN c.store) xs ys
  | [], [], _, _, _ => .nil
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [DS.allJoined, Bool.and_eq_true] at h
    exact .cons (c.joined_ok hf (hx x (by simp)) (hy y (by simp)) h.1)
      (DS.allJoined_ok hf xs ys (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) h.2)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [DS.allJoined] at h

/-- A node read through a proved view equals the node. -/
theorem rd_eqN {S : Store} {V : View} (hV : ViewOk S V) {n : Nat} {e : Node} (he : S[rd V n]? = some e) :
    EqN S n (rd V n) := by
  unfold rd at he ⊢
  rw [HashMap.getD_eq_getD_getElem?] at he ⊢
  cases hv : V[n]? with
  | none => rw [hv] at he; simp only [Option.getD_none] at he ⊢; exact EqN.refl (term?_of he)
  | some h => simpa using hV n h hv

theorem args_defd {S : Store} (hS : StoreOk S) {n : Nat} {e : Node} (he : S[n]? = some e) :
    ∀ x ∈ e.args.toList, DefN S x := fun _ hx =>
  ((hS.args he).mem_left hx).imp fun _ h => h.2

/-- The local congruence of a merge and of a `cong` step. -/
theorem DS.sameCur_ok {c : DS} (hc : DInv c) {n v : Nat} (h : c.sameCur n v = true) : EqN c.store n v := by
  unfold DS.sameCur at h
  split at h
  · next en ev hn hv =>
    simp only [Bool.and_eq_true] at h
    have hall := c.allJoined_ok hc.fwd _ _ (args_defd hc.store hn) (args_defd hc.store hv) h.2
    have e := cong_ok hc.store hn hv h.1 hall
    exact (rd_eqN hc.view hn).trans (EqN.trans ⟨_, _, term?_of hn, term?_of hv, e⟩ (rd_eqN hc.view hv).symm)
  · simp at h

theorem DInv.mono {c : DS} (hc : DInv c) {S : Store} (h : Sub c.store S) :
    FactsOk S c.facts ∧ ViewOk S c.view ∧ MemoOk S c.memo ∧ FwdOk S c.fwd ∧
      All2 (fun p X => WeakN S p.1 p.2 X) c.qs c.qx ∧ ∀ w ∈ c.weak, WeakN S w.1 w.2.1 w.2.2 :=
  ⟨hc.facts.mono h, hc.view.mono h, hc.memo.mono h, hc.fwd.mono h, hc.qs.imp fun _ _ e => e.mono h,
    fun w hw => (hc.weak w hw).mono h⟩

theorem WeakN.monoO {S S' : Store} (h : SubO S S') {a b : Nat} {X : List Sym} (ha : a < VBASE) (hb : b < VBASE)
    (hab : WeakN S a b X) : WeakN S' a b X := by
  obtain ⟨ta, tb, h1, h2, e⟩ := hab
  exact ⟨ta, tb, h.term? ha h1, h.term? hb h2, e⟩

/-! ## The patch -/

theorem repl_all2 {S : Store} {a b : Nat} (hab : EqN S a b) :
    ∀ (l : List Nat), (∀ x ∈ l, DefN S x) → All2 (EqN S) l (l.map (repl a b))
  | [], _ => .nil
  | x :: l, hl => by
    refine .cons ?_ (repl_all2 hab l fun z hz => hl z (by simp [hz]))
    simp only [repl]
    split
    · next he => simp only [beq_iff_eq] at he; subst he; exact hab
    · obtain ⟨t, ht⟩ := hl x (by simp); exact EqN.refl ht

/-! ### Replacing a version node -/

theorem getElem?_ins_ne {S : Store} {h n : Nat} {e : Node} (hn : n ≠ h) : (S.insert h e)[n]? = S[n]? := by
  rw [HashMap.getElem?_insert]
  have : (h == n) = false := by simp [Ne.symm hn]
  simp [this]

theorem term?_ins_ne {S : Store} {h n : Nat} {e : Node} (hn : n ≠ h) :
    Store.term? (S.insert h e) n = S.term? n := by
  simp only [Store.term?, getElem?_ins_ne hn]

theorem termsOf_ins_ne {S : Store} {h : Nat} {e : Node} :
    ∀ (l : List Nat), (∀ x ∈ l, x ≠ h) → termsOf (S.insert h e) l = termsOf S l
  | [], _ => rfl
  | x :: l, hl => by
    simp only [termsOf, getElem?_ins_ne (hl x (by simp)), termsOf_ins_ne l (fun z hz => hl z (by simp [hz]))]

theorem EqN.ins_ne {S : Store} {h : Nat} {e : Node} {a b : Nat} (ha : a ≠ h) (hb : b ≠ h) (hab : EqN S a b) :
    EqN (S.insert h e) a b := by
  obtain ⟨ta, tb, h1, h2, e'⟩ := hab
  exact ⟨ta, tb, by rw [term?_ins_ne ha]; exact h1, by rw [term?_ins_ne hb]; exact h2, e'⟩

theorem WeakN.ins_ne {S : Store} {h : Nat} {e : Node} {a b : Nat} {X : List Sym} (ha : a ≠ h) (hb : b ≠ h)
    (hab : WeakN S a b X) : WeakN (S.insert h e) a b X := by
  obtain ⟨ta, tb, h1, h2, e'⟩ := hab
  exact ⟨ta, tb, by rw [term?_ins_ne ha]; exact h1, by rw [term?_ins_ne hb]; exact h2, e'⟩

theorem WeakN2.ins_ne {S : Store} {h : Nat} {e : Node} {a b : Nat} {X Y : List Sym} (ha : a ≠ h) (hb : b ≠ h)
    (hab : WeakN2 S a b X Y) : WeakN2 (S.insert h e) a b X Y := by
  obtain ⟨ta, tb, h1, h2, e'⟩ := hab
  exact ⟨ta, tb, by rw [term?_ins_ne ha]; exact h1, by rw [term?_ins_ne hb]; exact h2, e'⟩

theorem setNode_eq {S S' : Store} {id : Nat} {o : Op} {s : Srt} {args : Array Nat} {line : Nat}
    (h : setNode S id o s args line = .ok S') :
    ∃ ts, termsOf S args.toList = some ts ∧ opOk o s (ts.map Term.srt) = true ∧
      S' = S.insert id ⟨.node o s ts, args⟩ := by
  unfold setNode at h
  split at h
  · simp at h
  · next ts hts =>
    split at h
    · next hok => simp only [Except.ok.injEq] at h; exact ⟨ts, hts, hok, h.symm⟩
    · simp at h

theorem lt_ne {x : Nat} (hx : x < VBASE) (u : Nat) : x ≠ VBASE + u := by omega

theorem DS.patchOne_ok {c c' : DS} (hc : DInv c) {a b line u : Nat} (hab : EqN c.store a b)
    (h : c.patchOne a b line u = .ok c') : DInv c' ∧ SubO c.store c'.store := by
  unfold DS.patchOne at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact ⟨hc, SubO.refl _⟩
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact ⟨hc, SubO.refl _⟩
  next eh heh =>
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact ⟨hc, SubO.refl _⟩
  next hg =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false, not_or, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨-, hu, hbl⟩ := hg
  dsimp only at h
  split at h
  · simp at h
  next S hS =>
  simp only [Except.ok.injEq] at h; subst h
  obtain ⟨ts, hts, hok, rfl⟩ := setNode_eq hS
  -- the new version node
  have hlow := hc.low _ _ heh
  have hargs' : ∀ x ∈ (eh.args.map (repl a b)).toList, x < VBASE := by
    intro x hx
    simp only [Array.toList_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [repl]; split
    · exact hbl
    · exact hlow y hy
  have hall : All2 (EqN c.store) eh.args.toList (eh.args.map (repl a b)).toList := by
    simpa using repl_all2 hab eh.args.toList (args_defd hc.store heh)
  have e : EqT eh.term (.node eh.term.op eh.term.srt ts) := by
    have := all2_eqT (hc.store.args heh) (termsOf_all2 hts) hall
    rcases heq : eh.term with ⟨o, s, la⟩
    rw [heq] at this
    exact EqT.cong o s this
  let h0 := VBASE + u
  have hne : ∀ x, x < VBASE → x ≠ h0 := fun x hx => lt_ne hx u
  have hlowne : ∀ (n : Nat) (e' : Node), c.store[n]? = some e' → ∀ x ∈ e'.args.toList, x ≠ h0 :=
    fun n e' he x hx => hne x (hc.low n e' he x hx)
  have hsubO : SubO c.store (c.store.insert h0 ⟨.node eh.term.op eh.term.srt ts, eh.args.map (repl a b)⟩) := by
    intro n e' hn he'; rw [getElem?_ins_ne (hne n hn)]; exact he'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hsubO⟩
  · -- StoreOk
    intro n e' he'
    by_cases hn : n = h0
    · subst hn
      rw [HashMap.getElem?_insert_self] at he'
      simp only [Option.some.injEq] at he'; subst he'
      refine ⟨?_, ?_⟩
      · simp only [Term.wf, hok, Bool.true_and, wfList_iff]
        intro t ht
        obtain ⟨n', _, hn'⟩ := (termsOf_all2 hts).mem_right ht
        exact hc.store.wf hn'
      · rw [termsOf_ins_ne _ (fun x hx => hne x (hargs' x hx))]; exact hts
    · rw [getElem?_ins_ne hn] at he'
      exact ⟨(hc.store n e' he').1, by rw [termsOf_ins_ne _ (hlowne n e' he')]; exact (hc.store n e' he').2⟩
  · -- Low
    intro n e' he'
    by_cases hn : n = h0
    · subst hn
      rw [HashMap.getElem?_insert_self] at he'
      simp only [Option.some.injEq] at he'; subst he'
      exact hargs'
    · rw [getElem?_ins_ne hn] at he'; exact hc.low n e' he'
  · -- facts
    intro i f hf
    have hfl := hc.factsLow i f hf
    have hfo := hc.facts i f hf
    cases f with
    | eq x y => exact EqN.ins_ne (hne x hfl.1) (hne y hfl.2) hfo
    | weak x y X Y => exact WeakN2.ins_ne (hne x hfl.1) (hne y hfl.2) hfo
    | atom k args ints =>
      obtain ⟨ts', h1, h2⟩ := hfo
      exact ⟨ts', by rw [termsOf_ins_ne _ (fun x hx => hne x (hfl x hx))]; exact h1, h2⟩
  · exact hc.factsLow
  · -- view
    intro n k hk
    rw [HashMap.getElem?_insert] at hk
    split at hk
    · next he =>
      simp only [beq_iff_eq] at he; subst he
      simp only [Option.some.injEq] at hk; subst hk
      obtain ⟨tu, tr, htu, htr, e1⟩ := rd_eqN hc.view heh
      rw [term?_of heh] at htr; cases htr
      refine ⟨tu, _, ?_, ?_, e1.trans e⟩
      · rw [term?_ins_ne (hne _ hu)]; exact htu
      · simp [Store.term?]
    · next hnu =>
      obtain ⟨hnl, rfl⟩ := hc.vshape n k hk
      have : VBASE + n ≠ h0 := by simp only [beq_iff_eq] at hnu; omega
      exact EqN.ins_ne (hne n hnl) this (hc.view n _ hk)
  · -- vshape
    intro n k hk
    rw [HashMap.getElem?_insert] at hk
    split at hk
    · next he => simp only [beq_iff_eq] at he; subst he; simp only [Option.some.injEq] at hk; exact ⟨hu, hk.symm⟩
    · exact hc.vshape n k hk
  · -- memo
    intro n v hv
    rw [HashMap.getElem?_erase] at hv
    split at hv
    · simp at hv
    · next hn =>
      have hn' : n ≠ h0 := by simp only [beq_iff_eq] at hn; exact Ne.symm hn
      obtain ⟨t, ht, h1, h2⟩ := hc.memo n v hv
      exact ⟨t, by rw [term?_ins_ne hn']; exact ht, h1, h2⟩
  · -- fwd
    intro x bs hx y hy
    obtain ⟨hxl, hbs⟩ := hc.fwdLow x bs hx
    exact EqN.ins_ne (hne x hxl) (hne y (hbs y hy)) (hc.fwd x bs hx y hy)
  · exact hc.fwdLow
  · exact All2.imp_mem' hc.qs fun p hp X hw =>
      WeakN.ins_ne (hne _ (hc.qsLow p hp).1) (hne _ (hc.qsLow p hp).2) hw
  · exact hc.qsLow
  · intro w hw
    exact WeakN.ins_ne (hne _ (hc.weakLow w hw).1) (hne _ (hc.weakLow w hw).2) (hc.weak w hw)
  · exact hc.weakLow

theorem DS.patchList_ok {a b line : Nat} (ha : a < VBASE) (hb : b < VBASE) :
    ∀ {c c' : DS} (us : List Nat), DInv c → EqN c.store a b → c.patchList a b line us = .ok c' →
      DInv c' ∧ SubO c.store c'.store
  | c, c', [], hc, _, h => by simp only [DS.patchList, Except.ok.injEq] at h; subst h; exact ⟨hc, SubO.refl _⟩
  | c, c', u :: us, hc, hab, h => by
    simp only [DS.patchList] at h
    split at h
    · next c1 h1 =>
      obtain ⟨hc1, hs1⟩ := c.patchOne_ok hc hab h1
      obtain ⟨hc2, hs2⟩ := DS.patchList_ok ha hb us hc1 (hab.monoO hs1 ha hb) h
      exact ⟨hc2, hs1.trans hs2⟩
    · simp at h

theorem DS.patch_ok {c c' : DS} (hc : DInv c) {a b line : Nat} (ha : a < VBASE) (hb : b < VBASE)
    (hab : EqN c.store a b) (h : c.patch a b line = .ok c') : DInv c' ∧ SubO c.store c'.store := by
  unfold DS.patch at h
  split at h
  · next c1 h1 =>
    simp only [Except.ok.injEq] at h; subst h
    obtain ⟨hc1, hs⟩ := DS.patchList_ok ha hb _ hc hab h1
    exact ⟨{ hc1 with }, hs⟩
  · simp at h

theorem fwdLow_getD {fwd : Fwd} (hl : ∀ a bs, fwd[a]? = some bs → a < VBASE ∧ ∀ b ∈ bs, b < VBASE) {z b : Nat}
    (hb : b ∈ (fwd.getD z #[]).toList) : b < VBASE := by
  rw [HashMap.getD_eq_getD_getElem?] at hb
  cases h : fwd[z]? with
  | none => rw [h] at hb; simp at hb
  | some bs => rw [h] at hb; exact (hl z bs h).2 b (by simpa using hb)

theorem DS.addFwd_ok {c : DS} (hc : DInv c) {a b : Nat} (ha : a < VBASE) (hb : b < VBASE)
    (hab : EqN c.store a b) : DInv (c.addFwd a b) := by
  refine { hc with fwd := ?_, fwdLow := ?_ }
  rotate_left
  · intro x bs hx
    simp only [DS.addFwd] at hx
    rw [HashMap.getElem?_insert] at hx
    split at hx
    · next he =>
      simp only [beq_iff_eq] at he; subst he
      simp only [Option.some.injEq] at hx; subst hx
      refine ⟨ha, fun y hy => ?_⟩
      simp only [Array.mem_push] at hy
      rcases hy with hy | rfl
      · exact fwdLow_getD hc.fwdLow (by simpa using hy)
      · exact hb
    · exact hc.fwdLow x bs hx
  intro x bs hx y hy
  simp only [DS.addFwd] at hx
  rw [HashMap.getElem?_insert] at hx
  split at hx
  · next he =>
    simp only [beq_iff_eq] at he; subst he
    simp only [Option.some.injEq] at hx; subst hx
    simp only [Array.mem_push] at hy
    rcases hy with hy | rfl
    · exact fwd_getD hc.fwd (by simpa using hy)
    · exact hab
  · exact hc.fwd x bs hx y hy

theorem DS.kill_ok {c : DS} (hc : DInv c) (n line : Nat) : DInv (c.kill n line) := { hc with }

/-! ## Steps -/

theorem DS.dD_ok {c c' : DS} (hc : DInv c) {s : Step} (h : c.dD s = .ok c') : DInv c' ∧ SubO c.store c'.store := by
  unfold DS.dD at h
  split at h
  · simp at h
  next hg =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true',
    Bool.not_eq_eq_eq_not, Bool.not_true] at hg
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  next S hS =>
  simp only [Except.ok.injEq] at h; subst h
  obtain ⟨hS', hsub, ts, -, -, rfl, -⟩ := addNode_ok hc.store hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc.mono hsub
  refine ⟨{ hc with store := hS', low := ?_, facts := h1, view := h2, memo := h3, fwd := h4, qs := h5, weak := h6 },
    SubO.of_sub hsub⟩
  intro n e he
  rw [HashMap.getElem?_insert] at he
  split at he
  · simp only [Option.some.injEq] at he; subst he
    intro x hx
    have := hg
    simp_all
  · exact hc.low n e he

theorem DS.classE_ok {P : Procs} (hP : P.Sound) {c : DS} (hc : DInv c) {s : Step} {hs : Array Int}
    {memo0 : Memo} (hm0 : MemoOk c.store memo0) (hh : hintsOk c.facts hs = true)
    (hsides : ∃ ea eb, c.store[s.a]? = some ea ∧ c.store[s.b]? = some eb ∧ ea.term.srt = eb.term.srt)
    {r : Memo × String × Bool} (h : c.classE P s hs memo0 = .ok r) : EqN c.store s.a s.b ∧ MemoOk c.store r.1 := by
  have hh' := hintsOk_ok hh
  obtain ⟨ea, eb, ha, hb, hsrt⟩ := hsides
  unfold DS.classE at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp only [Except.ok.injEq] at h; subst h
      next hcur => exact ⟨c.sameCur_ok hc hcur, hm0⟩
    · simp at h
  · split at h
    · simp at h
    next cls hcls =>
    have hsd : ∃ ea eb, c.store[s.a]? = some ea ∧ c.store[s.b]? = some eb ∧ ea.term.srt = eb.term.srt :=
      ⟨ea, eb, ha, hb, hsrt⟩
    let inp : ClassIn := { store := c.store, facts := c.facts, view := c.view, a := s.a, b := s.b, rule := s.rule,
                           hints := hs.map Int.toNat, adv := s.adv }
    cases cls with
    | eval =>
      simp only at h
      split at h
      · next memo hr =>
        simp only [Except.ok.injEq] at h; subst h
        split at hr
        · simp at hr
        next memo1 va h1 =>
        split at hr
        · simp at hr
        next memo2 vb h2 =>
        split at hr
        · simp at hr
        next hne =>
        simp only [Except.ok.injEq] at hr; subst hr
        obtain ⟨hm1, hva⟩ := ev_ok hc.store hc.view _ _ _ _ _ hm0 h1
        obtain ⟨hm2, hvb⟩ := ev_ok hc.store hc.view _ _ _ _ _ hm1 h2
        have : va = vb := by simpa using hne
        subst this
        have e : EqT ea.term eb.term := fun I =>
          (val_rd hc.view (term?_of ha) hva I).trans (val_rd hc.view (term?_of hb) hvb I).symm
        exact ⟨⟨_, _, term?_of ha, term?_of hb, e⟩, hm2⟩
      · split at h
        · next hok =>
          simp only [Except.ok.injEq] at h; subst h
          exact ⟨hP.2.2.2.2.2.1 inp hc.store hc.facts hc.view hh' hsd hok, hm0⟩
        · simp at h
    | ac o =>
      simp only at h
      split at h
      · simp at h
      next hok =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hP.1 o inp hc.store hc.facts hc.view hh' hsd (by simpa using hok), hm0⟩
    | lin =>
      simp only at h
      split at h
      · simp at h
      next hok =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hP.2.1 inp hc.store hc.facts hc.view hh' hsd (by simpa using hok), hm0⟩
    | slice =>
      simp only at h
      split at h
      · simp at h
      next hok =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hP.2.2.1 inp hc.store hc.facts hc.view hh' hsd (by simpa using hok), hm0⟩
    | bool =>
      simp only at h
      split at h
      · simp at h
      next hok =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hP.2.2.2.1 inp hc.store hc.facts hc.view hh' hsd (by simpa using hok), hm0⟩
    | subst =>
      simp only at h
      split at h
      · simp at h
      next hok =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hP.2.2.2.2.2.2.1 inp hc.store hc.facts hc.view hh' hsd (by simpa using hok), hm0⟩
    | cmp =>
      simp only at h
      split at h
      · simp at h
      next hok =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hP.2.2.2.2.2.2.2.1 inp hc.store hc.facts hc.view hh' hsd (by simpa using hok), hm0⟩
    | array =>
      simp only at h
      split at h
      · simp at h
      next hok =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hP.2.2.2.2.2.2.2.2.1 inp hc.store hc.facts hc.view hh' hsd (by simpa [Option.isSome_iff_ne_none] using hok), hm0⟩

theorem DS.addEq_ok {c : DS} (hc : DInv c) {s : Step} {memo : Memo} {cname : String} {unch : Bool}
    (hab : EqN c.store s.a s.b) (hl : s.a < VBASE ∧ s.b < VBASE) (hm : MemoOk c.store memo) :
    DInv (c.addEq s memo cname unch) :=
  { hc with facts := hc.facts.push hab, factsLow := FactsOk.push_low hc.factsLow hl, memo := hm }

theorem DS.cycleCheck_ok {c : DS} (hc : DInv c) (a b : Nat) : DInv (c.cycleCheck a b).2 := by
  unfold DS.cycleCheck DS.reaches
  split
  · split
    · exact hc
    · exact { hc with }
  · exact hc

theorem DS.cycleCheck_store (c : DS) (a b : Nat) : (c.cycleCheck a b).2.store = c.store := by
  unfold DS.cycleCheck DS.reaches
  split
  · split <;> rfl
  · rfl

theorem DS.dE_ok {P : Procs} (hP : P.Sound) {c c' : DS} (hc : DInv c) {s : Step} (h : c.dE P s = .ok c') :
    DInv c' ∧ SubO c.store c'.store := by
  unfold DS.dE at h
  split at h
  · simp at h
  split at h
  · simp at h
  · simp at h
  split at h
  · simp at h
  next hlow =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hlow
  split at h
  · simp at h
  split at h
  · simp at h
  next hs hmap =>
  split at h
  · simp at h
  next hhints =>
  split at h
  · next ea eb ha hb =>
    split at h
    · simp at h
    next hsrt =>
    dsimp only at h
    split at h
    · simp at h
    next r hr =>
    have hsd : ∃ ea eb, c.store[s.a]? = some ea ∧ c.store[s.b]? = some eb ∧ ea.term.srt = eb.term.srt :=
      ⟨ea, eb, ha, hb, by simpa using hsrt⟩
    have hc0 : DInv { c with memo := {} } := { hc with memo := MemoOk.empty _ }
    obtain ⟨hab, hm⟩ := DS.classE_ok hP hc0 hc.memo (by simpa using hhints) hsd hr
    split at h
    · simp at h
    split at h
    · simp at h
    next c2 h2 =>
    simp only [Except.ok.injEq] at h; subst h
    have hc1 := DS.cycleCheck_ok (DS.addEq_ok (c := { c with memo := {} }) (cname := r.2.1) (unch := r.2.2)
      hc0 hab ⟨hlow.1, hlow.2⟩ hm) s.a s.b
    have hab1 : EqN ((({ c with memo := {} }.addEq s r.1 r.2.1 r.2.2).cycleCheck s.a s.b).2.store) s.a s.b := by
      rw [DS.cycleCheck_store]; exact hab
    obtain ⟨hc2, hs2⟩ := DS.patch_ok hc1 hlow.1 hlow.2 hab1 h2
    rw [DS.cycleCheck_store] at hs2
    exact ⟨DS.addFwd_ok hc2 hlow.1 hlow.2 (hab.monoO hs2 hlow.1 hlow.2), hs2⟩
  · simp at h

theorem DS.dF_ok {P : Procs} (hP : P.Sound) {c c' : DS} (hc : DInv c) {s : Step} (h : c.dF P s = .ok c') :
    DInv c' ∧ SubO c.store c'.store := by
  unfold DS.dF at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  next hlow =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Array.all_eq_true', decide_eq_true_eq] at hlow
  split at h
  · simp at h
  split at h
  · simp at h
  next hs hmap =>
  split at h
  · simp at h
  next hhints =>
  split at h
  · simp at h
  dsimp only at h
  split at h
  · simp at h
  next k hk =>
  split at h
  · simp at h
  next hshape =>
  split at h
  · simp at h
  next hbv =>
  split at h
  · simp at h
  next hok =>
  simp only [Except.ok.injEq] at h; subst h
  have hat := hP.2.2.2.2.1 ⟨c.store, c.facts, c.view, k, s.args, s.ints, s.rule, hs.map Int.toNat⟩ hc.store hc.facts
    hc.view (hintsOk_ok (by simpa using hhints)) (by simpa using hshape) (by simpa using hbv) (by simpa using hok)
  have hfl : FactLow (.atom k s.args s.ints) := fun x hx => by
    have := hlow
    simp_all
  exact ⟨{ hc with facts := hc.facts.push (f := .atom k s.args s.ints) hat,
                   factsLow := FactsOk.push_low hc.factsLow hfl }, SubO.refl _⟩

theorem DS.dX_ok {c c' : DS} (hc : DInv c) {s : Step} (h : c.dX s = .ok c') : DInv c' ∧ SubO c.store c'.store := by
  unfold DS.dX at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    next hlow =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hlow
    split at h
    · simp at h
    next hcur =>
    have hnv := c.sameCur_ok hc (by simpa using hcur)
    split at h
    · simp at h
    next c2 h2 =>
    simp only [Except.ok.injEq] at h; subst h
    obtain ⟨hc2, hs2⟩ := DS.patch_ok (c := c.countMerge s.id _) { hc with } hlow.1 hlow.2 hnv h2
    exact ⟨DS.kill_ok (DS.addFwd_ok hc2 hlow.1 hlow.2 (hnv.monoO hs2 hlow.1 hlow.2)) _ _, hs2⟩
  · split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨DS.kill_ok (c := c.countX) { hc with } _ _, SubO.refl _⟩

theorem DS.qPath_ok {c : DS} (hc : DInv c) :
    ∀ (k x y : Nat) (X : List Sym), DefN c.store x → c.qPath k x y = some X → WeakN c.store x y X := by
  intro k
  induction k with
  | zero => intro x y X _ h; simp [DS.qPath] at h
  | succ k ih =>
    intro x y X hx h
    obtain ⟨t, ht⟩ := hx
    simp only [DS.qPath] at h
    split at h
    · next hxy =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.or_eq_true, beq_iff_eq] at hxy
      rcases hxy with rfl | hy
      · exact WeakN.ofEq (EqN.refl ht)
      · exact WeakN.ofEq (reachSet_ok hc.fwd _ [x] {} (by simpa using EqN.refl ht) (by simp) y hy)
    · split at h
      · next a b X' hf =>
        have hm := List.mem_of_find?_eq_some hf
        have hR := List.find?_some hf
        simp only at hR
        have hxa : EqN c.store x a := reachSet_ok hc.fwd _ [x] {} (by simpa using EqN.refl ht) (by simp) a hR
        have hab := hc.weak _ hm
        cases hr : c.qPath k b y with
        | none => rw [hr] at h; simp at h
        | some Y =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hb : DefN c.store b := by obtain ⟨_, tb, _, htb, _⟩ := hab; exact ⟨tb, htb⟩
          simpa using (WeakN.ofEq hxa).trans (hab.trans (ih b y Y hb hr))
      · simp at h

theorem DS.qPaths_ok {c : DS} (hc : DInv c) :
    ∀ (xs ys : List Nat) (Xs : List (List Sym)), (∀ x ∈ xs, DefN c.store x) → c.qPaths xs ys = some Xs →
      All2 (fun p X => WeakN c.store p.1 p.2 X) (xs.zip ys) Xs
  | [], [], _, _, h => by simp only [DS.qPaths, Option.some.injEq] at h; subst h; exact .nil
  | x :: xs, y :: ys, Xs, hx, h => by
    simp only [DS.qPaths] at h
    split at h
    · next X Xr h1 h2 =>
      simp only [Option.some.injEq] at h; subst h
      exact .cons (DS.qPath_ok hc _ x y X (hx x (by simp)) h1)
        (DS.qPaths_ok hc xs ys Xr (fun z hz => hx z (by simp [hz])) h2)
    · simp at h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [DS.qPaths] at h

theorem DS.dQ_ok {c c' : DS} (hc : DInv c) {s : Step} (h : c.dQ s = .ok c') : DInv c' ∧ SubO c.store c'.store := by
  unfold DS.dQ at h
  split at h
  · simp at h
  split at h
  · simp at h
  next hdef =>
  split at h
  · simp at h
  next hout =>
  split at h
  · simp at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  next qx hq =>
  split at h
  · simp at h
  simp only [Except.ok.injEq] at h; subst h
  have hdef2 : (s.ins.toList.all fun x => x < VBASE && (c.store.term? x).isSome) = true := by
    simpa only [Bool.not_eq_true', Bool.not_eq_false] using hdef
  have hdef' : ∀ x ∈ s.ins.toList, DefN c.store x ∧ x < VBASE := by
    intro x hx
    have := List.all_eq_true.mp hdef2 x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨defined_of_term this.2, this.1⟩
  have hout' : ∀ y ∈ s.outs.toList, y < VBASE := by
    have := hout
    simp only [Bool.not_eq_true', Bool.not_eq_false, Array.all_eq_true', decide_eq_true_eq] at this
    intro y hy; exact this y (by simpa using hy)
  have hall := c.qPaths_ok hc _ _ _ (fun x hx => (hdef' x hx).1) hq
  refine ⟨{ hc with qs := hall, qsLow := ?_ }, SubO.refl _⟩
  intro p hp
  exact ⟨(hdef' _ (List.of_mem_zip hp).1).2, hout' _ (List.of_mem_zip hp).2⟩

theorem DS.dW_ok {c c' : DS} (hc : DInv c) {s : Step} (h : c.dW s = .ok c') : DInv c' ∧ SubO c.store c'.store := by
  unfold DS.dW at h
  split at h
  · simp at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  next hlow =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hlow
  split at h
  · next ea eb hea heb =>
    split at h
    · simp at h
    split at h
    · simp at h
    next syms hd =>
    split at h
    · simp at h
    simp only [Except.ok.injEq] at h; subst h
    have hlow' : s.a < VBASE ∧ s.b < VBASE := by
      by_cases h1 : s.a < VBASE <;> by_cases h2 : s.b < VBASE <;> simp_all
    have hw := drop_sound _ _ _ _ _ _ _ _ hc.store hc.view hea heb hd
    refine ⟨{ hc with weak := ?_, weakLow := ?_ }, SubO.refl _⟩
    · intro w hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact hw
      · exact hc.weak w hw'
    · intro w hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact hlow'
      · exact hc.weakLow w hw'
  · simp at h

theorem dstep_ok {P : Procs} (hP : P.Sound) {c c' : DS} (hc : DInv c) {s : Step} (h : dstep P c s = .ok c') :
    DInv c' ∧ SubO c.store c'.store := by
  unfold dstep at h
  split at h
  · simp at h
  split at h
  · exact c.dD_ok hc h
  · exact c.dE_ok hP hc h
  · exact c.dF_ok hP hc h
  · exact c.dX_ok hc h
  · exact c.dQ_ok hc h
  · exact c.dW_ok hc h
  · simp at h

theorem dsteps_ok {P : Procs} (hP : P.Sound) :
    ∀ {c c' : DS} {l : List Step}, DInv c → dsteps P c l = .ok c' → DInv c' ∧ SubO c.store c'.store
  | c, c', [], hc, h => by simp only [dsteps, Except.ok.injEq] at h; subst h; exact ⟨hc, SubO.refl _⟩
  | c, c', s :: l, hc, h => by
    simp only [dsteps] at h
    split at h
    · next c1 h1 =>
      obtain ⟨hc1, hs1⟩ := dstep_ok hP hc h1
      obtain ⟨hc2, hs2⟩ := dsteps_ok hP hc1 h
      exact ⟨hc2, hs1.trans hs2⟩
    · simp at h

/-! ## The binding through the current structure -/

/-- Node n of S and node f of F have equal terms. -/
def EqF (S F : Store) (n f : Nat) : Prop := ∃ t u, S.term? n = some t ∧ F.term? f = some u ∧ EqT t u

def MemoV (S F : Store) (memo : PairSet) : Prop := ∀ p : Nat × Nat, memo.contains p = true → EqF S F p.1 p.2

theorem MemoV.empty (S F : Store) : MemoV S F ({} : PairSet) := by
  intro p h; simp at h

def TeqVClaim (S : Store) (V : View) (F : Store) (fuel : Nat) : Prop :=
  ∀ (memo memo' : PairSet) (n f : Nat), MemoV S F memo → teqV S V F fuel memo n f = some memo' →
    MemoV S F memo' ∧ EqF S F n f

theorem teqVList_ok {S : Store} {V : View} {F : Store} {fuel : Nat} (ht : TeqVClaim S V F fuel) :
    ∀ (xs ys : List Nat) (memo memo' : PairSet), MemoV S F memo → teqVList S V F fuel memo xs ys = some memo' →
      MemoV S F memo' ∧ All2 (EqF S F) xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys memo memo' hm h
    match ys with
    | [] => simp only [teqVList, Option.some.injEq] at h; subst h; exact ⟨hm, .nil⟩
    | _ :: _ => simp [teqVList] at h
  | cons x xs ih =>
    intro ys memo memo' hm h
    match ys with
    | [] => simp [teqVList] at h
    | y :: ys =>
      simp only [teqVList] at h
      split at h
      · next memo1 h1 =>
        obtain ⟨hm1, hxy⟩ := ht _ _ _ _ hm h1
        obtain ⟨hm2, hrest⟩ := ih ys _ _ hm1 h
        exact ⟨hm2, .cons hxy hrest⟩
      · simp at h

theorem all2_eqF {S F : Store} {xs ys : List Nat} {la lb : List Term}
    (h1 : All2 (fun a t => S.term? a = some t) xs la) (h2 : All2 (fun a t => F.term? a = some t) ys lb)
    (h : All2 (EqF S F) xs ys) : All2 EqT la lb := by
  induction h generalizing la lb with
  | nil => cases h1; cases h2; exact .nil
  | cons hab _ ih =>
    cases h1 with
    | cons ha t1 => cases h2 with
      | cons hb t2 =>
        obtain ⟨t, u, hs, hf, e⟩ := hab
        rw [ha] at hs; rw [hb] at hf; cases hs; cases hf
        exact .cons e (ih t1 t2)

theorem teqV_ok {S : Store} {V : View} {F : Store} (hS : StoreOk S) (hV : ViewOk S V) (hF : StoreOk F) :
    ∀ fuel, TeqVClaim S V F fuel := by
  intro fuel
  induction fuel with
  | zero => intro memo memo' n f hm h; unfold teqV at h; simp at h
  | succ fuel ih =>
    intro memo memo' n f hm h
    unfold teqV at h
    split at h
    · next hc => simp at h; subst h; exact ⟨hm, hm (n, f) hc⟩
    · split at h
      · next en ef hn hf =>
        split at h
        · next hh =>
          split at h
          · next memo1 h1 =>
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨hm1, hargs⟩ := teqVList_ok ih _ _ _ _ hm h1
            have e : EqT en.term ef.term := by
              have hl := all2_eqF (hS.args hn) (hF.args hf) hargs
              simp only [Bool.and_eq_true, beq_iff_eq] at hh
              rcases hta : en.term with ⟨o, s, la⟩
              rcases htb : ef.term with ⟨o', s', lb⟩
              rw [hta, htb] at hh; rw [hta, htb] at hl
              simp only [Term.op, Term.srt, Term.args] at hh hl
              rw [← hh.1, ← hh.2]
              exact EqT.cong o s hl
            obtain ⟨tn, tr, htn, htr, e1⟩ := rd_eqN hV hn
            rw [term?_of hn] at htr; cases htr
            have hnf : EqF S F n f := ⟨tn, ef.term, htn, term?_of hf, e1.trans e⟩
            refine ⟨?_, hnf⟩
            intro p hp
            rw [HashSet.contains_insert] at hp
            simp only [Bool.or_eq_true, beq_iff_eq] at hp
            rcases hp with rfl | hp
            · exact hnf
            · exact hm1 p hp
          · simp at h
        · simp at h
      · simp at h

/-! ## The theorem -/

theorem DInv.ofStore {c : DS} (hS : StoreOk c.store) (hl : Low c.store) (hf : c.facts = #[]) (hv : c.view = {})
    (hm : c.memo = {}) (hw : c.fwd = {}) (hq : c.qs = []) (hqx : c.qx = []) (hwk : c.weak = []) : DInv c where
  store := hS
  low := hl
  facts := by rw [hf]; exact FactsOk.empty _
  factsLow := by rw [hf]; intro i f h; simp at h
  view := by rw [hv]; exact ViewOk.empty _
  vshape := by rw [hv]; intro u h hu; simp at hu
  memo := by rw [hm]; exact MemoOk.empty _
  fwd := by rw [hw]; intro a bs h; simp at h
  fwdLow := by rw [hw]; intro a bs h; simp at h
  qs := by rw [hq, hqx]; exact .nil
  qsLow := by rw [hq]; simp
  weak := by rw [hwk]; simp
  weakLow := by rw [hwk]; simp

theorem Low.empty : Low ({} : Store) := by intro n e h; simp at h

theorem loadSteps_low : ∀ {S S' : Store} {l : List Step}, Low S →
    (∀ x ∈ l, x.id < VBASE ∧ ∀ a ∈ x.args.toList, a < VBASE) → loadSteps S l = .ok S' → Low S'
  | S, S', [], hl, _, h => by simp only [loadSteps, Except.ok.injEq] at h; subst h; exact hl
  | S, S', st :: l, hl, hs, h => by
    simp only [loadSteps] at h
    split at h
    · next S1 h1 =>
      obtain ⟨o, sr, -, -, -, ts, -, rfl⟩ := addStep_eq h1
      refine loadSteps_low ?_ (fun x hx => hs x (by simp [hx])) h
      intro n e he
      rw [HashMap.getElem?_insert] at he
      split at he
      · simp only [Option.some.injEq] at he; subst he; exact (hs st (by simp)).2
      · exact hl n e he
    · simp at h

theorem dinit_ok {F : Terms.Files} {inName outName : String} {byRef cycle : Bool} {c : DS}
    (h : dinit F inName outName byRef cycle = .ok c) :
    DInv c ∧ (byRef = true → loadSteps {} F.inSteps.toList = .ok c.store) := by
  unfold dinit at h
  dsimp only at h
  split at h
  · simp at h
  next c0 tr h0 =>
  split at h
  · simp at h
  simp only [Except.ok.injEq] at h; subst h
  split at h0
  · split at h0
    · simp at h0
    next hg =>
    split at h0
    · next S st hS _ =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, -⟩ := h0
      obtain ⟨hSok, -⟩ := loadSteps_ok StoreOk.empty hS
      have hg' : ∀ x ∈ F.inSteps.toList, x.id < VBASE ∧ ∀ a ∈ x.args.toList, a < VBASE := by
        intro x hx
        have := List.all_eq_true.mp (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hg) x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at this
        exact ⟨this.1, fun a ha => this.2 a (by simpa using ha)⟩
      exact ⟨DInv.ofStore hSok (loadSteps_low Low.empty hg' hS) rfl rfl rfl rfl rfl rfl rfl, fun _ => hS⟩
    · simp at h0
    · simp at h0
  · next hb =>
    split at h0
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, -⟩ := h0
      exact ⟨DInv.ofStore StoreOk.empty Low.empty rfl rfl rfl rfl rfl rfl rfl, fun hb' => absurd hb' hb⟩
    · simp at h0

theorem All2.imp_mem {α β : Type} {R R' : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l')
    (f : ∀ a ∈ l, ∀ b, R a b → R' a b) : All2 R' l l' := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (f _ (by simp) _ hab) (ih fun a ha b hr => f a (by simp [ha]) b hr)

theorem all2_chain {S : Store} {qin qout : List Nat} {tin tout : List Term}
    (hi : All2 (fun x t => S.term? x = some t) qin tin) (hq : All2 (EqN S) qin qout)
    (ho : All2 (fun y u => ∃ t, S.term? y = some t ∧ EqT t u) qout tout) : All2 EqT tin tout := by
  induction hq generalizing tin tout with
  | nil => cases hi; cases ho; exact .nil
  | cons hab _ ih =>
    cases hi with
    | cons h1 t1 => cases ho with
      | cons h2 t2 =>
        obtain ⟨ta, tb, ha, hb, e⟩ := hab
        obtain ⟨t, ht, e2⟩ := h2
        rw [h1] at ha; cases ha
        rw [hb] at ht; cases ht
        exact .cons (e.trans e2) (ih t1 t2)

/-- Soundness of the direct checker. If `checkD` accepts an arena log (its
steps, whatever reader produced them) against the term files `F`, and the
class procedures `P` are sound, then the files' terms (`Sem.ofFile`) are
well-sorted and the input file is equivalent to the output file under
every interpretation up to the hidden atoms `r.hidden` (`ClaimUpTo`:
output <=> exists hidden . input; `Claim` when none is hidden,
`checkD_sound_claim`): the claim of `check_sound`, without an elaborated
log. -/
theorem checkD_sound (P : Procs) (hP : P.Sound) (F : Terms.Files) (inName outName : String) (byRef : Bool)
    (log : List Step) (cycle : Bool) (r : DResult) (h : checkD P F inName outName byRef log cycle = .ok r)
    (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo tin tout r.hidden := by
  unfold checkD at h
  simp only [hin, hout, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  next FI hFI =>
  split at h
  · simp at h
  next FO hFO =>
  obtain ⟨hFIok, -⟩ := loadSteps_ok StoreOk.empty hFI
  obtain ⟨hFOok, -⟩ := loadSteps_ok StoreOk.empty hFO
  have hrin := ofFile_rel _ _ _ _ hin hFI
  have hrout := ofFile_rel _ _ _ _ hout hFO
  simp only [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp at h
  next hbin =>
  split at h
  · simp at h
  next hbout =>
  have hwin := file_wf hFIok hrin (by simpa using hbin)
  have hwout := file_wf hFOok hrout (by simpa using hbout)
  refine ⟨hwin, hwout, ?_⟩
  split at h
  · simp at h
  next c0 hc0 =>
  obtain ⟨hinv0, hbr0⟩ := dinit_ok hc0
  split at h
  · simp at h
  next c hc =>
  obtain ⟨hinv, hsub⟩ := dsteps_ok hP hinv0 hc
  split at h
  · simp at h
  have hbo : ¬ ((teqVList c.store c.view FO (FO.size + 1) ∅ (c.qs.map (·.2)) F.outRoots.toList).isNone = true) →
      All2 (fun y u => ∃ t, c.store.term? y = some t ∧ EqT t u) (c.qs.map (·.2)) tout := by
    intro hb
    obtain ⟨m, hm⟩ := some_of_not_none hb
    obtain ⟨-, hall⟩ := teqVList_ok (teqV_ok hinv.store hinv.view hFOok _) _ _ _ _ (MemoV.empty _ _) hm
    exact All2.trans (fun _ _ _ (h1 : EqF c.store FO _ _) (h2 : FO.term? _ = some _) => by
      obtain ⟨t, u, ht, hu, e⟩ := h1; rw [hu] at h2; cases h2; exact ⟨t, ht, e⟩) hall hrout
  have hfin : All2 (fun x t => c.store.term? x = some t) (c.qs.map (·.1)) tin →
      ¬ ((teqVList c.store c.view FO (FO.size + 1) ∅ (c.qs.map (·.2)) F.outRoots.toList).isNone = true) →
      ¬ ((!hiddenOk c.store c.view c.qs c.qx) = true) →
      ClaimUpTo tin tout c.qx.flatten := by
    intro hi ho hh
    obtain ⟨O, hx, hr, hof⟩ := hiddenOk_ok hinv.store hinv.view (by simpa using hh)
    -- the output roots' current structure is independent of the hidden
    -- atoms (`hiddenOk`): load-bearing for the claim
    have houtI : ∀ u ∈ tout, Indep (· ∈ c.qx.flatten) u := by
      intro u hu
      obtain ⟨y, hy, t, ht, e⟩ := (hbo ho).mem_right hu
      exact Indep.ofEqT e.symm (hof y hy t ht)
    exact claimUpTo_of_claimW (roots_claim O 0 c.qs c.qx tin tout c.qx.flatten (fun _ h => h) hi
      hinv.qs hx hr (hbo ho) houtI) houtI
  split at h
  · next hbr =>
    subst hbr
    split at h
    · simp at h
    next hids =>
    have hids' : c.qs.map (·.1) = F.inRoots.toList := by simpa using hids
    split at h
    · simp at h
    next ho =>
    split at h
    · simp at h
    next hh =>
    simp only [Except.ok.injEq] at h; subst h
    refine hfin ?_ ho hh
    have hlowin : ∀ x ∈ c.qs.map (·.1), x < VBASE := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hinv.qsLow p hp).1
    rw [hids'] at hlowin ⊢
    have he : FI = c0.store := by
      have := hbr0 rfl; rw [hFI] at this; cases this; rfl
    subst he
    exact All2.imp_mem hrin fun x hx _ h => hsub.term? (hlowin x hx) h
  · split at h
    · simp at h
    next hi =>
    split at h
    · simp at h
    next ho =>
    split at h
    · simp at h
    next hh =>
    simp only [Except.ok.injEq] at h; subst h
    refine hfin ?_ ho hh
    obtain ⟨m, hm⟩ := some_of_not_none hi
    obtain ⟨-, hall⟩ := teqList_ok (teq_ok hinv.store hFIok _) _ _ _ _ (MemoT.empty _ _) hm
    exact All2.trans (fun _ _ _ (h1 : SameT c.store FI _ _) (h2 : FI.term? _ = some _) => by
      obtain ⟨t, ht1, ht2⟩ := h1; rw [ht2] at h2; cases h2; exact ht1) hall hrin

/-- The direct path of `sea-arena-vcheck --arena` (the class procedures and
the fallback, any SAT oracle): no hypothesis. -/
theorem checkD_sound_vcheckWith (sat : String → SatOracle) (cfg : FbCfg) (F : Terms.Files)
    (inName outName : String) (byRef : Bool) (log : List Step) (cycle : Bool) (r : DResult)
    (h : checkD (Procs.vcheckWith sat cfg) F inName outName byRef log cycle = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo tin tout r.hidden :=
  checkD_sound _ (Procs.vcheckWith_sound sat cfg) F inName outName byRef log cycle r h tin tout hin hout

/-- With no hidden atom (no `w` step at q) the claim is equivalence. -/
theorem checkD_sound_claim (P : Procs) (hP : P.Sound) (F : Terms.Files) (inName outName : String) (byRef : Bool)
    (log : List Step) (cycle : Bool) (r : DResult) (h : checkD P F inName outName byRef log cycle = .ok r)
    (hh : r.hidden = []) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ Claim tin tout := by
  obtain ⟨h1, h2, h3⟩ := checkD_sound P hP F inName outName byRef log cycle r h tin tout hin hout
  rw [hh] at h3
  exact ⟨h1, h2, claim_of_claimUpTo h3⟩

end ArenaReplay.V
