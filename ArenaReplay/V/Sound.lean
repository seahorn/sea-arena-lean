-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ArenaReplay.V.Check
import ArenaReplay.V.Basic
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## The store -/

/-- S' extends S: every node of S is a node of S', unchanged. -/
abbrev Sub (S S' : Store) : Prop := ∀ (n : Nat) (e : Node), S[n]? = some e → S'[n]? = some e

theorem Sub.refl (S : Store) : Sub S S := fun _ _ h => h
theorem Sub.trans {S S' S'' : Store} (h : Sub S S') (h' : Sub S' S'') : Sub S S'' :=
  fun n e hn => h' n e (h n e hn)

theorem Sub.insert {S : Store} {id : Nat} (e : Node) (h : S[id]? = none) : Sub S (S.insert id e) := by
  intro n x hn
  rw [HashMap.getElem?_insert]
  split
  · next heq => simp at heq; subst heq; simp [h] at hn
  · exact hn

theorem Sub.term? {S S' : Store} (h : Sub S S') {n : Nat} {t : Term} (hn : S.term? n = some t) :
    S'.term? n = some t := by
  simp only [Store.term?, Option.map_eq_some_iff] at hn ⊢
  obtain ⟨e, he, rfl⟩ := hn
  exact ⟨e, h n e he, rfl⟩

theorem termsOf_all2 {S : Store} {l : List Nat} {ts : List Term} (h : termsOf S l = some ts) :
    All2 (fun n t => S.term? n = some t) l ts := by
  induction l generalizing ts with
  | nil => simp [termsOf] at h; subst h; exact .nil
  | cons n l ih =>
    simp only [termsOf] at h
    split at h
    · next e he =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨us, hus, rfl⟩ := h
      exact .cons (by simp [Store.term?, he]) (ih hus)
    · simp at h

theorem All2.mem_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, by simp [ha], h⟩

theorem All2.mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l')
    {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha; exact ⟨b, by simp [hb], h⟩

theorem termsOf_of_all2 {S : Store} {l : List Nat} {ts : List Term}
    (h : All2 (fun n t => S.term? n = some t) l ts) : termsOf S l = some ts := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [Store.term?, Option.map_eq_some_iff] at hab
    obtain ⟨e, he, rfl⟩ := hab
    simp [termsOf, he, ih]

theorem Sub.termsOf {S S' : Store} (h : Sub S S') {l : List Nat} {ts : List Term}
    (hl : termsOf S l = some ts) : termsOf S' l = some ts :=
  termsOf_of_all2 ((termsOf_all2 hl).imp fun _ _ hn => h.term? hn)

theorem wfList_iff (l : List Term) : Term.wf.wfList l = true ↔ ∀ t ∈ l, t.wf = true := by
  induction l with
  | nil => simp [Term.wf.wfList]
  | cons a l ih => simp [Term.wf.wfList, ih]

/-- A node of the store: its term is well-sorted and its arguments' terms
are the terms of its argument ids. -/
def NodeOk (S : Store) (e : Node) : Prop :=
  e.term.wf = true ∧ termsOf S e.args.toList = some e.term.args

abbrev StoreOk (S : Store) : Prop := ∀ (n : Nat) (e : Node), S[n]? = some e → NodeOk S e

theorem NodeOk.mono {S S' : Store} (h : Sub S S') {e : Node} (he : NodeOk S e) : NodeOk S' e :=
  ⟨he.1, h.termsOf he.2⟩

theorem StoreOk.empty : StoreOk ({} : Store) := by
  intro n e h; simp at h

theorem StoreOk.wf {S : Store} (hS : StoreOk S) {n : Nat} {t : Term} (h : S.term? n = some t) : t.wf = true := by
  simp only [Store.term?, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact (hS n e he).1

theorem StoreOk.args {S : Store} (hS : StoreOk S) {n : Nat} {e : Node} (h : S[n]? = some e) :
    All2 (fun a t => S.term? a = some t) e.args.toList e.term.args :=
  termsOf_all2 (hS n e h).2

/-- addNode keeps the store well-formed and extends it. -/
theorem addNode_ok {S S' : Store} {id : Nat} {o : Op} {s : Srt} {args : Array Nat} {line : Nat}
    (hS : StoreOk S) (h : addNode S id o s args line = .ok S') :
    StoreOk S' ∧ Sub S S' ∧ ∃ ts, termsOf S args.toList = some ts ∧ opOk o s (ts.map Term.srt) = true ∧
      S' = S.insert id ⟨.node o s ts, args⟩ ∧ S[id]? = none := by
  unfold addNode at h
  split at h
  · simp at h
  · next hfresh =>
    have hnone : S[id]? = none := by
      exact HashMap.getElem?_eq_none_of_contains_eq_false (by simpa using hfresh)
    split at h
    · simp at h
    · next ts hts =>
      split at h
      · next hok =>
        simp only [Except.ok.injEq] at h
        subst h
        have hsub := Sub.insert (S := S) ⟨.node o s ts, args⟩ hnone
        refine ⟨?_, hsub, ts, hts, hok, rfl, hnone⟩
        intro n e hn
        rw [HashMap.getElem?_insert] at hn
        split at hn
        · simp only [Option.some.injEq] at hn
          subst hn
          refine ⟨?_, hsub.termsOf hts⟩
          simp only [Term.wf, hok, Bool.true_and, wfList_iff]
          intro t ht
          obtain ⟨n', _, hn'⟩ := (termsOf_all2 hts).mem_right ht
          exact hS.wf hn'
        · exact (hS n e hn).mono hsub
      · simp at h

theorem loadSteps_ok {S S' : Store} {l : List Step} (hS : StoreOk S) (h : loadSteps S l = .ok S') :
    StoreOk S' ∧ Sub S S' := by
  induction l generalizing S with
  | nil => simp [loadSteps] at h; subst h; exact ⟨hS, Sub.refl _⟩
  | cons st l ih =>
    simp only [loadSteps] at h
    split at h
    · next S1 h1 =>
      have h1' : ∃ line, ∃ o s, addNode S st.id o s st.args line = .ok S1 := by
        unfold addStep at h1
        split at h1
        · exact ⟨_, _, _, h1⟩
        · simp at h1
        · simp at h1
      obtain ⟨_, _, _, h1'⟩ := h1'
      obtain ⟨hS1, hsub, -⟩ := addNode_ok hS h1'
      obtain ⟨hS', hsub'⟩ := ih hS1 h
      exact ⟨hS', hsub.trans hsub'⟩
    · simp at h

/-! ## The trusted conversion `Sem.ofFile` and the checker's loading

Both read a term file's node lines in order; when both succeed, the
term of every root is the same. -/

theorem addNode_eq {S S' : Store} {id : Nat} {o : Op} {s : Srt} {args : Array Nat} {line : Nat}
    (h : addNode S id o s args line = .ok S') :
    S[id]? = none ∧ ∃ ts, termsOf S args.toList = some ts ∧ S' = S.insert id ⟨.node o s ts, args⟩ := by
  unfold addNode at h
  split at h
  · simp at h
  · next hfresh =>
    refine ⟨HashMap.getElem?_eq_none_of_contains_eq_false (by simpa using hfresh), ?_⟩
    split at h
    · simp at h
    · next ts hts =>
      split at h
      · simp only [Except.ok.injEq] at h; exact ⟨ts, hts, h.symm⟩
      · simp at h

theorem addStep_eq {S S' : Store} {st : Step} (h : addStep S st = .ok S') :
    ∃ o s, opOfStep? st = some o ∧ Srt.ofWord? st.sort = some s ∧ S[st.id]? = none ∧
      ∃ ts, termsOf S st.args.toList = some ts ∧ S' = S.insert st.id ⟨.node o s ts, st.args⟩ := by
  unfold addStep at h
  split at h
  · next o s ho hs => exact ⟨o, s, ho, hs, addNode_eq h⟩
  · simp at h
  · simp at h

/-- The argument loop of `ofFile`: pushes the terms of the ids. -/
theorem forIn_push (env : HashMap Nat Term) (S : Store) (henv : ∀ k, env[k]? = S.term? k)
    (g : Nat → Array Term → Except String (ForInStep (Array Term)))
    (hg : ∀ a acc r, g a acc = .ok r → ∃ t, env.get? a = some t ∧ r = .yield (acc.push t))
    (l : List Nat) (acc res : Array Term) (ts : List Term)
    (h : forIn l acc g = .ok res) (hts : termsOf S l = some ts) : res.toList = acc.toList ++ ts := by
  induction l generalizing acc ts with
  | nil =>
    simp [termsOf] at hts; subst hts
    rw [List.forIn_nil] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | cons a l ih =>
    simp only [termsOf] at hts
    split at hts
    · next e he =>
      simp only [Option.map_eq_some_iff] at hts
      obtain ⟨us, hus, rfl⟩ := hts
      rw [List.forIn_cons] at h
      simp only [bind, Except.bind] at h
      split at h
      · simp at h
      · next r hr =>
        obtain ⟨t, ht, rfl⟩ := hg a acc r hr
        have : t = e.term := by
          rw [HashMap.get?_eq_getElem?, henv] at ht; simpa [Store.term?, he] using ht.symm
        subst this
        have := ih (acc.push e.term) us h hus
        simp [this]
    · simp at hts

/-- The roots loop of `ofFile`. -/
theorem forIn_roots (env : HashMap Nat Term)
    (g : Nat → Array Term → Except String (ForInStep (Array Term)))
    (hg : ∀ a acc r, g a acc = .ok r → ∃ t, env.get? a = some t ∧ r = .yield (acc.push t))
    (l : List Nat) (acc res : Array Term)
    (h : forIn l acc g = .ok res) :
    ∃ ts, res.toList = acc.toList ++ ts ∧ All2 (fun r t => env[r]? = some t) l ts := by
  induction l generalizing acc with
  | nil =>
    rw [List.forIn_nil] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[], by simp, .nil⟩
  | cons a l ih =>
    rw [List.forIn_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    · next r hr =>
      obtain ⟨t, ht, rfl⟩ := hg a acc r hr
      obtain ⟨ts, h1, h2⟩ := ih (acc.push t) h
      refine ⟨t :: ts, by simp [h1], .cons (by rw [← HashMap.get?_eq_getElem?]; exact ht) h2⟩

theorem ofFile_rel (steps : Array Step) (roots : Array Nat) (tf : TermFile) (F : Store)
    (h : ofFile steps roots = .ok tf) (hF : loadSteps {} steps.toList = .ok F) :
    All2 (fun r t => F.term? r = some t) roots.toList tf := by
  unfold ofFile at h
  dsimp only at h
  simp only [← Array.forIn_toList] at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · next env henv =>
    have hrel : ∀ k, env[k]? = F.term? k := by
      have h0 : ∀ k, (∅ : HashMap Nat Term)[k]? = (({} : Store)).term? k := by
        intro k; simp [Store.term?]
      revert henv hF h0
      generalize steps.toList = l
      generalize (∅ : HashMap Nat Term) = env0
      generalize ({} : Store) = S0
      intro hF henv h0
      induction l generalizing env0 S0 with
      | nil =>
        simp [loadSteps] at hF; subst hF
        rw [List.forIn_nil] at henv
        simp only [pure, Except.pure, Except.ok.injEq] at henv; subst henv; exact h0
      | cons st l ih =>
        simp only [loadSteps] at hF
        split at hF
        · next S1 h1 =>
          simp only [List.forIn_cons, bind, Except.bind] at henv
          split at henv
          · simp at henv
          · next r hr =>
            obtain ⟨o, srt, ho, hs, hnone, ts, hts, rfl⟩ := addStep_eq h1
            have hc : env0.contains st.id = false := by
              rw [HashMap.contains_eq_isSome_getElem?, h0]; simp [Store.term?, hnone]
            simp only [hc, ho, hs] at hr
            generalize hv : (forIn (m := Except String) st.args.toList (#[] : Array Term) _ : Except String (Array Term)) = res at hr
            cases res with
            | error e => simp at hr
            | ok v =>
              simp only [Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq] at hr
              subst hr
              have hvts := forIn_push env0 S0 h0 _ (by
                intro a acc r h
                split at h
                · next t ht => simp only [pure, Except.pure, Except.ok.injEq] at h; exact ⟨t, ht, h.symm⟩
                · simp [throw, throwThe, MonadExceptOf.throw] at h) _ _ _ _ hv hts
              simp only [List.nil_append] at hvts
              rw [hvts] at henv
              refine ih _ _ hF henv ?_
              intro k
              rw [HashMap.getElem?_insert, Store.term?, HashMap.getElem?_insert]
              split
              · rfl
              · exact h0 k
        · simp at hF
    generalize hv : (forIn (m := Except String) roots.toList (#[] : Array Term) _ : Except String (Array Term)) = res at h
    cases res with
    | error e => simp at h
    | ok v =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨ts, h1, h2⟩ := forIn_roots env _ (by
        intro a acc r h
        split at h
        · next t ht => simp only [pure, Except.pure, Except.ok.injEq] at h; exact ⟨t, ht, h.symm⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at h) _ _ _ hv
      simp only [List.nil_append] at h1
      rw [h1]
      exact h2.imp fun r t h => by rw [← hrel]; exact h
/-! ## Facts -/

/-- Nodes a and b are defined and their terms are equal under every
interpretation. -/
def EqN (S : Store) (a b : Nat) : Prop :=
  ∃ ta tb, S.term? a = some ta ∧ S.term? b = some tb ∧ EqT ta tb

/-- The meaning of an f atom over the terms of its nodes and its
integers, under I (docs/Format.md, the `f` step: over bit-vectors of
one width w, `ne(a, b)`: a != b; `diff(a, b, c)`: a - b = c (mod 2^w);
`range(a, lo, hi)`: lo <= a <= hi, unsigned). -/
def atomMeaning (I : Interp) : AtomK → List Term → List Int → Prop
  | .ne, [a, b], [] => val I a ≠ val I b
  | .diff, [a, b], [c] => ∃ w, a.srt = .bv w ∧ b.srt = .bv w ∧
      Arg.bv w (val I a) - Arg.bv w (val I b) = BitVec.ofInt w c
  | .range, [a], [lo, hi] => ∃ w, a.srt = .bv w ∧
      lo ≤ ((Arg.bv w (val I a)).toNat : Int) ∧ ((Arg.bv w (val I a)).toNat : Int) ≤ hi
  | _, _, _ => False

/-- An f atom holds: its nodes are defined and it holds under every
interpretation. -/
def AtomHolds (S : Store) (k : AtomK) (args : Array Nat) (ints : Array Int) : Prop :=
  ∃ ts, termsOf S args.toList = some ts ∧ ∀ I, atomMeaning I k ts ints.toList

def FactOk (S : Store) : Fact → Prop
  | .eq a b => EqN S a b
  | .atom k args ints => AtomHolds S k args ints

/-- The facts table invariant: every fact id maps to an equality (or an f
atom) that holds under every interpretation. -/
def FactsOk (S : Store) (fs : Array Fact) : Prop := ∀ (i : Nat) (f : Fact), fs[i]? = some f → FactOk S f

/-- The view invariant: every entry node -> handle is a proved equality. -/
def ViewOk (S : Store) (V : View) : Prop := ∀ (n h : Nat), V[n]? = some h → EqN S n h

theorem EqN.mono {S S' : Store} (h : Sub S S') {a b : Nat} (hab : EqN S a b) : EqN S' a b := by
  obtain ⟨ta, tb, ha, hb, e⟩ := hab
  exact ⟨ta, tb, h.term? ha, h.term? hb, e⟩

theorem EqN.refl {S : Store} {a : Nat} {t : Term} (h : S.term? a = some t) : EqN S a a :=
  ⟨t, t, h, h, EqT.refl t⟩

theorem EqN.symm {S : Store} {a b : Nat} (h : EqN S a b) : EqN S b a := by
  obtain ⟨ta, tb, ha, hb, e⟩ := h
  exact ⟨tb, ta, hb, ha, e.symm⟩

theorem EqN.trans {S : Store} {a b c : Nat} (h : EqN S a b) (h' : EqN S b c) : EqN S a c := by
  obtain ⟨ta, tb, ha, hb, e⟩ := h
  obtain ⟨tb', tc, hb', hc, e'⟩ := h'
  rw [hb] at hb'; cases hb'
  exact ⟨ta, tc, ha, hc, e.trans e'⟩

theorem EqN.left {S : Store} {a b : Nat} (h : EqN S a b) : ∃ t, S.term? a = some t := by
  obtain ⟨ta, _, ha, _⟩ := h; exact ⟨ta, ha⟩

theorem FactOk.mono {S S' : Store} (h : Sub S S') {f : Fact} (hf : FactOk S f) : FactOk S' f := by
  cases f with
  | eq a b => exact EqN.mono h hf
  | atom k args ints =>
    obtain ⟨ts, hts, hm⟩ := hf
    exact ⟨ts, h.termsOf hts, hm⟩

theorem FactsOk.mono {S S' : Store} (h : Sub S S') {fs : Array Fact} (hf : FactsOk S fs) : FactsOk S' fs :=
  fun i f hi => (hf i f hi).mono h

theorem FactsOk.push {S : Store} {fs : Array Fact} (hf : FactsOk S fs) {f : Fact} (h : FactOk S f) :
    FactsOk S (fs.push f) := by
  intro i g hi
  rw [Array.getElem?_push] at hi
  split at hi
  · simp only [Option.some.injEq] at hi; subst hi; exact h
  · exact hf i g hi

theorem FactsOk.empty (S : Store) : FactsOk S #[] := by
  intro i f h; simp at h

theorem defined_of_term {S : Store} {x : Nat} (h : (S.term? x).isSome) : ∃ t, S.term? x = some t := by
  cases hx : S.term? x with
  | none => simp [hx] at h
  | some t => exact ⟨t, rfl⟩

theorem proves_ok {S : Store} {fs : Array Fact} (hf : FactsOk S fs) {f : Int} {x y : Nat}
    (hx : ∃ t, S.term? x = some t) (h : proves fs f x y = true) : EqN S x y := by
  unfold proves at h
  split at h
  · simp at h; subst h; obtain ⟨t, ht⟩ := hx; exact EqN.refl ht
  · split at h
    · simp at h
    · split at h
      · next p q hpq =>
        have := hf _ _ hpq
        simp only [FactOk] at this
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
      · simp at h

theorem provesAll_ok {S : Store} {fs : Array Fact} (hf : FactsOk S fs) {bs : List Int} {xs ys : List Nat}
    (hx : ∀ x ∈ xs, ∃ t, S.term? x = some t) (h : provesAll fs bs xs ys = true) : All2 (EqN S) xs ys := by
  induction bs generalizing xs ys with
  | nil =>
    match xs, ys, h with
    | [], [], _ => exact .nil
  | cons b bs ih =>
    match xs, ys, h with
    | x :: xs, y :: ys, h =>
      simp only [provesAll, Bool.and_eq_true] at h
      exact .cons (proves_ok hf (hx x (by simp)) h.1) (ih (fun z hz => hx z (by simp [hz])) h.2)

theorem walk_ok {S : Store} {fs : Array Fact} (hf : FactsOk S fs) {ch : List Int} {x y : Nat}
    (hx : ∃ t, S.term? x = some t) (h : walk fs x ch = some y) : EqN S x y := by
  induction ch generalizing x with
  | nil =>
    simp [walk] at h; subst h; obtain ⟨t, ht⟩ := hx; exact EqN.refl ht
  | cons f ch ih =>
    unfold walk at h
    split at h
    · simp at h
    · split at h
      · next p q hpq =>
        have hpq' : EqN S p q := hf _ _ hpq
        split at h
        · next hp =>
          simp at hp; subst hp
          exact hpq'.trans (ih (hpq'.symm.left) h)
        · split at h
          · next hq =>
            simp at hq; subst hq
            exact hpq'.symm.trans (ih hpq'.left h)
          · simp at h
      · simp at h

theorem readView_ok {S : Store} {fs : Array Fact} (hf : FactsOk S fs) {line : Nat}
    {l : List (Nat × Nat × Int)} {m V : View} (hm : ViewOk S m) (h : readView S fs line l m = .ok V) :
    ViewOk S V := by
  induction l generalizing m with
  | nil => simp [readView] at h; subst h; exact hm
  | cons x l ih =>
    obtain ⟨n, hd, f⟩ := x
    simp only [readView] at h
    split at h
    · next en eh hn hh =>
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · next hp =>
            refine ih ?_ h
            intro k v hk
            rw [HashMap.getElem?_insert] at hk
            split at hk
            · next heq =>
              simp at heq hk; subst heq; subst hk
              exact proves_ok hf ⟨en.term, by simp [Store.term?, hn]⟩ (by simpa using hp)
            · exact hm k v hk
    · simp at h

theorem ViewOk.empty (S : Store) : ViewOk S ({} : View) := by
  intro n h hn; simp at hn

theorem rd_ok {S : Store} {V : View} (hV : ViewOk S V) {a : Nat} {ta : Term} (ha : S.term? a = some ta) :
    ∃ t, S.term? (rd V a) = some t ∧ EqT ta t := by
  unfold rd
  rw [HashMap.getD_eq_getD_getElem?]
  cases hv : V[a]? with
  | none => exact ⟨ta, ha, EqT.refl _⟩
  | some h =>
    obtain ⟨ta', th, ha', hh, e⟩ := hV a h hv
    rw [ha] at ha'; cases ha'
    exact ⟨th, hh, e⟩

/-- Pairwise equal nodes have pairwise equal terms. -/
theorem all2_eqT {S : Store} {xs ys : List Nat} {ts us : List Term}
    (hx : All2 (fun n t => S.term? n = some t) xs ts) (hy : All2 (fun n t => S.term? n = some t) ys us)
    (h : All2 (EqN S) xs ys) : All2 EqT ts us := by
  induction h generalizing ts us with
  | nil => cases hx; cases hy; exact .nil
  | cons hab _ ih =>
    cases hx with
    | cons h1 t1 => cases hy with
      | cons h2 t2 =>
        obtain ⟨ta, tb, ha, hb, e⟩ := hab
        rw [h1] at ha; rw [h2] at hb; cases ha; cases hb
        exact .cons e (ih t1 t2)

/-! ## The class eval -/

/-- v is the value of node n under every interpretation. -/
def ValOk (S : Store) (n : Nat) (v : Arg Unit) : Prop :=
  ∃ t, S.term? n = some t ∧ v.1 ≠ .other ∧ ∀ I : Interp, val I t = up v

/-- The memo invariant: every memoized value is the node's value. -/
def MemoOk (S : Store) (memo : Memo) : Prop := ∀ (n : Nat) (v : Arg Unit), memo[n]? = some (.val v) → ValOk S n v

theorem MemoOk.empty (S : Store) : MemoOk S ({} : Memo) := by
  intro n v h; simp at h

theorem MemoOk.busy {S : Store} {memo : Memo} (h : MemoOk S memo) (n : Nat) : MemoOk S (memo.insert n .busy) := by
  intro k v hk
  rw [HashMap.getElem?_insert] at hk
  split at hk
  · simp at hk
  · exact h k v hk

theorem MemoOk.val {S : Store} {memo : Memo} (h : MemoOk S memo) {n : Nat} {v : Arg Unit} (hv : ValOk S n v) :
    MemoOk S (memo.insert n (.val v)) := by
  intro k w hk
  rw [HashMap.getElem?_insert] at hk
  split at hk
  · next heq => simp at heq hk; subst heq; subst hk; exact hv
  · exact h k w hk

theorem ValOk.mono {S S' : Store} (h : Sub S S') {n : Nat} {v : Arg Unit} (hv : ValOk S n v) : ValOk S' n v := by
  obtain ⟨t, ht, ho, hI⟩ := hv
  exact ⟨t, h.term? ht, ho, hI⟩

theorem MemoOk.mono {S S' : Store} (h : Sub S S') {memo : Memo} (hm : MemoOk S memo) : MemoOk S' memo :=
  fun n v hn => (hm n v hn).mono h

/-- A value read through a proved view is the value of the node itself. -/
theorem val_rd {S : Store} {V : View} (hV : ViewOk S V) {a : Nat} {ta : Term} (ha : S.term? a = some ta)
    {v : Arg Unit} (hv : ValOk S (rd V a) v) (I : Interp) : val I ta = up v := by
  obtain ⟨t, ht, e⟩ := rd_ok hV ha
  obtain ⟨t', ht', _, hI⟩ := hv
  rw [ht] at ht'; cases ht'
  rw [e I, hI I]

theorem vals_rd {S : Store} {V : View} (hV : ViewOk S V) {l : List Nat} {ts : List Term} {vs : List (Arg Unit)}
    (ht : All2 (fun a t => S.term? a = some t) l ts) (hv : All2 (fun a v => ValOk S (rd V a) v) l vs) :
    (∀ I : Interp, ts.map (val I) = vs.map up) ∧ ∀ v ∈ vs, v.1 ≠ .other := by
  induction ht generalizing vs with
  | nil => cases hv; exact ⟨fun _ => rfl, by simp⟩
  | cons hab _ ih =>
    cases hv with
    | cons h1 t1 =>
      obtain ⟨ih1, ih2⟩ := ih t1
      refine ⟨fun I => by simp [ih1 I, val_rd hV hab h1 I], ?_⟩
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · obtain ⟨_, _, ho, _⟩ := h1; exact ho
      · exact ih2 v hv

theorem noVal_false {o : Op} {s : Srt} (h : noVal o s = false) : s ≠ .other ∧ (∀ n, o ≠ .atom n) ∧ ∀ n, o ≠ .app n := by
  unfold noVal at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  refine ⟨h.2, ?_, ?_⟩ <;> intro n hn <;> subst hn <;> simp at h

/-- The claim of `ev` at one fuel. -/
def EvClaim (S : Store) (V : View) (line fuel : Nat) : Prop :=
  ∀ (memo : Memo) (n : Nat) (memo' : Memo) (v : Arg Unit), MemoOk S memo →
    ev S V line fuel memo n = .ok (memo', v) → MemoOk S memo' ∧ ValOk S n v

theorem evList_ok {S : Store} {V : View} {line fuel : Nat} (hev : EvClaim S V line fuel) :
    ∀ (l : List Nat) (memo memo' : Memo) (vs : List (Arg Unit)), MemoOk S memo →
      evList S V line fuel memo l = .ok (memo', vs) →
      MemoOk S memo' ∧ All2 (fun a v => ValOk S (rd V a) v) l vs := by
  intro l
  induction l with
  | nil => intro memo memo' vs hm h; unfold evList at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hm, .nil⟩
  | cons a l ih =>
    intro memo memo' vs hm h
    unfold evList at h
    split at h
    · simp at h
    · next memo1 v h1 =>
      split at h
      · simp at h
      · next memo2 vs' h2 =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hm1, hv⟩ := hev _ _ _ _ hm h1
        obtain ⟨hm2, hvs⟩ := ih _ _ _ hm1 h2
        exact ⟨hm2, .cons hv hvs⟩

theorem ev_ok {S : Store} {V : View} {line : Nat} (hS : StoreOk S) (hV : ViewOk S V) :
    ∀ fuel, EvClaim S V line fuel := by
  intro fuel
  induction fuel with
  | zero => intro memo n memo' v hm h; unfold ev at h; simp at h
  | succ fuel ih =>
    intro memo n memo' v hm h
    unfold ev at h
    simp only at h
    split at h
    · next w hw =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm, hm n w hw⟩
    · simp at h
    · split at h
      · simp at h
      · next e he =>
        split at h
        next o s ts het =>
        split at h
        · simp at h
        · next hnv =>
          obtain ⟨hso, hna, hnp⟩ := noVal_false (by simpa using hnv)
          have hargs := hS.args he
          rw [het] at hargs
          simp only [Term.args] at hargs
          have hm1 := hm.busy n
          have hn : S.term? n = some e.term := by simp [Store.term?, he]
          split at h
          · next hite =>
            simp at hite; subst hite
            split at h
            · next c x y hl =>
              rw [hl] at hargs
              rcases hargs with _ | @⟨_, tc, _, _, hc, _ | @⟨_, tx, _, _, hx, _ | @⟨_, ty, _, _, hy, hnil⟩⟩⟩
              cases hnil
              split at h
              · simp at h
              · next memo2 vc h2 =>
                obtain ⟨hm2, hvc⟩ := ih _ _ _ _ hm1 h2
                split at h
                · simp at h
                · next hcb =>
                  split at h
                  · simp at h
                  · next memo3 vp h3 =>
                    obtain ⟨hm3, hvp⟩ := ih _ _ _ _ hm2 h3
                    split at h
                    · simp at h
                    · next hps =>
                      simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      have hps' : vp.1 = s := by simpa using hps
                      have hval : ValOk S n vp := by
                        refine ⟨e.term, hn, by rw [hps']; exact hso, fun I => ?_⟩
                        rw [het]
                        show (⟨s, denote I (.node .ite s [tc, tx, ty])⟩ : Arg I.U) = up vp
                        rw [denote_node]
                        simp only [List.map, evalOp_ite]
                        rw [val_rd hV hc hvc I, bool_up]
                        split
                        · next hb => rw [hb] at hvp; simp at hvp; rw [val_rd hV hx hvp I]; exact sigma_as _ hps'
                        · next hb =>
                          have : Arg.bool vc = false := by simpa using hb
                          rw [this] at hvp; simp at hvp; rw [val_rd hV hy hvp I]; exact sigma_as _ hps'
                      exact ⟨hm3.val hval, hval⟩
            · simp at h
          · next hite =>
            split at h
            · simp at h
            · next memo2 vs h2 =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hm2, hvs⟩ := evList_ok ih _ _ _ _ hm1 h2
              obtain ⟨hmap, hno⟩ := vals_rd hV hargs hvs
              have hplain : plainOp o = true := by
                cases o <;> simp_all [plainOp]
              have hval : ValOk S n ⟨s, evalU o s vs⟩ := by
                rw [evalU_eq]
                refine ⟨e.term, hn, hso, fun I => ?_⟩
                rw [het]
                show (⟨s, denote I (.node o s ts)⟩ : Arg I.U) = _
                rw [denote_node, hmap I]
                exact evalOp_up _ _ _ _ o hplain s hso vs hno
              exact ⟨hm2.val hval, hval⟩

/-! ## The class interface (M3) -/

/-- A class procedure for e steps is sound: whenever it accepts a step on
a well-formed store whose facts hold, with a view whose entries are
proved equalities and hints that cite earlier facts, the step's sides
(defined, of one sort) denote equal values under every interpretation. -/
def ClassSound (p : ClassIn → Bool) : Prop :=
  ∀ x : ClassIn, StoreOk x.store → FactsOk x.store x.facts → ViewOk x.store x.view →
    (∀ h ∈ x.hints, h < x.facts.size) →
    (∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧ ea.term.srt = eb.term.srt) →
    p x = true → EqN x.store x.a x.b

/-- A class procedure for f steps is sound: as `ClassSound`, for an atom
of the right shape over bit-vectors of one width; it holds. -/
def FactSound (p : FactIn → Bool) : Prop :=
  ∀ x : FactIn, StoreOk x.store → FactsOk x.store x.facts → ViewOk x.store x.view →
    (∀ h ∈ x.hints, h < x.facts.size) → (x.args.size, x.ints.size) = atomShape x.k →
    bvOneWidth x.store x.args.toList = true →
    p x = true → AtomHolds x.store x.k x.args x.ints

/-- The hypothesis of the theorem: every class procedure is sound. -/
def Procs.Sound (P : Procs) : Prop :=
  (∀ o, ClassSound (P.ac o)) ∧ ClassSound P.lin ∧ ClassSound P.slice ∧ ClassSound P.bool ∧
    FactSound P.linF ∧ ClassSound P.eval ∧ ClassSound P.subst ∧ ClassSound P.cmp

/-- The checker without unverified classes needs no hypothesis. -/
theorem Procs.none_sound : Procs.none.Sound := by
  refine ⟨fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x <;> simp [Procs.none]

/-! ## The checker's state -/

/-- The invariant of the checker's state. -/
structure Inv (c : CS) : Prop where
  store : StoreOk c.store
  facts : FactsOk c.store c.facts
  memo : MemoOk c.store c.memo
  qs : ∀ p ∈ c.qs, EqN c.store p.1 p.2

theorem Inv.mono {c : CS} (hc : Inv c) {S : Store} (h : Sub c.store S) :
    FactsOk S c.facts ∧ MemoOk S c.memo ∧ ∀ p ∈ c.qs, EqN S p.1 p.2 :=
  ⟨hc.facts.mono h, hc.memo.mono h, fun p hp => (hc.qs p hp).mono h⟩

theorem hintsOk_ok {fs : Array Fact} {hs : Array Int} (h : hintsOk fs hs = true) :
    ∀ x ∈ hs.map Int.toNat, x < fs.size := by
  intro x hx
  simp only [Array.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have := Array.all_eq_true_iff_forall_mem.mp h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

theorem All2.symm {α : Type} {R : α → α → Prop} {l l' : List α} (h : All2 R l l')
    (hR : ∀ a b, R a b → R b a) : All2 R l' l := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hR _ _ hab) ih

theorem All2.zip {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    ∀ p ∈ l.zip l', R p.1 p.2 := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hab
    · exact ih p hp

theorem CS.node_ok {c : CS} {line n : Nat} {role : String} {e : Node} (h : c.node line n role = .ok e) :
    c.store[n]? = some e := by
  unfold CS.node at h
  split at h
  · next e' he => simp at h; subst h; exact he
  · simp at h

theorem term?_of {S : Store} {n : Nat} {e : Node} (h : S[n]? = some e) : S.term? n = some e.term := by
  simp [Store.term?, h]

/-- Congruence over the store: a and b have one head and pairwise equal
arguments. -/
theorem cong_ok {S : Store} (hS : StoreOk S) {a b : Nat} {ea eb : Node} (ha : S[a]? = some ea)
    (hb : S[b]? = some eb) (hh : headEq ea.term eb.term = true)
    (hargs : All2 (EqN S) ea.args.toList eb.args.toList) : EqT ea.term eb.term := by
  have h1 := hS.args ha
  have h2 := hS.args hb
  have hwa := (hS a ea ha).1
  have hwb := (hS b eb hb).1
  have e := all2_eqT h1 h2 hargs
  generalize ea.term = ta at e hh hwa
  generalize eb.term = tb at e hh hwb
  rcases ta with ⟨oa, sa, la⟩
  rcases tb with ⟨ob, sb, lb⟩
  simp only [headEq, Term.op, Term.srt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hh
  obtain ⟨hop, rfl⟩ := hh
  simp only [Term.args] at e
  rcases hop with (rfl | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact EqT.cong _ _ e
  · simp only [Term.wf, Bool.and_eq_true] at hwa
    exact EqT.iff_eq sa hwa.1 e
  · simp only [Term.wf, Bool.and_eq_true] at hwb
    exact (EqT.iff_eq sa hwb.1 (All2.symm e fun _ _ h => h.symm)).symm

/-- A fact added to a state whose store is unchanged. -/
theorem Inv.addFact {c : CS} (hc : Inv c) {f : Fact} (hf : FactOk c.store f) (st : Stats) :
    Inv { c.addFact f with stats := st } :=
  ⟨hc.store, hc.facts.push hf, hc.memo, hc.qs⟩

/-- One step keeps the invariant and only extends the store. -/
theorem step_ok {P : Procs} (hP : P.Sound) {c c' : CS} {ls : Nat × EStep} (hc : Inv c)
    (h : step P c ls = .ok c') : Inv c' ∧ Sub c.store c'.store := by
  obtain ⟨line, st⟩ := ls
  unfold step at h
  simp only at h
  split at h
  · simp at h
  cases st with
  | d id o srt args =>
    simp only at h
    split at h
    · next S hS =>
      simp only [Except.ok.injEq] at h; subst h
      obtain ⟨hS', hsub, -⟩ := addNode_ok hc.store hS
      obtain ⟨h1, h2, h3⟩ := hc.mono hsub
      exact ⟨⟨hS', h1, h2, h3⟩, hsub⟩
    · simp at h
  | v id of args by_ =>
    simp only at h
    split at h
    · simp at h
    · next eo heo =>
      have ho := CS.node_ok heo
      split at h
      · simp at h
      · next S hS =>
        split at h
        · simp at h
        · next hp =>
          simp only [Except.ok.injEq] at h; subst h
          obtain ⟨hS', hsub, ts, hts, -, rfl, hnone⟩ := addNode_ok hc.store hS
          obtain ⟨h1, h2, h3⟩ := hc.mono hsub
          have hargs := hc.store.args ho
          have hdef : ∀ x ∈ eo.args.toList, ∃ t, c.store.term? x = some t := fun x hx =>
            (hargs.mem_left hx).imp fun _ h => h.2
          have hall := provesAll_ok hc.facts hdef (by simpa using hp)
          have e : EqT eo.term (.node eo.term.op eo.term.srt ts) := by
            have := all2_eqT hargs (termsOf_all2 hts) hall
            rcases heq : eo.term with ⟨o, s, la⟩
            rw [heq] at this
            exact EqT.cong o s this
          have hf : FactOk (c.store.insert id ⟨.node eo.term.op eo.term.srt ts, args⟩) (.eq of id) :=
            ⟨eo.term, _, hsub.term? (term?_of ho), by simp [Store.term?], e⟩
          exact ⟨⟨hS', h1.push hf, h2, h3⟩, hsub⟩
  | c a b args =>
    simp only at h
    split at h
    · next ea eb ha hb =>
      have ha := CS.node_ok ha
      have hb := CS.node_ok hb
      split at h
      · simp at h
      · next hh =>
        split at h
        · simp at h
        · next hp =>
          simp only [Except.ok.injEq] at h; subst h
          have hdef : ∀ x ∈ ea.args.toList, ∃ t, c.store.term? x = some t := fun x hx =>
            ((hc.store.args ha).mem_left hx).imp fun _ h => h.2
          have hall := provesAll_ok hc.facts hdef (by simpa using hp)
          have e := cong_ok hc.store ha hb (by simpa using hh) hall
          exact ⟨hc.addFact (f := .eq a b) ⟨_, _, term?_of ha, term?_of hb, e⟩ _, Sub.refl _⟩
    · simp at h
    · simp at h
  | t a b chain =>
    simp only at h
    split at h
    · next ea eb ha hb =>
      have ha := CS.node_ok ha
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · next hw =>
            simp only [Except.ok.injEq] at h; subst h
            have hw' : walk c.facts a chain.toList = some b := by simpa using hw
            exact ⟨hc.addFact (f := .eq a b) (walk_ok hc.facts ⟨_, term?_of ha⟩ hw') _, Sub.refl _⟩
    · simp at h
    · simp at h
  | e a b cls rule hints adv view =>
    simp only at h
    split at h
    · next ea eb ha hb =>
      have ha := CS.node_ok ha
      have hb := CS.node_ok hb
      split at h
      · simp at h
      next hsrt =>
      split at h
      · simp at h
      next hhints =>
      split at h
      · simp at h
      next V hV =>
      have hVok := readView_ok hc.facts (ViewOk.empty _) hV
      have hsrt' : ea.term.srt = eb.term.srt := by simpa using hsrt
      have hh := hintsOk_ok (by simpa using hhints)
      have hsides : ∃ ea' eb', c.store[a]? = some ea' ∧ c.store[b]? = some eb' ∧ ea'.term.srt = eb'.term.srt :=
        ⟨ea, eb, ha, hb, hsrt'⟩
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
          obtain ⟨hm1, hva⟩ := ev_ok hc.store hVok _ _ _ _ _ hc.memo h1
          obtain ⟨hm2, hvb⟩ := ev_ok hc.store hVok _ _ _ _ _ hm1 h2
          have : va = vb := by simpa using hne
          subst this
          have e : EqT ea.term eb.term := fun I =>
            (val_rd hVok (term?_of ha) hva I).trans (val_rd hVok (term?_of hb) hvb I).symm
          exact ⟨⟨hc.store, hc.facts.push (f := .eq a b) ⟨_, _, term?_of ha, term?_of hb, e⟩, hm2, hc.qs⟩,
            Sub.refl _⟩
        · -- the evaluator rejected the step: `P.eval` (the fallback) accepted it
          split at h
          · next hok =>
            simp only [Except.ok.injEq] at h; subst h
            exact ⟨hc.addFact (f := .eq a b) (hP.2.2.2.2.2.1 ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hc.facts hVok hh hsides (by simpa using hok)) _,
              Sub.refl _⟩
          · simp at h
      | ac o =>
        simp only at h
        split at h
        · simp at h
        next hok =>
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨hc.addFact (f := .eq a b) (hP.1 o ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hc.facts hVok hh hsides (by simpa using hok)) _,
          Sub.refl _⟩
      | lin =>
        simp only at h
        split at h
        · simp at h
        next hok =>
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨hc.addFact (f := .eq a b) (hP.2.1 ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hc.facts hVok hh hsides (by simpa using hok)) _,
          Sub.refl _⟩
      | slice =>
        simp only at h
        split at h
        · simp at h
        next hok =>
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨hc.addFact (f := .eq a b) (hP.2.2.1 ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hc.facts hVok hh hsides (by simpa using hok)) _,
          Sub.refl _⟩
      | bool =>
        simp only at h
        split at h
        · simp at h
        next hok =>
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨hc.addFact (f := .eq a b) (hP.2.2.2.1 ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hc.facts hVok hh hsides (by simpa using hok)) _,
          Sub.refl _⟩
      | subst =>
        simp only at h
        split at h
        · simp at h
        next hok =>
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨hc.addFact (f := .eq a b) (hP.2.2.2.2.2.2.1 ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hc.facts hVok hh hsides (by simpa using hok)) _,
          Sub.refl _⟩
      | cmp =>
        simp only at h
        split at h
        · simp at h
        next hok =>
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨hc.addFact (f := .eq a b) (hP.2.2.2.2.2.2.2 ⟨c.store, c.facts, V, a, b, rule, hints.map Int.toNat, adv⟩ hc.store hc.facts hVok hh hsides (by simpa using hok)) _,
          Sub.refl _⟩
    · simp at h
    · simp at h
  | f k args ints rule hints view =>
    simp only at h
    split at h
    · simp at h
    next hshape =>
    split at h
    · simp at h
    next hbv =>
    split at h
    · simp at h
    next hhints =>
    split at h
    · simp at h
    next V hV =>
    have hVok := readView_ok hc.facts (ViewOk.empty _) hV
    split at h
    · simp at h
    next hok =>
    simp only [Except.ok.injEq] at h; subst h
    exact ⟨hc.addFact (f := .atom k args ints)
      (hP.2.2.2.2.1 ⟨c.store, c.facts, V, k, args, ints, rule, hints.map Int.toNat⟩ hc.store hc.facts hVok
        (hintsOk_ok (by simpa using hhints)) (by simpa using hshape) (by simpa using hbv)
        (by simpa using hok)) _, Sub.refl _⟩
  | q ins outs by_ =>
    simp only at h
    split at h
    · simp at h
    split at h
    · simp at h
    next hdef =>
    split at h
    · simp at h
    next hp =>
    simp only [Except.ok.injEq] at h; subst h
    have hdef' : ∀ x ∈ ins.toList, ∃ t, c.store.term? x = some t := by
      intro x hx
      have hdef2 : (ins.toList.all fun x => (c.store.term? x).isSome) = true := by
        simpa only [Bool.not_eq_true', Bool.not_eq_false] using hdef
      exact defined_of_term (List.all_eq_true.mp hdef2 x hx)
    have hall := provesAll_ok hc.facts hdef' (by simpa using hp)
    exact ⟨⟨hc.store, hc.facts, hc.memo, hall.zip⟩, Sub.refl _⟩

theorem steps_ok {P : Procs} (hP : P.Sound) {c c' : CS} {l : List (Nat × EStep)} (hc : Inv c)
    (h : steps P c l = .ok c') : Inv c' ∧ Sub c.store c'.store := by
  induction l generalizing c with
  | nil => simp [steps] at h; subst h; exact ⟨hc, Sub.refl _⟩
  | cons s l ih =>
    simp only [steps] at h
    split at h
    · next c1 h1 =>
      obtain ⟨hc1, hs1⟩ := step_ok hP hc h1
      obtain ⟨hc', hs'⟩ := ih hc1 h
      exact ⟨hc', hs1.trans hs'⟩
    · simp at h

/-! ## The binding -/

/-- Node n of S and node f of F have one term. -/
def SameT (S F : Store) (n f : Nat) : Prop := ∃ t, S.term? n = some t ∧ F.term? f = some t

def MemoT (S F : Store) (memo : PairSet) : Prop := ∀ p : Nat × Nat, memo.contains p = true → SameT S F p.1 p.2

theorem MemoT.empty (S F : Store) : MemoT S F ({} : PairSet) := by
  intro p h; simp at h

def TeqClaim (S F : Store) (fuel : Nat) : Prop :=
  ∀ (memo memo' : PairSet) (n f : Nat), MemoT S F memo → teq S F fuel memo n f = some memo' →
    MemoT S F memo' ∧ SameT S F n f

theorem teqList_ok {S F : Store} {fuel : Nat} (ht : TeqClaim S F fuel) :
    ∀ (xs ys : List Nat) (memo memo' : PairSet), MemoT S F memo → teqList S F fuel memo xs ys = some memo' →
      MemoT S F memo' ∧ All2 (SameT S F) xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys memo memo' hm h
    match ys with
    | [] => simp only [teqList, Option.some.injEq] at h; subst h; exact ⟨hm, .nil⟩
    | _ :: _ => simp [teqList] at h
  | cons x xs ih =>
    intro ys memo memo' hm h
    match ys with
    | [] => simp [teqList] at h
    | y :: ys =>
      simp only [teqList] at h
      split at h
      · next memo1 h1 =>
        obtain ⟨hm1, hxy⟩ := ht _ _ _ _ hm h1
        obtain ⟨hm2, hrest⟩ := ih ys _ _ hm1 h
        exact ⟨hm2, .cons hxy hrest⟩
      · simp at h

theorem args_eq {S F : Store} {xs ys : List Nat} {la lb : List Term}
    (h1 : All2 (fun a t => S.term? a = some t) xs la) (h2 : All2 (fun a t => F.term? a = some t) ys lb)
    (h : All2 (SameT S F) xs ys) : la = lb := by
  induction h generalizing la lb with
  | nil => cases h1; cases h2; rfl
  | cons hab _ ih =>
    cases h1 with
    | cons ha t1 => cases h2 with
      | cons hb t2 =>
        obtain ⟨t, hs, hf⟩ := hab
        rw [ha] at hs; rw [hb] at hf; cases hs; cases hf
        rw [ih t1 t2]

theorem teq_ok {S F : Store} (hS : StoreOk S) (hF : StoreOk F) : ∀ fuel, TeqClaim S F fuel := by
  intro fuel
  induction fuel with
  | zero => intro memo memo' n f hm h; unfold teq at h; simp at h
  | succ fuel ih =>
    intro memo memo' n f hm h
    unfold teq at h
    split at h
    · next hc => simp at h; subst h; exact ⟨hm, hm (n, f) hc⟩
    · split at h
      · next en ef hn hf =>
        split at h
        · next hh =>
          split at h
          · next memo1 h1 =>
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨hm1, hargs⟩ := teqList_ok ih _ _ _ _ hm h1
            have h1 := hS.args hn
            have h2 := hF.args hf
            have hsame : en.term = ef.term := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hh
              have hl : en.term.args = ef.term.args := args_eq h1 h2 hargs
              rcases hta : en.term with ⟨o, s, la⟩
              rcases htb : ef.term with ⟨o', s', lb⟩
              rw [hta, htb] at hh; rw [hta, htb] at hl
              simp only [Term.op, Term.srt, Term.args] at hh hl
              rw [hh.1, hh.2, hl]
            have hnf : SameT S F n f := ⟨en.term, term?_of hn, by rw [hsame]; exact term?_of hf⟩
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

theorem meaning_eq {tin tout : TermFile} (h : All2 EqT tin tout) (I : Interp) :
    meaning I tin = meaning I tout := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [meaning, List.all_cons] at ih ⊢
    rw [ih]
    have e : holds I _ = holds I _ := congrArg Arg.bool (hab I)
    rw [e]

theorem file_wf {F : Store} (hF : StoreOk F) {roots : List Nat} {tf : TermFile}
    (hrel : All2 (fun r t => F.term? r = some t) roots tf) (hb : rootsBool F roots = true) :
    TermFile.wf tf = true := by
  unfold TermFile.wf
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨r, hr, hrt⟩ := hrel.mem_right ht
  have := List.all_eq_true.mp hb r hr
  rw [hrt] at this
  simp only [Bool.and_eq_true]
  exact ⟨hF.wf hrt, this⟩

theorem some_of_not_none {α : Type} {x : Option α} (h : ¬ (x.isNone = true)) : ∃ m, x = some m := by
  cases x <;> simp_all

theorem all2_of_pairs {R : Nat → Nat → Prop} {qs : List (Nat × Nat)} (h : ∀ p ∈ qs, R p.1 p.2) :
    All2 R (qs.map (·.1)) (qs.map (·.2)) := by
  induction qs with
  | nil => exact .nil
  | cons p qs ih =>
    exact .cons (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem All2.flip {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    All2 (fun b a => R a b) l' l := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons hab ih

/-- Soundness of the checker. If `check` accepts an elaborated log against
the term files `F` (as `Terms.read` reads them), and the class procedures
`P` are sound, then the files' terms (`Sem.ofFile`) are well-sorted and
the input file is equivalent to the output file under every
interpretation. -/
theorem check_sound (P : Procs) (hP : P.Sound) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep))
    (r : Result) (h : check P F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ Claim tin tout := by
  unfold check at h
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
  next c hc =>
  have h0 : Inv ({ store := if byRef = true then FI else ∅ } : CS) := by
    refine ⟨?_, FactsOk.empty _, MemoOk.empty _, by simp⟩
    cases byRef
    · exact StoreOk.empty
    · exact hFIok
  obtain ⟨hinv, hsub⟩ := steps_ok hP h0 hc
  split at h
  · simp at h
  -- the output binding, common to both inputs
  have hbout : ¬ ((teqList c.store FO (FO.size + 1) ∅ (c.qs.map (·.2)) F.outRoots.toList).isNone = true) →
      All2 (fun y u => c.store.term? y = some u) (c.qs.map (·.2)) tout := by
    intro hb
    obtain ⟨m, hm⟩ := some_of_not_none hb
    obtain ⟨-, hall⟩ := teqList_ok (teq_ok hinv.store hFOok _) _ _ _ _ (MemoT.empty _ _) hm
    exact All2.trans (fun _ _ _ (h1 : SameT c.store FO _ _) (h2 : FO.term? _ = some _) => by
      obtain ⟨t, ht1, ht2⟩ := h1; rw [ht2] at h2; cases h2; exact ht1) hall hrout
  have hfin : All2 (fun x t => c.store.term? x = some t) (c.qs.map (·.1)) tin →
      ¬ ((teqList c.store FO (FO.size + 1) ∅ (c.qs.map (·.2)) F.outRoots.toList).isNone = true) →
      Claim tin tout := by
    intro hi ho I
    have hq := all2_of_pairs hinv.qs
    rw [meaning_eq (all2_eqT hi (hbout ho) hq) I]
  split at h
  · -- by reference: q's input roots are the file's roots
    next hbr =>
    subst hbr
    split at h
    · simp at h
    next hids =>
    have hids' : c.qs.map (·.1) = F.inRoots.toList := by simpa using hids
    split at h
    · simp at h
    next ho =>
    refine hfin ?_ ho
    rw [hids']
    simp only [ite_true] at hsub
    exact hrin.imp fun _ _ h => hsub.term? h
  · split at h
    · simp at h
    next hi =>
    split at h
    · simp at h
    next ho =>
    refine hfin ?_ ho
    obtain ⟨m, hm⟩ := some_of_not_none hi
    obtain ⟨-, hall⟩ := teqList_ok (teq_ok hinv.store hFIok _) _ _ _ _ (MemoT.empty _ _) hm
    exact All2.trans (fun _ _ _ (h1 : SameT c.store FI _ _) (h2 : FI.term? _ = some _) => by
      obtain ⟨t, ht1, ht2⟩ := h1; rw [ht2] at h2; cases h2; exact ht1) hall hrin

/-- Without class procedures (`Procs.none`: every class step rejected)
the theorem has no hypothesis. -/
theorem check_sound_none (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep)) (r : Result)
    (h : check Procs.none F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ Claim tin tout :=
  check_sound Procs.none Procs.none_sound F byRef log r h tin tout hin hout

end ArenaReplay.V
