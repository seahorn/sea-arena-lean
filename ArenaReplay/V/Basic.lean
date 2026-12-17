-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Lemmas on the semantics (`Sem`) that the soundness proof of the checker
uses: equality of terms under every interpretation (`EqT`), congruence,
`iff` as `=` on Booleans, and the evaluation of ground terms by
`Sem.evalOp` at the carrier `Unit` (the class eval).
-/
import ArenaReplay.Sem.Denote
set_option autoImplicit false
namespace ArenaReplay.V
open Sem

/-- A term's value with its sort, under I. -/
abbrev val (I : Interp) (t : Term) : Arg I.U := ⟨t.srt, denote I t⟩

/-- Two terms are equal under every interpretation: one sort and one
value (an equality of sigma pairs). -/
def EqT (s t : Term) : Prop := ∀ I : Interp, val I s = val I t

theorem EqT.refl (t : Term) : EqT t t := fun _ => rfl
theorem EqT.symm {s t : Term} (h : EqT s t) : EqT t s := fun I => (h I).symm
theorem EqT.trans {s t u : Term} (h : EqT s t) (h' : EqT t u) : EqT s u := fun I => (h I).trans (h' I)
theorem EqT.srt {s t : Term} (h : EqT s t) : s.srt = t.srt := by
  have := h ⟨Unit, (), inferInstance, fun _ s => default, fun _ r _ => default⟩
  exact congrArg Sigma.fst this

/-- Pairwise: a relation holds between the elements of two lists of one
length. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b l l'} : R a b → All2 R l l' → All2 R (a :: l) (b :: l')

theorem All2.length {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem All2.imp {α β : Type} {R R' : α → β → Prop} (f : ∀ a b, R a b → R' a b) {l : List α} {l' : List β}
    (h : All2 R l l') : All2 R' l l' := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (f _ _ hab) ih

theorem All2.trans {α β γ : Type} {R : α → β → Prop} {R' : β → γ → Prop} {R'' : α → γ → Prop}
    (f : ∀ a b c, R a b → R' b c → R'' a c) {l : List α} {l' : List β} {l'' : List γ}
    (h : All2 R l l') (h' : All2 R' l' l'') : All2 R'' l l'' := by
  induction h generalizing l'' with
  | nil => cases h'; exact .nil
  | cons hab _ ih => cases h' with
    | cons hbc t => exact .cons (f _ _ _ hab hbc) (ih t)

theorem All2.eq {α : Type} {l l' : List α} (h : All2 (· = ·) l l') : l = l' := by
  induction h with
  | nil => rfl
  | cons hab _ ih => subst hab; rw [ih]

theorem All2.map_eq {α β γ : Type} {f : α → γ} {g : β → γ} {l : List α} {l' : List β}
    (h : All2 (fun a b => f a = g b) l l') : l.map f = l'.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hab, ih]

theorem denoteArgs_eq (I : Interp) (l : List Term) : denote.denoteArgs I l = l.map (val I) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [denote.denoteArgs, ih]

theorem denote_node (I : Interp) (o : Op) (s : Srt) (ts : List Term) :
    denote I (.node o s ts) = evalOp I.atom I.fn o s (ts.map (val I)) := by
  rw [denote, denoteArgs_eq]

theorem map_val_eq {ts us : List Term} (h : All2 EqT ts us) (I : Interp) : ts.map (val I) = us.map (val I) := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [ih, hab I]

/-- Congruence: one operator and sort over pairwise equal arguments. -/
theorem EqT.cong (o : Op) (s : Srt) {ts us : List Term} (h : All2 EqT ts us) :
    EqT (.node o s ts) (.node o s us) := by
  intro I
  simp only [val, Term.srt, denote_node, map_val_eq h I]

theorem evalOp_iff_eq {U : Type} [Inhabited U] [DecidableEq U] (atom : String → (s : Srt) → s.Val U)
    (fn : String → (r : Srt) → List (Arg U) → r.Val U) (p q : Arg U) (hp : p.1 = .bool) (hq : q.1 = .bool) :
    evalOp atom fn .iff .bool [p, q] = evalOp atom fn .eq .bool [p, q] := by
  rcases p with ⟨sp, p⟩; rcases q with ⟨sq, q⟩
  simp only at hp hq; subst hp; subst hq
  simp only [evalOp, boolOp, Arg.beq]
  cases p <;> cases q <;> rfl

/-- `iff` is `=` on two Booleans. -/
theorem EqT.iff_eq (s : Srt) {ts us : List Term} (hok : opOk .iff s (ts.map Term.srt) = true)
    (h : All2 EqT ts us) : EqT (.node .iff s ts) (.node .eq s us) := by
  refine EqT.trans (EqT.cong .iff s h) ?_
  have hs : s = .bool := by
    simp [opOk] at hok; exact hok.2.1
  have hts : ts.map Term.srt = [.bool, .bool] := by
    simp [opOk] at hok; exact hok.2.2
  have hus : us.map Term.srt = [.bool, .bool] := by
    rw [← hts]; exact (All2.map_eq (h.imp fun a b hab => EqT.srt hab)).symm
  subst hs
  intro I
  match us, hus with
  | [x, y], hus =>
    simp only [List.map, List.cons.injEq] at hus
    simp only [val, Term.srt, denote_node, List.map]
    rw [evalOp_iff_eq _ _ _ _ hus.1 hus.2.1]
  | [], hus | [_], hus | _ :: _ :: _ :: _, hus => simp at hus

/-! ## Ground values: `Sem.evalOp` at the carrier `Unit`

The class eval computes values as `Arg Unit`. A value of sort bool or
bv w is the same at every carrier: `up` carries it to `Arg U`, and
`Sem.evalOp` commutes with `up` for every operator but the foreign ones
(`atom`, `app`) on arguments that are not of sort `other`. -/

def upVal {U : Type} [Inhabited U] : (s : Srt) → s.Val Unit → s.Val U
  | .bool, b => b
  | .bv _, x => x
  | .other, _ => default
  | .array _ _, f => f

def up {U : Type} [Inhabited U] (a : Arg Unit) : Arg U := ⟨a.1, upVal a.1 a.2⟩

section
variable {U : Type} [Inhabited U]

@[simp] theorem up_fst (a : Arg Unit) : (up a : Arg U).1 = a.1 := rfl

@[simp] theorem bool_up (a : Arg Unit) : Arg.bool (up a : Arg U) = Arg.bool a := by
  rcases a with ⟨s, v⟩; cases s <;> rfl

@[simp] theorem bv_up (w : Nat) (a : Arg Unit) : Arg.bv w (up a : Arg U) = Arg.bv w a := by
  rcases a with ⟨s, v⟩
  cases s with
  | bv w' =>
    by_cases h : w' = w
    · subst h; simp [up, upVal, Arg.bv, Arg.as]; rfl
    · simp [up, upVal, Arg.bv, Arg.as, h]; rfl
  | _ => rfl

theorem bvsOf_up (l : List (Arg Unit)) : bvsOf (l.map up : List (Arg U)) = bvsOf l := by
  simp [bvsOf, List.map_map, Function.comp_def]

theorem cmpOp_up (o : Op) (l : List (Arg Unit)) : cmpOp o (l.map up : List (Arg U)) = cmpOp o l := by
  match l with
  | [a, b] => simp [cmpOp]
  | [] => simp [cmpOp]
  | [a] => simp [cmpOp]
  | _ :: _ :: _ :: _ => simp [cmpOp]

theorem bvOp_up (o : Op) (w : Nat) (l : List (Arg Unit)) :
    bvOp o w (l.map up : List (Arg U)) = bvOp o w l := by
  have h1 : (l.map up : List (Arg U)).map (Arg.bv w) = l.map (Arg.bv w) := by
    simp [List.map_map, Function.comp_def]
  unfold bvOp
  rw [h1, bvsOf_up]
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases o <;> simp
end

variable {U : Type} [Inhabited U] [DecidableEq U]

theorem beq_up (a b : Arg Unit) (ha : a.1 ≠ .other) : Arg.beq (up a : Arg U) (up b) = Arg.beq a b := by
  rcases a with ⟨s, v⟩; rcases b with ⟨t, x⟩
  cases s with
  | other => exact absurd rfl ha
  | bool => cases t <;> rfl
  | array i e =>
    cases t with
    | array i' e' =>
      by_cases h : i = i' ∧ e = e'
      · obtain ⟨rfl, rfl⟩ := h; rfl
      · have h' : ¬ (Srt.array i e = Srt.array i' e') := fun hh => h (by cases hh; exact ⟨rfl, rfl⟩)
        simp only [up, upVal, Arg.beq, h', dite_false]; exact dif_neg h'
    | _ => rfl
  | bv w =>
    cases t with
    | bv w' =>
      by_cases h : w = w'
      · subst h; simp [up, upVal, Arg.beq]; exact decide_eq_decide.mpr Iff.rfl
      · simp [up, upVal, Arg.beq, h]
    | _ => rfl

theorem boolOp_up (o : Op) (l : List (Arg Unit)) (hl : ∀ a ∈ l, a.1 ≠ .other) :
    boolOp o (l.map up : List (Arg U)) = boolOp o l := by
  have h1 : (l.map up : List (Arg U)).map Arg.bool = l.map Arg.bool := by
    simp [List.map_map, Function.comp_def]
  unfold boolOp
  rw [h1, cmpOp_up]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> cases o <;> simp [beq_up, hl]


section
variable {U : Type} [Inhabited U] [DecidableEq U]

/-- Not a foreign operator and not ite: `evalOp` reads its arguments
through `boolOp` / `bvOp` only. -/
def plainOp (o : Op) : Bool := match o with
  | .atom _ | .app _ | .ite | .select | .store | .constArray | .ptr _ _ => false
  | _ => true

theorem evalOp_up_bool (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)
    (atom' : String → (s : Srt) → s.Val Unit) (fn' : String → (r : Srt) → List (Arg Unit) → r.Val Unit)
    (o : Op) (ho : plainOp o = true) (vs : List (Arg Unit)) (hl : ∀ a ∈ vs, a.1 ≠ .other) :
    evalOp atom fn o .bool (vs.map up) = evalOp atom' fn' o .bool vs := by
  cases o <;> simp_all [plainOp, evalOp, boolOp_up] <;> rfl

theorem evalOp_up_bv (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)
    (atom' : String → (s : Srt) → s.Val Unit) (fn' : String → (r : Srt) → List (Arg Unit) → r.Val Unit)
    (o : Op) (ho : plainOp o = true) (w : Nat) (vs : List (Arg Unit)) :
    evalOp atom fn o (.bv w) (vs.map up) = evalOp atom' fn' o (.bv w) vs := by
  cases o <;> simp_all [plainOp, evalOp, bvOp_up] <;> rfl

/-- `evalOp` commutes with `up` (the class eval's values are the
semantics' values at every carrier). -/
theorem evalOp_up (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)
    (atom' : String → (s : Srt) → s.Val Unit) (fn' : String → (r : Srt) → List (Arg Unit) → r.Val Unit)
    (o : Op) (ho : plainOp o = true) (s : Srt) (hs : s ≠ .other) (vs : List (Arg Unit))
    (hl : ∀ a ∈ vs, a.1 ≠ .other) :
    (⟨s, evalOp atom fn o s (vs.map up)⟩ : Arg U) = up ⟨s, evalOp atom' fn' o s vs⟩ := by
  cases s with
  | bool => simp only [up, upVal]; rw [evalOp_up_bool _ _ atom' fn' o ho vs hl]
  | bv w => simp only [up, upVal]; rw [evalOp_up_bv _ _ atom' fn' o ho w vs]
  | other => exact absurd rfl hs
  | array i e => cases o <;> simp_all [plainOp, evalOp, up, upVal] <;> rfl

theorem evalOp_ite (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)
    (s : Srt) (c a b : Arg U) :
    evalOp atom fn .ite s [c, a, b] = if c.bool then a.as s else b.as s := rfl

omit [DecidableEq U] in
theorem sigma_as {s : Srt} (a : Arg U) (h : a.1 = s) : (⟨s, a.as s⟩ : Arg U) = a := by
  rcases a with ⟨t, v⟩
  simp only at h; subst h
  simp [Arg.as]
end


/-! ## Atoms of a term and the claim up to hidden atoms (drops) -/

mutual
/-- The atom symbol y (name, sort) occurs in t. -/
def _root_.ArenaReplay.Sem.Term.hasAtom (y : String × Srt) : Term → Bool
  | .node o s args => (o == .atom y.1 && s == y.2) || ArenaReplay.Sem.Term.hasAtomL y args

def _root_.ArenaReplay.Sem.Term.hasAtomL (y : String × Srt) : List Term → Bool
  | [] => false
  | t :: ts => ArenaReplay.Sem.Term.hasAtom y t || ArenaReplay.Sem.Term.hasAtomL y ts
end

theorem hasAtomL_iff (y : String × Srt) (ts : List Term) :
    Term.hasAtomL y ts = true ↔ ∃ t ∈ ts, t.hasAtom y = true := by
  induction ts with
  | nil => simp [Term.hasAtomL]
  | cons t ts ih => rw [Term.hasAtomL, Bool.or_eq_true, ih]; simp

theorem hasAtom_node (y : String × Srt) (o : Op) (s : Srt) (ts : List Term) :
    (Term.node o s ts).hasAtom y = true ↔ (o = .atom y.1 ∧ s = y.2) ∨ ∃ t ∈ ts, t.hasAtom y = true := by
  rw [Term.hasAtom, Bool.or_eq_true, hasAtomL_iff]
  simp

theorem evalOp_atoms {U : Type} [Inhabited U] [DecidableEq U] (atom atom' : String → (s : Srt) → s.Val U)
    (fn : String → (r : Srt) → List (Arg U) → r.Val U) (o : Op) (s : Srt) (vs : List (Arg U))
    (h : ∀ n, o = .atom n → atom' n s = atom n s) : evalOp atom' fn o s vs = evalOp atom fn o s vs := by
  cases o <;> first | rfl | exact h _ rfl

mutual
/-- A term's value depends only on the atoms that occur in it. -/
theorem denote_atoms (I : Interp) (atom : String → (s : Srt) → s.Val I.U) :
    ∀ t : Term, (∀ n s, t.hasAtom (n, s) = true → atom n s = I.atom n s) →
      denote { I with atom := atom } t = denote I t
  | .node o s args, h => by
    have ha : denote.denoteArgs { I with atom := atom } args = denote.denoteArgs I args :=
      denoteArgs_atoms I atom args fun t ht n s' hn => h n s' ((hasAtom_node _ _ _ _).mpr (.inr ⟨t, ht, hn⟩))
    simp only [denote]
    rw [ha]
    exact evalOp_atoms _ _ _ _ _ _ fun n hn => h n s ((hasAtom_node _ _ _ _).mpr (.inl ⟨hn, rfl⟩))

theorem denoteArgs_atoms (I : Interp) (atom : String → (s : Srt) → s.Val I.U) :
    ∀ ts : List Term, (∀ t ∈ ts, ∀ n s, t.hasAtom (n, s) = true → atom n s = I.atom n s) →
      denote.denoteArgs { I with atom := atom } ts = denote.denoteArgs I ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [denote.denoteArgs]
    rw [denote_atoms I atom t (h t (by simp)), denoteArgs_atoms I atom ts fun u hu => h u (by simp [hu])]
end

theorem val_atoms (I : Interp) (atom : String → (s : Srt) → s.Val I.U) (t : Term)
    (h : ∀ n s, t.hasAtom (n, s) = true → atom n s = I.atom n s) :
    val { I with atom := atom } t = val I t := by
  show (⟨t.srt, denote { I with atom := atom } t⟩ : Arg I.U) = ⟨t.srt, denote I t⟩
  rw [denote_atoms I atom t h]

theorem holds_atoms (I : Interp) (atom : String → (s : Srt) → s.Val I.U) (t : Term)
    (h : ∀ n s, t.hasAtom (n, s) = true → atom n s = I.atom n s) :
    holds { I with atom := atom } t = holds I t :=
  congrArg Arg.bool (val_atoms I atom t h)

/-- t and u are related by a drop of the atoms X: t implies u under every
interpretation, and every interpretation of u extends to one of t that
agrees with it outside X. -/
def WeakT (t u : Term) (X : List (String × Srt)) : Prop :=
  ∀ I : Interp, (holds I t = true → holds I u = true) ∧
    (holds I u = true → ∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧ holds { I with atom := atom } t = true)

theorem WeakT.ofEq {t u : Term} (h : EqT t u) : WeakT t u [] := by
  intro I
  have e : holds I t = holds I u := congrArg Arg.bool (h I)
  exact ⟨fun ht => e ▸ ht, fun hu => ⟨I.atom, fun _ _ _ => rfl, e ▸ hu⟩⟩

theorem WeakT.trans {t u v : Term} {X Y : List (String × Srt)} (h1 : WeakT t u X) (h2 : WeakT u v Y) :
    WeakT t v (X ++ Y) := by
  intro I
  refine ⟨fun ht => (h2 I).1 ((h1 I).1 ht), fun hv => ?_⟩
  obtain ⟨atom1, hag1, hu⟩ := (h2 I).2 hv
  obtain ⟨atom2, hag2, ht⟩ := (h1 { I with atom := atom1 }).2 hu
  refine ⟨atom2, fun n s hn => ?_, ht⟩
  simp only [List.mem_append, not_or] at hn
  exact (hag2 n s hn.1).trans (hag1 n s hn.2)

/-- t's value does not depend on the atoms that satisfy mem: changing
them leaves it unchanged under every interpretation. -/
def Indep (mem : String × Srt → Prop) (t : Term) : Prop :=
  ∀ (I : Interp) (atom : String → (s : Srt) → s.Val I.U),
    (∀ n s, ¬ mem (n, s) → atom n s = I.atom n s) → val { I with atom := atom } t = val I t

theorem Indep.ofFree {mem : String × Srt → Prop} {t : Term} (h : ∀ y, mem y → t.hasAtom y = false) :
    Indep mem t := by
  intro I atom hag
  apply val_atoms
  intro n s hn
  apply hag
  intro hm
  rw [h _ hm] at hn; cases hn

theorem Indep.ofEqT {mem : String × Srt → Prop} {t u : Term} (e : EqT t u) (h : Indep mem u) : Indep mem t := by
  intro I atom hag
  rw [e, e I]; exact h I atom hag

theorem Indep.mono {mem mem' : String × Srt → Prop} (hm : ∀ y, mem' y → mem y) {t : Term}
    (h : Indep mem t) : Indep mem' t := by
  intro I atom hag
  exact h I atom fun n s hn => hag n s fun h' => hn (hm _ h')

theorem Indep.holds {mem : String × Srt → Prop} {t : Term} (h : Indep mem t) (I : Interp)
    (atom : String → (s : Srt) → s.Val I.U) (hag : ∀ n s, ¬ mem (n, s) → atom n s = I.atom n s) :
    holds { I with atom := atom } t = holds I t :=
  congrArg Arg.bool (h I atom hag)

/-- A node over independent arguments, not an atom of mem, is independent. -/
theorem Indep.node {mem : String × Srt → Prop} {o : Op} {s : Srt} {ts : List Term}
    (ho : ∀ n, o = .atom n → ¬ mem (n, s)) (hts : ∀ t ∈ ts, Indep mem t) : Indep mem (.node o s ts) := by
  intro I atom hag
  show (⟨s, denote { I with atom := atom } (.node o s ts)⟩ : Arg I.U) = ⟨s, denote I (.node o s ts)⟩
  rw [denote_node, denote_node]
  have hm : ts.map (val { I with atom := atom }) = ts.map (val I) :=
    List.map_congr_left fun t ht => hts t ht I atom hag
  rw [hm]
  congr 1
  exact evalOp_atoms _ _ _ _ _ _ fun n hn => hag n s (ho n hn)

/-- The relation the checker composes root by root: the input implies the
output, and every interpretation of the output extends to one of the
input agreeing outside X. With no atom of X in the output it is
`ClaimUpTo` (`claimUpTo_of_claimW`). -/
def ClaimW (input output : TermFile) (X : List (String × Srt)) : Prop :=
  ∀ I : Interp, (meaning I input = true → meaning I output = true) ∧
    (meaning I output = true → ∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧ meaning { I with atom := atom } input = true)

theorem WeakT.trans_eq {t u v : Term} {X : List (String × Srt)} (h : WeakT t u X) (e : EqT u v) :
    WeakT t v X := by
  have := h.trans (WeakT.ofEq e)
  simpa using this

theorem claimW_nil : ClaimW [] [] [] := by
  intro I
  exact ⟨fun _ => rfl, fun _ => ⟨I.atom, fun _ _ _ => rfl, rfl⟩⟩

/-- One more root: its own drop, and the claim of the other roots, when
the other roots' hidden atoms are not in its output and its hidden atoms
are not in the other roots' inputs. -/
theorem claimW_cons {ti to : Term} {tin tout : TermFile} {X Xr : List (String × Srt)}
    (hw : WeakT ti to X) (hr : ClaimW tin tout Xr)
    (h1 : Indep (· ∈ Xr) to) (h2 : ∀ t ∈ tin, Indep (· ∈ X) t) :
    ClaimW (ti :: tin) (to :: tout) (X ++ Xr) := by
  intro I
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [meaning, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨(hw I).1 h.1, (hr I).1 h.2⟩
  · simp only [meaning, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨atom1, hag1, hin1⟩ := (hr I).2 h.2
    have hto : holds { I with atom := atom1 } to = true := by
      rw [h1.holds I atom1 hag1]
      exact h.1
    obtain ⟨atom2, hag2, hti⟩ := (hw { I with atom := atom1 }).2 hto
    refine ⟨atom2, fun n s hn => ?_, ?_⟩
    · simp only [List.mem_append, not_or] at hn
      exact (hag2 n s hn.1).trans (hag1 n s hn.2)
    · simp only [meaning, List.all_cons, Bool.and_eq_true]
      refine ⟨hti, List.all_eq_true.mpr fun t ht => ?_⟩
      rw [(h2 t ht).holds { I with atom := atom1 } atom2 hag2]
      exact List.all_eq_true.mp hin1 t ht

/-- The claim with drops: the composed relation, and no atom of X in the
output (the checks at q), so the output's truth does not depend on X. -/
theorem claimUpTo_of_claimW {tin tout : TermFile} {X : List (String × Srt)} (h : ClaimW tin tout X)
    (hfree : ∀ t ∈ tout, Indep (· ∈ X) t) : ClaimUpTo tin tout X := by
  intro I
  refine ⟨(h I).2, fun ⟨atom, hag, hin⟩ => ?_⟩
  have hout := (h { I with atom := atom }).1 hin
  simp only [meaning] at hout ⊢
  refine List.all_eq_true.mpr fun t ht => ?_
  rw [← (hfree t ht).holds I atom hag]
  exact List.all_eq_true.mp hout t ht

theorem claim_of_claimUpTo {tin tout : TermFile} (h : ClaimUpTo tin tout []) : Claim tin tout := by
  intro I
  refine ⟨fun hi => (h I).mpr ⟨I.atom, fun _ _ _ => rfl, hi⟩, fun ho => ?_⟩
  obtain ⟨atom, hag, hm⟩ := (h I).mp ho
  have e : atom = I.atom := funext fun n => funext fun s => hag n s (by simp)
  subst e
  exact hm

/-! ## Hidden atoms on both sides (ack steps) -/

/-- t and u are related with hidden atoms on both sides: every
interpretation of t extends, outside Y, to one of u, and every
interpretation of u extends, outside X, to one of t. -/
def Weak2 (t u : Term) (X Y : List (String × Srt)) : Prop :=
  ∀ I : Interp, (holds I t = true → ∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ Y → atom n s = I.atom n s) ∧ holds { I with atom := atom } u = true) ∧
    (holds I u = true → ∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧ holds { I with atom := atom } t = true)

theorem Weak2.ofWeakT {t u : Term} {X : List (String × Srt)} (h : WeakT t u X) : Weak2 t u X [] := by
  intro I
  exact ⟨fun ht => ⟨I.atom, fun _ _ _ => rfl, (h I).1 ht⟩, (h I).2⟩

theorem Weak2.trans {t u v : Term} {X Y X' Y' : List (String × Srt)} (h1 : Weak2 t u X Y) (h2 : Weak2 u v X' Y') :
    Weak2 t v (X ++ X') (Y ++ Y') := by
  intro I
  refine ⟨fun ht => ?_, fun hv => ?_⟩
  · obtain ⟨a1, hag1, hu⟩ := (h1 I).1 ht
    obtain ⟨a2, hag2, hv⟩ := (h2 { I with atom := a1 }).1 hu
    refine ⟨a2, fun n s hn => ?_, hv⟩
    simp only [List.mem_append, not_or] at hn
    exact (hag2 n s hn.2).trans (hag1 n s hn.1)
  · obtain ⟨a1, hag1, hu⟩ := (h2 I).2 hv
    obtain ⟨a2, hag2, ht⟩ := (h1 { I with atom := a1 }).2 hu
    refine ⟨a2, fun n s hn => ?_, ht⟩
    simp only [List.mem_append, not_or] at hn
    exact (hag2 n s hn.1).trans (hag1 n s hn.2)

/-- The relation the checker composes root by root with hidden atoms on
both sides. -/
def ClaimW2 (input output : TermFile) (X Y : List (String × Srt)) : Prop :=
  ∀ I : Interp, (meaning I input = true → ∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ Y → atom n s = I.atom n s) ∧ meaning { I with atom := atom } output = true) ∧
    (meaning I output = true → ∃ atom : String → (s : Srt) → s.Val I.U,
      (∀ n s, (n, s) ∉ X → atom n s = I.atom n s) ∧ meaning { I with atom := atom } input = true)

theorem claimW2_nil : ClaimW2 [] [] [] [] := by
  intro I
  exact ⟨fun _ => ⟨I.atom, fun _ _ _ => rfl, rfl⟩, fun _ => ⟨I.atom, fun _ _ _ => rfl, rfl⟩⟩

/-- One more root (`claimW_cons` with hidden atoms on the output side too):
the other roots' input-side atoms are not in its output and its own not
in their inputs; the other roots' output-side atoms are not in its input
and its own not in their outputs. -/
theorem claimW2_cons {ti to : Term} {tin tout : TermFile} {X Y Xr Yr : List (String × Srt)}
    (hw : Weak2 ti to X Y) (hr : ClaimW2 tin tout Xr Yr)
    (h1 : Indep (· ∈ Xr) to) (h2 : ∀ t ∈ tin, Indep (· ∈ X) t)
    (h3 : Indep (· ∈ Yr) ti) (h4 : ∀ t ∈ tout, Indep (· ∈ Y) t) :
    ClaimW2 (ti :: tin) (to :: tout) (X ++ Xr) (Y ++ Yr) := by
  intro I
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [meaning, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨atom1, hag1, hout1⟩ := (hr I).1 h.2
    have hti : holds { I with atom := atom1 } ti = true := by
      rw [h3.holds I atom1 hag1]; exact h.1
    obtain ⟨atom2, hag2, hto⟩ := (hw { I with atom := atom1 }).1 hti
    refine ⟨atom2, fun n s hn => ?_, ?_⟩
    · simp only [List.mem_append, not_or] at hn
      exact (hag2 n s hn.1).trans (hag1 n s hn.2)
    · simp only [meaning, List.all_cons, Bool.and_eq_true]
      refine ⟨hto, List.all_eq_true.mpr fun t ht => ?_⟩
      rw [(h4 t ht).holds { I with atom := atom1 } atom2 hag2]
      exact List.all_eq_true.mp hout1 t ht
  · simp only [meaning, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨atom1, hag1, hin1⟩ := (hr I).2 h.2
    have hto : holds { I with atom := atom1 } to = true := by
      rw [h1.holds I atom1 hag1]; exact h.1
    obtain ⟨atom2, hag2, hti⟩ := (hw { I with atom := atom1 }).2 hto
    refine ⟨atom2, fun n s hn => ?_, ?_⟩
    · simp only [List.mem_append, not_or] at hn
      exact (hag2 n s hn.1).trans (hag1 n s hn.2)
    · simp only [meaning, List.all_cons, Bool.and_eq_true]
      refine ⟨hti, List.all_eq_true.mpr fun t ht => ?_⟩
      rw [(h2 t ht).holds { I with atom := atom1 } atom2 hag2]
      exact List.all_eq_true.mp hin1 t ht

theorem meaning_atoms {mem : String × Srt → Prop} {f : TermFile} (h : ∀ t ∈ f, Indep mem t) (I : Interp)
    (atom : String → (s : Srt) → s.Val I.U) (hag : ∀ n s, ¬ mem (n, s) → atom n s = I.atom n s) :
    meaning { I with atom := atom } f = meaning I f := by
  simp only [meaning]
  induction f with
  | nil => rfl
  | cons t f ih =>
    simp only [List.all_cons]
    rw [(h t (by simp)).holds I atom hag, ih fun u hu => h u (by simp [hu])]

/-- The claim with hidden atoms on both sides: the composed relation, no
input-side atom in the output and no output-side atom in the input. -/
theorem claimUpTo2_of_claimW2 {tin tout : TermFile} {X Y : List (String × Srt)} (h : ClaimW2 tin tout X Y)
    (hfree : ∀ t ∈ tout, Indep (· ∈ X) t) (hfreeIn : ∀ t ∈ tin, Indep (· ∈ Y) t) : ClaimUpTo2 tin tout X Y := by
  classical
  intro I
  constructor
  · rintro ⟨aY, hagY, hout⟩
    obtain ⟨aX, hagX, hin⟩ := (h { I with atom := aY }).2 hout
    refine ⟨fun n s => if (n, s) ∈ X then aX n s else I.atom n s, fun n s hn => by simp [hn], ?_⟩
    have e := meaning_atoms hfreeIn { I with atom := fun n s => if (n, s) ∈ X then aX n s else I.atom n s } aX
      (fun n s hn => by
        by_cases hx : (n, s) ∈ X
        · simp [hx]
        · simp only [hx, ite_false]; exact (hagX n s hx).trans (hagY n s hn))
    exact e.symm ▸ hin
  · rintro ⟨aX, hagX, hin⟩
    obtain ⟨aY, hagY, hout⟩ := (h { I with atom := aX }).1 hin
    refine ⟨fun n s => if (n, s) ∈ Y then aY n s else I.atom n s, fun n s hn => by simp [hn], ?_⟩
    have e := meaning_atoms hfree { I with atom := fun n s => if (n, s) ∈ Y then aY n s else I.atom n s } aY
      (fun n s hn => by
        by_cases hy : (n, s) ∈ Y
        · simp [hy]
        · simp only [hy, ite_false]; exact (hagY n s hy).trans (hagX n s hn))
    exact e.symm ▸ hout

theorem claimUpTo_of_claimUpTo2 {tin tout : TermFile} {X : List (String × Srt)} (h : ClaimUpTo2 tin tout X []) :
    ClaimUpTo tin tout X := by
  intro I
  constructor
  · intro ho; exact (h I).1 ⟨I.atom, fun _ _ _ => rfl, ho⟩
  · intro hi
    obtain ⟨atom, hag, hm⟩ := (h I).2 hi
    have e : atom = I.atom := funext fun n => funext fun s => hag n s (by simp)
    subst e
    exact hm

theorem claimUpTo2_of_claimUpTo {tin tout : TermFile} {X : List (String × Srt)} (h : ClaimUpTo tin tout X) :
    ClaimUpTo2 tin tout X [] := by
  intro I
  constructor
  · rintro ⟨atom, hag, hm⟩
    have e : atom = I.atom := funext fun n => funext fun s => hag n s (by simp)
    subst e
    exact (h I).1 hm
  · intro hi; exact ⟨I.atom, fun _ _ _ => rfl, (h I).2 hi⟩

end ArenaReplay.V
