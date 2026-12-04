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
  | .atom _ | .app _ | .ite => false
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

theorem evalOp_ite (atom : String → (s : Srt) → s.Val U) (fn : String → (r : Srt) → List (Arg U) → r.Val U)
    (s : Srt) (c a b : Arg U) :
    evalOp atom fn .ite s [c, a, b] = if c.bool then a.as s else b.as s := rfl

omit [DecidableEq U] in
theorem sigma_as {s : Srt} (a : Arg U) (h : a.1 = s) : (⟨s, a.as s⟩ : Arg U) = a := by
  rcases a with ⟨t, v⟩
  simp only at h; subst h
  simp [Arg.as]
end

end ArenaReplay.V
