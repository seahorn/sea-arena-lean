-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The verdict `checked` of `sea-arena-vcheck` (docs/Proof.md): the executable
is a run of `check P` for any `Procs` P; when no step used the procedure
of a class that P does not call verified (the counter `unchecked` is empty),
`check P.restrict` accepts the same log with the same result, so the
claim holds under the soundness of the verified classes alone
(`check_sound_checked`).
-/
import ArenaReplay.V.Ack
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

theorem bump_isEmpty (m : HashMap String Nat) (k : String) (n : Nat) :
    (bump m k n).isEmpty = false := by
  simp [bump]

/-- A step either does not depend on the procedures of the classes that
P does not call verified, or leaves `unchecked` non-empty. -/
theorem step_restrict_or {P : Procs} {c c' : CS} {ls : Nat × EStep} (h : step P c ls = .ok c') :
    step P.restrict c ls = .ok c' ∨ c'.stats.unchecked.isEmpty = false := by
  obtain ⟨line, s⟩ := ls
  unfold step at h ⊢
  simp only at h ⊢
  split at h
  · simp at h
  next hq =>
  split
  · contradiction
  cases s <;> dsimp only at h ⊢
  case e a b cls rule hints adv view =>
    split at h
    · split at h
      · simp at h
      next h1 =>
      split at h
      · simp at h
      next h2 =>
      split at h
      · simp at h
      next V hV =>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      cases cls <;> dsimp only at h ⊢
      case eval =>
        split at h
        · exact Or.inl h
        · next r hr =>
          split at h
          · next hok =>
            simp only [Except.ok.injEq] at h; subst h
            by_cases hv : P.verified .eval = true
            · left; simp_all [Procs.restrict]
            · right; simp [hv, bump_isEmpty]
          · simp at h
      all_goals
        split at h
        · simp at h
        rename_i hok
        simp only [Except.ok.injEq] at h
        subst h
      case ac o =>
        by_cases hv : P.verified (.ac o) = true
        · left; simp_all [Procs.restrict]
        · right; simp [hv, bump_isEmpty]
      case lin =>
        by_cases hv : P.verified .lin = true
        · left; simp_all [Procs.restrict]
        · right; simp [hv, bump_isEmpty]
      case slice =>
        by_cases hv : P.verified .slice = true
        · left; simp_all [Procs.restrict]
        · right; simp [hv, bump_isEmpty]
      case bool =>
        by_cases hv : P.verified .bool = true
        · left; simp_all [Procs.restrict]
        · right; simp [hv, bump_isEmpty]
      case subst =>
        by_cases hv : P.verified .subst = true
        · left; simp_all [Procs.restrict]
        · right; simp [hv, bump_isEmpty]
      case cmp =>
        by_cases hv : P.verified .cmp = true
        · left; simp_all [Procs.restrict]
        · right; simp [hv, bump_isEmpty]
      case array =>
        by_cases hv : P.verified .array = true
        · left; simp_all [Procs.restrict]
        · right; simp [hv, bump_isEmpty]
    · simp at h
    · simp at h
  case f k args ints rule hints view =>
    split at h
    · simp at h
    next h1 =>
    split at h
    · simp at h
    next h2 =>
    split at h
    · simp at h
    next h3 =>
    split at h
    · simp at h
    next V hV =>
    split at h
    · simp at h
    next hok =>
    simp only [Except.ok.injEq] at h
    subst h
    by_cases hv : P.verifiedF = true
    · left; simp [Procs.restrict, h1, h2, h3, hv, hok]
    · right; simp [hv, bump_isEmpty]
  all_goals exact Or.inl h

/-- A step keeps `unchecked` or leaves it non-empty. -/
theorem step_unchecked {P : Procs} {c c' : CS} {ls : Nat × EStep} (h : step P c ls = .ok c') :
    c'.stats.unchecked = c.stats.unchecked ∨ c'.stats.unchecked.isEmpty = false := by
  obtain ⟨line, s⟩ := ls
  unfold step at h
  simp only at h
  split at h
  · simp at h
  cases s <;> dsimp only at h <;> (repeat' split at h) <;> (try simp at h) <;>
    (try (obtain rfl := h; simp [bump_isEmpty]))

theorem steps_unchecked {P : Procs} {c c' : CS} {l : List (Nat × EStep)} (h : steps P c l = .ok c')
    (hc : c.stats.unchecked.isEmpty = false) : c'.stats.unchecked.isEmpty = false := by
  induction l generalizing c with
  | nil => simp only [steps, Except.ok.injEq] at h; exact h ▸ hc
  | cons s l ih =>
    simp only [steps] at h
    split at h
    · next c1 h1 =>
      exact ih h (by rcases step_unchecked h1 with e | e <;> simp_all)
    · simp at h

/-- The steps that P accepts with `unchecked` empty, `P.restrict` accepts
with the same state. -/
theorem steps_restrict {P : Procs} {c c' : CS} {l : List (Nat × EStep)}
    (h : steps P c l = .ok c') (he : c'.stats.unchecked.isEmpty = true) :
    steps P.restrict c l = .ok c' := by
  induction l generalizing c with
  | nil => simpa only [steps] using h
  | cons s l ih =>
    simp only [steps] at h ⊢
    split at h
    · next c1 h1 =>
      have he1 : c1.stats.unchecked.isEmpty = true := by
        cases e : c1.stats.unchecked.isEmpty
        · have := steps_unchecked h e; simp_all
        · rfl
      rcases step_restrict_or h1 with h1' | h1'
      · rw [h1']; exact ih h
      · simp_all
    · simp at h

/-- The verdict `checked`: a log that `check P` accepts with `unchecked`
empty (no step of a class P does not call verified) is accepted by `check
P.restrict`, with the same result. -/
theorem check_restrict (P : Procs) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep))
    (r : Result) (h : check P F byRef log = .ok r)
    (he : r.cs.stats.unchecked.isEmpty = true) : check P.restrict F byRef log = .ok r := by
  unfold check at h ⊢
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h ⊢
  cases hI : ofFile F.inSteps F.inRoots <;> simp only [hI] at h ⊢
  · simp at h
  cases hO : ofFile F.outSteps F.outRoots <;> simp only [hO] at h ⊢
  · simp at h
  cases hFI : loadSteps ∅ F.inSteps.toList <;> simp only [hFI] at h ⊢
  · simp at h
  cases hFO : loadSteps ∅ F.outSteps.toList <;> simp only [hFO] at h ⊢
  · simp at h
  next FI FO =>
  cases hs : steps P { store := if byRef = true then FI else ∅, ptr := F.ptr } log.toList <;>
    simp only [hs] at h
  · split at h <;> (try simp at h) <;> split at h <;> simp at h
  next c =>
  have hc : r.cs = c := by
    (repeat' split at h) <;> (try simp at h) <;> (try (obtain rfl := h; rfl))
  rw [steps_restrict hs (hc ▸ he)]
  exact h

/-- What `sea-arena-vcheck` prints as `checked`: the claim, under the
soundness of the procedures P calls verified only. -/
theorem check_sound_checked (P : Procs) (hP : P.restrict.Sound) (F : Terms.Files) (byRef : Bool)
    (log : Array (Nat × EStep)) (r : Result)
    (h : check P F byRef log = .ok r) (he : r.cs.stats.unchecked.isEmpty = true)
    (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut :=
  check_sound P.restrict hP F byRef log r (check_restrict P F byRef log r h he) tin tout hin hout

/-- `Procs.unverified` calls no class verified: its restriction rejects
every class step. -/
theorem Procs.unverified_restrict_sound : Procs.unverified.restrict.Sound := by
  refine ⟨fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x <;> simp [Procs.restrict, Procs.unverified]

end ArenaReplay.V
