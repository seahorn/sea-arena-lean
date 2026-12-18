-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class procedures `sea-arena-vcheck` runs (docs/Proof.md, "The
verified classes"): ac(op), slice, lin, lin of f steps, bool, subst, cmp and array, all
verified, so no step is counted as unchecked; it is sound without
hypothesis. M5: each of them backed by the fallback (`Procs.vcheckWith`,
docs/Proof.md, "The fallback").
-/
import ArenaReplay.V.AC
import ArenaReplay.V.Slice
import ArenaReplay.V.Bool
import ArenaReplay.V.Subst
import ArenaReplay.V.Cmp
import ArenaReplay.V.Checked
import ArenaReplay.V.Fallback
import ArenaReplay.V.Arr
set_option autoImplicit false
namespace ArenaReplay.V
open Sem

/-- The class lin: its procedure, else bool's at depth d (a lin step that
rests on Boolean structure, e.g. a compare pushed into an ite, or a
compare bool decides by linear forms). Both are sound, so is either. -/
def linOrBool (d : Nat) (x : ClassIn) : Bool := linProc x || boolProcD d x

theorem linOrBool_sound (d : Nat) : ClassSound (linOrBool d) := by
  intro x hS hF hV hh hab h
  simp only [linOrBool, Bool.or_eq_true] at h
  rcases h with h | h
  · exact lin_sound x hS hF hV hh hab h
  · exact boolD_sound d x hS hF hV hh hab h

/-- The verified class procedures (without the fallback: `Procs.vcheckWith`). -/
def Procs.vcheck : Procs :=
  { ac := acProc, lin := linOrBool boolDepth, slice := sliceProc, bool := boolProc,
    linF := linFProc, subst := substProc, cmp := cmpProc, array := fun x => if arrProc x then some true else Option.none,
    verified := fun | .ac _ => true | .lin => true | .slice => true | .bool => true | .eval => true
                    | .subst => true | .cmp => true | .array => true,
    verifiedF := true, decide := linDecide }

/-- A Boolean procedure as an array procedure: accepted steps are its own
(`some true`). -/
theorem ClassSound.tag {p : ClassIn → Bool} (hp : ClassSound p) :
    ClassSound fun x => (if p x then some true else none : Option Bool).isSome := by
  intro x hS hF hV hh hab h
  apply hp x hS hF hV hh hab
  by_cases hx : p x = true
  · exact hx
  · simp [hx] at h

/-- The verified classes of `Procs.vcheck` are sound. -/
theorem Procs.vcheck_restrict_sound : Procs.vcheck.restrict.Sound := by
  refine ⟨fun o => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hS hF hV hh hab h
    simp only [Procs.restrict, Procs.vcheck, Bool.true_and] at h
    exact ac_sound o x hS hF hV hh hab h
  · intro x hS hF hV hh hab h
    simp only [Procs.restrict, Procs.vcheck, Bool.true_and] at h
    exact linOrBool_sound boolDepth x hS hF hV hh hab h
  · intro x hS hF hV hh hab h
    simp only [Procs.restrict, Procs.vcheck, Bool.true_and] at h
    exact slice_sound x hS hF hV hh hab h
  · intro x hS hF hV hh hab h
    simp only [Procs.restrict, Procs.vcheck, Bool.true_and] at h
    exact bool_sound x hS hF hV hh hab h
  · intro x hS hF hV hh hs hw h
    simp only [Procs.restrict, Procs.vcheck, Bool.true_and] at h
    exact linF_sound x hS hF hV hh hs hw h
  · intro x _ _ _ _ _ h
    simp [Procs.restrict, Procs.vcheck] at h
  · intro x hS hF hV hh hab h
    simp only [Procs.restrict, Procs.vcheck, Bool.true_and] at h
    exact subst_sound x hS hF hV hh hab h
  · intro x hS hF hV hh hab h
    simp only [Procs.restrict, Procs.vcheck, Bool.true_and] at h
    exact cmp_sound x hS hF hV hh hab h
  · intro x hS hF hV hh hab h
    simp only [Procs.restrict, Procs.vcheck, ↓reduceIte] at h
    exact arrProc_sound.tag x hS hF hV hh hab h
  · exact linDecide_sound

/-- The verdict `checked` of `sea-arena-vcheck`: no hypothesis. -/
theorem check_sound_vcheck (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep)) (r : Result)
    (h : check Procs.vcheck F byRef log = .ok r) (he : r.cs.stats.unchecked.isEmpty = true)
    (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut :=
  check_sound_checked Procs.vcheck Procs.vcheck_restrict_sound F byRef log r h he tin tout hin hout

/-- Every class procedure of `Procs.vcheck` is sound. -/
theorem Procs.vcheck_sound : Procs.vcheck.Sound :=
  ⟨fun o => ac_sound o, linOrBool_sound boolDepth, slice_sound, bool_sound, linF_sound, fun _ _ _ _ _ _ h => by simp [Procs.vcheck] at h,
    subst_sound, cmp_sound, arrProc_sound.tag, linDecide_sound⟩

/-- Every log `sea-arena-vcheck` accepts: no hypothesis, whatever the
counter `unchecked` (which `Procs.vcheck` leaves empty: every class is
verified). -/
theorem check_sound_vcheck_all (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep)) (r : Result)
    (h : check Procs.vcheck F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut :=
  check_sound Procs.vcheck Procs.vcheck_sound F byRef log r h tin tout hin hout

/-! ## The fallback behind every class (M5) -/

/-- Which procedures run (all on by default). Every configuration is
sound (`Procs.vcheckWith_sound`); turning the class procedures off is a
measurement of the fallback alone. -/
structure FbCfg where
  /-- the class procedure of an e class runs -/
  fast : EClass → Bool := fun _ => true
  /-- lin's procedure of f steps runs -/
  fastF : Bool := true
  /-- the fallback runs when the class procedure rejects -/
  fallback : Bool := true
  /-- the depth of bool's decision tree (`boolDepth`; smaller: a
  measurement of the fallback behind a cut-down bool) -/
  boolDepth : Nat := boolDepth

/-- The procedures of `sea-arena-vcheck` with the fallback: each class's
procedure, else the fallback (`V/Fallback.lean`); an eval step the
evaluator rejects goes to the fallback alone. `sat k` is the SAT oracle
of the steps of class k (`ac`, `lin`, `slice`, `bool`, `eval`, `fact`:
one oracle, the executable counts its calls per class). -/
def Procs.vcheckWith (sat : String → SatOracle) (cfg : FbCfg := {}) : Procs :=
  let fb := fun (k : String) x => cfg.fallback && fallback (sat k) x
  { ac := fun o x => (cfg.fast (.ac o) && acProc o x) || fb "ac" x,
    lin := fun x => (cfg.fast .lin && linOrBool cfg.boolDepth x) || fb "lin" x,
    slice := fun x => (cfg.fast .slice && sliceProc x) || fb "slice" x,
    bool := fun x => (cfg.fast .bool && boolProcD cfg.boolDepth x) || fb "bool" x,
    linF := fun x => (cfg.fastF && linFProc x) || (cfg.fallback && fallbackF (sat "fact") x),
    eval := fb "eval",
    subst := fun x => (cfg.fast .subst && substProc x) || fb "subst" x,
    cmp := fun x => (cfg.fast .cmp && cmpProc x) || fb "cmp" x,
    array := fun x => if cfg.fast .array && arrProc x then some true
      else if fb "array" x then some false else Option.none,
    verified := Procs.vcheck.verified,
    verifiedF := true,
    withFallback := cfg.fallback,
    decide := linDecide }

/-- A class procedure or the fallback. -/
theorem ClassSound.or_fallback {p : ClassIn → Bool} (hp : ClassSound p) (sat : SatOracle) (b c : Bool) :
    ClassSound fun x => (b && p x) || (c && fallback sat x) := by
  intro x hS hF hV hh hab h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact hp x hS hF hV hh hab h
  · exact fallback_sound sat x hS hF hV hh hab h

/-- Every procedure of `Procs.vcheckWith` is sound, for every oracle and
configuration. -/
theorem Procs.vcheckWith_sound (sat : String → SatOracle) (cfg : FbCfg) : (Procs.vcheckWith sat cfg).Sound := by
  refine ⟨fun o => (ac_sound o).or_fallback _ _ _, (linOrBool_sound _).or_fallback _ _ _,
    slice_sound.or_fallback _ _ _, (boolD_sound _).or_fallback _ _ _, ?_, ?_,
    subst_sound.or_fallback _ _ _, cmp_sound.or_fallback _ _ _, ?_, linDecide_sound⟩
  · intro x hS hF hV hh hs hw h
    simp only [Procs.vcheckWith, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact linF_sound x hS hF hV hh hs hw h
    · exact fallbackF_sound _ x hS hF hV hh hs hw h
  · intro x hS hF hV hh hab h
    simp only [Procs.vcheckWith, Bool.and_eq_true] at h
    exact fallback_sound _ x hS hF hV hh hab h.2
  · intro x hS hF hV hh hab h
    simp only [Procs.vcheckWith] at h
    by_cases h1 : (cfg.fast .array && arrProc x) = true
    · simp only [Bool.and_eq_true] at h1
      exact arrProc_sound x hS hF hV hh hab h1.2
    · rw [if_neg h1] at h
      by_cases h2 : (cfg.fallback && fallback (sat "array") x) = true
      · simp only [Bool.and_eq_true] at h2
        exact fallback_sound _ x hS hF hV hh hab h2.2
      · rw [if_neg h2] at h
        simp at h

/-- Every log `sea-arena-vcheck` accepts (the class procedures and the
fallback, any SAT oracle): no hypothesis. -/
theorem check_sound_vcheckWith (sat : String → SatOracle) (cfg : FbCfg) (F : Terms.Files) (byRef : Bool)
    (log : Array (Nat × EStep)) (r : Result)
    (h : check (Procs.vcheckWith sat cfg) F byRef log = .ok r) (tin tout : TermFile)
    (hin : ofFile F.inSteps F.inRoots = .ok tin) (hout : ofFile F.outSteps F.outRoots = .ok tout) :
    TermFile.wf tin = true ∧ TermFile.wf tout = true ∧ ClaimUpTo2 tin tout r.hidden r.hiddenOut :=
  check_sound _ (Procs.vcheckWith_sound sat cfg) F byRef log r h tin tout hin hout

end ArenaReplay.V
