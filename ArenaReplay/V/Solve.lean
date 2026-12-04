-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
A certified decision procedure for a whole term file (docs/Backend.md):
the formula "the roots hold" in the fallback's encoding (`BVEnc.lean`, `Fallback.lean`:
one bit-vector variable per node, each node's operator over its
arguments as a local constraint, the atoms of one name and sort one
variable, Ackermann's constraints for foreign nodes) and one bit per
root; Std's bit-blaster, `relabelNat'` and `AIG.toCNF`; an untrusted SAT
solver; Std's verified LRAT checker. `sea-arena-solve` (SolveMain.lean)
runs these functions; the theorems are about them.

- `solve_unsat_sound`: a checked refutation of the formula of a term
  file means the file's roots (`Sem.ofFile`) are unsatisfiable: false
  under every interpretation.
- `solve_sat_sound`: a model checked by evaluating every node of the file
  under an interpretation (`evalNodes`, which computes `Sem.denote` per
  node with a memo) makes the file's roots true under that
  interpretation.
-/
import ArenaReplay.V.Fallback
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std Std.Tactic.BVDecide Std.Sat

/-! ## Expansions

A node is read as its expression over its arguments, and has no
variable of its own and no constraint, when it is

- of sort bv and its operator `BVExpr` expresses without a case split
  (`bvExpr`: numerals, `bvnot`, `bvneg`, `bvadd`, `bvmul`, `bvand`,
  `bvor`, `bvxor`, `bvsub`, `bvurem`, the shifts, `concat`, `extract`,
  `zero_extend`, `sign_extend` as its sign bit's mask appended, and `ite`
  as a bitwise select on its condition's bit);
- of sort bool and its operator is a connective or a predicate that
  `boolDef` expresses (`not`, `and`, `or`, `xor`, `implies`, `iff`,
  Boolean `ite`, `=` and `distinct`, the bv comparisons: a `BoolExpr` over
  the arguments, a comparison or bv equality a `BVPred` literal), and
  the sharing policy lets it (`boolKeep`).

The bv expressions share their arguments' expressions (one object per
node), and Std's bit-blaster caches a `BVExpr` (by its hash and
structural equality), so a shared node is bit-blasted once. Std's
bit-blaster (4.35.0) has no cache for the Boolean layer: it walks a
`BoolExpr` as a tree, so an expanded Boolean node is walked once per path
to it through expanded Boolean readers (its AIG gates are shared by the
AIG's structural hashing; only the walk repeats). `boolKeep` gives a
Boolean node its variable when it would be walked more than T times.
Boolean nodes read as a bv `ite`'s condition keep their variables (the
mask reads the variable's bit), as do atoms, foreign nodes and the
arguments of foreign nodes (read by Ackermann's constraints). Which nodes
are expanded does not matter to soundness (`expand_sound`: every
expansion has its node's value wherever every variable has its node's
value). -/

/-- The arguments of the foreign nodes among l. -/
def appArgs (S : Store) (l : List Nat) : HashSet Nat :=
  l.foldl (fun acc n => match S[n]? with
    | some e => match e.term with
      | .node (.app _) _ _ => e.args.foldl (fun a k => a.insert k) acc
      | _ => acc
    | none => acc) {}

/-- The Boolean nodes that keep their variables, besides `keep`: the
condition of a bv `ite`, and a node that would be walked more than T
times. `walks n`: how often the bit-blaster walks n's expression if n is
expanded: one per reader that is not expanded (its constraint, a root)
and, per reader that is expanded, that reader's walks. The readers come
after a node in `order` (file order), so the walk is in reverse order;
the depth bound of `expand` may later keep a node this expands, which
only lowers its arguments' walks. Not part of any proof. -/
def boolKeep (S : Store) (keep : HashSet Nat) (roots order : List Nat) (T : Nat) : HashSet Nat :=
  let w0 : HashMap Nat Nat := roots.foldl (fun m r => m.insert r (m.getD r 0 + 1)) {}
  (order.reverse.foldl (fun (p : HashMap Nat Nat × HashSet Nat) n =>
    let (w, kp) := p
    match S[n]? with
    | some e => match e.term with
      | .node o s _ =>
        let cnt := w.getD n 0
        let isB := s == .bool
        let exp := isB && !kp.contains n && cnt ≤ T
        let kp := if isB && !exp then kp.insert n else kp
        let kp := match o, s, e.args.toList with
          | .ite, .bv _, c :: _ => kp.insert c
          | _, _, _ => kp
        let mult := if exp then cnt else 1
        (e.args.foldl (fun w k => w.insert k (w.getD k 0 + mult)) w, kp)
    | none => (w, kp)) (w0, keep)).2

/-- The expansion of node n over the expansions M so far. -/
def expandOne (S : Store) (M : Expn) (n : Nat) : Expn :=
  match S[n]? with
  | some e => match e.term with
    | .node o (.bv w) ts => match bvExpr (axOf S M) w o (e.args.toList.zip (ts.map Term.srt)) with
      | some x => M.insert n (.bv w x)
      | none => M
    | .node o .bool ts => match boolDef (kOf S) (axOf S M) o (e.args.toList.zip (ts.map Term.srt)) with
      | some x => M.insert n (.b x)
      | none => M
    | _ => M
  | none => M

/-- The depth of node n's expansion: one more than the deepest of its
arguments' (`dep`: the depths of the expanded nodes; others 0). -/
def expDepth (S : Store) (dep : HashMap Nat Nat) (n : Nat) : Nat :=
  match S[n]? with
  | some e => e.args.foldl (fun d k => max d (dep.getD k 0)) 0 + 1
  | none => 0

/-- The expansions of the nodes l in order (a node's arguments before it,
so that they are expanded in its expression), but the nodes in `keep`
and the nodes whose expansion would be deeper than D (an expression
nests at most D expansions; Std's bit-blaster recurses on it). With the
expansions, their depths. -/
def expand (S : Store) (keep : HashSet Nat) (D : Nat) :
    List Nat → Expn × HashMap Nat Nat → Expn × HashMap Nat Nat
  | [], p => p
  | n :: l, (M, dep) =>
    let d := expDepth S dep n
    if keep.contains n || D < d then expand S keep D l (M, dep)
    else
      let M' := expandOne S M n
      expand S keep D l (M', if M'.contains n then dep.insert n d else dep)

/-- The nodes that keep their variables: the arguments of foreign nodes,
and the Boolean nodes `boolKeep` keeps (T: the most walks of an expanded
Boolean node). -/
def keepOf (S : Store) (roots order : List Nat) (T : Nat) : HashSet Nat :=
  boolKeep S (appArgs S order) roots order T

theorem expandOne_sound {S : Store} (hS : StoreOk S) {M : Expn} (hM : MSound S M) (n : Nat) :
    MSound S (expandOne S M n) := by
  unfold expandOne
  split
  · next e he =>
    have hargs := StoreOk.args hS he
    have hwf0 := (hS _ e he).1
    split
    · next o w ts het =>
      split
      · next x hx =>
        intro k p hk
        rw [HashMap.getElem?_insert] at hk
        split at hk
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at hk; subst hk
          refine ⟨e.term, term?_of he, fun I enc A hA => ?_⟩
          rw [het] at hargs
          have hk' : All2 (fun k t => ∃ t', S.term? k = some t' ∧ EqT t t') e.args.toList ts :=
            hargs.imp fun a t hat => ⟨t, hat, EqT.refl t⟩
          obtain ⟨hag, hsrt⟩ := zip_ok hM hA hk'
          have hwf : (Term.node o (.bv w) ts).wf = true := by rw [← het]; exact hwf0
          have hok : opOk o (.bv w) ((ts.map (val I)).map (·.1)) = true := by
            simp only [Term.wf, Bool.and_eq_true] at hwf
            simpa [List.map_map, Function.comp_def] using hwf.1
          simp only [Ex.Holds]
          rw [bvExpr_eval A I.atom I.fn w o _ _ hok hsrt hag hx, het]
          simp only [Term.srt, denote_node, Arg.bv, Arg.as, ↓reduceDIte]
          rfl
        · exact hM k p hk
      · exact hM
    · next o ts het =>
      split
      · next x hx =>
        intro k p hk
        rw [HashMap.getElem?_insert] at hk
        split at hk
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at hk; subst hk
          refine ⟨e.term, term?_of he, fun I enc A hA => ?_⟩
          rw [het] at hargs
          have hk' : All2 (fun k t => ∃ t', S.term? k = some t' ∧ EqT t t') e.args.toList ts :=
            hargs.imp fun a t hat => ⟨t, hat, EqT.refl t⟩
          obtain ⟨hag, hsrt⟩ := zip_ok hM hA hk'
          have hwf : (Term.node o .bool ts).wf = true := by rw [← het]; exact hwf0
          have hok : opOk o .bool ((ts.map (val I)).map (·.1)) = true := by
            simp only [Term.wf, Bool.and_eq_true] at hwf
            simpa [List.map_map, Function.comp_def] using hwf.1
          simp only [Ex.Holds]
          rw [boolDef_ok A I.atom I.fn o _ _ hok hsrt hag (inj_of_kids hA hk') hx, het]
          simp only [Term.srt, denote_node, Arg.bool, Arg.as, ↓reduceDIte]
          rfl
        · exact hM k p hk
      · exact hM
    · exact hM
  · exact hM

theorem expand_sound {S : Store} (hS : StoreOk S) (keep : HashSet Nat) (D : Nat) :
    ∀ (l : List Nat) (p : Expn × HashMap Nat Nat), MSound S p.1 → MSound S (expand S keep D l p).1 := by
  intro l
  induction l with
  | nil => intro p hM; exact hM
  | cons n l ih =>
    intro ⟨M, dep⟩ hM
    simp only [expand]
    split
    · exact ih _ hM
    · exact ih _ (expandOne_sound hS hM n)

/-! ## The formula of a term file -/

/-- The formula of the roots of store S: the conjunction of the roots'
bits, and the constraints of every node below them (read through their
own arguments, no view), with Ackermann's constraints of the foreign
nodes; the nodes of `order` expanded (`expand`, in that order, at most D
deep; `[]`: no expansion). Also the state of the walk (the atoms' first
nodes, for a model). `none`: a node not found. -/
def rootsFormula (S : Store) (roots order : List Nat) (D T : Nat) : Option (LE × GS) :=
  let M := (expand S (keepOf S roots order T) D order ({}, {})).1
  let p := pushNew {} [] roots
  match gather S M {} true {} (S.size + 1) p.2 { seen := p.1 } with
  | some g => some (andE (conjE (roots.map (axOf S M).b)) (conjE (g.cs.toList ++ ackC S {} true g.apps.toList)), g)
  | none => none

/-- An unsatisfiable formula of the roots: no interpretation makes them
all true. -/
theorem rootsFormula_sound {S : Store} (hS : StoreOk S) {roots : List Nat} {tf : TermFile}
    (hrel : All2 (fun r t => S.term? r = some t) roots tf) (hb : rootsBool S roots = true)
    {order : List Nat} {D T : Nat} {φ : LE} {g : GS} (hφ : rootsFormula S roots order D T = some (φ, g))
    (hu : φ.Unsat)
    (I : Interp) :
    meaning I tf = false := by
  unfold rootsFormula at hφ
  simp only at hφ
  split at hφ
  · next g' hg =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hφ
    obtain ⟨rfl, -⟩ := hφ
    have hMs := expand_sound hS (keepOf S roots order T) D order ({}, {}) (MSound.empty S)
    have hcs := gather_ok hMs hS (ViewOk.empty S) true {} _ _ _ _ hg
      (fun c hc => by simp at hc)
    obtain ⟨enc, A, hA⟩ := agreeAll_exists S I
    have hc : (conjE (g'.cs.toList ++ ackC S {} true g'.apps.toList)).eval A = true :=
      (eval_conjE A _).mpr fun c hc => by
        rcases List.mem_append.mp hc with hc | hc
        · exact hcs c hc I enc A hA
        · exact ackC_valid hS (ViewOk.empty S) true _ c hc I enc A hA
    cases hm : meaning I tf
    · rfl
    · exfalso
      have hr : (conjE (roots.map (axOf S (expand S (keepOf S roots order T) D order ({}, {})).1).b)).eval A = true :=
        (eval_conjE A _).mpr fun c hc => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        obtain ⟨t, ht, hrt⟩ := hrel.mem_left hr
        have hsb : t.srt = .bool := by
          have := List.all_eq_true.mp hb r hr
          rw [hrt] at this
          simpa using this
        have hh : holds I t = true := List.all_eq_true.mp hm t ht
        have hvb : (val I t).1 = .bool := by simp [val, hsb]
        rw [(axOf_sound hMs hA hrt).2 hvb]
        exact hh
      have := hu A
      simp only [eval_andE, hr, hc, Bool.and_self] at this
      exact Bool.noConfusion this
  · simp at hφ

/-- Soundness of an `unsat` verdict of `sea-arena-solve`. If the term
file's node lines and roots (`Terms.read`) convert to terms
(`Sem.ofFile`) and load into a store (`loadSteps`) whose roots are
Boolean, and an LRAT proof checks (Std's `LRAT.check`) against the CNF of
the bit-blasted formula of the roots, then the file is well-sorted and
its roots are false together under every interpretation. -/
theorem solve_unsat_sound (steps : Array Step) (roots : Array Nat) (tf : TermFile)
    (hof : ofFile steps roots = .ok tf) (S : Store) (hS : loadSteps {} steps.toList = .ok S)
    (hb : rootsBool S roots.toList = true) (order : List Nat) (D T : Nat) (φ : LE) (g : GS)
    (hφ : rootsFormula S roots.toList order D T = some (φ, g)) (proof : Array LRAT.IntAction)
    (hc : LRAT.check proof (AIG.toCNF φ.bitblast.relabelNat'.1) = true) :
    TermFile.wf tf = true ∧ ∀ I : Interp, meaning I tf = false := by
  obtain ⟨hSok, -⟩ := loadSteps_ok StoreOk.empty hS
  have hrel := ofFile_rel _ _ _ _ hof hS
  refine ⟨file_wf hSok hrel hb, rootsFormula_sound hSok hrel hb hφ ?_⟩
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff]
  rw [← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ hc

/-! ## Checking a model: evaluation per node -/

/-- `Sem.evalOp` as compiled code can run it: a left shift by w or more
is 0 without computing `x.toNat <<< y` (`evalG_eq`; as `evalU`). -/
def evalG (I : Interp) (o : Op) (s : Srt) (vs : List (Arg I.U)) : s.Val I.U :=
  match o, s, vs with
  | .bvshl, .bv w, [_, b] =>
    if w ≤ (Arg.bv w b).toNat then (0 : BitVec w) else Sem.evalOp I.atom I.fn o (.bv w) vs
  | o, s, vs => Sem.evalOp I.atom I.fn o s vs

theorem evalG_eq (I : Interp) (o : Op) (s : Srt) (vs : List (Arg I.U)) :
    evalG I o s vs = Sem.evalOp I.atom I.fn o s vs := by
  unfold evalG
  split
  · next w a b =>
    by_cases h : w ≤ (Arg.bv w b).toNat
    · simp only [h, ↓reduceIte]
      show (0 : BitVec w) = Arg.bv w a <<< Arg.bv w b
      rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq_zero h]; rfl
    · simp only [h, ↓reduceIte]
  · rfl

/-- The values of the nodes l in the memo, if all are there. -/
def argVals {U : Type} (M : HashMap Nat (Arg U)) : List Nat → Option (List (Arg U))
  | [] => some []
  | n :: l => match M[n]? with
    | some v => (argVals M l).map (v :: ·)
    | none => none

/-- The value of every node of the file under I, in the order of its
node lines (each line's arguments come before it): `Sem.evalOp` of the
node's operator over its arguments' values. `none`: a node not in the
store, or an argument without a value. -/
def evalNodes (I : Interp) (S : Store) : List Step → HashMap Nat (Arg I.U) → Option (HashMap Nat (Arg I.U))
  | [], M => some M
  | st :: l, M =>
    match S[st.id]? with
    | none => none
    | some e =>
      match e.term with
      | .node o s _ =>
        match argVals M e.args.toList with
        | some vs => evalNodes I S l (M.insert st.id ⟨s, evalG I o s vs⟩)
        | none => none

/-- The roots are true in the memo. -/
def evalRoots {U : Type} [Inhabited U] (M : HashMap Nat (Arg U)) (roots : List Nat) : Bool :=
  roots.all fun r => match M[r]? with
    | some v => v.bool
    | none => false

/-- Every value of the memo is its node's value under I. -/
def MOk (I : Interp) (S : Store) (M : HashMap Nat (Arg I.U)) : Prop :=
  ∀ n v, M[n]? = some v → ∃ t, S.term? n = some t ∧ v = val I t

theorem argVals_ok {I : Interp} {S : Store} {M : HashMap Nat (Arg I.U)} (hM : MOk I S M) :
    ∀ {l : List Nat} {ts : List Term} {vs : List (Arg I.U)},
      All2 (fun a t => S.term? a = some t) l ts → argVals M l = some vs → vs = ts.map (val I) := by
  intro l ts vs h
  induction h generalizing vs with
  | nil => intro hv; simp [argVals] at hv; simp [hv]
  | @cons a t l ts hat _ ih =>
    intro hv
    simp only [argVals] at hv
    split at hv
    · next v hv' =>
      simp only [Option.map_eq_some_iff] at hv
      obtain ⟨vs', hvs', rfl⟩ := hv
      obtain ⟨t', ht', rfl⟩ := hM a v hv'
      rw [hat] at ht'; cases ht'
      simp [ih hvs']
    · simp at hv

theorem evalNodes_ok (I : Interp) {S : Store} (hS : StoreOk S) :
    ∀ (l : List Step) (M M' : HashMap Nat (Arg I.U)), MOk I S M → evalNodes I S l M = some M' → MOk I S M' := by
  intro l
  induction l with
  | nil => intro M M' hM h; simp only [evalNodes, Option.some.injEq] at h; subst h; exact hM
  | cons st l ih =>
    intro M M' hM h
    simp only [evalNodes] at h
    split at h
    · simp at h
    · next e he =>
      split at h
      · next o s ts het =>
        split at h
        · next vs hvs =>
          refine ih _ _ ?_ h
          intro n v hn
          rw [HashMap.getElem?_insert] at hn
          split at hn
          · next heq =>
            simp only [Option.some.injEq] at hn
            subst hn
            have hargs := StoreOk.args hS he
            rw [het] at hargs
            have hv := argVals_ok hM hargs hvs
            refine ⟨e.term, ?_, ?_⟩
            · have := term?_of he
              simp only [beq_iff_eq] at heq
              rw [← heq]; exact this
            · rw [het, hv, evalG_eq]
              simp only [val, Term.srt, denote_node]
              rfl
          · exact hM n v hn
        · simp at h

/-- Soundness of a `sat` verdict of `sea-arena-solve`: when every node of
the file evaluates under I (`evalNodes`, from the empty memo) and the
roots evaluate to true, the file's roots (`Sem.ofFile`) are true under I. -/
theorem solve_sat_sound (steps : Array Step) (roots : Array Nat) (tf : TermFile)
    (hof : ofFile steps roots = .ok tf) (S : Store) (hS : loadSteps {} steps.toList = .ok S)
    (I : Interp) (M : HashMap Nat (Arg I.U)) (hM : evalNodes I S steps.toList {} = some M)
    (hr : evalRoots M roots.toList = true) : meaning I tf = true := by
  obtain ⟨hSok, -⟩ := loadSteps_ok StoreOk.empty hS
  have hrel := ofFile_rel _ _ _ _ hof hS
  have hMok := evalNodes_ok I hSok _ _ _ (fun n v h => by simp at h) hM
  unfold meaning
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨r, hr', hrt⟩ := hrel.mem_right ht
  have := List.all_eq_true.mp hr r hr'
  split at this
  · next v hv =>
    obtain ⟨t', ht', rfl⟩ := hMok r v hv
    rw [hrt] at ht'; cases ht'
    exact this
  · simp at this

/-- The two certificates compose: a checked arena log (`check_sound`:
`Claim tin tout`) and an `unsat` verdict on its output file give the
input file's unsatisfiability. -/
theorem unsat_of_claim {tin tout : TermFile} (hc : Claim tin tout) (hu : ∀ I : Interp, meaning I tout = false)
    (I : Interp) : meaning I tin = false := by
  cases h : meaning I tin
  · rfl
  · have := (hc I).mp h
    rw [hu I] at this
    exact this.symm

end ArenaReplay.V
