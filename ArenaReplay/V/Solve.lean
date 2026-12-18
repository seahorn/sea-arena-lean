-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
A certified decision procedure for a whole term file (docs/Backend.md):
the formula "the roots hold" in the fallback's encoding (`BVEnc.lean`, `Fallback.lean`:
one bit-vector variable per node, each node's operator over its
arguments as a local constraint, the atoms of one name and sort one
variable, Ackermann's constraints for foreign nodes) and one bit per
root conjunct but the free definitions (`freeDefs`); Std's bit-blaster,
`relabelNat'` and `AIG.toCNF`; an untrusted SAT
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
import ArenaReplay.V.Units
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
  as a bitwise select on its condition's bit), or a pointer operator of
  sort bv (`ptrBvExpr`);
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

/-! ## Root conjuncts

The roots' conjuncts: a root that is an `and` is replaced by its
arguments (recursively; each node once). Every conjunct holds wherever
the roots hold (`flatRoots_ok`). -/

/-- The conjuncts of the roots l, but the nodes in `seen`, after `acc`
(reversed). Fuel: one per node pushed; when it runs out the rest is kept
as it is. -/
def flatRoots (S : Store) : Nat → List Nat → HashSet Nat → List Nat → List Nat
  | 0, l, _, acc => acc.reverse ++ l
  | _ + 1, [], _, acc => acc.reverse
  | f + 1, r :: l, seen, acc =>
    if seen.contains r then flatRoots S f l seen acc else
    match S[r]? with
    | some e => match e.term with
      | .node .and .bool _ => flatRoots S f (e.args.toList ++ l) (seen.insert r) acc
      | _ => flatRoots S f l (seen.insert r) (r :: acc)
    | none => flatRoots S f l (seen.insert r) (r :: acc)

/-- The conjuncts of the roots (`flatRoots` with fuel for every root and
argument of the store). -/
def rootConj (S : Store) (roots : List Nat) : List Nat :=
  flatRoots S (S.fold (fun k _ e => k + e.args.size) (roots.length + 1)) roots {} []

/-- Node r is Boolean and holds under I. -/
def RootHolds (S : Store) (I : Interp) (r : Nat) : Prop :=
  ∃ t, S.term? r = some t ∧ t.srt = .bool ∧ holds I t = true

theorem foldl_and_mem : ∀ (l : List Bool) (x : Bool), l.foldl (· && ·) x = true → x = true ∧ ∀ y ∈ l, y = true
  | [], x, h => by simpa using h
  | y :: l, x, h => by
    have ih := foldl_and_mem l (x && y) h
    simp only [Bool.and_eq_true] at ih
    exact ⟨ih.1.1, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ih.1.2
      · exact ih.2 z hz⟩

theorem fold1_and_mem {l : List Bool} (h : fold1 (· && ·) false l = true) : ∀ y ∈ l, y = true := by
  cases l with
  | nil => simp [fold1] at h
  | cons x l =>
    have := foldl_and_mem l x h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact this.1
    · exact this.2 y hy

/-- The arguments of a Boolean `and` that holds hold. -/
theorem and_args_hold {S : Store} (hS : StoreOk S) {I : Interp} {r : Nat} {e : Node} (he : S[r]? = some e)
    {ts : List Term} (het : e.term = .node .and .bool ts) (hh : holds I e.term = true) :
    ∀ k ∈ e.args.toList, RootHolds S I k := by
  intro k hk
  have hargs := StoreOk.args hS he
  rw [het] at hargs
  obtain ⟨tk, htk, hkt⟩ := hargs.mem_left hk
  have hwf := (hS r e he).1
  rw [het] at hwf
  simp only [Term.wf, Bool.and_eq_true] at hwf
  have hall : ∀ t ∈ ts, t.srt = .bool := by
    have := hwf.1
    simp only [opOk, Bool.and_eq_true] at this
    intro t ht
    have h2 := List.all_eq_true.mp this.2.2 t.srt (List.mem_map_of_mem ht)
    simpa using h2
  refine ⟨tk, hkt, hall tk htk, ?_⟩
  rw [het] at hh
  simp only [holds, Term.srt, denote_node, Sem.evalOp, boolOp, Arg.bool, Arg.as, ↓reduceDIte,
    List.map_map] at hh
  have := fold1_and_mem hh _ (List.mem_map_of_mem htk)
  simpa [holds, Function.comp_def, Arg.bool, Arg.as] using this

theorem flatRoots_ok {S : Store} (hS : StoreOk S) (I : Interp) :
    ∀ (f : Nat) (l : List Nat) (seen : HashSet Nat) (acc : List Nat), (∀ r ∈ l, RootHolds S I r) →
      (∀ r ∈ acc, RootHolds S I r) → ∀ c ∈ flatRoots S f l seen acc, RootHolds S I c := by
  intro f
  induction f with
  | zero =>
    intro l seen acc h ha c hc
    simp only [flatRoots, List.mem_append, List.mem_reverse] at hc
    exact hc.elim (ha c) (h c)
  | succ f ih =>
    intro l seen acc h ha
    cases l with
    | nil => intro c hc; simp only [flatRoots, List.mem_reverse] at hc; exact ha c hc
    | cons r l =>
      have hl : ∀ r ∈ l, RootHolds S I r := fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
      have hr : RootHolds S I r := h r (List.mem_cons_self ..)
      have ha' : ∀ c ∈ r :: acc, RootHolds S I c := fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hr
        · exact ha c hc
      simp only [flatRoots]
      split
      · exact ih l seen acc hl ha
      · split
        · next e he =>
          split
          · next ts het =>
            refine ih _ _ _ (fun k hk => ?_) ha
            rcases List.mem_append.mp hk with hk | hk
            · obtain ⟨t, ht, -, hh⟩ := hr
              have : t = e.term := by simp [Store.term?, he] at ht; exact ht.symm
              subst this
              exact and_args_hold hS he het hh k hk
            · exact hl k hk
          · exact ih l _ _ hl ha'
        · exact ih l _ _ hl ha'

/-! ## Free definitions

A root `x = t` (`=`, `iff`, either side), where x is an atom of which no
other node reachable from the roots is a use and t has no use of x, holds
under the value of t for x: the other roots and t do not read x. Its
atom alone (`x`, x := true) and its negation (`not x`, x := false) are
the same with a constant. Such a root is left out of the formula, and
with it the nodes only it reaches; dropping it makes x free again for
the atoms of other roots (`x = y`, then `y = t'`), so the search repeats
over the roots (at most `passes` times).

None of this is part of a proof: an unsatisfiable formula of any subset
of the roots refutes the roots (`rootsFormula_sound`, for every set of
dropped roots), and a model is extended by evaluating each dropped
definition's t, last dropped first, before the model check (which
evaluates every node of the file: `solve_sat_sound`). -/

/-- The value given to a dropped definition's atom: node t's value or a
constant. -/
inductive DefR where
  | node (t : Nat)
  | const (b : Bool)

/-- A dropped root: its node, its atom's node, the atom's value. -/
structure FreeDef where
  root : Nat
  atom : Nat
  rhs : DefR

/-- The key of an atom node (its name and sort): the atoms of one key are
one variable. -/
def atomKey (S : Store) (n : Nat) : Option (String × Srt) :=
  match S.term? n with
  | some (.node (.atom name) s []) => some (name, s)
  | _ => none

/-- The use counts: per node, its occurrences as a root and as an
argument of a node reachable from the roots (with multiplicity: `x = x`
uses x twice). Fuel: one per node visited. -/
def useCounts (S : Store) : Nat → List Nat → HashSet Nat → HashMap Nat Nat → HashMap Nat Nat
  | 0, _, _, u => u
  | _ + 1, [], _, u => u
  | fuel + 1, m :: st, seen, u =>
    match S[m]? with
    | none => useCounts S fuel st seen u
    | some e =>
      let u := e.args.foldl (fun u k => u.insert k (u.getD k 0 + 1)) u
      let p := pushNew seen st e.args.toList
      useCounts S fuel p.2 p.1 u

/-- The state of the search: use counts per node and per atom key, the
dropped roots, the definitions in the order they were dropped. -/
structure FDS where
  /-- Fuel of one cascade of `unuse`: the nodes and edges of the store. -/
  fuel : Nat
  uses : HashMap Nat Nat
  kuses : HashMap (String × Srt) Nat
  drop : HashSet Nat := {}
  defs : Array FreeDef := #[]
  /-- The passes that dropped a root. -/
  rounds : Nat := 0

/-- Remove one use of each of the nodes l; a node left without uses is no
longer reachable, and its arguments lose its uses. Fuel: one per node
that loses its last use, plus one per edge. -/
def FDS.unuse (S : Store) : Nat → List Nat → FDS → FDS
  | 0, _, st => st
  | _ + 1, [], st => st
  | fuel + 1, n :: l, st =>
    let c0 := st.uses.getD n 0
    if c0 == 0 then FDS.unuse S fuel l st else
    let c := c0 - 1
    let st := { st with uses := st.uses.insert n c }
    let st := match atomKey S n with
      | some k => { st with kuses := st.kuses.insert k (st.kuses.getD k 0 - 1) }
      | none => st
    if c == 0 then
      match S[n]? with
      | some e => FDS.unuse S fuel (e.args.toList ++ l) st
      | none => FDS.unuse S fuel l st
    else FDS.unuse S fuel l st

/-- Node x is an atom with exactly one use (the root's edge to it). -/
def FDS.free (S : Store) (st : FDS) (x : Nat) : Bool :=
  match atomKey S x with
  | some k => st.kuses.getD k 0 == 1
  | none => false

/-- The definition root r makes, if it is one. -/
def FDS.defOf (S : Store) (st : FDS) (r : Nat) : Option FreeDef :=
  if st.drop.contains r || st.uses.getD r 0 != 1 then none else
  match S[r]? with
  | some e => match e.term, e.args.toList with
    | .node .eq _ _, [p, q] | .node .iff _ _, [p, q] =>
      if st.free S p then some ⟨r, p, .node q⟩
      else if st.free S q then some ⟨r, q, .node p⟩
      else none
    | .node (.atom _) .bool [], [] => if st.free S r then some ⟨r, r, .const true⟩ else none
    | .node .not _ _, [p] =>
      if srtOf S p == some .bool && st.free S p then some ⟨r, p, .const false⟩ else none
    | _, _ => none
  | none => none

/-- One pass over the roots: drop each root that is a free definition. -/
def FDS.pass (S : Store) (roots : List Nat) (st : FDS) : FDS :=
  roots.foldl (fun st r => match st.defOf S r with
    | some d => FDS.unuse S st.fuel [r] { st with drop := st.drop.insert r, defs := st.defs.push d }
    | none => st) st

/-- Repeat the passes while one drops a root, at most `passes` times. -/
def FDS.passes (S : Store) (roots : List Nat) : Nat → FDS → FDS
  | 0, st => st
  | k + 1, st =>
    let st' := st.pass S roots
    if st'.defs.size == st.defs.size then st' else FDS.passes S roots k { st' with rounds := st'.rounds + 1 }

/-- The free definitions among the roots' conjuncts (`rootConj`; `passes`: the most passes; 0:
none). -/
def freeDefs (S : Store) (roots : List Nat) (passes : Nat) : FDS :=
  let roots := rootConj S roots
  let u0 : HashMap Nat Nat := roots.foldl (fun m r => m.insert r (m.getD r 0 + 1)) {}
  let p := pushNew {} [] roots
  let uses := useCounts S (S.size + 1) p.2 p.1 u0
  let kuses := uses.fold (fun (m : HashMap (String × Srt) Nat) n c => match atomKey S n with
    | some k => m.insert k (m.getD k 0 + c)
    | none => m) {}
  let fuel := S.fold (fun k _ e => k + e.args.size + 1) 1
  FDS.passes S roots passes { fuel, uses, kuses }

/-! ## The formula of a term file -/

/-- The roots the formula asserts: all (`none`), or the conjuncts of the
roots that are not dropped (`some drop`). -/
def keptRoots (S : Store) (roots : List Nat) : Option (HashSet Nat) → List Nat
  | none => roots
  | some drop => (rootConj S roots).filter fun r => !drop.contains r

theorem keptRoots_ok {S : Store} (hS : StoreOk S) {I : Interp} {roots : List Nat}
    (h : ∀ r ∈ roots, RootHolds S I r) (sel : Option (HashSet Nat)) :
    ∀ c ∈ keptRoots S roots sel, RootHolds S I c := by
  cases sel with
  | none => exact h
  | some drop =>
    intro c hc
    exact flatRoots_ok hS I _ roots {} [] h (by simp) c (List.mem_filter.mp hc).1


/-- The formula of the roots of store S (`sel`: all of them, or their
conjuncts but the dropped ones, `keptRoots`; the free definitions,
`freeDefs`): the conjunction of the kept roots'
bits, and the constraints of every node below them (read through their
own arguments, no view), with Ackermann's constraints of the foreign
nodes; the nodes of `order` expanded (`expand`, in that order, at most D
deep; `[]`: no expansion). Also the state of the walk (the atoms' first
nodes, for a model). `none`: a node not found. -/
def rootsFormula (S : Store) (roots order : List Nat) (D T : Nat) (sel : Option (HashSet Nat)) : Option (LE × GS) :=
  let rs := keptRoots S roots sel
  let M := (expand S (keepOf S rs order T) D order ({}, {})).1
  let p := pushNew {} [] rs
  match gather S M {} true {} (S.size + 1) p.2 { seen := p.1 } with
  | some g => some (andE (conjE (rs.map (axOf S M).b)) (conjE (g.cs.toList ++ ackC S {} true g.apps.toList)), g)
  | none => none

/-- An unsatisfiable formula of the roots: no interpretation makes them
all true. -/
theorem rootsFormula_sound {S : Store} (hS : StoreOk S) {roots : List Nat} {tf : TermFile}
    (hrel : All2 (fun r t => S.term? r = some t) roots tf) (hb : rootsBool S roots = true)
    {order : List Nat} {D T : Nat} {sel : Option (HashSet Nat)} {φ : LE} {g : GS}
    (hφ : rootsFormula S roots order D T sel = some (φ, g))
    (hu : φ.Unsat)
    (I : Interp) :
    meaning I tf = false := by
  unfold rootsFormula at hφ
  simp only at hφ
  split at hφ
  · next g' hg =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hφ
    obtain ⟨rfl, -⟩ := hφ
    have hMs := expand_sound hS (keepOf S (keptRoots S roots sel) order T) D order ({}, {}) (MSound.empty S)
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
      have hroots : ∀ r ∈ roots, RootHolds S I r := fun r hr => by
        obtain ⟨t, ht, hrt⟩ := hrel.mem_left hr
        have hsb : t.srt = .bool := by
          have := List.all_eq_true.mp hb r hr
          rw [hrt] at this
          simpa using this
        exact ⟨t, hrt, hsb, List.all_eq_true.mp hm t ht⟩
      have hr : (conjE ((keptRoots S roots sel).map
          (axOf S (expand S (keepOf S (keptRoots S roots sel) order T) D order ({}, {})).1).b)).eval A = true :=
        (eval_conjE A _).mpr fun c hc => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        obtain ⟨t, hrt, hsb, hh⟩ := keptRoots_ok hS hroots sel r hr
        have hvb : (val I t).1 = .bool := hsb
        rw [(axOf_sound hMs hA hrt).2 hvb]
        exact hh
      have := hu A
      simp only [eval_andE, hr, hc, Bool.and_self] at this
      exact Bool.noConfusion this
  · simp at hφ

/-- Soundness of an `unsat` verdict of `sea-arena-solve`. If the term
file's node lines and roots (`Terms.readL`; with the layer ptr-erasure, steps marked `ptrLayer`) convert to terms
(`Sem.ofFile`) and load into a store (`loadSteps`) whose roots are
Boolean, and an LRAT proof checks (Std's `LRAT.check`) against the CNF of
the bit-blasted formula of the roots (or of their conjuncts, any of them
dropped: `keptRoots`), then the file is well-sorted and
its roots are false together under every interpretation. -/
theorem solve_unsat_sound (steps : Array Step) (roots : Array Nat) (tf : TermFile)
    (hof : ofFile steps roots = .ok tf) (S : Store) (hS : loadSteps {} steps.toList = .ok S)
    (hb : rootsBool S roots.toList = true) (order : List Nat) (D T : Nat) (sel : Option (HashSet Nat)) (φ : LE) (g : GS)
    (hφ : rootsFormula S roots.toList order D T sel = some (φ, g)) (proof : Array LRAT.IntAction)
    (hc : LRAT.check proof (AIG.toCNF φ.bitblast.relabelNat'.1) = true) :
    TermFile.wf tf = true ∧ ∀ I : Interp, meaning I tf = false := by
  obtain ⟨hSok, -⟩ := loadSteps_ok StoreOk.empty hS
  have hrel := ofFile_rel _ _ _ _ hof hS
  refine ⟨file_wf hSok hrel hb, rootsFormula_sound hSok hrel hb hφ ?_⟩
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff]
  rw [← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ hc

/-- Soundness of an `unsat` verdict of `sea-arena-solve`: as
`solve_unsat_sound`, with the LRAT proof checked against the CNF
simplified by steps of units and equivalent literals (`simplify`: each
unit checked against its reason clause, each equivalence against its two
binary clauses; a step that does not check leaves the CNF as it is). -/
theorem solve_unsat_sound_units (steps : Array Step) (roots : Array Nat) (tf : TermFile)
    (hof : ofFile steps roots = .ok tf) (S : Store) (hS : loadSteps {} steps.toList = .ok S)
    (hb : rootsBool S roots.toList = true) (order : List Nat) (D T : Nat) (sel : Option (HashSet Nat)) (φ : LE) (g : GS)
    (hφ : rootsFormula S roots.toList order D T sel = some (φ, g)) (cs : List CStep)
    (proof : Array LRAT.IntAction)
    (hc : LRAT.check proof (simplify (AIG.toCNF φ.bitblast.relabelNat'.1) cs) = true) :
    TermFile.wf tf = true ∧ ∀ I : Interp, meaning I tf = false := by
  obtain ⟨hSok, -⟩ := loadSteps_ok StoreOk.empty hS
  have hrel := ofFile_rel _ _ _ _ hof hS
  refine ⟨file_wf hSok hrel hb, rootsFormula_sound hSok hrel hb hφ ?_⟩
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff]
  rw [← AIG.toCNF_equisat]
  exact unsat_of_simplify (LRAT.check_sound _ _ hc)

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

/-- The same with drops (`ClaimUpTo`): the input implies the output, so an
`unsat` output file gives an unsatisfiable input file. -/
theorem unsat_of_claimUpTo {tin tout : TermFile} {X : List (String × Srt)} (hc : ClaimUpTo tin tout X)
    (hu : ∀ I : Interp, meaning I tout = false) (I : Interp) : meaning I tin = false := by
  cases h : meaning I tin
  · rfl
  · have := (hc I).mpr ⟨I.atom, fun _ _ _ => rfl, h⟩
    rw [hu I] at this
    exact this.symm

/-- The same with ack steps (`ClaimUpTo2`): the input implies the output
under some cell values, so an `unsat` output file gives an unsatisfiable
input file. -/
theorem unsat_of_claimUpTo2 {tin tout : TermFile} {X Y : List (String × Srt)} (hc : ClaimUpTo2 tin tout X Y)
    (hu : ∀ I : Interp, meaning I tout = false) (I : Interp) : meaning I tin = false := by
  cases h : meaning I tin
  · rfl
  · obtain ⟨atom, -, ho⟩ := (hc I).mpr ⟨I.atom, fun _ _ _ => rfl, h⟩
    rw [hu] at ho
    exact ho.symm

end ArenaReplay.V
