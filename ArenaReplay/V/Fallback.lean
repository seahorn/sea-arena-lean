-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The fallback (M5; docs/Proof.md, "The fallback"): a decision
procedure for an e step a = b of any class (`Complete.lean`). The nodes
below a and b (read through the view, or, on the third try, through
their own arguments with the view's entries as equalities) are
bit-vector variables (sort `other` of width `kOf`); each node's operator
over its arguments is a constraint (`opDef`); atoms of one name and sort
are one variable; foreign nodes of one symbol are related by
Ackermann's constraints (`ackC`). The cited facts are constraints too.
The formula "constraints and a != b" goes to `bv_decide`'s bit-blaster
(Std); an untrusted SAT solver (`SatOracle`) answers with an LRAT proof,
which Std's verified LRAT checker checks. The step is accepted iff the
check succeeds.

Soundness (`fallback_sound`): every constraint holds under the
assignment and the encoding of sort `other` that give each node its
value under an interpretation I (`Valid`, `BVEnc.lean`); Std's theorems
turn a checked proof into the formula's unsatisfiability
(`refutes_ok`); so a = b under every I.
-/
import ArenaReplay.V.BVEnc
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std Std.Tactic.BVDecide Std.Sat

/-- An untrusted SAT solver: a CNF to an LRAT refutation (any answer;
the checker checks it). -/
abbrev SatOracle := CNF Nat → Array LRAT.IntAction

/-- The oracle's proof refutes φ: bit-blast φ (Std), relabel to a CNF,
check the proof with Std's LRAT checker. -/
def refutes (sat : SatOracle) (φ : LE) : Bool :=
  let cnf := AIG.toCNF φ.bitblast.relabelNat
  LRAT.check (sat cnf) cnf

/-- A checked refutation: φ is unsatisfiable (Std's theorems, as
`Std.Tactic.BVDecide.Reflect.unsat_of_verifyBVExpr_eq_true`). -/
theorem refutes_ok {sat : SatOracle} {φ : LE} (h : refutes sat φ = true) : φ.Unsat := by
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff]
  rw [← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ h

/-! ## Constants as constants, expansions

A constraint reads an argument that is a numeral (`num`) as its
`BVExpr.const`, and `true`/`false` as `BoolExpr.const` (`axOf`). Std's
bit-blaster then folds an operator over a constant (a multiplication,
division or shift by a constant) as it does for `bv_decide`.

A node in the expansions M (`Expn`) is read as its expression: of sort
bv w, a `BVExpr` (`bvExpr` over its arguments); of sort bool, a
`BVLogicalExpr` (`boolDef` over its arguments; `Solve.lean`'s `expand`),
and has no constraint (`nodeC`); any other argument is read as its
variable. The fallback has no expansions (M = ∅): its completeness
theorems are about that encoding. Soundness needs only that each
expansion has its node's value wherever every variable holds its node's
value (`MSound`). -/

/-- An expansion: a bit-vector expression of width w, or a Boolean one. -/
inductive Ex where
  | bv (w : Nat) (x : BVExpr w)
  | b (x : LE)

/-- The expansions: node to expression. -/
abbrev Expn := HashMap Nat Ex

/-- How the constraints over store S read their arguments. -/
def axOf (S : Store) (M : Expn) : Ax where
  bv n w := match S.term? n with
    | some (.node (.num c) (.bv w') _) => if w' = w then .const (BitVec.ofNat w c) else vE w n
    | _ => match M[n]? with
      | some (.bv u x) => if h : u = w then h ▸ x else vE w n
      | _ => vE w n
  b n := match S.term? n with
    | some (.node .true_ .bool _) => .const true
    | some (.node .false_ .bool _) => .const false
    | _ => match M[n]? with
      | some (.b x) => x
      | _ => bE n

/-- Expansion p has the value v (of its width, or Boolean). -/
def Ex.Holds (A : BVExpr.Assignment) (I : Interp) : Ex → Arg I.U → Prop
  | .bv w x, v => x.eval A = Arg.bv w v
  | .b x, v => x.eval A = v.bool

/-- Every expansion has its node's value where every variable has its
node's value. -/
def MSound (S : Store) (M : Expn) : Prop :=
  ∀ n p, M[n]? = some p → ∃ t, S.term? n = some t ∧
    ∀ (I : Interp) (enc : I.U → BitVec (kOf S)) (A : BVExpr.Assignment), AgreeAll S I enc A →
      p.Holds A I (val I t)

theorem MSound.empty (S : Store) : MSound S {} := fun n p h => by simp at h

/-- The value of a numeral node. -/
theorem val_num (I : Interp) (c w : Nat) (ts : List Term) :
    Arg.bv w (val I (.node (.num c) (.bv w) ts)) = BitVec.ofNat w c := by
  simp [Term.srt, denote_node, Sem.evalOp, bvOp, Arg.bv, Arg.as]

/-- The Boolean reading of `axOf` with no expansions: true/false as
constants. -/
theorem axOf_b {S : Store} {I : Interp} {K : Nat} {enc : I.U → BitVec K} {A : BVExpr.Assignment}
    {k : Nat} {t : Term} (ht : S.term? k = some t) (h : Agree enc A k (val I t)) (hs : (val I t).1 = .bool) :
    ((axOf S {}).b k).eval A = (val I t).bool := by
  have hv := agree_bool A h hs
  simp only [axOf, ht]
  split
  · next ts heq => cases heq; simp [Term.srt, denote_node, Sem.evalOp, boolOp, Arg.bool, Arg.as]
  · next ts heq => cases heq; simp [Term.srt, denote_node, Sem.evalOp, boolOp, Arg.bool, Arg.as]
  · simp only [HashMap.getElem?_empty]; exact hv

/-- With no expansions, `axOf` reads the value of a node whose variable
holds it. -/
theorem axOf_ok {S : Store} {I : Interp} {K : Nat} {enc : I.U → BitVec K} {A : BVExpr.Assignment} {k : Nat}
    {t : Term} (ht : S.term? k = some t) (h : Agree enc A k (val I t)) : AxOk A (axOf S {}) k (val I t) := by
  refine ⟨fun w hs => ?_, fun hs => axOf_b ht h hs⟩
  have hv := agree_bv A h hs
  simp only [axOf, ht]
  split
  · next c w' ts heq =>
    cases heq
    split
    · next hw =>
      subst hw
      simp only [BVExpr.eval_const]
      exact (val_num I c w' ts).symm
    · exact hv
  · simp only [HashMap.getElem?_empty]; exact hv

/-- With sound expansions, `axOf` reads every node's value where every
variable holds its node's value. -/
theorem axOf_sound {S : Store} {M : Expn} (hM : MSound S M) {I : Interp} {enc : I.U → BitVec (kOf S)}
    {A : BVExpr.Assignment} (hA : AgreeAll S I enc A) {k : Nat} {t : Term} (ht : S.term? k = some t) :
    AxOk A (axOf S M) k (val I t) := by
  have h := hA.1 k t ht
  refine ⟨fun w hs => ?_, fun hs => ?_⟩
  · have hv := agree_bv A h hs
    simp only [axOf, ht]
    split
    · next c w' ts heq =>
      cases heq
      split
      · next hw =>
        subst hw
        simp only [BVExpr.eval_const]
        exact (val_num I c w' ts).symm
      · exact hv
    · split
      · next u x hx =>
        split
        · next hu =>
          subst hu
          obtain ⟨t', ht', hev⟩ := hM k _ hx
          rw [ht] at ht'; cases ht'
          exact hev I enc A hA
        · exact hv
      · exact hv
  · have hv := agree_bool A h hs
    simp only [axOf, ht]
    split
    · next ts heq => cases heq; simp [Term.srt, denote_node, Sem.evalOp, boolOp, Arg.bool, Arg.as]
    · next ts heq => cases heq; simp [Term.srt, denote_node, Sem.evalOp, boolOp, Arg.bool, Arg.as]
    · split
      · next x hx =>
        obtain ⟨t', ht', hev⟩ := hM k _ hx
        rw [ht] at ht'; cases ht'
        exact hev I enc A hA
      · exact hv

/-- The constraint of node m: none (`.const true`) when m is expanded. -/
def nodeC (S : Store) (M : Expn) (m : Nat) (o : Op) (s : Srt) (ks : List (Nat × Srt)) : Option LE :=
  if M.contains m then some (.const true) else opDef (kOf S) (axOf S M) m o s ks

theorem nodeC_empty (S : Store) (m : Nat) (o : Op) (s : Srt) (ks : List (Nat × Srt)) :
    nodeC S {} m o s ks = opDef (kOf S) (axOf S {}) m o s ks := by
  simp [nodeC]


/-! ## Collecting the constraints -/

/-- The sort of node n. -/
def srtOf (S : Store) (n : Nat) : Option Srt := (S.term? n).map Term.srt

/-- Node r is the atom (name, s). -/
def atomAt (S : Store) (r : Nat) (name : String) (s : Srt) : Bool :=
  match S.term? r with
  | some (.node (.atom name') s' []) => name' == name && s' == s
  | _ => false

/-- The constraint of a cited fact, and its nodes. -/
def factC (S : Store) : Fact → Option LE × List Nat
  | .weak _ _ _ _ => (none, [])
  | .eq p q =>
    ((srtOf S p).bind fun s => if srtOf S q == some s then sameE (kOf S) p q s else none, [p, q])
  | .atom .ne args ints =>
    match args.toList, ints.toList with
    | [p, q], [] => ((srtOf S p).bind fun s => if srtOf S q == some s then (sameE (kOf S) p q s).map .not else none, [p, q])
    | _, _ => (none, [])
  | .atom .diff args ints =>
    match args.toList, ints.toList with
    | [p, q], [c] =>
      match srtOf S p, srtOf S q with
      | some (.bv w), some (.bv w') =>
        if w = w' then (some (eqE (.bin (vE w p) .add (negE (vE w q))) (.const (BitVec.ofInt w c))), [p, q])
        else (none, [])
      | _, _ => (none, [])
    | _, _ => (none, [])
  | .atom .range args ints =>
    match args.toList, ints.toList with
    | [p], [lo, hi] =>
      match srtOf S p with
      | some (.bv w) =>
        let x := vE w p
        let loC : LE := if lo ≤ 0 then .const true
          else if lo < 2 ^ w then .not (ultE x (.const (BitVec.ofNat w lo.toNat))) else .const false
        let hiC : LE := if hi < 0 then .const false
          else if hi < 2 ^ w then .not (ultE (.const (BitVec.ofNat w hi.toNat)) x) else .const true
        (some (andE loC hiC), [p])
      | _ => (none, [])
    | _, _ => (none, [])

/-- An operator of the layer arrays. -/
def _root_.ArenaReplay.Sem.Op.isArrOp : Op → Bool
  | .select | .store | .constArray => true
  | _ => false

/-- A node of the layer arrays without a constraint of its own: an array
operator, or `=` of two arrays (extensionality, `extC`). -/
def arrNode (o : Op) (ts : List Term) : Bool :=
  o.isArrOp || (o == .eq && ts.any fun t => !t.srt.hasVar)

/-- The constraints collected so far, the nodes seen, the first node of
each atom, the foreign nodes (`app`) seen (their Ackermann constraints are
added at the end, `ackC`). -/
structure GS where
  seen : HashSet Nat := {}
  atoms : HashMap (String × Srt) Nat := {}
  cs : Array LE := #[]
  apps : Array Nat := #[]

/-- Push the nodes not seen yet (and mark them seen). -/
def pushNew (seen : HashSet Nat) (st : List Nat) : List Nat → HashSet Nat × List Nat
  | [] => (seen, st)
  | k :: l => if seen.contains k then pushNew seen st l else pushNew (seen.insert k) (k :: st) l

def GS.add (g : GS) : Option LE → GS
  | some c => { g with cs := g.cs.push c }
  | none => g

/-- The arguments of a node as the fallback reads them: through the view
(`full = false`) or its own (`full = true`, the view's entries then are
equalities). -/
def kidsOf (V : View) (full : Bool) (e : Node) : List Nat :=
  if full then e.args.toList else e.args.toList.map (rd V)

/-- Node m's view entry: an equality, and the handle to visit. -/
def viewStep (K : Nat) (V : View) (m : Nat) (e : Node) (g : GS) (st : List Nat) : GS × List Nat :=
  match V[m]? with
  | some h =>
    let p := pushNew g.seen st [h]
    ({ g.add (sameE K m h e.term.srt) with seen := p.1 }, p.2)
  | none => (g, st)

/-- Visit the nodes of the stack: each node's constraint, its view entry
as an equality (and its handle), and the arguments its constraint reads;
a foreign node is recorded (and its arguments visited). Fuel: one per
node visited (a node is pushed once). -/
def gather (S : Store) (M : Expn) (V : View) (full : Bool) (free : HashSet Nat) : Nat → List Nat → GS → Option GS
  | 0, _, _ => none
  | _ + 1, [], g => some g
  | fuel + 1, m :: st, g =>
    if free.contains m then gather S M V full free fuel st g else
    match S[m]? with
    | none => none
    | some e =>
      let p := viewStep (kOf S) V m e g st
      let g := p.1
      let st := p.2
      match e.term with
      | .node (.atom name) s _ =>
        match g.atoms[(name, s)]? with
        | some r => gather S M V full free fuel st (if atomAt S r name s then g.add (sameE (kOf S) m r s) else g)
        | none => gather S M V full free fuel st { g with atoms := g.atoms.insert (name, s) m }
      | .node (.app _) _ _ =>
        let p := pushNew g.seen st (kidsOf V full e)
        gather S M V full free fuel p.2 { g with seen := p.1, apps := g.apps.push m }
      | .node o s ts =>
        let kids := kidsOf V full e
        match nodeC S M m o s (kids.zip (ts.map Term.srt)) with
        | some c =>
          let p := pushNew g.seen st kids
          gather S M V full free fuel p.2 { g with seen := p.1, cs := g.cs.push c }
        | none =>
          -- an array operator or an equality of arrays: no constraint of its
          -- own (its read-over-write and extensionality instances are added at
          -- the end, `rowC`, `extC`); its arguments are visited
          if arrNode o ts then
            let p := pushNew g.seen st kids
            gather S M V full free fuel p.2 { g with seen := p.1, apps := g.apps.push m }
          else gather S M V full free fuel st g

/-- The nodes reachable from the stack through the arguments as read. -/
def reach (S : Store) (V : View) (full : Bool) : Nat → List Nat → HashSet Nat → HashSet Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, m :: st, seen =>
    match S[m]? with
    | none => reach S V full fuel st seen
    | some e =>
      let p := pushNew seen st (kidsOf V full e)
      reach S V full fuel p.2 p.1

/-- The nodes below both sides (the first try leaves them free: the
class steps rewrite the top of a term over shared subterms). -/
def shared (S : Store) (V : View) (a b : Nat) : HashSet Nat :=
  let ra := reach S V false (S.size + 1) [a] {a}
  let rb := reach S V false (S.size + 1) [b] {b}
  let (sm, lg) := if ra.size ≤ rb.size then (ra, rb) else (rb, ra)
  sm.fold (fun acc n => if lg.contains n then acc.insert n else acc) {}

/-! ## Foreign nodes: Ackermann's constraints -/

/-- x implies y. -/
def implE (x y : LE) : LE := .gate .or (.not x) y

/-- A foreign node as the fallback reads it: node, name, sort, and its
arguments (read as `kidsOf` reads them) with their sorts. -/
abbrev AppR := Nat × String × Srt × List (Nat × Srt)

/-- Node m as a foreign node. -/
def appOf (S : Store) (V : View) (full : Bool) (m : Nat) : Option AppR :=
  match S[m]? with
  | some e => match e.term with
    | .node (.app name) s ts => some (m, name, s, (kidsOf V full e).zip (ts.map Term.srt))
    | _ => none
  | none => none

/-- Every pair of the list, each once (in list order). -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

/-- Ackermann's constraint of two nodes of one symbol (name, argument
sorts, sort): equal arguments give equal values. -/
def ackOne (K : Nat) (p q : AppR) : Option LE :=
  if p.2.1 == q.2.1 && p.2.2.1 == q.2.2.1 && p.2.2.2.map (·.2) == q.2.2.2.map (·.2) &&
      p.2.2.1.hasVar && p.2.2.2.all (·.2.hasVar) then
    some (implE (conjE (List.zipWith (fun k l => sameT K k.1 l.1 k.2) p.2.2.2 q.2.2.2)) (sameT K p.1 q.1 p.2.2.1))
  else none

/-! ## Arrays: read-over-write instances

An array has no variable; a select is a free bit-vector variable. The
instances below relate selects to each other and to the values stored,
between nodes of the formula (no new node): for x = select(a, j), the
store chain from a (a = store(b, k, v), b = store(...), ...) gives x = v
when j = k and j differs from the indices passed, and x = v for a
const-array(v) on the chain; for y = select(a', j') with a' on the chain
(or an arm of an ite a), x = y when j = j' (and the chain's conditions
hold). Each instance is valid (`rowC_valid`). -/

/-- Node m as a select read as the fallback reads it: element width w,
the array argument a, the index argument j, the index width i. -/
def selOf (S : Store) (V : View) (full : Bool) (m : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match S[m]? with
  | some e =>
    match e.term, kidsOf V full e with
    | .node .select (.bv w) [ta, _], [a, j] =>
      match ta.srt with
      | .array i w' => if w' = w then some (w, a, j, i) else none
      | _ => none
    | _, _ => none
  | none => none

/-- The store chain from array node a (of sort array<bvI,bvW>) for index
j: each node reached with the conditions under which a and it agree at
j (the indices of the stores passed differ from j). Fuel bounds the
chain. -/
def storePath (S : Store) (V : View) (full : Bool) (i w j : Nat) : Nat → Nat → List LE → List (Nat × List LE)
  | 0, _, _ => []
  | fuel + 1, a, cs =>
    (a, cs) ::
    match S[a]? with
    | some e =>
      match e.term, kidsOf V full e with
      | .node .store (.array i' w') _, [b, k, _] =>
        if i' = i ∧ w' = w then storePath S V full i w j fuel b (.not (eqE (vE i j) (vE i k)) :: cs) else []
      | _, _ => []
    | none => []

/-- A read: the value variable m (width w) is array node a (of sort
array<bvI,bvW>) at the index variable j (width i). A select node is a
read (`descOf`); extensionality adds reads at a fresh index (`extC`). -/
structure Desc where
  m : Nat
  w : Nat
  a : Nat
  j : Nat
  i : Nat
  deriving DecidableEq

/-- Select node m as a read. -/
def descOf (S : Store) (V : View) (full : Bool) (m : Nat) : Option Desc :=
  (selOf S V full m).map fun r => ⟨m, r.1, r.2.1, r.2.2.1, r.2.2.2⟩

/-- The store chain of a read (`storePath`). -/
def pathD (S : Store) (V : View) (full : Bool) (d : Desc) : List (Nat × List LE) :=
  storePath S V full d.i d.w d.j (S.size + 1) d.a []

/-- The value instances of read d: on its store chain, a store at its
index (`x = v`) and a const-array (`x = v`). -/
def rowOneD (S : Store) (V : View) (full : Bool) (d : Desc) : List LE :=
  (pathD S V full d).flatMap fun pc =>
    match S[pc.1]? with
    | some e =>
      match e.term, kidsOf V full e with
      | .node .store (.array i' w') _, [_, k, v] =>
        if i' = d.i ∧ w' = d.w then
          [implE (conjE (eqE (vE d.i d.j) (vE d.i k) :: pc.2)) (eqE (vE d.w d.m) (vE d.w v))] else []
      | .node .constArray (.array i' w') _, [v] =>
        if i' = d.i ∧ w' = d.w then [implE (conjE pc.2) (eqE (vE d.w d.m) (vE d.w v))] else []
      | _, _ => []
    | none => []

/-- The value instances of select m (`rowOneD`). -/
def rowOne (S : Store) (V : View) (full : Bool) (m : Nat) : List LE :=
  match descOf S V full m with
  | some d => rowOneD S V full d
  | none => []

/-- The store chain of select m1's array for its index (`storePath`),
computed once per select (`rowC`). -/
def selPath (S : Store) (V : View) (full : Bool) (m1 : Nat) : List (Nat × List LE) :=
  match descOf S V full m1 with
  | some d => pathD S V full d
  | none => []

/-- The instances of two reads d1, d2 of one sort (`P`: d1's store
chain): the array of d2 on the store chain of d1's array, or an arm of
an ite that is d1's array; equal indices give equal values. -/
def rowTwoD (S : Store) (V : View) (full : Bool) (d1 : Desc) (P : List (Nat × List LE)) (d2 : Desc) : List LE :=
  if d2.w = d1.w ∧ d2.i = d1.i then
    let same := eqE (vE d1.i d1.j) (vE d1.i d2.j)
    let res := eqE (vE d1.w d1.m) (vE d1.w d2.m)
    let chain := P.filterMap fun pc =>
      if pc.1 = d2.a then some (implE (conjE (same :: pc.2)) res) else none
    let ite : List LE := match S[d1.a]? with
      | some e =>
        match e.term, kidsOf V full e with
        | .node .ite (.array i' w') _, [c, p, q] =>
          if i' = d1.i ∧ w' = d1.w then
            (if p = d2.a then [implE (andE (bE c) same) res] else []) ++
            (if q = d2.a then [implE (andE (.not (bE c)) same) res] else [])
          else []
        | _, _ => []
      | none => []
    chain ++ ite
  else []

/-- The instances of two selects m1, m2 (`rowTwoD`). -/
def rowTwo (S : Store) (V : View) (full : Bool) (m1 : Nat) (P : List (Nat × List LE)) (m2 : Nat) : List LE :=
  match descOf S V full m1, descOf S V full m2 with
  | some d1, some d2 => rowTwoD S V full d1 P d2
  | _, _ => []

/-- The instances of two reads d1, d2 of one sort whose store chains (P1,
P2) meet at a node p: equal indices give equal values when both chains'
conditions hold (both reads agree with p's value at the index). -/
def sharedD (d1 : Desc) (P1 : List (Nat × List LE)) (d2 : Desc) (P2 : List (Nat × List LE)) : List LE :=
  if d2.w = d1.w ∧ d2.i = d1.i then
    let same := eqE (vE d1.i d1.j) (vE d1.i d2.j)
    let res := eqE (vE d1.w d1.m) (vE d1.w d2.m)
    P1.flatMap fun pc1 => P2.filterMap fun pc2 =>
      if pc1.1 = pc2.1 then some (implE (conjE (same :: (pc1.2 ++ pc2.2))) res) else none
  else []

/-! ## Arrays: extensionality

Two arrays x, y of sort array<bvI,bvW> are equal when they agree at
every index. A group reads x and y at one fresh index variable k (the
reads sx, sy: fresh value variables): for the step's sides, the goal is
sx = sy; for an equality node n = (x = y) of the formula, the constraint
n <-> sx = sy. Valid for one choice of k: an index where x and y differ
when they do (`ext_exists`). The reads take part in the read-over-write
instances (`rowOneD`, `rowTwoD`, `sharedD`). The fresh variables are
numbered above the store's nodes (`keyBound`): group t has k = B + 3t,
sx = B + 3t + 1, sy = B + 3t + 2. -/

/-- A group: the arrays x, y (index width i, element width w), and the
equality node of the formula it reads (none: the step's sides). -/
structure XG where
  i : Nat
  w : Nat
  x : Nat
  y : Nat
  e : Option Nat

/-- The nodes of a group are arrays of its sort. -/
def XG.wf (S : Store) (g : XG) : Bool :=
  srtOf S g.x == some (.array g.i g.w) && srtOf S g.y == some (.array g.i g.w)

/-- The two reads of group t. -/
def virtD (B t : Nat) (g : XG) : List Desc :=
  [⟨B + 3 * t + 1, g.w, g.x, B + 3 * t, g.i⟩, ⟨B + 3 * t + 2, g.w, g.y, B + 3 * t, g.i⟩]

def virts (B : Nat) (G : List XG) : List Desc :=
  (List.range G.length).flatMap fun t => match G[t]? with
    | some g => virtD B t g
    | none => []

/-- An equality node's group: n <-> sx = sy. -/
def groupC (B t : Nat) (g : XG) : List LE :=
  match g.e with
  | some n => [iffE (bE n) (eqE (vE g.w (B + 3 * t + 1)) (vE g.w (B + 3 * t + 2)))]
  | none => []

def groupsC (B : Nat) (G : List XG) : List LE :=
  (List.range G.length).flatMap fun t => match G[t]? with
    | some g => groupC B t g
    | none => []

/-- Node n = (x = y) of two arrays as a group (its arguments as read). -/
def eqArrOf (S : Store) (V : View) (full : Bool) (n : Nat) : Option XG :=
  match S[n]? with
  | some e =>
    match e.term, kidsOf V full e with
    | .node .eq .bool [tx, _], [x, y] =>
      match tx.srt with
      | .array i w => some ⟨i, w, x, y, some n⟩
      | _ => none
    | _, _ => none
  | none => none

/-- The extensionality instances of groups G (fresh variables from B) with
the reads of the selects `reals`: each group read's value instances, the
instances of each group read with every other read (both orders, and
through a shared node of their store chains), and the groups' equality
constraints. -/
def extC (S : Store) (V : View) (full : Bool) (B : Nat) (G : List XG) (reals : List Desc) : List LE :=
  let vs := virts B G
  vs.flatMap (rowOneD S V full) ++
  vs.flatMap (fun d1 =>
    let P1 := pathD S V full d1
    (reals ++ vs).flatMap fun d2 =>
      if d2 = d1 then [] else
        let P2 := pathD S V full d2
        rowTwoD S V full d1 P1 d2 ++ rowTwoD S V full d2 P2 d1 ++ sharedD d1 P1 d2 P2) ++
  groupsC B G

/-- The goal of a step whose sides are of sort s: they are equal (for
arrays: their reads in group 0, numbered from `keyBound S + 1`). -/
def goalOf (S : Store) (a b : Nat) (s : Srt) : Option LE :=
  match s with
  | .array _ w => some (eqE (vE w (keyBound S + 1 + 1)) (vE w (keyBound S + 1 + 2)))
  | _ => sameE (kOf S) a b s

/-- The step's group: its sides when they are arrays. -/
def goalG (a b : Nat) (s : Srt) : List XG :=
  match s with
  | .array i w => [⟨i, w, a, b, none⟩]
  | _ => []

/-- The extensionality constraints of a formula: none without a group. -/
def extOf (S : Store) (V : View) (full : Bool) (G0 : List XG) (apps : List Nat) : List LE :=
  let G := G0 ++ (apps.filterMap (eqArrOf S V full)).filter (·.wf S)
  if G.isEmpty then [] else extC S V full (keyBound S + 1) G (apps.filterMap (descOf S V full))

/-- The read-over-write instances of the selects recorded (each node and
each ordered pair of distinct nodes; each select's store chain once). -/
def rowC (S : Store) (V : View) (full : Bool) (apps : List Nat) : List LE :=
  apps.flatMap (rowOne S V full) ++
    apps.flatMap fun m1 =>
      let P := selPath S V full m1
      apps.flatMap fun m2 => if m2 = m1 then [] else rowTwo S V full m1 P m2

/-- Ackermann's constraints of the foreign nodes recorded (every pair;
quadratic in the foreign nodes of the formula), and the read-over-write
instances of the selects. -/
def ackC (S : Store) (V : View) (full : Bool) (apps : List Nat) : List LE :=
  (pairs (apps.filterMap (appOf S V full))).filterMap (fun pq => ackOne (kOf S) pq.1 pq.2) ++
    rowC S V full apps

/-- The formula of an e step: the constraints below the sides and of the
cited facts (the nodes in `free` and below them left free), the
Ackermann constraints of the foreign nodes, and a != b. `none`: a node
not found (the step is rejected). -/
def formulaAB (x : ClassIn) (full : Bool) (free : HashSet Nat) (a b : Nat) : Option LE :=
  match srtOf x.store x.a with
  | none => none
  | some s =>
    match goalOf x.store a b s with
    | none => none
    | some goal =>
      let G0 := goalG a b s
      if !G0.all (·.wf x.store) then none else
      let fs := x.hints.toList.filterMap fun h => x.facts[h]?
      let hs := fs.map (factC x.store)
      let p := pushNew {} [] (a :: b :: hs.flatMap (·.2))
      match gather x.store {} x.view full free (x.store.size + 1) p.2 { seen := p.1, cs := (hs.filterMap (·.1)).toArray } with
      | some g => some (andE (conjE (g.cs.toList ++ ackC x.store x.view full g.apps.toList ++
          extOf x.store x.view full G0 g.apps.toList)) (.not goal))
      | none => none

/-- The formula with the sides as read (`formulaAB`). -/
def formula (x : ClassIn) (full : Bool) (free : HashSet Nat) : Option LE :=
  formulaAB x full free (if full then x.a else rd x.view x.a) (if full then x.b else rd x.view x.b)

def tryF : Option LE → SatOracle → Bool
  | some φ, sat => refutes sat φ
  | none, _ => false

/-- The fallback, three tries, each accepted when the oracle's
refutation checks: through the view with the nodes below both sides
free; through the view; through the nodes' own arguments with the
view's entries as equalities. -/
def fallback (sat : SatOracle) (x : ClassIn) : Bool :=
  tryF (formula x false (shared x.store x.view (rd x.view x.a) (rd x.view x.b))) sat ||
  tryF (formula x false {}) sat ||
  tryF (formula x true {}) sat

/-- The formula of an f step: the constraints below the atom's nodes and
of the cited facts, and the atom's negation (`factC` of the atom). -/
def factFormula (x : FactIn) (full : Bool) : Option LE :=
  match (factC x.store (.atom x.k x.args x.ints)).1 with
  | none => none
  | some goal =>
    let fs := x.hints.toList.filterMap fun h => x.facts[h]?
    let hs := fs.map (factC x.store)
    let p := pushNew {} [] (x.args.toList ++ hs.flatMap (·.2))
    match gather x.store {} x.view full {} (x.store.size + 1) p.2 { seen := p.1, cs := (hs.filterMap (·.1)).toArray } with
    | some g => some (andE (conjE (g.cs.toList ++ ackC x.store x.view full g.apps.toList)) (.not goal))
    | none => none

/-- The fallback of f steps: through the view, then through the nodes'
own arguments. -/
def fallbackF (sat : SatOracle) (x : FactIn) : Bool :=
  tryF (factFormula x false) sat || tryF (factFormula x true) sat

/-! ## Soundness -/

/-- The encoding of an assignment that agrees with I is injective on the
values of the store's nodes. -/
theorem AgreeAll.inj {S : Store} {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment}
    (hA : AgreeAll S I enc A) {n m : Nat} {tn tm : Term} (hn : S.term? n = some tn) (hm : S.term? m = some tm) :
    InjOn enc (val I tn) (val I tm) :=
  fun h1 h2 h3 => hA.2 n m tn tm hn hm h1 h2 h3

theorem sameE_valid {S : Store} {m h : Nat} {tm th : Term} {s : Srt} (hm : S.term? m = some tm)
    (hh : S.term? h = some th) (he : ∀ I, val I tm = val I th) (hs : tm.srt = s) {C : LE}
    (hC : sameE (kOf S) m h s = some C) : Valid S C := by
  intro I enc A hA
  have hs' : th.srt = s := by rw [← hs]; exact (congrArg Sigma.fst (he I)).symm
  exact (sameE_iff A (hA.1 m tm hm) (hA.1 h th hh) hs hs' (hA.inj hm hh) hC).mpr (he I)

theorem srtOf_some {S : Store} {n : Nat} {s : Srt} (h : srtOf S n = some s) :
    ∃ t, S.term? n = some t ∧ t.srt = s := by
  simp only [srtOf, Option.map_eq_some_iff] at h; exact h

/-- The arguments read: each is a node whose term equals the argument's. -/
theorem kids_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) {m : Nat} {e : Node}
    (he : S[m]? = some e) :
    All2 (fun k t => ∃ t', S.term? k = some t' ∧ EqT t t') (kidsOf V full e) e.term.args := by
  have h := StoreOk.args hS he
  unfold kidsOf
  cases full
  · simp only [Bool.false_eq_true, ↓reduceIte]
    clear he
    generalize e.args.toList = l at h ⊢
    generalize e.term.args = ts at h ⊢
    induction h with
    | nil => exact .nil
    | cons hab _ ih =>
      obtain ⟨t', h1, h2⟩ := rd_ok hV hab
      exact .cons ⟨t', h1, h2⟩ ih
  · simp only [↓reduceIte]
    exact h.imp fun a t hat => ⟨t, hat, EqT.refl t⟩

theorem zip_ok {S : Store} {M : Expn} (hM : MSound S M) {I : Interp} {enc : I.U → BitVec (kOf S)}
    {A : BVExpr.Assignment} (hA : AgreeAll S I enc A) {kids : List Nat}
    {ts : List Term} (h : All2 (fun k t => ∃ t', S.term? k = some t' ∧ EqT t t') kids ts) :
    All2 (fun k v => ArgOk A enc (axOf S M) k.1 v) (kids.zip (ts.map Term.srt)) (ts.map (val I)) ∧
      (kids.zip (ts.map Term.srt)).map (·.2) = (ts.map (val I)).map (·.1) := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons hab _ ih =>
    obtain ⟨t', h1, h2⟩ := hab
    refine ⟨.cons ?_ ih.1, ?_⟩
    · simp only; rw [h2 I]; exact ⟨hA.1 _ _ h1, axOf_sound hM hA h1⟩
    · simp only [List.map_cons, List.zip_cons_cons, ih.2]

/-- The encoding is injective on the values of a node's arguments. -/
theorem inj_of_kids {S : Store} {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment}
    (hA : AgreeAll S I enc A) {kids : List Nat} {ts : List Term}
    (h : All2 (fun k t => ∃ t', S.term? k = some t' ∧ EqT t t') kids ts) :
    ∀ v ∈ ts.map (val I), ∀ u ∈ ts.map (val I), InjOn enc v u := by
  intro v hv u hu
  obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp hv
  obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp hu
  obtain ⟨k1, -, t1', h1, e1⟩ := h.mem_right ht1
  obtain ⟨k2, -, t2', h2, e2⟩ := h.mem_right ht2
  rw [e1 I, e2 I]; exact hA.inj h1 h2

theorem opDef_valid {S : Store} {M : Expn} (hM : MSound S M) {V : View} (hS : StoreOk S) (hV : ViewOk S V)
    (full : Bool) {m : Nat}
    {e : Node} (he : S[m]? = some e) {o : Op} {s : Srt} {ts : List Term} (het : e.term = .node o s ts)
    {C : LE} (hC : opDef (kOf S) (axOf S M) m o s ((kidsOf V full e).zip (ts.map Term.srt)) = some C) :
    Valid S C := by
  intro I enc A hA
  have hk := kids_ok hS hV full he
  rw [het] at hk
  obtain ⟨hag, hsrt⟩ := zip_ok hM hA hk
  have hwf : (Term.node o s ts).wf = true := by rw [← het]; exact (hS m e he).1
  have hok : opOk o s ((ts.map (val I)).map (·.1)) = true := by
    simp only [Term.wf, Bool.and_eq_true] at hwf
    simpa [List.map_map, Function.comp_def] using hwf.1
  have hn := hA.1 m e.term (term?_of he)
  rw [het] at hn
  simp only [val, Term.srt, denote_node] at hn
  exact opDef_ok A I.atom I.fn m o s _ _ hok hsrt hag (inj_of_kids hA hk) hn hC

theorem termsOf_pair {S : Store} {p q : Nat} {ts : List Term} (h : termsOf S [p, q] = some ts) :
    ∃ tp tq, ts = [tp, tq] ∧ S.term? p = some tp ∧ S.term? q = some tq := by
  have h2 := termsOf_all2 h
  cases h2 with | @cons _ tp _ _ hp h2 =>
  cases h2 with | @cons _ tq _ _ hq h2 =>
  cases h2
  exact ⟨tp, tq, rfl, hp, hq⟩

theorem termsOf_single {S : Store} {p : Nat} {ts : List Term} (h : termsOf S [p] = some ts) :
    ∃ tp, ts = [tp] ∧ S.term? p = some tp := by
  have h2 := termsOf_all2 h
  cases h2 with | @cons _ tp _ _ hp h2 =>
  cases h2
  exact ⟨tp, rfl, hp⟩

theorem toNat_lt_of_ult {w : Nat} (x y : BitVec w) : x.ult y = true ↔ x.toNat < y.toNat := by
  simp [BitVec.ult]

/-- The constraint of a fact that holds is valid. -/
theorem factC_valid {S : Store} {f : Fact} (hf : FactOk S f) {C : LE} (hC : (factC S f).1 = some C) :
    Valid S C := by
  cases f with
  | weak _ _ _ _ => simp [factC] at hC
  | eq p q =>
    simp only [factC, Option.bind_eq_some_iff] at hC
    obtain ⟨s, hs, hC⟩ := hC
    split at hC
    · obtain ⟨tp, tq, hp, hq, e⟩ := hf
      obtain ⟨tp', hp', hs'⟩ := srtOf_some hs
      rw [hp] at hp'; cases hp'
      exact sameE_valid hp hq e hs' hC
    · simp at hC
  | atom k args ints =>
    obtain ⟨ts, hts, hm⟩ := hf
    cases k with
    | ne =>
      simp only [factC] at hC
      split at hC
      · next p q hargs hints =>
        simp only [Option.bind_eq_some_iff] at hC
        obtain ⟨s, hs, hC⟩ := hC
        split at hC
        · next hq =>
          simp only [Option.map_eq_some_iff] at hC
          obtain ⟨C', hC', rfl⟩ := hC
          rw [hargs] at hts
          obtain ⟨tp, tq, rfl, hp, hq'⟩ := termsOf_pair hts
          obtain ⟨tp', hp', hs'⟩ := srtOf_some hs
          rw [hp] at hp'; cases hp'
          have hqs : srtOf S q = some s := by simpa using hq
          obtain ⟨tq', hq'', hsq⟩ := srtOf_some hqs
          rw [hq'] at hq''; cases hq''
          intro I enc A hA
          have hne := hm I
          rw [hints] at hne
          simp only [atomMeaning] at hne
          simp only [BVLogicalExpr.eval_not, Bool.not_eq_eq_eq_not, Bool.not_true]
          have := sameE_iff A (hA.1 p tp hp) (hA.1 q tq hq') hs' hsq (hA.inj hp hq') hC'
          cases hev : BVLogicalExpr.eval A C'
          · rfl
          · exact absurd (this.mp hev) hne
        · simp at hC
      · simp at hC
    | diff =>
      simp only [factC] at hC
      split at hC
      · next p q c hargs hints =>
        split at hC
        · next w w' hps hqs =>
          split at hC
          · next hw =>
            subst hw
            simp only [Option.some.injEq] at hC; subst hC
            rw [hargs] at hts
            obtain ⟨tp, tq, rfl, hp, hq⟩ := termsOf_pair hts
            obtain ⟨tp', hp', hs'⟩ := srtOf_some hps
            rw [hp] at hp'; cases hp'
            obtain ⟨tq', hq', hsq⟩ := srtOf_some hqs
            rw [hq] at hq'; cases hq'
            intro I enc A hA
            have hd := hm I
            rw [hints] at hd
            simp only [atomMeaning] at hd
            obtain ⟨w2, h1, _, h3⟩ := hd
            rw [hs'] at h1; cases h1
            have ap := agree_bv A (hA.1 p tp hp) (show (val I tp).1 = .bv w from hs')
            have aq := agree_bv A (hA.1 q tq hq) (show (val I tq).1 = .bv w from hsq)
            simp only [eval_eqE, BVExpr.eval_bin, BVBinOp.eval_add, eval_negE, eval_vE, BVExpr.eval_const,
              ap, aq, ← BitVec.sub_eq_add_neg, h3, beq_self_eq_true]
          · simp at hC
        · simp at hC
      · simp at hC
    | range =>
      simp only [factC] at hC
      split at hC
      · next p lo hi hargs hints =>
        split at hC
        · next w hps =>
          simp only [Option.some.injEq] at hC; subst hC
          rw [hargs] at hts
          obtain ⟨tp, rfl, hp⟩ := termsOf_single hts
          obtain ⟨tp', hp', hs'⟩ := srtOf_some hps
          rw [hp] at hp'; cases hp'
          intro I enc A hA
          have hd := hm I
          rw [hints] at hd
          simp only [atomMeaning] at hd
          obtain ⟨w2, h1, hlo, hhi⟩ := hd
          rw [hs'] at h1; cases h1
          have ap := agree_bv A (hA.1 p tp hp) (show (val I tp).1 = .bv w from hs')
          generalize Arg.bv w (val I tp) = X at ap hlo hhi
          have hX := X.isLt
          have hc : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
          simp only [eval_andE, Bool.and_eq_true]
          constructor
          · split
            · rfl
            · split
              · next h0 h1 =>
                simp only [BVLogicalExpr.eval_not, eval_ultE, eval_vE, ap, BVExpr.eval_const,
                  Bool.not_eq_eq_eq_not, Bool.not_true]
                cases hu : X.ult (BitVec.ofNat w lo.toNat)
                · rfl
                · have hl : lo.toNat < 2 ^ w := by omega
                  rw [toNat_lt_of_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at hu
                  omega
              · next h0 h1 => exfalso; omega
          · split
            · next h0 => exfalso; omega
            · split
              · next h0 h1 =>
                simp only [BVLogicalExpr.eval_not, eval_ultE, eval_vE, ap, BVExpr.eval_const,
                  Bool.not_eq_eq_eq_not, Bool.not_true]
                cases hu : (BitVec.ofNat w hi.toNat).ult X
                · rfl
                · have hl : hi.toNat < 2 ^ w := by omega
                  rw [toNat_lt_of_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at hu
                  omega
              · rfl
        · simp at hC
      · simp at hC

/-- Every constraint collected is valid. -/
def CsOk (S : Store) (g : GS) : Prop := ∀ c ∈ g.cs.toList, Valid S c

theorem CsOk.add {S : Store} {g : GS} (h : CsOk S g) {c : Option LE} (hc : ∀ C, c = some C → Valid S C) :
    CsOk S (g.add c) := by
  cases c with
  | none => exact h
  | some C =>
    intro d hd
    simp only [GS.add, Array.toList_push, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact h d hd
    · exact hc _ rfl

theorem viewStep_ok {S : Store} {V : View} (hV : ViewOk S V) {m : Nat} {e : Node} (he : S[m]? = some e)
    {g : GS} (hg : CsOk S g) (st : List Nat) : CsOk S (viewStep (kOf S) V m e g st).1 := by
  unfold viewStep
  split
  · next h hh =>
    have h1 := CsOk.add hg (c := sameE (kOf S) m h e.term.srt) fun C hC => by
      obtain ⟨tm, th, hm, hh', heq⟩ := hV m h hh
      rw [term?_of he] at hm; cases hm
      exact sameE_valid (term?_of he) hh' heq rfl hC
    exact h1
  · exact hg

theorem atomAt_term {S : Store} {r : Nat} {name : String} {s : Srt} (h : atomAt S r name s = true) :
    S.term? r = some (.node (.atom name) s []) := by
  unfold atomAt at h
  split at h
  · next name' s' hr =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hr
  · simp at h

theorem gather_ok {S : Store} {M : Expn} (hM : MSound S M) {V : View} (hS : StoreOk S) (hV : ViewOk S V)
    (full : Bool) (free : HashSet Nat) :
    ∀ (fuel : Nat) (st : List Nat) (g g' : GS), gather S M V full free fuel st g = some g' → CsOk S g → CsOk S g' := by
  intro fuel
  induction fuel with
  | zero => intro st g g' h; simp [gather] at h
  | succ fuel ih =>
    intro st g g' h hg
    cases st with
    | nil => simp only [gather, Option.some.injEq] at h; subst h; exact hg
    | cons m st =>
      simp only [gather] at h
      split at h
      · exact ih _ _ _ h hg
      split at h
      · simp at h
      · next e he =>
        have hg1 := viewStep_ok hV he hg st
        generalize viewStep (kOf S) V m e g st = p at h hg1
        split at h
        · next name s ts0 het =>
          split at h
          · next r hr =>
            refine ih _ _ _ h ?_
            split
            · next hat =>
              refine CsOk.add hg1 fun C hC => ?_
              have hwf := (hS m e he).1
              rw [het] at hwf
              have hts : ts0 = [] := by
                simp only [Term.wf, opOk, Bool.and_eq_true] at hwf
                have := hwf.1.2
                simpa using this
              subst hts
              have hm : S.term? m = some (.node (.atom name) s []) := by rw [term?_of he, het]
              exact sameE_valid hm (atomAt_term hat) (fun _ => rfl) rfl hC
            · exact hg1
          · exact ih _ _ _ h hg1
        · exact ih _ _ _ h hg1
        · next o s ts _ _ het =>
          split at h
          · next c hc =>
            refine ih _ _ _ h ?_
            intro d hd
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
            rcases hd with hd | rfl
            · exact hg1 d hd
            · unfold nodeC at hc
              split at hc
              · simp only [Option.some.injEq] at hc; subst hc
                intro I enc A _; rfl
              · exact opDef_valid hM hS hV full he het hc
          · split at h
            · exact ih _ _ _ h hg1
            · exact ih _ _ _ h hg1

theorem hints_ok {S : Store} {fs : Array Fact} (hF : FactsOk S fs) (hints : List Nat) (seen : HashSet Nat) :
    CsOk S { seen := seen, cs := (((hints.filterMap fun h => fs[h]?).map (factC S)).filterMap (·.1)).toArray } := by
  intro c hc
  simp only [List.mem_filterMap, List.mem_map] at hc
  obtain ⟨p, ⟨f, ⟨h, -, hfh⟩, rfl⟩, hpc⟩ := hc
  exact factC_valid (hF h f hfh) hpc

theorem side_ok {S : Store} {V : View} (hV : ViewOk S V) (full : Bool) {a : Nat} {ta : Term}
    (ha : S.term? a = some ta) : ∃ t, S.term? (if full then a else rd V a) = some t ∧ EqT ta t := by
  cases full
  · exact rd_ok hV ha
  · exact ⟨ta, ha, EqT.refl ta⟩

/-! ### Ackermann's constraints are valid -/

theorem appOf_some {S : Store} {V : View} {full : Bool} {m : Nat} {r : AppR} (h : appOf S V full m = some r) :
    ∃ e name s ts, S[m]? = some e ∧ e.term = .node (.app name) s ts ∧
      r = (m, name, s, (kidsOf V full e).zip (ts.map Term.srt)) := by
  unfold appOf at h
  split at h
  · next e he =>
    split at h
    · next name s ts het =>
      simp only [Option.some.injEq] at h
      exact ⟨e, name, s, ts, he, het, h.symm⟩
    · simp at h
  · simp at h

theorem mem_pairs {α : Type} : ∀ {l : List α} {p : α × α}, p ∈ pairs l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by simp [pairs] at h
  | x :: xs, p, h => by
    simp only [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | h
    · exact ⟨by simp, by simp [hy]⟩
    · obtain ⟨h1, h2⟩ := mem_pairs h
      exact ⟨by simp [h1], by simp [h2]⟩

theorem eval_sameT_conj {S : Store} {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment}
    (hA : AgreeAll S I enc A) :
    ∀ {k1 k2 : List Nat} {ts1 ts2 : List Term},
      All2 (fun k t => ∃ t', S.term? k = some t' ∧ EqT t t') k1 ts1 →
      All2 (fun k t => ∃ t', S.term? k = some t' ∧ EqT t t') k2 ts2 →
      ts1.map Term.srt = ts2.map Term.srt → (∀ t ∈ ts1, t.srt.hasVar = true) →
      (∀ c ∈ List.zipWith (fun k l => sameT (kOf S) k.1 l.1 k.2) (k1.zip (ts1.map Term.srt))
        (k2.zip (ts2.map Term.srt)), c.eval A = true) →
      ts1.map (val I) = ts2.map (val I) := by
  intro k1 k2 ts1 ts2 h1 h2 hs hvar hc
  induction h1 generalizing k2 ts2 with
  | nil => cases ts2 with
    | nil => rfl
    | cons => simp at hs
  | @cons a t l l' hat _ ih =>
    cases h2 with
    | nil => simp at hs
    | @cons b u l2 l2' hbu h2' =>
      simp only [List.map_cons, List.cons.injEq] at hs ⊢
      obtain ⟨t', ht', et⟩ := hat
      obtain ⟨u', hu', eu⟩ := hbu
      simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, List.mem_cons,
        forall_eq_or_imp] at hc
      simp only [List.mem_cons, forall_eq_or_imp] at hvar
      refine ⟨?_, ih h2' hs.2 hvar.2 hc.2⟩
      have e := (sameT_iff A (hA.1 a t' ht') (hA.1 b u' hu') (show t'.srt = t.srt from (EqT.srt et).symm)
        (show u'.srt = t.srt by rw [← EqT.srt eu, hs.1]) (hA.inj ht' hu') hvar.1).mp hc.1
      rw [et I, eu I, e]

/-- Ackermann's constraint of two foreign nodes is valid. -/
theorem ackOne_valid {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {full : Bool} {m1 m2 : Nat}
    {r1 r2 : AppR} (h1 : appOf S V full m1 = some r1) (h2 : appOf S V full m2 = some r2) {C : LE}
    (hC : ackOne (kOf S) r1 r2 = some C) : Valid S C := by
  obtain ⟨e1, n1, s1, ts1, he1, het1, rfl⟩ := appOf_some h1
  obtain ⟨e2, n2, s2, ts2, he2, het2, rfl⟩ := appOf_some h2
  unfold ackOne at hC
  split at hC
  · next hk =>
    simp only [Option.some.injEq] at hC; subst hC
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hsr⟩, hvr⟩, hva⟩ := hk
    intro I enc A hA
    have k1 := kids_ok hS hV full he1
    have k2 := kids_ok hS hV full he2
    rw [het1] at k1; rw [het2] at k2
    simp only [Term.args] at k1 k2
    have hs : ts1.map Term.srt = ts2.map Term.srt := by
      rw [List.map_snd_zip (by simp [k1.length]), List.map_snd_zip (by simp [k2.length])] at hsr
      exact hsr
    simp only [implE, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not, Gate.eval]
    cases hp : (conjE (List.zipWith (fun k l => sameT (kOf S) k.1 l.1 k.2)
        ((kidsOf V full e1).zip (ts1.map Term.srt)) ((kidsOf V full e2).zip (ts2.map Term.srt)))).eval A
    · rfl
    · have hvar : ∀ t ∈ ts1, t.srt.hasVar = true := by
        intro t ht
        have hmem : t.srt ∈ ((kidsOf V full e1).zip (ts1.map Term.srt)).map (·.2) := by
          rw [List.map_snd_zip (by simp [k1.length])]; exact List.mem_map_of_mem ht
        obtain ⟨k, hk, hkt⟩ := List.mem_map.mp hmem
        have := List.all_eq_true.mp hva k hk
        rw [hkt] at this; exact this
      have ea := eval_sameT_conj hA k1 k2 hs hvar ((eval_conjE A _).mp hp)
      have hv : val I e1.term = val I e2.term := by
        rw [het1, het2]
        simp only [val, Term.srt, denote_node, Sem.evalOp, ea]
      have := (sameT_iff A (hA.1 m1 e1.term (term?_of he1)) (hA.1 m2 e2.term (term?_of he2))
        (show e1.term.srt = s1 by rw [het1]; rfl) (show e2.term.srt = s1 by rw [het2]; rfl)
        (hA.inj (term?_of he1) (term?_of he2)) hvr).mpr hv
      simp [this]
  · simp at hC

/-! ### The read-over-write instances are valid -/

theorem val_node_eq (I : Interp) (o : Op) (s : Srt) (ts : List Term) :
    val I (.node o s ts) = ⟨s, Sem.evalOp I.atom I.fn o s (ts.map (val I))⟩ := by
  simp [val, denote_node, Term.srt]

theorem val_select (I : Interp) {ta tj : Term} {i w : Nat} (ha : ta.srt = .array i w) :
    Arg.bv w (val I (.node .select (.bv w) [ta, tj])) = (Arg.as (.array i w) (val I ta)) (Arg.bv i (val I tj)) := by
  rw [val_node_eq]
  simp only [List.map, Sem.evalOp]
  have h1 : (val I ta).1 = .array i w := ha
  generalize val I ta = A at h1 ⊢
  generalize val I tj = J
  rcases A with ⟨sa, x⟩
  simp only at h1; subst h1
  unfold arrOp
  simp only [castBv, Arg.bv, Arg.as, dite_true]
  simp

theorem val_store (I : Interp) {tb tk tv : Term} {i w : Nat} :
    Arg.as (.array i w) (val I (.node .store (.array i w) [tb, tk, tv])) =
      fun x => if x = Arg.bv i (val I tk) then Arg.bv w (val I tv) else Arg.as (.array i w) (val I tb) x := by
  rw [val_node_eq]
  simp only [List.map, Sem.evalOp]
  generalize val I tb = B
  generalize val I tk = K
  generalize val I tv = W
  unfold arrOp
  simp only [Arg.as]
  simp
  rfl

theorem val_constArray (I : Interp) {tv : Term} {i w : Nat} :
    Arg.as (.array i w) (val I (.node .constArray (.array i w) [tv])) = fun _ => Arg.bv w (val I tv) := by
  rw [val_node_eq]
  simp only [List.map, Sem.evalOp]
  generalize val I tv = W
  unfold arrOp
  simp only [Arg.as]
  simp
  rfl

theorem val_ite (I : Interp) {tc tp tq : Term} {s : Srt} :
    Arg.as s (val I (.node .ite s [tc, tp, tq])) =
      if Arg.bool (val I tc) then Arg.as s (val I tp) else Arg.as s (val I tq) := by
  rw [val_node_eq]
  simp only [List.map, Sem.evalOp]
  generalize val I tc = C
  generalize val I tp = P
  generalize val I tq = Q
  split <;> simp only [Arg.as, dite_true]

theorem eval_implE {A : BVExpr.Assignment} {x y : LE} (h : x.eval A = true → y.eval A = true) :
    (implE x y).eval A = true := by
  simp only [implE, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not, Gate.eval]
  cases hx : x.eval A <;> simp_all

/-- The kids of a node of three arguments: their terms, equal to the
arguments'. -/
theorem kids3 {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) {m : Nat} {e : Node}
    (he : S[m]? = some e) {o : Op} {s : Srt} {t1 t2 t3 : Term} (het : e.term = .node o s [t1, t2, t3])
    {a b c : Nat} (hk : kidsOf V full e = [a, b, c]) :
    ∃ u1 u2 u3, S.term? a = some u1 ∧ S.term? b = some u2 ∧ S.term? c = some u3 ∧
      EqT t1 u1 ∧ EqT t2 u2 ∧ EqT t3 u3 := by
  have k := kids_ok hS hV full he
  rw [het, hk] at k
  simp only [Term.args] at k
  rcases k with _ | ⟨⟨u1, h1, e1⟩, _ | ⟨⟨u2, h2, e2⟩, _ | ⟨⟨u3, h3, e3⟩, _⟩⟩⟩
  exact ⟨u1, u2, u3, h1, h2, h3, e1, e2, e3⟩

theorem kids2 {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) {m : Nat} {e : Node}
    (he : S[m]? = some e) {o : Op} {s : Srt} {t1 t2 : Term} (het : e.term = .node o s [t1, t2])
    {a b : Nat} (hk : kidsOf V full e = [a, b]) :
    ∃ u1 u2, S.term? a = some u1 ∧ S.term? b = some u2 ∧ EqT t1 u1 ∧ EqT t2 u2 := by
  have k := kids_ok hS hV full he
  rw [het, hk] at k
  simp only [Term.args] at k
  rcases k with _ | ⟨⟨u1, h1, e1⟩, _ | ⟨⟨u2, h2, e2⟩, _⟩⟩
  exact ⟨u1, u2, h1, h2, e1, e2⟩

theorem kids1 {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) {m : Nat} {e : Node}
    (he : S[m]? = some e) {o : Op} {s : Srt} {t1 : Term} (het : e.term = .node o s [t1])
    {a : Nat} (hk : kidsOf V full e = [a]) :
    ∃ u1, S.term? a = some u1 ∧ EqT t1 u1 := by
  have k := kids_ok hS hV full he
  rw [het, hk] at k
  simp only [Term.args] at k
  rcases k with _ | ⟨⟨u1, h1, e1⟩, _⟩
  exact ⟨u1, h1, e1⟩

/-- A select as the fallback reads it: its value is its array's at its
index. -/
theorem selOf_spec {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {full : Bool} {m w a j i : Nat}
    (h : selOf S V full m = some (w, a, j, i)) :
    ∃ tm ta tj, S.term? m = some tm ∧ S.term? a = some ta ∧ S.term? j = some tj ∧
      tm.srt = .bv w ∧ ta.srt = .array i w ∧ tj.srt = .bv i ∧
      ∀ I, Arg.bv w (val I tm) = Arg.as (.array i w) (val I ta) (Arg.bv i (val I tj)) := by
  unfold selOf at h
  split at h
  · next e he =>
    split at h
    · next w0 ta0 tj0 a0 j0 het hk =>
      split at h
      · next i0 w' hsa =>
        split at h
        · next hw =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          subst hw
          obtain ⟨ua, uj, ha, hj, ea, ej⟩ := kids2 hS hV full he het hk
          have hwf := (hS m e he).1
          rw [het] at hwf
          simp only [Term.wf, opOk, Bool.and_eq_true, List.map, hsa] at hwf
          have hsj : tj0.srt = .bv i0 := by
            obtain ⟨⟨_, h2⟩, _⟩ := hwf
            revert h2
            cases tj0.srt <;> simp
          refine ⟨e.term, ua, uj, term?_of he, ha, hj, by rw [het]; rfl, by rw [← EqT.srt ea, hsa],
            by rw [← EqT.srt ej, hsj], fun I => ?_⟩
          rw [het, val_select I hsa, ea I, ej I]
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem storePath_cs {S : Store} {V : View} {full : Bool} {i w j : Nat} :
    ∀ (fuel a : Nat) (cs : List LE) (p : Nat) (cs' : List LE), (p, cs') ∈ storePath S V full i w j fuel a cs →
      ∀ c ∈ cs, c ∈ cs' := by
  intro fuel
  induction fuel with
  | zero => intro a cs p cs' h; simp [storePath] at h
  | succ fuel ih =>
    intro a cs p cs' h c hc
    simp only [storePath, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hc
    · split at h
      · split at h
        · split at h
          · exact ih _ _ _ _ h c (List.mem_cons_of_mem _ hc)
          · simp at h
        · simp at h
      · simp at h

/-- The store chain: a and each node reached agree at index j when the
conditions of the chain hold. -/
theorem storePath_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {full : Bool} {i w j : Nat}
    {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment} (hA : AgreeAll S I enc A) :
    ∀ (fuel a : Nat) (cs : List LE) (p : Nat) (cs' : List LE), (p, cs') ∈ storePath S V full i w j fuel a cs →
      (∀ c ∈ cs', c.eval A = true) → ∀ ta, S.term? a = some ta → ta.srt = .array i w →
      ∃ tp, S.term? p = some tp ∧ tp.srt = .array i w ∧
        Arg.as (.array i w) (val I ta) (bvOf A j i) = Arg.as (.array i w) (val I tp) (bvOf A j i) := by
  intro fuel
  induction fuel with
  | zero => intro a cs p cs' h; simp [storePath] at h
  | succ fuel ih =>
    intro a cs p cs' h hcs ta hta hsa
    simp only [storePath, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨ta, hta, hsa, rfl⟩
    · split at h
      · next e he =>
        split at h
        · next i' w' tsx b k v het hk =>
          split at h
          · next hiw =>
            obtain ⟨hi, hw⟩ := hiw
            subst i'; subst w'
            rw [term?_of he] at hta; cases hta
            have hwf := (hS a e he).1
            rw [het] at hwf
            simp only [Term.wf, opOk, Bool.and_eq_true] at hwf
            obtain ⟨⟨_, hargs⟩, _⟩ := hwf
            have hlen : tsx.length = 3 := by
              have := congrArg List.length (beq_iff_eq.mp hargs); simpa using this
            match tsx, hlen with
            | [tb0, tk0, tv0], _ =>
            simp only [List.map, beq_iff_eq, List.cons.injEq] at hargs
            obtain ⟨hsb, hsk, -, -⟩ := hargs
            obtain ⟨ub, uk, uv, hb, hk', hv, eb, ek, ev⟩ := kids3 hS hV full he het hk
            obtain ⟨tp, htp, hsp, hval⟩ := ih b _ p cs' h hcs ub hb (by rw [← EqT.srt eb, hsb])
            refine ⟨tp, htp, hsp, ?_⟩
            rw [← hval, het, val_store I]
            have hc0 := hcs _ (storePath_cs fuel b _ p cs' h _ (List.mem_cons_self ..))
            simp only [BVLogicalExpr.eval_not, eval_eqE, eval_vE, Bool.not_eq_true', beq_eq_false_iff_ne] at hc0
            have hkv : bvOf A k i = Arg.bv i (val I tk0) := by
              rw [agree_bv A (hA.1 k uk hk') (show (val I uk).1 = .bv i by show uk.srt = _; rw [← EqT.srt ek, hsk]), ek I]
            rw [hkv] at hc0
            simp only [hc0, ↓reduceIte, eb I]
          · simp at h
        · simp at h
      · simp at h

/-- The meaning of a read under A: m holds a's value at j. -/
def DescOk (S : Store) (I : Interp) (A : BVExpr.Assignment) (d : Desc) : Prop :=
  ∃ ta, S.term? d.a = some ta ∧ ta.srt = .array d.i d.w ∧
    bvOf A d.m d.w = Arg.as (.array d.i d.w) (val I ta) (bvOf A d.j d.i)

theorem bv_of_node {S : Store} {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment}
    (hA : AgreeAll S I enc A) {n w : Nat} {t : Term} (ht : S.term? n = some t) (hs : t.srt = .bv w) :
    bvOf A n w = Arg.bv w (val I t) :=
  agree_bv A (hA.1 n t ht) hs

/-- A select node is a read. -/
theorem descOf_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {full : Bool} {m : Nat} {d : Desc}
    (h : descOf S V full m = some d) {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment}
    (hA : AgreeAll S I enc A) : DescOk S I A d := by
  unfold descOf at h
  cases hs : selOf S V full m with
  | none => rw [hs] at h; simp at h
  | some r =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨w, a, j, i⟩ := r
    obtain ⟨tm, ta, tj, hm, ha, hj, hsm, hsa, hsj, hval⟩ := selOf_spec hS hV hs
    exact ⟨ta, ha, hsa, by simp only; rw [bv_of_node hA hm hsm, hval I, ← bv_of_node hA hj hsj]⟩

theorem rowOneD_holds {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool)
    {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment} (hA : AgreeAll S I enc A)
    (d : Desc) (hd : DescOk S I A d) : ∀ c ∈ rowOneD S V full d, c.eval A = true := by
  obtain ⟨m, w, a, j, i⟩ := d
  obtain ⟨ta, ha, hsa, hdm⟩ := hd
  simp only at ha hsa hdm
  intro c hc
  simp only [rowOneD, pathD] at hc
  simp only [List.mem_flatMap] at hc
  obtain ⟨⟨p, cs⟩, hpc, hc⟩ := hc
  simp only at hc
  split at hc
  · next e he =>
    have hwf := (hS p e he).1
    split at hc
    · next i' w' tsx b k v het hk =>
      split at hc
      · next hiw =>
        obtain ⟨hi, hw⟩ := hiw
        subst i'; subst w'
        simp only [List.mem_singleton] at hc; subst hc
        rw [het] at hwf
        simp only [Term.wf, opOk, Bool.and_eq_true] at hwf
        obtain ⟨⟨_, hargs⟩, _⟩ := hwf
        have hlen : tsx.length = 3 := by
          have := congrArg List.length (beq_iff_eq.mp hargs); simpa using this
        match tsx, hlen with
        | [tb0, tk0, tv0], _ =>
        simp only [List.map, beq_iff_eq, List.cons.injEq] at hargs
        obtain ⟨-, hsk, hsv, -⟩ := hargs
        obtain ⟨ub, uk, uv, -, hk', hv, -, ek, ev⟩ := kids3 hS hV full he het hk
        apply eval_implE
        intro hconj
        have hall := (eval_conjE A _).mp hconj
        have hjk := hall _ (List.mem_cons_self ..)
        simp only [eval_eqE, eval_vE, beq_iff_eq] at hjk
        obtain ⟨tp, htp, -, hpv⟩ := storePath_ok hS hV hA _ a [] p cs hpc
          (fun c hc => hall c (List.mem_cons_of_mem _ hc)) ta ha hsa
        rw [term?_of he, het] at htp; cases htp
        simp only [eval_eqE, eval_vE, beq_iff_eq]
        rw [hdm, hpv, val_store I,
          bv_of_node hA hv (by rw [← EqT.srt ev, hsv]), ← ev I]
        have : bvOf A j i = Arg.bv i (val I tk0) := by
          rw [hjk, bv_of_node hA hk' (by rw [← EqT.srt ek, hsk]), ← ek I]
        simp [this]
      · simp at hc
    · next i' w' tsx v het hk =>
      split at hc
      · next hiw =>
        obtain ⟨hi, hw⟩ := hiw
        subst i'; subst w'
        simp only [List.mem_singleton] at hc; subst hc
        rw [het] at hwf
        simp only [Term.wf, opOk, Bool.and_eq_true] at hwf
        obtain ⟨⟨_, hargs⟩, _⟩ := hwf
        have hlen : tsx.length = 1 := by
          have := congrArg List.length (beq_iff_eq.mp hargs); simpa using this
        match tsx, hlen with
        | [tv0], _ =>
        simp only [List.map, beq_iff_eq, List.cons.injEq] at hargs
        obtain ⟨hsv, -⟩ := hargs
        obtain ⟨uv, hv, ev⟩ := kids1 hS hV full he het hk
        apply eval_implE
        intro hconj
        have hall := (eval_conjE A _).mp hconj
        obtain ⟨tp, htp, -, hpv⟩ := storePath_ok hS hV hA _ a [] p cs hpc hall ta ha hsa
        rw [term?_of he, het] at htp; cases htp
        simp only [eval_eqE, eval_vE, beq_iff_eq]
        rw [hdm, hpv, val_constArray I,
          bv_of_node hA hv (by rw [← EqT.srt ev, hsv]), ← ev I]
      · simp at hc
    · simp at hc
  · simp at hc

theorem rowOne_valid {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) (m : Nat) :
    ∀ c ∈ rowOne S V full m, Valid S c := by
  intro c hc I enc A hA
  unfold rowOne at hc
  split at hc
  · next d hd => exact rowOneD_holds hS hV full hA d (descOf_ok hS hV hd hA) c hc
  · simp at hc

theorem rowTwoD_holds {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool)
    {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment} (hA : AgreeAll S I enc A)
    (d1 d2 : Desc) (hd1 : DescOk S I A d1) (hd2 : DescOk S I A d2) :
    ∀ c ∈ rowTwoD S V full d1 (pathD S V full d1) d2, c.eval A = true := by
  obtain ⟨m1, w, a, j, i⟩ := d1
  obtain ⟨m2, w2, a2, j2, i2⟩ := d2
  obtain ⟨ta, ha, hsa, hdm1⟩ := hd1
  obtain ⟨ta2, ha2, hsa2, hdm2⟩ := hd2
  simp only at ha hsa hdm1 ha2 hsa2 hdm2
  intro c hc
  unfold rowTwoD at hc
  split at hc
  · next hwi =>
      obtain ⟨hw, hi⟩ := hwi
      simp only at hw hi
      subst w2; subst i2
      -- the common conclusion: equal indices and equal arrays at the index
      have fin : bvOf A j i = bvOf A j2 i →
          Arg.as (.array i w) (val I ta) (bvOf A j i) = Arg.as (.array i w) (val I ta2) (bvOf A j i) →
          (eqE (vE w m1) (vE w m2)).eval A = true := by
        intro hjj hval
        simp only [eval_eqE, eval_vE, beq_iff_eq]
        rw [hdm1, hdm2, ← hjj, hval]
      simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · simp only [List.mem_filterMap] at hc
        obtain ⟨⟨p, cs⟩, hpc, hc⟩ := hc
        simp only [pathD] at hpc
        simp only at hc
        split at hc
        · next hp =>
          subst hp
          simp only [Option.some.injEq] at hc; subst hc
          apply eval_implE
          intro hconj
          have hall := (eval_conjE A _).mp hconj
          have hjj := hall _ (List.mem_cons_self ..)
          simp only [eval_eqE, eval_vE, beq_iff_eq] at hjj
          obtain ⟨tp, htp, -, hpv⟩ := storePath_ok hS hV hA _ a [] p cs hpc
            (fun c hc => hall c (List.mem_cons_of_mem _ hc)) ta ha hsa
          rw [ha2] at htp; cases htp
          exact fin hjj hpv
        · simp at hc
      · split at hc
        · next e he =>
          split at hc
          · next i' w' tsx c0 p q het hk =>
            split at hc
            · next hiw =>
              obtain ⟨hi, hw⟩ := hiw
              subst i'; subst w'
              have hwf := (hS a e he).1
              rw [term?_of he] at ha; cases ha
              rw [het] at hwf
              simp only [Term.wf, opOk, Bool.and_eq_true] at hwf
              obtain ⟨⟨_, hargs⟩, _⟩ := hwf
              match tsx, hargs with
              | [tc0, tp0, tq0], hargs =>
              simp only [List.map, Bool.and_eq_true, beq_iff_eq] at hargs
              obtain ⟨⟨hsc, -⟩, -⟩ := hargs
              obtain ⟨uc, up, uq, hc', hp, hq, ec, ep, eq⟩ := kids3 hS hV full he het hk
              have hbit : ∀ I enc A, AgreeAll S I enc A → (bE c0).eval A = Arg.bool (val I tc0) := by
                intro I enc A hA
                rw [eval_bE, agree_bool A (hA.1 c0 uc hc') (show uc.srt = .bool by rw [← EqT.srt ec, hsc]), ec I]
              simp only [List.mem_append] at hc
              rcases hc with hc | hc
              · split at hc
                · next hpa =>
                  subst hpa
                  simp only [List.mem_singleton] at hc; subst hc
                  apply eval_implE
                  intro hh
                  simp only [eval_andE, Bool.and_eq_true, eval_eqE, eval_vE, beq_iff_eq] at hh
                  rw [hbit I enc A hA] at hh
                  rw [hp] at ha2; cases ha2
                  refine fin hh.2 ?_
                  rw [het, val_ite I]
                  simp only [hh.1, ↓reduceIte, ep I]
                · simp at hc
              · split at hc
                · next hqa =>
                  subst hqa
                  simp only [List.mem_singleton] at hc; subst hc
                  apply eval_implE
                  intro hh
                  simp only [eval_andE, Bool.and_eq_true, BVLogicalExpr.eval_not, Bool.not_eq_true',
                    eval_eqE, eval_vE, beq_iff_eq] at hh
                  rw [hbit I enc A hA] at hh
                  rw [hq] at ha2; cases ha2
                  refine fin hh.2 ?_
                  rw [het, val_ite I]
                  simp only [hh.1, Bool.false_eq_true, ↓reduceIte, eq I]
                · simp at hc
            · simp at hc
          · simp at hc
        · simp at hc
  · simp at hc

theorem rowTwo_valid {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) (m1 m2 : Nat) :
    ∀ c ∈ rowTwo S V full m1 (selPath S V full m1) m2, Valid S c := by
  intro c hc I enc A hA
  unfold rowTwo at hc
  split at hc
  · next d1 d2 h1 h2 =>
    have hp : selPath S V full m1 = pathD S V full d1 := by simp [selPath, h1]
    rw [hp] at hc
    exact rowTwoD_holds hS hV full hA d1 d2 (descOf_ok hS hV h1 hA) (descOf_ok hS hV h2 hA) c hc
  · simp at hc

theorem sharedD_holds {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool)
    {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment} (hA : AgreeAll S I enc A)
    (d1 d2 : Desc) (hd1 : DescOk S I A d1) (hd2 : DescOk S I A d2) :
    ∀ c ∈ sharedD d1 (pathD S V full d1) d2 (pathD S V full d2), c.eval A = true := by
  obtain ⟨m1, w, a, j, i⟩ := d1
  obtain ⟨m2, w2, a2, j2, i2⟩ := d2
  obtain ⟨ta, ha, hsa, hdm1⟩ := hd1
  obtain ⟨ta2, ha2, hsa2, hdm2⟩ := hd2
  simp only at ha hsa hdm1 ha2 hsa2 hdm2
  intro c hc
  unfold sharedD at hc
  split at hc
  · next hwi =>
    obtain ⟨hw, hi⟩ := hwi
    simp only at hw hi
    subst w2; subst i2
    simp only [List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨⟨p1, cs1⟩, hp1, ⟨p2, cs2⟩, hp2, hc⟩ := hc
    simp only at hc
    split at hc
    · next hpp =>
      subst hpp
      simp only [Option.some.injEq] at hc; subst hc
      apply eval_implE
      intro hconj
      have hall := (eval_conjE A _).mp hconj
      have hjj := hall _ (List.mem_cons_self ..)
      simp only [eval_eqE, eval_vE, beq_iff_eq] at hjj
      simp only [pathD] at hp1 hp2
      obtain ⟨tp, htp, -, hv1⟩ := storePath_ok hS hV hA _ a [] p1 cs1 hp1
        (fun c hc => hall c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))) ta ha hsa
      obtain ⟨tp', htp', -, hv2⟩ := storePath_ok hS hV hA _ a2 [] p1 cs2 hp2
        (fun c hc => hall c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))) ta2 ha2 hsa2
      rw [htp] at htp'; cases htp'
      simp only [eval_eqE, eval_vE, beq_iff_eq]
      rw [hdm1, hdm2, hv1, hv2, hjj]
    · simp at hc
  · simp at hc

/-- The fresh variables hold the reads of the groups at an index where
their arrays differ, if they do. -/
def SlotsOk (S : Store) (I : Interp) (A : BVExpr.Assignment) (B : Nat) (G : List XG) : Prop :=
  ∀ t g, G[t]? = some g → ∃ tx ty, S.term? g.x = some tx ∧ S.term? g.y = some ty ∧
    tx.srt = .array g.i g.w ∧ ty.srt = .array g.i g.w ∧
    bvOf A (B + 3 * t + 1) g.w = Arg.as (.array g.i g.w) (val I tx) (bvOf A (B + 3 * t) g.i) ∧
    bvOf A (B + 3 * t + 2) g.w = Arg.as (.array g.i g.w) (val I ty) (bvOf A (B + 3 * t) g.i) ∧
    (Arg.as (.array g.i g.w) (val I tx) = Arg.as (.array g.i g.w) (val I ty) ↔
      Arg.as (.array g.i g.w) (val I tx) (bvOf A (B + 3 * t) g.i) =
        Arg.as (.array g.i g.w) (val I ty) (bvOf A (B + 3 * t) g.i))

/-- The equality node of each group is the equality of its arrays. -/
def GroupsOk (S : Store) (G : List XG) : Prop :=
  ∀ g ∈ G, ∀ n, g.e = some n → ∃ tn, S.term? n = some tn ∧ tn.srt = .bool ∧
    ∀ (I : Interp) tx ty, S.term? g.x = some tx → S.term? g.y = some ty →
      tx.srt = .array g.i g.w → ty.srt = .array g.i g.w →
      (Arg.bool (val I tn) = true ↔ Arg.as (.array g.i g.w) (val I tx) = Arg.as (.array g.i g.w) (val I ty))

theorem virts_ok {S : Store} {I : Interp} {A : BVExpr.Assignment} {B : Nat} {G : List XG}
    (hsl : SlotsOk S I A B G) : ∀ d ∈ virts B G, DescOk S I A d := by
  intro d hd
  simp only [virts, List.mem_flatMap, List.mem_range] at hd
  obtain ⟨t, -, hd⟩ := hd
  cases hg : G[t]? with
  | none => rw [hg] at hd; simp at hd
  | some g =>
    rw [hg] at hd
    obtain ⟨tx, ty, hx, hy, hsx, hsy, h1, h2, -⟩ := hsl t g hg
    simp only [virtD, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨tx, hx, hsx, h1⟩
    · exact ⟨ty, hy, hsy, h2⟩

theorem groupsC_holds {S : Store} {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment}
    (hA : AgreeAll S I enc A) {B : Nat} {G : List XG} (hsl : SlotsOk S I A B G) (hG : GroupsOk S G) :
    ∀ c ∈ groupsC B G, c.eval A = true := by
  intro c hc
  simp only [groupsC, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨t, -, hc⟩ := hc
  cases hg : G[t]? with
  | none => rw [hg] at hc; simp at hc
  | some g =>
    simp only [hg] at hc
    unfold groupC at hc
    split at hc
    · next n hn =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; subst hc
      obtain ⟨tx, ty, hx, hy, hsx, hsy, h1, h2, hw⟩ := hsl t g hg
      obtain ⟨tn, htn, hsn, hiff⟩ := hG g (List.mem_of_getElem? hg) n hn
      have hb := agree_bool A (hA.1 n tn htn) hsn
      have hiff := hiff I tx ty hx hy hsx hsy
      simp only [eval_iffE, eval_bE, eval_eqE, eval_vE]
      rw [hb, h1, h2]
      generalize Arg.bool (val I tn) = b at hiff ⊢
      cases b <;> simp_all
    · simp at hc

theorem extC_holds {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool)
    {I : Interp} {enc : I.U → BitVec (kOf S)} {A : BVExpr.Assignment} (hA : AgreeAll S I enc A)
    {B : Nat} {G : List XG} {reals : List Desc} (hsl : SlotsOk S I A B G) (hG : GroupsOk S G)
    (hr : ∀ d ∈ reals, DescOk S I A d) : ∀ c ∈ extC S V full B G reals, c.eval A = true := by
  have hv := virts_ok hsl
  intro c hc
  simp only [extC, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (⟨d, hd, hc⟩ | ⟨d1, hd1, d2, hd2, hc⟩) | hc
  · exact rowOneD_holds hS hV full hA d (hv d hd) c hc
  · have h2 : DescOk S I A d2 := by
      rcases hd2 with h | h
      · exact hr d2 h
      · exact hv d2 h
    split at hc
    · simp at hc
    · simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact rowTwoD_holds hS hV full hA d1 d2 (hv d1 hd1) h2 c hc
      · exact rowTwoD_holds hS hV full hA d2 d1 h2 (hv d1 hd1) c hc
      · exact sharedD_holds hS hV full hA d1 d2 (hv d1 hd1) h2 c hc
  · exact groupsC_holds hA hsl hG c hc

theorem argBeq_iff {U : Type} [DecidableEq U] (a b : Arg U) : Arg.beq a b = true ↔ a = b := by
  rcases a with ⟨s, x⟩
  rcases b with ⟨s', y⟩
  by_cases h : s = s'
  · subst h; simp [Arg.beq]
  · simp only [Arg.beq, h, dite_false, Bool.false_eq_true, false_iff]
    intro h'; cases h'; exact h rfl

theorem arg_eq_iff_as {U : Type} [Inhabited U] {a b : Arg U} {s : Srt} (ha : a.1 = s) (hb : b.1 = s) :
    a = b ↔ a.as s = b.as s := by
  rcases a with ⟨sa, xa⟩; rcases b with ⟨sb, xb⟩
  simp only at ha hb; subst ha; subst hb
  simp [Arg.as]

theorem eqArrOf_spec {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {full : Bool} {n : Nat} {g : XG}
    (h : eqArrOf S V full n = some g) : ∀ m, g.e = some m → ∃ tn, S.term? m = some tn ∧ tn.srt = .bool ∧
      ∀ (I : Interp) tx ty, S.term? g.x = some tx → S.term? g.y = some ty →
        tx.srt = .array g.i g.w → ty.srt = .array g.i g.w →
        (Arg.bool (val I tn) = true ↔ Arg.as (.array g.i g.w) (val I tx) = Arg.as (.array g.i g.w) (val I ty)) := by
  unfold eqArrOf at h
  split at h
  · next e he =>
    split at h
    · next tx0 t2 x y het hk =>
      split at h
      · next i w hsrt =>
        simp only [Option.some.injEq] at h; subst h
        intro m hm; simp only [Option.some.injEq] at hm; subst hm
        obtain ⟨ux, uy, hx, hy, ex, ey⟩ := kids2 hS hV full he het hk
        refine ⟨e.term, term?_of he, by rw [het]; rfl, fun I tx ty htx hty hsx hsy => ?_⟩
        simp only at htx hty hsx hsy ⊢
        rw [hx] at htx; cases htx
        rw [hy] at hty; cases hty
        rw [het, val_node_eq]
        simp only [List.map, Sem.evalOp, Sem.boolOp]
        show Arg.beq (val I tx0) (val I t2) = true ↔ _
        rw [argBeq_iff, ex I, ey I]
        exact arg_eq_iff_as hsx hsy
      · simp at h
    · simp at h
  · simp at h

/-- An index where two arrays differ, if they do. -/
noncomputable def witnessIdx {i w : Nat} (f g : BitVec i → BitVec w) : BitVec i := by
  classical
  exact if h : f = g then 0 else Classical.choose (Classical.not_forall.mp (fun hall => h (funext hall)))

theorem witnessIdx_spec {i w : Nat} (f g : BitVec i → BitVec w) : f = g ↔ f (witnessIdx f g) = g (witnessIdx f g) := by
  classical
  by_cases h : f = g
  · subst h; simp
  · have hs := Classical.choose_spec (Classical.not_forall.mp (fun hall => h (funext hall)))
    have : witnessIdx f g = Classical.choose (Classical.not_forall.mp (fun hall => h (funext hall))) := by
      simp [witnessIdx, h]
    rw [this]
    exact ⟨fun e => absurd e h, fun e => absurd e hs⟩

/-- Array node n's value (sort array<bvI,bvW>), zero when n is not a node. -/
noncomputable def arrOfN (S : Store) (I : Interp) (n i w : Nat) : BitVec i → BitVec w :=
  match S.term? n with
  | some t => Arg.as (.array i w) (val I t)
  | none => fun _ => 0

/-- The fresh variables can hold the groups' reads at a witness index. -/
theorem ext_exists (S : Store) (I : Interp) (G : List XG) (hwf : ∀ g ∈ G, g.wf S = true) :
    ∃ enc A, AgreeAll S I enc A ∧ SlotsOk S I A (keyBound S + 1) G := by
  let kv : (g : XG) → BitVec g.i := fun g => witnessIdx (arrOfN S I g.x g.i g.w) (arrOfN S I g.y g.i g.w)
  let ext : Nat → BVExpr.PackedBitVec := fun r => match G[r / 3]? with
    | some g =>
      if r % 3 = 0 then ⟨kv g⟩
      else if r % 3 = 1 then ⟨arrOfN S I g.x g.i g.w (kv g)⟩
      else ⟨arrOfN S I g.y g.i g.w (kv g)⟩
    | none => ⟨0#0⟩
  obtain ⟨enc, A, hA, hget⟩ := agreeAll_ext S I (3 * G.length) ext
  refine ⟨enc, A, hA, fun t g hg => ?_⟩
  have ht : t < G.length := by
    rcases List.getElem?_eq_some_iff.mp hg with ⟨h, -⟩; exact h
  have hw := hwf g (List.mem_of_getElem? hg)
  simp only [XG.wf, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨tx, htx, hsx⟩ := srtOf_some hw.1
  obtain ⟨ty, hty, hsy⟩ := srtOf_some hw.2
  have hX : arrOfN S I g.x g.i g.w = Arg.as (.array g.i g.w) (val I tx) := by
    unfold arrOfN; rw [htx]
  have hY : arrOfN S I g.y g.i g.w = Arg.as (.array g.i g.w) (val I ty) := by
    unfold arrOfN; rw [hty]
  have g0 : A.get (keyBound S + 1 + 3 * t) = ⟨kv g⟩ := by
    rw [hget (3 * t) (by omega)]
    have e1 : 3 * t / 3 = t := by omega
    have e2 : 3 * t % 3 = 0 := by omega
    simp only [ext, e1, e2, hg, ↓reduceIte]
  have g1 : A.get (keyBound S + 1 + 3 * t + 1) = ⟨arrOfN S I g.x g.i g.w (kv g)⟩ := by
    rw [show keyBound S + 1 + 3 * t + 1 = keyBound S + 1 + (3 * t + 1) by omega, hget _ (by omega)]
    have e1 : (3 * t + 1) / 3 = t := by omega
    have e2 : (3 * t + 1) % 3 = 1 := by omega
    simp only [ext, e1, e2, hg]
    rfl
  have g2 : A.get (keyBound S + 1 + 3 * t + 2) = ⟨arrOfN S I g.y g.i g.w (kv g)⟩ := by
    rw [show keyBound S + 1 + 3 * t + 2 = keyBound S + 1 + (3 * t + 2) by omega, hget _ (by omega)]
    have e1 : (3 * t + 2) / 3 = t := by omega
    have e2 : (3 * t + 2) % 3 = 2 := by omega
    simp only [ext, e1, e2, hg]
    rfl
  have b0 := bvOf_of_get g0
  refine ⟨tx, ty, htx, hty, hsx, hsy, ?_, ?_, ?_⟩
  · rw [bvOf_of_get g1, b0, hX]
  · rw [bvOf_of_get g2, b0, hY]
  · rw [b0, ← hX, ← hY]
    exact witnessIdx_spec _ _

theorem slots_prefix {S : Store} {I : Interp} {A : BVExpr.Assignment} {B : Nat} {G1 G2 : List XG}
    (h : SlotsOk S I A B (G1 ++ G2)) : SlotsOk S I A B G1 := by
  intro t g hg
  refine h t g ?_
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1]
  exact hg

/-- The extensionality constraints hold under an assignment that agrees
with I and holds the step's group's reads at a witness index. -/
theorem extOf_holds {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool)
    {G0 : List XG} (apps : List Nat) (hw : ∀ g ∈ G0, g.wf S = true) (he : ∀ g ∈ G0, g.e = none) (I : Interp) :
    ∃ enc A, AgreeAll S I enc A ∧ SlotsOk S I A (keyBound S + 1) G0 ∧
      ∀ c ∈ extOf S V full G0 apps, c.eval A = true := by
  have hwG : ∀ g ∈ G0 ++ (apps.filterMap (eqArrOf S V full)).filter (·.wf S), g.wf S = true := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hw g h
    · exact (List.mem_filter.mp h).2
  obtain ⟨enc, A, hA, hsl⟩ := ext_exists S I _ hwG
  refine ⟨enc, A, hA, slots_prefix hsl, ?_⟩
  unfold extOf
  simp only
  split
  · simp
  · refine extC_holds hS hV full hA hsl ?_ ?_
    · intro g hg n hn
      rcases List.mem_append.mp hg with h | h
      · rw [he g h] at hn; cases hn
      · obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp (List.mem_filter.mp h).1
        exact eqArrOf_spec hS hV hm n hn
    · intro d hd
      obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hd
      exact descOf_ok hS hV hm hA

theorem rowC_valid {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) (apps : List Nat) :
    ∀ c ∈ rowC S V full apps, Valid S c := by
  intro c hc
  simp only [rowC, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨m, -, hc⟩ | ⟨m1, -, m2, -, hc⟩
  · exact rowOne_valid hS hV full m c hc
  · split at hc
    · simp at hc
    · exact rowTwo_valid hS hV full _ _ c hc

theorem ackC_valid {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) (full : Bool) (apps : List Nat) :
    ∀ c ∈ ackC S V full apps, Valid S c := by
  intro c hc
  simp only [ackC, List.mem_append] at hc
  rcases hc with hc | hc
  case inr => exact rowC_valid hS hV full apps c hc
  simp only [List.mem_filterMap] at hc
  obtain ⟨pq, hpq, hC⟩ := hc
  obtain ⟨m1r, m2r⟩ := mem_pairs hpq
  obtain ⟨m1, -, h1⟩ := List.mem_filterMap.mp m1r
  obtain ⟨m2, -, h2⟩ := List.mem_filterMap.mp m2r
  exact ackOne_valid hS hV h1 h2 hC

/-- An unsatisfiable formula of a well-formed step: its sides are equal. -/
theorem formula_sound (x : ClassIn) (hS : StoreOk x.store) (hF : FactsOk x.store x.facts)
    (hV : ViewOk x.store x.view)
    (hab : ∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧ ea.term.srt = eb.term.srt)
    (full : Bool) (free : HashSet Nat) {φ : LE} (hφ : formula x full free = some φ) (hu : φ.Unsat) :
    EqN x.store x.a x.b := by
  obtain ⟨ea, eb, ha, hb, hs⟩ := hab
  obtain ⟨ta', hta', ea'⟩ := side_ok hV full (term?_of ha)
  obtain ⟨tb', htb', eb'⟩ := side_ok hV full (term?_of hb)
  unfold formula at hφ
  generalize (if full = true then x.a else rd x.view x.a) = a at hφ hta'
  generalize (if full = true then x.b else rd x.view x.b) = b at hφ htb'
  unfold formulaAB at hφ
  split at hφ
  · simp at hφ
  · next s hsa =>
    obtain ⟨ta, hta, hts⟩ := srtOf_some hsa
    rw [term?_of ha] at hta; cases hta
    split at hφ
    · simp at hφ
    · next goal hgoal =>
      dsimp only at hφ
      split at hφ
      · simp at hφ
      · next hw =>
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
        split at hφ
        · next g hgat =>
          simp only [Option.some.injEq] at hφ; subst hφ
          have hg := gather_ok (MSound.empty _) hS hV full free _ _ _ _ hgat (hints_ok hF x.hints.toList _)
          refine ⟨ea.term, eb.term, term?_of ha, term?_of hb, fun I => ?_⟩
          have hw' : ∀ g ∈ goalG a b s, g.wf x.store = true := by
            intro g hg; exact List.all_eq_true.mp (by simpa using hw) g hg
          have he' : ∀ g ∈ goalG a b s, g.e = none := by
            intro g hg; cases s <;> simp [goalG] at hg; subst hg; rfl
          obtain ⟨enc, A, hA, hsl, hext⟩ := extOf_holds hS hV full g.apps.toList hw' he' I
          have hc : (conjE (g.cs.toList ++ ackC x.store x.view full g.apps.toList ++
              extOf x.store x.view full (goalG a b s) g.apps.toList)).eval A = true :=
            (eval_conjE A _).mpr fun c hc => by
              rcases List.mem_append.mp hc with hc | hc
              · rcases List.mem_append.mp hc with hc | hc
                · exact hg c hc I enc A hA
                · exact ackC_valid hS hV full _ c hc I enc A hA
              · exact hext c hc
          have hφA := hu A
          simp only [eval_andE, hc, BVLogicalExpr.eval_not, Bool.true_and, Bool.not_eq_false'] at hφA
          have hsa' : (val I ta').1 = s := by
            show ta'.srt = s; rw [← EqT.srt ea', hts]
          have hsb' : (val I tb').1 = s := by
            show tb'.srt = s; rw [← EqT.srt eb', ← hs, hts]
          rw [ea' I, eb' I]
          cases s with
          | array i w =>
            simp only [goalOf, Option.some.injEq] at hgoal; subst hgoal
            obtain ⟨tx, ty, hx, hy, -, -, h1, h2, hwit⟩ := hsl 0 ⟨i, w, a, b, none⟩ (by simp [goalG])
            simp only at hx hy h1 h2 hwit
            rw [hta'] at hx; cases hx
            rw [htb'] at hy; cases hy
            simp only [Nat.mul_zero, Nat.add_zero] at h1 h2 hwit
            simp only [eval_eqE, eval_vE, beq_iff_eq] at hφA
            exact (arg_eq_iff_as hsa' hsb').mpr (hwit.mpr (by rw [← h1, ← h2]; exact hφA))
          | _ =>
            simp only [goalOf] at hgoal
            exact (sameE_iff A (hA.1 _ _ hta') (hA.1 _ _ htb') hsa' hsb' (hA.inj hta' htb') hgoal).mp hφA
        · simp at hφ

/-- The fallback is sound, whatever the oracle answers. -/
theorem tryF_sound (x : ClassIn) (hS : StoreOk x.store) (hF : FactsOk x.store x.facts)
    (hV : ViewOk x.store x.view)
    (hab : ∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧ ea.term.srt = eb.term.srt)
    (full : Bool) (free : HashSet Nat) (sat : SatOracle) (h : tryF (formula x full free) sat = true) :
    EqN x.store x.a x.b := by
  unfold tryF at h
  split at h
  · next φ hφ => exact formula_sound x hS hF hV hab _ _ hφ (refutes_ok h)
  · simp at h

/-- The fallback is sound, whatever the oracle answers. -/
theorem fallback_sound (sat : SatOracle) : ClassSound (fallback sat) := by
  intro x hS hF hV _ hab h
  simp only [fallback, Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> exact tryF_sound x hS hF hV hab _ _ sat h

/-- An atom whose constraint holds under every assignment that agrees
with an interpretation holds. -/
theorem factC_holds {S : Store} {k : AtomK} {args : Array Nat} {ints : Array Int} {C : LE}
    (hC : (factC S (.atom k args ints)).1 = some C)
    (hv : ∀ (I : Interp) (enc : I.U → BitVec (kOf S)) (A : BVExpr.Assignment), AgreeAll S I enc A → C.eval A = true) :
    AtomHolds S k args ints := by
  cases k with
  | ne =>
    simp only [factC] at hC
    split at hC
    · next p q hargs hints =>
      simp only [Option.bind_eq_some_iff] at hC
      obtain ⟨s, hs, hC⟩ := hC
      split at hC
      · next hq =>
        simp only [Option.map_eq_some_iff] at hC
        obtain ⟨C', hC', rfl⟩ := hC
        obtain ⟨tp, hp, hs'⟩ := srtOf_some hs
        obtain ⟨tq, hq', hsq⟩ := srtOf_some (by simpa using hq : srtOf S q = some s)
        refine ⟨[tp, tq], by rw [hargs]; exact termsOf_of_all2 (.cons hp (.cons hq' .nil)), fun I => ?_⟩
        rw [hints]
        simp only [atomMeaning]
        intro he
        obtain ⟨enc, A, hA⟩ := agreeAll_exists S I
        have h1 := hv I enc A hA
        simp only [BVLogicalExpr.eval_not, Bool.not_eq_eq_eq_not, Bool.not_true] at h1
        have := (sameE_iff A (hA.1 p tp hp) (hA.1 q tq hq') hs' hsq (hA.inj hp hq') hC').mpr he
        rw [h1] at this; cases this
      · simp at hC
    · simp at hC
  | diff =>
    simp only [factC] at hC
    split at hC
    · next p q c hargs hints =>
      split at hC
      · next w w' hps hqs =>
        split at hC
        · next hw =>
          subst hw
          simp only [Option.some.injEq] at hC; subst hC
          obtain ⟨tp, hp, hs'⟩ := srtOf_some hps
          obtain ⟨tq, hq, hsq⟩ := srtOf_some hqs
          refine ⟨[tp, tq], by rw [hargs]; exact termsOf_of_all2 (.cons hp (.cons hq .nil)), fun I => ?_⟩
          rw [hints]
          simp only [atomMeaning]
          refine ⟨w, hs', hsq, ?_⟩
          obtain ⟨enc, A, hA⟩ := agreeAll_exists S I
          have h1 := hv I enc A hA
          have ap := agree_bv A (hA.1 p tp hp) (show (val I tp).1 = .bv w from hs')
          have aq := agree_bv A (hA.1 q tq hq) (show (val I tq).1 = .bv w from hsq)
          simp only [eval_eqE, BVExpr.eval_bin, BVBinOp.eval_add, eval_negE, eval_vE, BVExpr.eval_const,
            ap, aq, ← BitVec.sub_eq_add_neg, beq_iff_eq] at h1
          exact h1
        · simp at hC
      · simp at hC
    · simp at hC
  | range =>
    simp only [factC] at hC
    split at hC
    · next p lo hi hargs hints =>
      split at hC
      · next w hps =>
        simp only [Option.some.injEq] at hC; subst hC
        obtain ⟨tp, hp, hs'⟩ := srtOf_some hps
        refine ⟨[tp], by rw [hargs]; exact termsOf_of_all2 (.cons hp .nil), fun I => ?_⟩
        rw [hints]
        simp only [atomMeaning]
        refine ⟨w, hs', ?_⟩
        obtain ⟨enc, A, hA⟩ := agreeAll_exists S I
        have h1 := hv I enc A hA
        have ap := agree_bv A (hA.1 p tp hp) (show (val I tp).1 = .bv w from hs')
        generalize Arg.bv w (val I tp) = X at ap ⊢
        have hX := X.isLt
        have hc : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
        simp only [eval_andE, Bool.and_eq_true] at h1
        obtain ⟨h1, h2⟩ := h1
        constructor
        · split at h1
          · omega
          · split at h1
            · next h0 h3 =>
              simp only [BVLogicalExpr.eval_not, eval_ultE, eval_vE, ap, BVExpr.eval_const,
                Bool.not_eq_eq_eq_not, Bool.not_true] at h1
              have hl : lo.toNat < 2 ^ w := by omega
              have : ¬ (X.toNat < (BitVec.ofNat w lo.toNat).toNat) := by
                rw [← toNat_lt_of_ult]; simp [h1]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
              omega
            · simp at h1
        · split at h2
          · simp at h2
          · split at h2
            · next h0 h3 =>
              simp only [BVLogicalExpr.eval_not, eval_ultE, eval_vE, ap, BVExpr.eval_const,
                Bool.not_eq_eq_eq_not, Bool.not_true] at h2
              have hl : hi.toNat < 2 ^ w := by omega
              have : ¬ ((BitVec.ofNat w hi.toNat).toNat < X.toNat) := by
                rw [← toNat_lt_of_ult]; simp [h2]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
              omega
            · next h0 h3 =>
              have : X.toNat < 2 ^ w := hX
              omega
      · simp at hC
    · simp at hC

theorem factFormula_sound (x : FactIn) (hS : StoreOk x.store) (hF : FactsOk x.store x.facts)
    (hV : ViewOk x.store x.view) (full : Bool) {φ : LE} (hφ : factFormula x full = some φ) (hu : φ.Unsat) :
    AtomHolds x.store x.k x.args x.ints := by
  unfold factFormula at hφ
  split at hφ
  · simp at hφ
  · next goal hgoal =>
    simp only at hφ
    split at hφ
    · next g hgat =>
      simp only [Option.some.injEq] at hφ; subst hφ
      have hg := gather_ok (MSound.empty _) hS hV full {} _ _ _ _ hgat (hints_ok hF x.hints.toList _)
      refine factC_holds hgoal fun I enc A hA => ?_
      have hc : (conjE (g.cs.toList ++ ackC x.store x.view full g.apps.toList)).eval A = true :=
        (eval_conjE A _).mpr fun c hc => by
          rcases List.mem_append.mp hc with hc | hc
          · exact hg c hc I enc A hA
          · exact ackC_valid hS hV full _ c hc I enc A hA
      have hφA := hu A
      simp only [eval_andE, hc, BVLogicalExpr.eval_not, Bool.true_and, Bool.not_eq_false'] at hφA
      exact hφA
    · simp at hφ

/-- The fallback of f steps is sound, whatever the oracle answers. -/
theorem fallbackF_sound (sat : SatOracle) : FactSound (fallbackF sat) := by
  intro x hS hF hV _ _ _ h
  simp only [fallbackF, Bool.or_eq_true] at h
  rcases h with h | h <;>
  · unfold tryF at h
    split at h
    · next φ hφ => exact factFormula_sound x hS hF hV _ hφ (refutes_ok h)
    · simp at h

end ArenaReplay.V
