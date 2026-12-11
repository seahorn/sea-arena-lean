-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The certified checker of elaborated logs (M2; docs/Proof.md): the code
that runs (`sea-arena-vcheck`) and the code the soundness theorem
(`V/Sound.lean`) is about. One implementation: the executable calls
`check` below, the theorem is stated about `check`.

The checker keeps a node store (id -> the node's term and argument ids),
the table of facts (fact id -> an equality of two nodes, or an f atom) and
the memo of eval values. Every step is checked locally against the cited
facts (docs/ElaboratedLog.md). The classes ac, lin, slice, bool, subst and cmp are
parameters (`Procs`): their soundness is a hypothesis of the theorem
(`Procs.Sound`), discharged per class by M3. The class eval is built in
and proved: it evaluates by the semantics' own operator table
(`Sem.evalOp`).

Proof-oriented shape: every loop is a structural recursion over a list or
a fuel-bounded recursion, every check a Bool (the messages are computed on
the failing path only).
-/
import ArenaReplay.Sem.OfFile
import ArenaReplay.Terms
import Std.Data.HashMap
import Std.Data.HashSet
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## The node store -/

/-- A node of the store: its term (as a tree; the arguments' terms are
shared) and the ids of its arguments. -/
structure Node where
  term : Term
  args : Array Nat
  deriving Inhabited

abbrev Store := HashMap Nat Node

def Store.term? (S : Store) (n : Nat) : Option Term := S[n]?.map (·.term)

/-- The terms of the nodes l, if all are defined. -/
def termsOf (S : Store) : List Nat → Option (List Term)
  | [] => some []
  | n :: l => match S[n]? with
    | some e => (termsOf S l).map (e.term :: ·)
    | none => none

abbrev R := Except Rej

def rej (line : Nat) (kind msg : String) : Rej := { kind, msg := s!"line {line}: {msg}" }

/-- The d check: `id` is fresh, the arguments are defined, the node fits
its operator's sort rules (`Sem.opOk`). The new node's term is the
operator over its arguments' terms. -/
def addNode (S : Store) (id : Nat) (o : Op) (s : Srt) (args : Array Nat) (line : Nat) : R Store :=
  if S.contains id then .error (rej line "d.id" s!"node {id} is defined twice") else
  match termsOf S args.toList with
  | none => .error (rej line "d.arg" s!"node {id}: an argument is not defined before")
  | some ts =>
    if opOk o s (ts.map Term.srt) then .ok (S.insert id ⟨.node o s ts, args⟩)
    else .error (rej line "d.sort" s!"node {id}: {repr o} of sort {repr s} over {repr (ts.map Term.srt)} breaks the sort rules")

/-- The layer ptr-erasure (`ptr`): node args's terms read a foreign
operator named as a pointer operator as that operator (`Sem.ptrConv`, as
`Sem.ofFile` reads a term file). -/
def ptrOp? (ptr : Bool) (S : Store) (o : Op) (s : Srt) (args : Array Nat) : Op :=
  if ptr then
    match termsOf S args.toList with
    | some ts => ptrConv o s ts
    | none => o
  else o

/-- One node line of a term file (`Terms.read`) as a d step: its operator
and sort words as `Sem.ofFile` reads them. -/
def addStep (S : Store) (st : Step) : R Store :=
  match opOfStep? st, Srt.ofWord? st.sort with
  | some o, some s => addNode S st.id (ptrOp? st.ptrLayer S o s st.args) s st.args st.line
  | none, _ => .error (rej st.line "d.op" s!"node {st.id}: unknown operator '{st.op}'")
  | _, none => .error (rej st.line "d.sort" s!"node {st.id}: '{st.sort}' is not a sort")

/-- The nodes of a term file (or the input by reference) into S. -/
def loadSteps (S : Store) : List Step → R Store
  | [] => .ok S
  | st :: l => match addStep S st with
    | .ok S' => loadSteps S' l
    | .error e => .error e

/-! ## Facts -/

inductive AtomK where
  | ne | diff | range
  deriving DecidableEq, Repr, Inhabited

/-- An atom symbol: name and sort (docs/Format.md: atoms of one name and
sort are one value). -/
abbrev Sym := String × Srt

/-- A fact: an equality of two nodes (e, c, t, v steps), the atom of an
f step (cited only by classes), or a weak edge a -> b hiding the atoms xs
(w steps and t chains through them; cited only by t and q). -/
inductive Fact where
  | eq (a b : Nat)
  | atom (k : AtomK) (args : Array Nat) (ints : Array Int)
  | weak (a b : Nat) (xs : List Sym)
  deriving Inhabited

/-- Fact f proves x = y (either way); -1 proves x = x. -/
def proves (fs : Array Fact) (f : Int) (x y : Nat) : Bool :=
  if f = -1 then x == y
  else if f < 0 then false
  else match fs[f.toNat]? with
    | some (.eq p q) => (p == x && q == y) || (p == y && q == x)
    | _ => false

/-- The facts bys prove xs = ys pairwise (one fact per pair). -/
def provesAll (fs : Array Fact) : List Int → List Nat → List Nat → Bool
  | [], [], [] => true
  | f :: bs, x :: xs, y :: ys => proves fs f x y && provesAll fs bs xs ys
  | _, _, _ => false

/-- The node a transitivity chain reaches from x: each fact continues at
the node reached so far. -/
def walk (fs : Array Fact) (x : Nat) : List Int → Option Nat
  | [] => some x
  | f :: ch =>
    if f < 0 then none
    else match fs[f.toNat]? with
      | some (.eq p q) => if p == x then walk fs q ch else if q == x then walk fs p ch else none
      | _ => none

/-- The node a chain through equalities and weak edges reaches from x, and
the atoms its weak edges hide (in chain order): an equality continues
either way, a weak edge p -> q only from p. -/
def walkW (fs : Array Fact) (x : Nat) : List Int → Option (Nat × List Sym)
  | [] => some (x, [])
  | f :: ch =>
    if f < 0 then none
    else match fs[f.toNat]? with
      | some (.eq p q) => if p == x then walkW fs q ch else if q == x then walkW fs p ch else none
      | some (.weak p q xs) => if p == x then (walkW fs q ch).map fun r => (r.1, xs ++ r.2) else none
      | _ => none

/-- Fact f proves x = y (`proves`, no hidden atom) or is a weak edge x -> y:
its hidden atoms. -/
def provesW (fs : Array Fact) (f : Int) (x y : Nat) : Option (List Sym) :=
  if proves fs f x y then some []
  else if f < 0 then none
  else match fs[f.toNat]? with
    | some (.weak p q xs) => if p == x && q == y then some xs else none
    | _ => none

/-- `provesW` per root pair: the hidden atoms of each root. -/
def provesWAll (fs : Array Fact) : List Int → List Nat → List Nat → Option (List (List Sym))
  | [], [], [] => some []
  | f :: bs, x :: xs, y :: ys =>
    match provesW fs f x y, provesWAll fs bs xs ys with
    | some h, some hs => some (h :: hs)
    | _, _ => none
  | _, _, _ => none

/-- A view: node -> handle (docs/Format.md, "Views"). -/
abbrev View := HashMap Nat Nat

/-- read(n): the handle of n in the view, else n. -/
@[inline] def rd (V : View) (n : Nat) : Nat := V.getD n n

/-! ## Drops (w steps)

A w step (positive drop) replaces definitions E_j (`= x_j t_j`, `= t_j
x_j`, `iff` alike; x_j an atom node; the symbols x_j distinct and in no
t_k) by `true` where they occur at positive positions of a: through
`and`, `or`, `not` (flipping the polarity), the arguments of `=>` (the
first flipped), and the branches of a Boolean `ite` (its condition kept,
without the symbols). Every other pair of a and b is one node without
the symbols, so b has no occurrence of them (and a none outside the
E_j). A root drop-def is the case and(.., E, ..) -> and(.., true, ..).
Occurrence is by symbol (name and sort), over the store's terms, walked
by node ids. -/

/-- The symbol of an atom term. -/
def atomSym? : Term → Option Sym
  | .node (.atom n) s _ => some (n, s)
  | _ => none

/-- The term is an atom of one of the symbols xs. -/
def symIn (xs : HashSet Sym) (t : Term) : Bool :=
  match atomSym? t with
  | some y => xs.contains y
  | none => false

mutual
/-- No symbol of xs occurs in a node of the cone of n (visited nodes are
known free of them). -/
def noOcc (S : Store) (V : View) (x : HashSet Sym) (fuel : Nat) (vis : HashSet Nat) (n : Nat) : Option (HashSet Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if vis.contains n then some vis else
    match S[rd V n]? with
    | none => none
    | some e =>
      if symIn x e.term then none else
      match noOccList S V x fuel vis e.args.toList with
      | some vis => some (vis.insert n)
      | none => none
  termination_by (fuel, 0)

def noOccList (S : Store) (V : View) (x : HashSet Sym) (fuel : Nat) (vis : HashSet Nat) (l : List Nat) : Option (HashSet Nat) :=
  match l with
  | [] => some vis
  | n :: l =>
    match noOcc S V x fuel vis n with
    | some vis => noOccList S V x fuel vis l
    | none => none
  termination_by (fuel, l.length + 1)
end

/-- Node v is the literal `true`. -/
def isTrueLit (S : Store) (V : View) (v : Nat) : Bool :=
  match S[rd V v]? with
  | some e => e.term.op == .true_
  | none => false

/-- The state of the positive walk: the pairs (u, v, polarity) shown, the
nodes known free of the symbol. -/
abbrev PState := HashSet (Nat × Nat × Bool) × HashSet Nat

mutual
/-- Node v is node u with the definitions Es replaced by `true` at
positive positions (pos: the polarity of the pair); x their symbols. -/
def pw (S : Store) (V : View) (x : HashSet Sym) (E : HashSet Nat) (fuel : Nat) (st : PState) (pos : Bool) (u v : Nat) : Option PState :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if st.1.contains (u, v, pos) then some st else
    if u == v then
      match noOcc S V x fuel st.2 u with
      | some vis => some (st.1, vis)
      | none => none
    else if pos && E.contains u && isTrueLit S V v then some st else
    match S[rd V u]?, S[rd V v]? with
    | some eu, some ev =>
      if !(eu.term.op == ev.term.op && eu.term.srt == ev.term.srt) then none else
      let r : Option PState :=
        match eu.term.op, eu.args.toList, ev.args.toList with
        | .and, us, vs => pwList S V x E fuel st pos us vs
        | .or, us, vs => pwList S V x E fuel st pos us vs
        | .not, [u1], [v1] => pw S V x E fuel st (!pos) u1 v1
        | .implies, [p1, q1], [p2, q2] =>
          match pw S V x E fuel st (!pos) p1 p2 with
          | some st => pw S V x E fuel st pos q1 q2
          | none => none
        | .ite, [c1, x1, y1], [c2, x2, y2] =>
          if c1 == c2 && eu.term.srt == .bool then
            match noOcc S V x fuel st.2 c1 with
            | some vis =>
              match pw S V x E fuel (st.1, vis) pos x1 x2 with
              | some st => pw S V x E fuel st pos y1 y2
              | none => none
            | none => none
          else none
        | _, _, _ => none
      match r with
      | some st => some (st.1.insert (u, v, pos), st.2)
      | none => none
    | _, _ => none
  termination_by (fuel, 0)

/-- Arguments pairwise, one polarity. -/
def pwList (S : Store) (V : View) (x : HashSet Sym) (E : HashSet Nat) (fuel : Nat) (st : PState) (pos : Bool) (us vs : List Nat) :
    Option PState :=
  match us, vs with
  | [], [] => some st
  | u :: us, v :: vs =>
    match pw S V x E fuel st pos u v with
    | some st => pwList S V x E fuel st pos us vs
    | none => none
  | _, _ => none
  termination_by (fuel, us.length + 1)

end

/-- One definition of a w step: E is `= p q` or `iff p q` with p or q the
atom node x: its term t (the other side) and x's symbol. -/
def defOf (S : Store) (V : View) (E x : Nat) : Except (String × String) (Nat × Sym) :=
  match S[x]?, S[rd V E]? with
  | some ex, some ed =>
    match atomSym? ex.term with
    | none => .error ("w.def", s!"var {x} is not an atom")
    | some sym =>
      match ed.term.op, ed.args.toList with
      | .eq, [p, q] | .iff, [p, q] =>
        if p != x && q != x then .error ("w.def", s!"node {E} is not = / iff with the atom {x}")
        else .ok (if p == x then q else p, sym)
      | _, _ => .error ("w.def", s!"node {E} is not = / iff with the atom {x}")
  | _, _ => .error ("el.node", s!"var {x} or definition {E} is not defined")

/-- The definitions (E, x) of a w step: (E, t, symbol) each. -/
def defsOf (S : Store) (V : View) : List (Nat × Nat) → Except (String × String) (List (Nat × Nat × Sym))
  | [] => .ok []
  | (E, x) :: rest =>
    match defOf S V E x, defsOf S V rest with
    | .ok (t, y), .ok l => .ok ((E, t, y) :: l)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- The symbols are pairwise distinct. -/
def distinctSyms : List Sym → HashSet Sym → Bool
  | [], _ => true
  | y :: ys, seen => !seen.contains y && distinctSyms ys (seen.insert y)

/-- The checks of a w step on the store: the kind and message of the first
failure, else the hidden symbols (in the order of the definitions). -/
def dropCheck (S : Store) (V : View) (a b : Nat) (defs : List (Nat × Nat)) : Except (String × String) (List Sym) :=
  match defsOf S V defs with
  | .error e => .error e
  | .ok ds =>
    let syms := ds.map (·.2.2)
    if defs.isEmpty then .error ("w.shape", "no definition") else
    if !distinctSyms syms {} then .error ("w.def", "two definitions of one atom symbol") else
    let xs := HashSet.ofList syms
    let fuel := S.size + 1
    match noOccList S V xs fuel {} (ds.map (·.2.1)) with
    | none => .error ("w.occurs", "a dropped atom occurs in a definition's term")
    | some _ =>
      match pw S V xs (HashSet.ofList (ds.map (·.1))) fuel ({}, {}) true a b with
      | some _ => .ok syms
      | none => .error ("w.walk", "b is not a with the definitions replaced by true at positive positions (or a dropped atom occurs outside them)")

/-! ## The hidden atoms at q -/

/-- Each hidden atom's root (the root i of `ownersOf i`); none when two
roots hide one atom. -/
def ownersOf (i : Nat) : List Sym → HashMap Sym Nat → Option (HashMap Sym Nat)
  | [], O => some O
  | y :: ys, O =>
    match O[y]? with
    | some j => if j == i then ownersOf i ys O else none
    | none => ownersOf i ys (O.insert y i)

def owners : Nat → List (List Sym) → HashMap Sym Nat → Option (HashMap Sym Nat)
  | _, [], O => some O
  | i, xs :: rest, O =>
    match ownersOf i xs O with
    | some O => owners (i + 1) rest O
    | none => none

/-- Two owners of parts of one cone: none (no hidden atom), one root, or
two roots (none). -/
def joinO : Option Nat → Option Nat → Option (Option Nat)
  | none, c => some c
  | c, none => some c
  | some i, some j => if i == j then some (some i) else none

abbrev OMemo := HashMap Nat (Option Nat)

/-- The root that hides an atom term's symbol. -/
def atomOwner (O : HashMap Sym Nat) (t : Term) : Option Nat :=
  match atomSym? t with
  | some y => O[y]?
  | none => none

mutual
/-- The root whose hidden atoms occur in the cone of n (none: no hidden
atom); a cone with hidden atoms of two roots fails. Memoized. -/
def coneOwn (S : Store) (O : HashMap Sym Nat) (fuel : Nat) (memo : OMemo) (n : Nat) : Option (OMemo × Option Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match memo[n]? with
    | some c => some (memo, c)
    | none =>
      match S[n]? with
      | none => none
      | some e =>
        match coneOwnList S O fuel memo (atomOwner O e.term) e.args.toList with
        | some (memo, c) => some (memo.insert n c, c)
        | none => none
  termination_by (fuel, 0)

def coneOwnList (S : Store) (O : HashMap Sym Nat) (fuel : Nat) (memo : OMemo) (acc : Option Nat) (l : List Nat) :
    Option (OMemo × Option Nat) :=
  match l with
  | [] => some (memo, acc)
  | n :: l =>
    match coneOwn S O fuel memo n with
    | some (memo, c) =>
      match joinO acc c with
      | some acc => coneOwnList S O fuel memo acc l
      | none => none
    | none => none
  termination_by (fuel, l.length + 1)
end

/-- Root i's input (its d structure) has hidden atoms of root i only. -/
def rootsOwn (S : Store) (O : HashMap Sym Nat) (fuel : Nat) : OMemo → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | memo, i, (a, _) :: rest =>
    match coneOwn S O fuel memo a with
    | some (memo, ca) => (ca == none || ca == some i) && rootsOwn S O fuel memo (i + 1) rest
    | none => false

/-- The checks at q with drops: the roots' hidden sets are disjoint, no
hidden atom of a root occurs in another root's input (its d structure),
none in an output root (read through the view V: the current structure
on the direct path, none for an elaborated log). -/
def hiddenOk (S : Store) (V : View) (qs : List (Nat × Nat)) (qx : List (List Sym)) : Bool :=
  qx.all List.isEmpty ||
    match owners 0 qx {} with
    | some O => rootsOwn S O (S.size + 1) {} 0 qs &&
        (noOccList S V (HashSet.ofList qx.flatten) (S.size + 1) {} (qs.map (·.2))).isSome
    | none => false

/-! ## Views -/


/-- The view of a step: node -> handle, each entry proved by its fact; a
node at most once; node and handle of one sort. -/
def readView (S : Store) (fs : Array Fact) (line : Nat) : List (Nat × Nat × Int) → View → R View
  | [], m => .ok m
  | (n, h, f) :: rest, m =>
    match S[n]?, S[h]? with
    | some en, some eh =>
      if m.contains n then .error (rej line "el.view" s!"node {n} is in the view twice")
      else if en.term.srt != eh.term.srt then .error (rej line "el.sort" s!"view entry {n} -> {h}: two sorts")
      else if !proves fs f n h then .error (rej line "el.cite" s!"view entry {n} -> {h}: fact {f} does not prove it")
      else readView S fs line rest (m.insert n h)
    | _, _ => .error (rej line "el.node" s!"view entry {n} -> {h}: not defined")


/-! ## The class eval: evaluation by the semantics' operator table

A value is a `Sem.Arg Unit` (sort and value; never of sort `other`). The
value of a node is `Sem.evalOp` of its operator over its read arguments'
values, the same function `Sem.denote` applies; atoms and foreign
operators have none. Values are memoized per node across steps: a value is
proved whatever view computed it. Reading is fuel-bounded; a node met
again while it is being read is a cycle of the view (`el.cycle`). -/

inductive ME where
  | busy
  | val (v : Arg Unit)

abbrev Memo := HashMap Nat ME

def dAtom : String → (s : Srt) → s.Val Unit := fun _ _ => default
def dFn : String → (r : Srt) → List (Arg Unit) → r.Val Unit := fun _ _ _ => default

/-- `Sem.evalOp` at `Unit`, as compiled code can run it: a left shift by
w or more is 0 without computing `x.toNat <<< y` (a shift by a huge
amount panics in `Nat.shiftLeft`). Equal to `Sem.evalOp` (`evalU_eq`). -/
def evalU (o : Op) (s : Srt) (vs : List (Arg Unit)) : s.Val Unit :=
  match o, s, vs with
  | .bvshl, .bv w, [a, b] => if w ≤ (Arg.bv w b).toNat then (0 : BitVec w) else Sem.evalOp dAtom dFn o (.bv w) vs
  | o, s, vs => Sem.evalOp dAtom dFn o s vs

theorem evalU_eq (o : Op) (s : Srt) (vs : List (Arg Unit)) : evalU o s vs = Sem.evalOp dAtom dFn o s vs := by
  unfold evalU
  split
  · next w a b =>
    by_cases h : w ≤ (Arg.bv w b).toNat
    · simp only [h, ↓reduceIte]
      show (0 : BitVec w) = Arg.bv w a <<< Arg.bv w b
      rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq_zero h]; rfl
    · simp only [h, ↓reduceIte]
  · rfl

/-- Operators without a ground value: atoms, foreign operators, the array
operators; and the sorts `other` and arrays (eval computes no array). -/
def noVal (o : Op) (s : Srt) : Bool :=
  (match o with | .atom _ | .app _ | .select | .store | .constArray | .ptr _ _ => true | _ => false) ||
    (match s with | .other | .array _ _ => true | _ => false)

mutual
def ev (S : Store) (V : View) (line : Nat) (fuel : Nat) (memo : Memo) (n : Nat) : R (Memo × Arg Unit) :=
  match fuel with
  | 0 => .error (rej line "el.cycle" s!"reading node {n}: deeper than the store")
  | fuel + 1 =>
    match memo[n]? with
    | some (.val v) => .ok (memo, v)
    | some .busy => .error (rej line "el.cycle" s!"reading through the view reaches node {n} again")
    | none =>
      match S[n]? with
      | none => .error (rej line "el.node" s!"node {n} is not defined")
      | some e =>
        match e.term with
        | .node o s _ =>
          if noVal o s then .error (rej line "e.eval" s!"node {n} has no constant value") else
          let memo := memo.insert n .busy
          if o == .ite then
            match e.args.toList with
            | [c, x, y] =>
              match ev S V line fuel memo (rd V c) with
              | .error r => .error r
              | .ok (memo, vc) =>
                if vc.1 != .bool then .error (rej line "e.eval" s!"node {n}: a condition that is not Boolean") else
                let pick := if Arg.bool vc then x else y
                match ev S V line fuel memo (rd V pick) with
                | .error r => .error r
                | .ok (memo, vp) =>
                  if vp.1 != s then .error (rej line "e.eval" s!"node {n}: a branch of another sort") else
                  .ok (memo.insert n (.val vp), vp)
            | _ => .error (rej line "e.eval" s!"node {n}: an ite without three arguments")
          else
            match evList S V line fuel memo e.args.toList with
            | .error r => .error r
            | .ok (memo, vs) =>
              let v : Arg Unit := ⟨s, evalU o s vs⟩
              .ok (memo.insert n (.val v), v)
  termination_by (fuel, 0)

def evList (S : Store) (V : View) (line : Nat) (fuel : Nat) (memo : Memo) (l : List Nat) :
    R (Memo × List (Arg Unit)) :=
  match l with
  | [] => .ok (memo, [])
  | a :: l =>
    match ev S V line fuel memo (rd V a) with
    | .error r => .error r
    | .ok (memo, v) =>
      match evList S V line fuel memo l with
      | .error r => .error r
      | .ok (memo, vs) => .ok (memo, v :: vs)
  termination_by (fuel, l.length + 1)
end

/-! ## Classes -/

/-- What a class procedure reads for an e step: the store, the facts (its
hints cite them), the step's view, its sides, rule, hints and advice. -/
structure ClassIn where
  store : Store
  facts : Array Fact
  view : View
  a : Nat
  b : Nat
  rule : String
  hints : Array Nat
  adv : Array Int

/-- What a class procedure reads for an f step: as `ClassIn`, with the
atom's kind, nodes and integers in place of the sides. -/
structure FactIn where
  store : Store
  facts : Array Fact
  view : View
  k : AtomK
  args : Array Nat
  ints : Array Int
  rule : String
  hints : Array Nat

/-- The class of an e step. -/
inductive EClass where
  | ac (o : Op)
  | lin | slice | bool | eval | subst | cmp
  /-- the layer arrays (read over write, store shapes): the fallback with
  read-over-write instances -/
  | array
  deriving Inhabited

/-- The class procedures that are parameters of the checker. `verified`
names the e classes (`verifiedF`: lin of f steps) whose procedure is
proved sound; a step of another class is counted as unchecked. The flags
only drive the counter: what a run of `P` proves is stated with
`Procs.restrict` (`V/Checked.lean`). -/
structure Procs where
  ac : Op → ClassIn → Bool
  lin : ClassIn → Bool
  slice : ClassIn → Bool
  bool : ClassIn → Bool
  linF : FactIn → Bool
  /-- the class subst (substitution of a defining conjunct) -/
  subst : ClassIn → Bool := fun _ => false
  /-- the class cmp (comparisons of one base term with numerals) -/
  cmp : ClassIn → Bool := fun _ => false
  /-- eval-labelled steps the built-in evaluator (`ev`) rejects (M5: the
  fallback; none by default) -/
  eval : ClassIn → Bool := fun _ => false
  /-- the class array (the layer arrays; M5: the fallback; none by default) -/
  array : ClassIn → Bool := fun _ => false
  verified : EClass → Bool := fun _ => false
  verifiedF : Bool := false
  /-- the fallback backs the class procedures (the rejection message
  only) -/
  withFallback : Bool := false

/-- Accepts every class step (the classes are counted, not checked). -/
def Procs.unverified : Procs :=
  { ac := fun _ _ => true, lin := fun _ => true, slice := fun _ => true, bool := fun _ => true,
    linF := fun _ => true, subst := fun _ => true, cmp := fun _ => true }

/-- Rejects every class step: the checker without hypotheses. -/
def Procs.none : Procs :=
  { ac := fun _ _ => false, lin := fun _ => false, slice := fun _ => false, bool := fun _ => false,
    linF := fun _ => false, subst := fun _ => false, cmp := fun _ => false }

/-- P with the procedures of the classes it does not call verified
replaced by rejection. -/
def Procs.restrict (P : Procs) : Procs :=
  { ac := fun o x => P.verified (.ac o) && P.ac o x, lin := fun x => P.verified .lin && P.lin x,
    slice := fun x => P.verified .slice && P.slice x, bool := fun x => P.verified .bool && P.bool x,
    linF := fun x => P.verifiedF && P.linF x, eval := fun x => P.verified .eval && P.eval x,
    subst := fun x => P.verified .subst && P.subst x,
    cmp := fun x => P.verified .cmp && P.cmp x,
    array := fun x => P.verified .array && P.array x,
    verified := P.verified, verifiedF := P.verifiedF,
    withFallback := P.withFallback }

def EClass.name : EClass → String
  | .ac o => s!"ac({((Op.byWord.find? (·.2 == o)).map (·.1)).getD "?"})" | .lin => "lin" | .slice => "slice" | .bool => "bool" | .eval => "eval"
  | .subst => "subst" | .cmp => "cmp" | .array => "array"

/-- The verb of a class rejection: the class alone, or the class and the
fallback behind it. -/
def fbRej (P : Procs) : String := if P.withFallback then " and the fallback reject " else " rejects "

/-! ## Steps -/

/-- One step of an elaborated log, as the (untrusted) reader gives it. -/
inductive EStep where
  | d (id : Nat) (o : Op) (s : Srt) (args : Array Nat)
  | v (id of : Nat) (args : Array Nat) (by_ : Array Int)
  | c (a b : Nat) (args : Array Int)
  | t (a b : Nat) (chain : Array Int)
  | e (a b : Nat) (cls : EClass) (rule : String) (hints : Array Int) (adv : Array Int)
      (view : Array (Nat × Nat × Int))
  | f (k : AtomK) (args : Array Nat) (ints : Array Int) (rule : String) (hints : Array Int)
      (view : Array (Nat × Nat × Int))
  | q (ins outs : Array Nat) (by_ : Array Int)
  /-- drop-def: b is a with the definitions (E_j, x_j) (E_j defines the
  atom node x_j) replaced by `true` at positive positions (a weak edge a ->
  b hiding the x_j). -/
  | w (a b : Nat) (defs : Array (Nat × Nat))
  deriving Inhabited

/-- Counters of the steps checked (not used by the proof). -/
structure Stats where
  n : HashMap String Nat := {}
  byClass : HashMap String Nat := {}
  unchecked : HashMap String Nat := {}
  deriving Inhabited

def bump (m : HashMap String Nat) (k : String) (by_ : Nat := 1) : HashMap String Nat :=
  m.insert k (m.getD k 0 + by_)

/-- The checker's state. -/
structure CS where
  store : Store := {}
  facts : Array Fact := #[]
  memo : Memo := {}
  /-- q's root pairs (in, out); `query`: q was checked. -/
  qs : List (Nat × Nat) := []
  /-- the atoms hidden per root of q (its weak edges), in root order. -/
  qx : List (List Sym) := []
  query : Bool := false
  qline : Nat := 0
  stats : Stats := {}
  /-- the layer ptr-erasure: the log's d steps read pointer operators
  (`ptrOp?`) -/
  ptr : Bool := false
  deriving Inhabited

/-- Same head for a c step: operator (`iff` as `=`) and sort. Arity is
checked by `provesAll`; parameters are part of the operator. -/
def headEq (t u : Term) : Bool :=
  (t.op == u.op || (t.op == .iff && u.op == .eq) || (t.op == .eq && u.op == .iff)) && t.srt == u.srt

def hintsOk (fs : Array Fact) (hs : Array Int) : Bool := hs.all fun h => 0 ≤ h && h.toNat < fs.size

def atomShape : AtomK → Nat × Nat
  | .ne => (2, 0) | .diff => (2, 1) | .range => (1, 2)

/-- The nodes are bit-vectors of one width. -/
def bvOneWidth (S : Store) (l : List Nat) : Bool :=
  match l.map (fun n => (S.term? n).map Term.srt) with
  | some (.bv w) :: rest => w > 0 && rest.all (· == some (.bv w))
  | _ => false

def CS.node (c : CS) (line : Nat) (n : Nat) (role : String) : R Node :=
  match c.store[n]? with
  | some e => .ok e
  | none => .error (rej line "el.node" s!"{role} {n} is not defined")

def CS.addFact (c : CS) (f : Fact) : CS := { c with facts := c.facts.push f }

def step (P : Procs) (c : CS) (ls : Nat × EStep) : R CS :=
  let (line, s) := ls
  if c.query then .error (rej line "log.order" "a step after q") else
  match s with
  | .d id o srt args =>
    match addNode c.store id (ptrOp? c.ptr c.store o srt args) srt args line with
    | .ok S => .ok { c with store := S, stats := { c.stats with n := bump c.stats.n "d" } }
    | .error r => .error r
  | .v id of args by_ =>
    match c.node line of "of" with
    | .error r => .error r
    | .ok eo =>
      match addNode c.store id eo.term.op eo.term.srt args line with
      | .error r => .error r
      | .ok S =>
        if !provesAll c.facts by_.toList eo.args.toList args.toList then
          .error (rej line "el.cong" s!"v {id} of {of}: the argument facts do not prove the arguments equal")
        else .ok { c with store := S, facts := c.facts.push (.eq of id), stats := { c.stats with n := bump c.stats.n "v" } }
  | .c a b args =>
    match c.node line a "a", c.node line b "b" with
    | .ok ea, .ok eb =>
      if !headEq ea.term eb.term then
        .error (rej line "el.cong" s!"c {c.facts.size}: {a} and {b} differ in operator, parameters or sort")
      else if !provesAll c.facts args.toList ea.args.toList eb.args.toList then
        .error (rej line "el.cong" s!"c {c.facts.size}: the argument facts do not prove the arguments of {a} and {b} equal")
      else .ok { c.addFact (.eq a b) with stats := { c.stats with n := bump c.stats.n "c" } }
    | .error r, _ => .error r
    | _, .error r => .error r
  | .t a b chain =>
    match c.node line a "a", c.node line b "b" with
    | .ok ea, .ok eb =>
      if ea.term.srt != eb.term.srt then .error (rej line "el.sort" s!"t {c.facts.size}: two sorts")
      else if chain.isEmpty then .error (rej line "el.trans" s!"t {c.facts.size}: an empty chain")
      else if walk c.facts a chain.toList == some b then
        .ok { c.addFact (.eq a b) with stats := { c.stats with n := bump c.stats.n "t" } }
      else match walkW c.facts a chain.toList with
        | some (y, xs) =>
          if y == b then .ok { c.addFact (.weak a b xs) with stats := { c.stats with n := bump c.stats.n "t" } }
          else .error (rej line "el.trans" s!"t {c.facts.size}: the chain does not lead from {a} to {b}")
        | none => .error (rej line "el.trans" s!"t {c.facts.size}: the chain does not lead from {a} to {b}")
    | .error r, _ => .error r
    | _, .error r => .error r
  | .e a b cls rule hints adv view =>
    match c.node line a "a", c.node line b "b" with
    | .ok ea, .ok eb =>
      if ea.term.srt != eb.term.srt then .error (rej line "el.sort" s!"e {c.facts.size}: two sorts") else
      if !hintsOk c.facts hints then .error (rej line "el.fact" s!"e {c.facts.size}: a hint is not an earlier fact") else
      match readView c.store c.facts line view.toList {} with
      | .error r => .error r
      | .ok V =>
        let inp : ClassIn := { store := c.store, facts := c.facts, view := V, a, b, rule,
                               hints := hints.map Int.toNat, adv }
        match cls with
        | .eval =>
          let fuel := c.store.size + 1
          let r : R Memo :=
            match ev c.store V line fuel c.memo (rd V a) with
            | .error r => .error r
            | .ok (memo, va) =>
              match ev c.store V line fuel memo (rd V b) with
              | .error r => .error r
              | .ok (memo, vb) =>
                if va != vb then .error (rej line "e.eval" s!"e {c.facts.size}: the sides evaluate to two values")
                else .ok memo
          match r with
          | .ok memo =>
            let st : Stats := { c.stats with n := bump c.stats.n "e", byClass := bump c.stats.byClass "eval" }
            .ok { c.addFact (.eq a b) with memo := memo, stats := st }
          | .error r =>
            -- what the evaluator rejects (atoms, a cycle of the view, two
            -- values) goes to `P.eval` (M5: the fallback)
            if P.eval inp then
              .ok { c.addFact (.eq a b) with
                    stats := { c.stats with n := bump c.stats.n "e", byClass := bump c.stats.byClass "eval",
                                            unchecked := if P.verified .eval then c.stats.unchecked
                                                         else bump c.stats.unchecked "eval" } }
            else .error (if P.withFallback then { r with msg := r.msg ++ "; the fallback rejects the step" } else r)
        | _ =>
          let ok := match cls with
            | .ac o => P.ac o inp | .lin => P.lin inp | .slice => P.slice inp | .bool => P.bool inp
            | .subst => P.subst inp
            | .cmp => P.cmp inp
            | .array => P.array inp
            | .eval => false
          if !ok then .error (rej line "e.class" s!"e {c.facts.size}: class {cls.name}{fbRej P}the step")
          else .ok { c.addFact (.eq a b) with
                     stats := { c.stats with n := bump c.stats.n "e", byClass := bump c.stats.byClass cls.name,
                                             unchecked := if P.verified cls then c.stats.unchecked
                                                          else bump c.stats.unchecked cls.name } }
    | .error r, _ => .error r
    | _, .error r => .error r
  | .f k args ints rule hints view =>
    if (args.size, ints.size) != atomShape k then
      .error (rej line "log.format" s!"f {c.facts.size}: {repr k} with {args.size} nodes and {ints.size} ints")
    else if !bvOneWidth c.store args.toList then
      .error (rej line "el.sort" s!"f {c.facts.size}: the nodes are not bit-vectors of one width")
    else if !hintsOk c.facts hints then .error (rej line "el.fact" s!"f {c.facts.size}: a hint is not an earlier fact") else
    match readView c.store c.facts line view.toList {} with
    | .error r => .error r
    | .ok V =>
      let inp : FactIn := { store := c.store, facts := c.facts, view := V, k, args, ints, rule,
                            hints := hints.map Int.toNat }
      if !P.linF inp then .error (rej line "e.class" s!"f {c.facts.size}: class lin{fbRej P}the atom")
      else .ok { c.addFact (.atom k args ints) with
                 stats := { c.stats with n := bump c.stats.n "f", byClass := bump c.stats.byClass "fact.lin",
                                         unchecked := if P.verifiedF then c.stats.unchecked
                                                      else bump c.stats.unchecked "fact.lin" } }
  | .q ins outs by_ =>
    if ins.size != outs.size || ins.size != by_.size then
      .error (rej line "q.shape" s!"{ins.size} input roots, {outs.size} output roots, {by_.size} facts")
    else
      let ps := ins.toList.zip outs.toList
      if !(ins.toList.all fun x => (c.store.term? x).isSome) then
        .error (rej line "el.node" "a q root is not defined")
      else match provesWAll c.facts by_.toList ins.toList outs.toList with
        | none => .error (rej line "el.cite" "q: a root's fact does not prove the root pair equal (or lead from input to output by weak edges)")
        | some xs => .ok { c with qs := ps, qx := xs, query := true, qline := line }
  | .w a b defs =>
    match c.node line a "a", c.node line b "b" with
    | .ok _, .ok _ =>
      match dropCheck c.store {} a b defs.toList with
      | .error (kind, msg) => .error (rej line kind s!"w {c.facts.size}: {msg}")
      | .ok syms => .ok { c.addFact (.weak a b syms) with stats := { c.stats with n := bump c.stats.n "w" } }
    | .error r, _ => .error r
    | _, .error r => .error r

/-- The steps of a log, in order. -/
def steps (P : Procs) (c : CS) : List (Nat × EStep) → R CS
  | [] => .ok c
  | s :: l => match step P c s with
    | .ok c' => steps P c' l
    | .error r => .error r

/-! ## The binding: q's roots are the files' roots as trees -/

abbrev PairSet := HashSet (Nat × Nat)

mutual
/-- Node n of S and node f of F have one tree: operator (with its
parameters), sort and, recursively, arguments. Memoized pairs. -/
def teq (S F : Store) (fuel : Nat) (memo : PairSet) (n f : Nat) : Option PairSet :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if memo.contains (n, f) then some memo else
    match S[n]?, F[f]? with
    | some en, some ef =>
      if en.term.op == ef.term.op && en.term.srt == ef.term.srt then
        match teqList S F fuel memo en.args.toList ef.args.toList with
        | some memo => some (memo.insert (n, f))
        | none => none
      else none
    | _, _ => none
  termination_by (fuel, 0)

def teqList (S F : Store) (fuel : Nat) (memo : PairSet) (xs ys : List Nat) : Option PairSet :=
  match xs, ys with
  | [], [] => some memo
  | x :: xs, y :: ys =>
    match teq S F fuel memo x y with
    | some memo => teqList S F fuel memo xs ys
    | none => none
  | _, _ => none
  termination_by (fuel, xs.length + 1)
end

/-- The roots of a file are of sort bool. -/
def rootsBool (F : Store) (roots : List Nat) : Bool :=
  roots.all fun r => match F.term? r with | some t => t.srt == .bool | none => false

/-- The result of a check: the files' terms (by `Sem.ofFile`) and the
counters. -/
structure Result where
  tin : TermFile
  tout : TermFile
  cs : CS
  /-- the atoms projected away (the roots' hidden atoms, in root order;
  empty: the claim is equivalence). -/
  hidden : List Sym := []

/-- Checks an elaborated log (its steps with their lines) against the
claim's term files `F` (`Terms.read`): `byRef` the input by reference
(its node lines are the log's first d steps and q's input roots are the
file's roots, by id). Accepting means: the input file's terms and the
output file's terms are equivalent (`V.check_sound`), under the
soundness of the classes `P`. -/
def check (P : Procs) (F : Terms.Files) (byRef : Bool) (log : Array (Nat × EStep)) : R Result := do
  let tin ← match ofFile F.inSteps F.inRoots with
    | .ok t => pure t
    | .error m => throw { kind := "terms.format", msg := s!"input: {m}" }
  let tout ← match ofFile F.outSteps F.outRoots with
    | .ok t => pure t
    | .error m => throw { kind := "terms.format", msg := s!"output: {m}" }
  let FI ← loadSteps {} F.inSteps.toList
  let FO ← loadSteps {} F.outSteps.toList
  if !rootsBool FI F.inRoots.toList then throw { kind := "terms.format", msg := "input: a root is not of sort bool" }
  if !rootsBool FO F.outRoots.toList then throw { kind := "terms.format", msg := "output: a root is not of sort bool" }
  let c ← steps P { store := if byRef then FI else {}, ptr := F.ptr } log.toList
  if !c.query then throw { kind := "log.order", msg := "the log has no q step: it claims nothing" }
  let qin := c.qs.map (·.1)
  let qout := c.qs.map (·.2)
  let pre := s!"line {c.qline} q: "
  if byRef then
    if qin != F.inRoots.toList then
      throw { kind := "q.bind-in", msg := pre ++ s!"the input roots {qin} are not the file's root nodes {F.inRoots.toList} (the input by reference)" }
  else
    if (teqList c.store FI (FI.size + 1) {} qin F.inRoots.toList).isNone then
      throw { kind := "q.bind-in", msg := pre ++ "the input roots are not the input file's roots (as trees, in order)" }
  if (teqList c.store FO (FO.size + 1) {} qout F.outRoots.toList).isNone then
    throw { kind := "q.bind-out", msg := pre ++ "the output roots are not the output file's roots (as trees, in order)" }
  if !hiddenOk c.store {} c.qs c.qx then
    throw { kind := "q.hidden", msg := pre ++ "a hidden atom of one root is hidden by another root, occurs in another root's input or in an output root" }
  return { tin, tout, cs := c, hidden := c.qx.flatten }

end ArenaReplay.V
