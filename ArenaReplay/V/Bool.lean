-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class bool (M3; docs/Proof.md, "The verified classes", bool): Boolean
reasoning over the step's view (arena-check.py `check_bool`, `ite_push`).

Two checks, either suffices:

- ite-push (`pushTop`): a (or b) is an equation l = r and the other side is
  its push into the ites of l and r, checked top-down by the identities
  (ite(c, x, y) = r) = ite(c, x = r, y = r),
  (ite(c, x, y) = ite(c, u, v)) = ite(c, x = u, y = v),
  (l = r) = ite(c, l = r, l = r),
  conditions compared by identity, a leaf b in the form l = r or r = l
  (`=`, ptr-eq or `iff`), or the constant the compare is decided to (one
  node: true; two distinct literals: false; a cited ne / diff fact; linear
  forms, `linDecideV`), and the split of an ite of l or r when b is a
  constant.
- the decision tree (`explore`): a and b evaluate to one value under every
  assignment of the Boolean atoms met while evaluating them. Values are
  Booleans, numerals and nodes (`BVal`); not, and, or, xor, =>, iff, ite
  (of any sort), =, ptr-eq and distinct are interpreted within depth D of
  the sides (D = 1..6), and so is an order of two arguments with one
  value (`bevOrd`: false when strict, true otherwise); every other Boolean
  node is an atom (by identity)
  and so is a compare of two node values that is not decided (by the
  values, a cited fact or linear forms): an atom keyed by the linear form
  of their difference up to sign, or by the pair of values when they have
  no form. An ite under a linear operator in such a form is replaced by
  its chosen branch when its condition is known, else its condition is
  the atom split (`iteSub`). Each depth first runs with the nodes within depth D + 1 of
  both a and b left closed (a subterm both sides share is an atom, not
  expanded), then, if that fails, with them opened. At most 4096
  assignments per try. The work is shared along
  the tree: what a node of the tree finds under its partial assignment (the
  values of nodes, and how many leading arguments of an `and` / `or` do not
  decide it) holds under every extension, so the subtrees resume from it.

Soundness: an interpretation I induces a value for every atom (`KeyOk`);
along the tree, the branch that agrees with I reaches a leaf whose
assignment I satisfies (`Cons`), and there the evaluation of a node is its
value under I (`bev_ok`); the memo carried down holds under I whatever
assignment it was found under (`BMemoOk`). The identities of ite-push
hold under every interpretation (`pgo_ok`). Neither depends on how the view or the opened
set were chosen.
-/
import ArenaReplay.V.Lin
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## Values, atoms, assignments -/

/-- A value of the evaluator: a Boolean, a numeral (width, value), or a
node standing for its own value. -/
inductive BVal where
  | b (x : Bool)
  | k (w v : Nat)
  | c (m : Nat)
  deriving DecidableEq, Inhabited, Hashable

/-- An atom: a Boolean node (by identity), the compare of two values, or
the compare of two bit-vectors of width w by the linear form of their
difference (`keyForm`: its terms and constant as numbers below 2^w), so
that x + k = y + k and x = y are one atom. -/
inductive BKey where
  | n (m : Nat)
  | eq (x y : BVal)
  | lin (w : Nat) (ts : List (Nat × Nat)) (c : Nat)
  deriving DecidableEq, Inhabited, Hashable

/-- The form of a `lin` atom. -/
def keyForm (w : Nat) (ts : List (Nat × Nat)) (c : Nat) : LForm w :=
  ⟨ts.map fun p => (p.1, BitVec.ofNat w p.2), BitVec.ofNat w c⟩

/-- The atom of the compare whose difference has the form d: d or -d,
the one whose first coefficient is the smaller number (d = 0 and
-d = 0 hold together). -/
def linKey {w : Nat} (d : LForm w) : BKey :=
  let K := Wd.of w
  let e := match d.terms with
    | (_, c) :: _ => if c.toNat ≤ (cneg K c).toNat then d else d.neg K
    | [] => d
  .lin w (e.terms.map fun p => (p.1, p.2.toNat)) e.const.toNat

/-- A partial assignment of the atoms. -/
abbrev Asg := HashMap BKey Bool

def asgGet (asg : Asg) (k : BKey) : Option Bool := asg[k]?

/-- The compares the cited facts decide: two values and the truth of
their compare. -/
abbrev Dec := List (BVal × BVal × Bool)

def decGet (dec : Dec) (x y : BVal) : Option Bool :=
  (dec.find? (fun e => (e.1 == x && e.2.1 == y) || (e.1 == y && e.2.1 == x))).map (·.2.2)

/-- The literal of a term: true, false, a numeral. -/
def blit : Term → Option BVal
  | .node .true_ _ _ => some (.b true)
  | .node .false_ _ _ => some (.b false)
  | .node (.num v) (.bv w) _ => some (.k w v)
  | _ => none

def litN (S : Store) (m : Nat) : Option BVal := (S[m]?).bind fun e => blit e.term

/-- The value of a (read) node in a compare: its numeral, else itself
(arena-check.py `val`). -/
def valOf (S : Store) (m : Nat) : BVal :=
  match litN S m with
  | some (.k w v) => .k w v
  | _ => .c m

/-- The compares decided by the f atoms the hints cite: ne false, diff
true when its constant is 0 mod 2^w, false otherwise. -/
def decOf (S : Store) (V : View) (fs : Array Fact) (hints : List Nat) : Dec :=
  hints.filterMap fun h =>
    match (fs[h]? : Option Fact) with
    | some (.atom .ne args ints) =>
      match args.toList, ints.toList with
      | [p, q], [] => some (valOf S (rd V p), valOf S (rd V q), false)
      | _, _ => none
    | some (.atom .diff args ints) =>
      match args.toList, ints.toList with
      | [p, q], [c] =>
        match S.term? p with
        | some (.node _ (.bv w) _) => some (valOf S (rd V p), valOf S (rd V q), c % (2 ^ w : Int) == 0)
        | _ => none
      | _, _ => none
    | _ => none

/-! ## The evaluator -/

/-- What the evaluation knows under the assignment and keeps for every
extension of it (so for the subtrees below): the value of a node (`v`),
and for an opened `and` / `or` node how many of its first arguments are
known not to decide it (`p`: true for `and`, false for `or`). -/
structure BMemo where
  v : HashMap Nat BVal := {}
  p : HashMap Nat Nat := {}

def BMemo.insert (memo : BMemo) (m : Nat) (x : BVal) : BMemo := { memo with v := memo.v.insert m x }

/-- What one leaf of the tree evaluates in: the store, the view, the
decided compares, the opened nodes, the assignment. -/
structure BCtx where
  S : Store
  V : View
  dec : Dec
  opened : HashSet Nat
  asg : Asg

inductive ER (α : Type) where
  | ok (memo : BMemo) (v : α)
  | need (memo : BMemo) (k : BKey)
  | bad

inductive BR where
  | val (x : Bool)
  | need (k : BKey)
  | bad

def BVal.isK : BVal → Bool
  | .k _ _ => true
  | _ => false

def BVal.isB : BVal → Bool
  | .b _ => true
  | _ => false

/-- The compare of two values that are not Booleans: one value true; two
numerals false; a decided compare; else the atom of the pair. -/
def eqNB (X : BCtx) (x y : BVal) : BR :=
  if x == y then .val true
  else if x.isK && y.isK then .val false
  else match decGet X.dec x y with
    | some d => .val d
    | none =>
      match asgGet X.asg (.eq x y) with
      | some d => .val d
      | none =>
        match asgGet X.asg (.eq y x) with
        | some d => .val d
        | none => .need (.eq x y)

/-- The compare of two values. -/
def eqv (X : BCtx) (x y : BVal) : BR :=
  match x, y with
  | .b p, .b q => .val (p == q)
  | x, y => if x.isB || y.isB then .bad else eqNB X x y

/-- The read arguments of an ite node. -/
def iteOf (S : Store) (V : View) (n : Nat) : Option (Nat × Nat × Nat) :=
  match S[n]? with
  | some e =>
    if e.term.op == .ite then
      match e.args.toList with
      | [c, x, y] => some (rd V c, rd V x, rd V y)
      | _ => none
    else none
  | none => none

/-- The value of the Boolean node c (read) as known: a literal, a value
of the memo, or an atom of the assignment. -/
def condOf (X : BCtx) (memo : BMemo) (c : Nat) : Option Bool :=
  match litN X.S c with
  | some (.b b) => some b
  | _ =>
    match memo.v[c]? with
    | some (.b b) => some b
    | _ => asgGet X.asg (.n c)

/-- A term of d whose node is an ite (read), with its coefficient and the
ite's condition and branches. -/
def iteTerm (S : Store) (V : View) {w : Nat} (d : LForm w) : Option (Nat × BitVec w × Nat × Nat × Nat) :=
  d.terms.findSome? fun p => (iteOf S V p.1).map fun q => (p.1, p.2, q)

/-- The ites among the terms of d replaced by their chosen branches
(`inl`), the condition known (`condOf`): k·t becomes k·form(branch); at
most n rounds. `inr c`: an ite whose condition c is not known. -/
def iteSub (X : BCtx) (memo : BMemo) {w : Nat} (K : Wd w) : Nat → LForm w → LForm w ⊕ Nat
  | 0, d => .inl d
  | n + 1, d =>
    match iteTerm X.S X.V d with
    | none => .inl d
    | some (t, k, c, x, y) =>
      match condOf X memo c with
      | none => .inr c
      | some b =>
        match form X.S X.V K (X.S.size + 1) {} (if b then x else y) with
        | some (fb, _) => iteSub X memo K n (d.add K ((fb.sub K ⟨[(t, cnum K 1)], cnum K 0⟩).scale K k))
        | none => .inl d

/-- The rounds of `iteSub`. -/
def iteRounds : Nat := 8

/-- The node of a value in a compare: a node value is its node, another
value (a numeral) the argument node n it was read from. -/
def vnode : BVal → Nat → Nat
  | .c m, _ => m
  | _, n => n

/-- The compare of the values x and y of the (read) arguments n1 and n2:
`eqv`, and when it needs an atom, the linear form d of the difference of
the two nodes (`cmpForm`): decided when d is 0 or a constant the terms'
low zero bits refute (`linDecideF`, as `linDecideV`); else its ites
replaced by their chosen branches (`iteSub`; an ite whose condition is
not known needs the condition's atom) and decided again, else the atom
of the form (`linKey`). -/
def cmpv (X : BCtx) (memo : BMemo) (x y : BVal) (n1 n2 : Nat) : BR :=
  match eqv X x y with
  | .need k =>
    match cmpForm X.S X.V (vnode x n1) (vnode y n2) with
    | some ⟨w, d⟩ =>
      match linDecideF d with
      | some r => .val r
      | none =>
        match iteSub X memo (Wd.of w) iteRounds d with
        | .inr c => .need (.n c)
        | .inl d =>
          match linDecideF d with
          | some r => .val r
          | none =>
            match asgGet X.asg (linKey d) with
            | some r => .val r
            | none => .need (linKey d)
    | none => .need k
  | r => r

/-- A node that is not opened, or not interpreted: a Boolean is the atom
of the node, another sort the node itself. -/
def bleaf (X : BCtx) (memo : BMemo) (m : Nat) (s : Srt) : ER BVal :=
  if s == .bool then
    match asgGet X.asg (.n m) with
    | some x => .ok memo (.b x)
    | none => .need memo (.n m)
  else .ok memo (.c m)

/-- The Booleans of the arguments (read), in order; `none` when one is
`stop` (the rest is not read). -/
def bevBs (V : View) (rec : BMemo → Nat → ER BVal) (stop : Option Bool) :
    List Nat → BMemo → ER (Option (List Bool))
  | [], memo => .ok memo (some [])
  | y :: ys, memo =>
    match rec memo (rd V y) with
    | .ok memo (.b x) =>
      if stop == some x then .ok memo none
      else
        match bevBs V rec stop ys memo with
        | .ok memo (some bs) => .ok memo (some (x :: bs))
        | .ok memo none => .ok memo none
        | .need memo k => .need memo k
        | .bad => .bad
    | .ok _ _ => .bad
    | .need memo k => .need memo k
    | .bad => .bad

/-- `=` or ptr-eq (pos) or `distinct` over the arguments y1, y2 (read). -/
def bevCmp (X : BCtx) (rec : BMemo → Nat → ER BVal) (m : Nat) (pos : Bool) (y1 y2 : Nat) (memo : BMemo) :
    ER BVal :=
  match rec memo (rd X.V y1) with
  | .ok memo x =>
    match rec memo (rd X.V y2) with
    | .ok memo y =>
      match cmpv X memo x y (rd X.V y1) (rd X.V y2) with
      | .val r => .ok (memo.insert m (.b (if pos then r else !r))) (.b (if pos then r else !r))
      | .need k => .need memo k
      | .bad => .bad
    | .need memo k => .need memo k
    | .bad => .bad
  | .need memo k => .need memo k
  | .bad => .bad

/-- `and` (stop false) or `or` (stop true) of node m over its arguments
(read) from index j on: `true` when one is `stop` (the rest is not read),
`false` when none is. When an argument needs an atom, the memo records
that the first j do not decide m, so the evaluation below the split
resumes at argument j. -/
def bevAO (V : View) (rec : BMemo → Nat → ER BVal) (m : Nat) (stop : Bool) (ys : Array Nat) :
    Nat → Nat → BMemo → ER Bool
  | 0, _, _ => .bad
  | n + 1, j, memo =>
    match ys[j]? with
    | none => .ok memo false
    | some y =>
      match rec memo (rd V y) with
      | .ok memo (.b x) => if x == stop then .ok memo true else bevAO V rec m stop ys n (j + 1) memo
      | .ok _ _ => .bad
      | .need memo k => .need { memo with p := memo.p.insert m j } k
      | .bad => .bad

/-- An opened `and` / `or` node m (stop false / true, arguments ys), from
the argument its recorded progress names. -/
def bevAnd (V : View) (rec : BMemo → Nat → ER BVal) (m : Nat) (stop : Bool) (ys : Array Nat)
    (memo : BMemo) : ER BVal :=
  match bevAO V rec m stop ys (ys.size + 1) ((memo.p[m]?).getD 0) memo with
  | .ok memo r =>
    let v : BVal := .b (if r then stop else !stop)
    .ok (memo.insert m v) v
  | .need memo k => .need memo k
  | .bad => .bad

/-- The truth of an order compare of two equal values: false for a
strict order, true for a non-strict one; `none` for another operator. -/
def ordRefl : Op → Option Bool
  | .bvult | .bvugt | .bvslt | .bvsgt => some false
  | .bvule | .bvuge | .bvsle | .bvsge => some true
  | _ => none

/-- An order compare (`ordRefl`) over the arguments y1, y2 (read): decided
when the two have one value (`valOf`: one node, or two equal numerals;
the arguments are not evaluated), else the atom of the node (`bleaf`);
another operator is a leaf. -/
def bevOrd (X : BCtx) (memo : BMemo) (m : Nat) (s : Srt) (o : Op) (y1 y2 : Nat) : ER BVal :=
  match ordRefl o with
  | some r =>
    if valOf X.S (rd X.V y1) == valOf X.S (rd X.V y2) then .ok (memo.insert m (.b r)) (.b r)
    else bleaf X memo m s
  | none => bleaf X memo m s

/-- An opened node m (operator o other than `and` / `or`, sort s,
arguments ys), `rec` evaluating an argument (read through the view). -/
def bevOp (X : BCtx) (rec : BMemo → Nat → ER BVal) (m : Nat) (s : Srt) (o : Op) (ys : List Nat)
    (memo : BMemo) : ER BVal :=
  let fin (v : BVal) (memo : BMemo) : ER BVal := .ok (memo.insert m v) v
  let fold (stop : Option Bool) (f : Bool → Bool → Bool) : ER BVal :=
    match bevBs X.V rec stop ys memo with
    | .ok memo none => fin (.b stop.get!) memo
    | .ok memo (some bs) => fin (.b (fold1 f false bs)) memo
    | .need memo k => .need memo k
    | .bad => .bad
  match o, ys with
  | .not, [y] =>
    match rec memo (rd X.V y) with
    | .ok memo (.b x) => fin (.b !x) memo
    | .ok _ _ => .bad
    | .need memo k => .need memo k
    | .bad => .bad
  | .xor, _ => fold none Bool.xor
  | .implies, [y1, y2] =>
    match rec memo (rd X.V y1) with
    | .ok memo (.b p) =>
      if !p then fin (.b true) memo
      else
        match rec memo (rd X.V y2) with
        | .ok memo (.b q) => fin (.b q) memo
        | .ok _ _ => .bad
        | .need memo k => .need memo k
        | .bad => .bad
    | .ok _ _ => .bad
    | .need memo k => .need memo k
    | .bad => .bad
  | .iff, [y1, y2] =>
    match rec memo (rd X.V y1) with
    | .ok memo (.b p) =>
      match rec memo (rd X.V y2) with
      | .ok memo (.b q) => fin (.b (p == q)) memo
      | .ok _ _ => .bad
      | .need memo k => .need memo k
      | .bad => .bad
    | .ok _ _ => .bad
    | .need memo k => .need memo k
    | .bad => .bad
  | .eq, [y1, y2] => bevCmp X rec m true y1 y2 memo
  | .ptr .eq _, [y1, y2] => bevCmp X rec m true y1 y2 memo
  | .distinct, [y1, y2] => bevCmp X rec m false y1 y2 memo
  | .ite, [yc, y1, y2] =>
    match rec memo (rd X.V yc) with
    | .ok memo (.b p) =>
      match rec memo (rd X.V (if p then y1 else y2)) with
      | .ok memo v => fin v memo
      | .need memo k => .need memo k
      | .bad => .bad
    | .ok _ _ => .bad
    | .need memo k => .need memo k
    | .bad => .bad
  | _, [y1, y2] => bevOrd X memo m s o y1 y2
  | _, _ => bleaf X memo m s

/-- The value of node m (read already) under the assignment: a literal is
its constant, an opened node is interpreted, any other node is a leaf.
Memoized along the path of the tree; fuel bounds the depth (a cycle of
the view runs out of it). -/
def bev (X : BCtx) : Nat → BMemo → Nat → ER BVal
  | 0, _, _ => .bad
  | fuel + 1, memo, m =>
    match memo.v[m]? with
    | some v => .ok memo v
    | none =>
      match X.S[m]? with
      | none => .bad
      | some e =>
        match blit e.term with
        | some v => .ok memo v
        | none =>
          if X.opened.contains m then
            match e.term.op with
            | .and => bevAnd X.V (bev X fuel) m false e.args memo
            | .or => bevAnd X.V (bev X fuel) m true e.args memo
            | o => bevOp X (bev X fuel) m e.term.srt o e.args.toList memo
          else bleaf X memo m e.term.srt

inductive LR where
  | agree
  | differ
  | need (memo : BMemo) (k : BKey)
  | bad

/-- One node of the tree: a, then b, evaluated with the memo of the
node above (one memo for both sides). When a needs an atom, b is
evaluated too, for the memo only (the split is a's atom, as when b is
not evaluated), so that below the split both resume. -/
def leafEval (X : BCtx) (fuel : Nat) (memo : BMemo) (a b : Nat) : LR :=
  match bev X fuel memo a with
  | .ok memo va =>
    match bev X fuel memo b with
    | .ok _ vb => if va == vb then .agree else .differ
    | .need memo k => .need memo k
    | .bad => .bad
  | .need memo k =>
    match bev X fuel memo b with
    | .ok memo' _ => .need memo' k
    | .need memo' _ => .need memo' k
    | .bad => .need memo k
  | .bad => .bad

def boolLeaves : Nat := 4096
def boolDepth : Nat := 6

/-- The decision tree: an atom the evaluation needs is split, false then
true, both subtrees starting from the memo of the node; every leaf must
agree; `cnt` counts the leaves (at most `boolLeaves`). The first argument
bounds the depth of the tree. -/
def explore (X : BCtx) (fuel a b : Nat) : Nat → Asg → BMemo → Nat → Option Nat
  | 0, _, _, _ => none
  | d + 1, asg, memo, cnt =>
    match leafEval { X with asg } fuel memo a b with
    | .agree => if cnt < boolLeaves then some (cnt + 1) else none
    | .need memo k =>
      match explore X fuel a b d (asg.insert k false) memo cnt with
      | some c => explore X fuel a b d (asg.insert k true) memo c
      | none => none
    | _ => none

/-- The nodes within depth D of the roots (breadth first, read
arguments): `D + 1` rounds. -/
def openSet (S : Store) (V : View) : Nat → List Nat → HashSet Nat → HashSet Nat
  | 0, _, o => o
  | d + 1, fr, o =>
    let p := fr.foldl (fun (acc : HashSet Nat × List Nat) n =>
      if acc.1.contains n then acc
      else (acc.1.insert n, ((S[n]?.map (·.args.toList)).getD []).map (rd V) ++ acc.2)) (o, [])
    openSet S V d p.2 p.1

/-- The tree with the opened nodes given. -/
def boolTreeWith (S : Store) (V : View) (dec : Dec) (a b : Nat) (opened : HashSet Nat) : Bool :=
  let X : BCtx := { S, V, dec, opened, asg := {} }
  (explore X (S.size + 1) a b (boolLeaves + 1) {} {} 0).isSome

/-- The nodes within depth D + 1 of a and within depth D + 1 of b. -/
def sharedSet (S : Store) (V : View) (a b D : Nat) : HashSet Nat :=
  let rb := openSet S V (D + 2) [b] {}
  (openSet S V (D + 2) [a] {}).filter rb.contains

/-- The tree at depth D: first with the nodes shared by both sides as
atoms (when one of them would be opened), then with them opened. -/
def boolTree (S : Store) (V : View) (dec : Dec) (a b D : Nat) : Bool :=
  let o := openSet S V (D + 1) [a, b] {}
  let sh := sharedSet S V a b D
  let o' := o.filter fun n => !sh.contains n
  (o'.size < o.size && boolTreeWith S V dec a b o') || boolTreeWith S V dec a b o

/-! ## ite-push -/

/-- The arms of m under condition c: an ite of m over c, else m twice. -/
def arms (S : Store) (V : View) (m c : Nat) : Nat × Nat :=
  match iteOf S V m with
  | some (c', x, y) => if c' == c then (x, y) else (m, m)
  | none => (m, m)

/-- The equations of ite-push: `=`, ptr-eq (`isEqOp`) and `iff`. -/
def isEqI (o : Op) : Bool := isEqOp o || o == .iff

/-- n is the node l = r or r = l (`isEqI`, arguments read). -/
def isEq (S : Store) (V : View) (l r n : Nat) : Bool :=
  match S[n]? with
  | some e =>
    isEqI e.term.op &&
    match e.args.toList with
    | [x, y] => (rd V x == l && rd V y == r) || (rd V x == r && rd V y == l)
    | _ => false
  | none => false

/-- The decision of the compare of l and r: true on one node, by the
literals, by a cited fact, or by linear forms (`linDecideV`). -/
def pdec (S : Store) (V : View) (dec : Dec) (l r : Nat) : Option Bool :=
  if l == r then some true
  else match litN S l, litN S r with
    | some x, some y => some (x == y)
    | _, _ =>
      match decGet dec (valOf S l) (valOf S r) with
      | some d => some d
      | none => linDecideV S V l r

/-- The decision, read only against a literal n (k: n's literal). -/
def pdecK (S : Store) (V : View) (dec : Dec) (k : Option Bool) (l r : Nat) : Option Bool :=
  if k.isSome then pdec S V dec l r else none

def boolLit? (S : Store) (n : Nat) : Option Bool :=
  match litN S n with
  | some (.b x) => some x
  | _ => none

abbrev PMemo := HashMap (Nat × Nat × Nat) Bool

def pushCalls : Nat := 100000

/-- n is the push of the compare of l and r (arena-check.py `ite_push`,
`go`). Memoized; at most `pushCalls` entries; fuel bounds the depth. -/
def pgo (S : Store) (V : View) (dec : Dec) : Nat → PMemo → Nat → Nat → Nat → Bool × PMemo
  | 0, memo, _, _, _ => (false, memo)
  | f + 1, memo, l, r, n =>
    match memo[(l, r, n)]? with
    | some ok => (ok, memo)
    | none =>
      if pushCalls ≤ memo.size then (false, memo) else
      let memo := memo.insert (l, r, n) false
      let k := boolLit? S n
      let d := pdecK S V dec k l r
      if (d.isSome && d == k) || isEq S V l r n then (true, memo.insert (l, r, n) true)
      else
        match iteOf S V n with
        | some (c, n1, n2) =>
          let al := arms S V l c
          let ar := arms S V r c
          let p := pgo S V dec f memo al.1 ar.1 n1
          if p.1 then
            let q := pgo S V dec f p.2 al.2 ar.2 n2
            (q.1, q.2.insert (l, r, n) q.1)
          else (false, p.2)
        | none =>
          if k.isSome && d.isNone then
            match (match iteOf S V l with | some t => some t | none => iteOf S V r) with
            | some (c, _, _) =>
              let al := arms S V l c
              let ar := arms S V r c
              let p := pgo S V dec f memo al.1 ar.1 n
              if p.1 then
                let q := pgo S V dec f p.2 al.2 ar.2 n
                (q.1, q.2.insert (l, r, n) q.1)
              else (false, p.2)
            | none => (false, memo)
          else (false, memo)

/-- a (read) is an equation l = r and b (read) its push. -/
def pushTop (S : Store) (V : View) (dec : Dec) (a b : Nat) : Bool :=
  match S[a]? with
  | some e =>
    isEqI e.term.op &&
    match e.args.toList with
    | [l, r] => (pgo S V dec (3 * S.size + 3) {} (rd V l) (rd V r) b).1
    | _ => false
  | none => false

/-- bool with the tree at depths 1, ..., d (`boolProc`: d = `boolDepth`;
a smaller d is a measurement of the fallback, `FbCfg.boolDepth`). -/
def boolProcD (d : Nat) (x : ClassIn) : Bool :=
  let S := x.store
  let V := x.view
  let a := rd V x.a
  let b := rd V x.b
  let dec := decOf S V x.facts x.hints.toList
  pushTop S V dec a b || pushTop S V dec b a ||
    (List.range d).any fun i => boolTree S V dec a b (i + 1)

/-- The class bool: ite-push either way, else the decision tree at depth
1, ..., 6. -/
def boolProc (x : ClassIn) : Bool := boolProcD boolDepth x

/-! ## Soundness: meanings -/

/-- The term of a node (a default for an undefined one). -/
def tm (S : Store) (m : Nat) : Term := (S.term? m).getD default

theorem tm_of {S : Store} {m : Nat} {t : Term} (h : S.term? m = some t) : tm S m = t := by
  simp [tm, h]

/-- The meaning of a value under I. -/
def mean (S : Store) (I : Interp) : BVal → Arg I.U
  | .b x => ⟨.bool, x⟩
  | .k w v => ⟨.bv w, BitVec.ofNat w v⟩
  | .c m => val I (tm S m)

/-- A numeral value is below 2^w. -/
def BVal.ok : BVal → Prop
  | .k w v => v < 2 ^ w
  | _ => True

/-- The meaning of an atom under I. -/
def KeyOk (S : Store) (I : Interp) : BKey → Bool → Prop
  | .n m, b => Arg.bool (val I (tm S m)) = b
  | .eq x y, b => (mean S I x = mean S I y ↔ b = true)
  | .lin w ts c, b => ((keyForm w ts c).eval S I = 0 ↔ b = true)

/-- The assignment holds under I. -/
def Cons (S : Store) (I : Interp) (asg : Asg) : Prop := ∀ k b, asg[k]? = some b → KeyOk S I k b

/-- The decided compares hold under I. -/
def DecOk (S : Store) (I : Interp) (dec : Dec) : Prop :=
  ∀ e ∈ dec, (mean S I e.1 = mean S I e.2.1 ↔ e.2.2 = true)

/-- v is the value of node m under I. -/
def EvOk (S : Store) (I : Interp) (m : Nat) (v : BVal) : Prop := val I (tm S m) = mean S I v ∧ v.ok

/-- The first i arguments of node m do not decide it under I: true for
`and`, false for `or` (the only nodes with a recorded progress). -/
def PrefOk (S : Store) (I : Interp) (m i : Nat) : Prop :=
  ∀ o s ts, tm S m = .node o s ts → ∀ t ∈ ts.take i, Arg.bool (val I t) = (o == .and)

/-- The memo holds under I (whatever the assignment it was found under). -/
def BMemoOk (S : Store) (I : Interp) (memo : BMemo) : Prop :=
  (∀ m v, memo.v[m]? = some v → EvOk S I m v) ∧ (∀ m i, memo.p[m]? = some i → PrefOk S I m i)

theorem BMemoOk.empty (S : Store) (I : Interp) : BMemoOk S I {} :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem BMemoOk.insert {S : Store} {I : Interp} {memo : BMemo} (h : BMemoOk S I memo) {m : Nat} {v : BVal}
    (hv : EvOk S I m v) : BMemoOk S I (memo.insert m v) := by
  refine ⟨fun n v' hn => ?_, h.2⟩
  simp only [BMemo.insert] at hn
  rw [HashMap.getElem?_insert] at hn
  split at hn
  · next heq => simp at heq hn; subst heq; subst hn; exact hv
  · exact h.1 n v' hn

theorem BMemoOk.prog {S : Store} {I : Interp} {memo : BMemo} (h : BMemoOk S I memo) {m i : Nat}
    (hp : PrefOk S I m i) : BMemoOk S I { memo with p := memo.p.insert m i } := by
  refine ⟨h.1, fun n j hn => ?_⟩
  simp only at hn
  rw [HashMap.getElem?_insert] at hn
  split at hn
  · next heq => simp at heq hn; subst heq; subst hn; exact hp
  · exact h.2 n j hn

section
variable {U : Type} [Inhabited U] [DecidableEq U]

omit [Inhabited U] in
theorem Arg.beq_iff (a b : Arg U) : Arg.beq a b = true ↔ a = b := by
  rcases a with ⟨s, x⟩
  rcases b with ⟨s', y⟩
  by_cases h : s = s'
  · subst h; simp [Arg.beq]
  · simp only [Arg.beq, h, dite_false, Bool.false_eq_true, false_iff]
    intro h'; cases h'; exact h rfl

omit [Inhabited U] in
theorem Arg.beq_comm (a b : Arg U) : Arg.beq a b = Arg.beq b a :=
  Bool.eq_iff_iff.mpr (by rw [Arg.beq_iff, Arg.beq_iff]; exact eq_comm)

omit [Inhabited U] in
theorem Arg.beq_self (a : Arg U) : Arg.beq a a = true := (Arg.beq_iff a a).mpr rfl

theorem Arg.beq_bool (a b : Arg U) (ha : a.1 = .bool) (hb : b.1 = .bool) :
    Arg.beq a b = (Arg.bool a == Arg.bool b) := by
  rcases a with ⟨s, x⟩
  rcases b with ⟨s', y⟩
  simp only at ha hb; subst ha; subst hb
  simp only [Arg.beq, Arg.bool, Arg.as, dite_true]
  change decide (x = y) = (x == y)
  cases x <;> cases y <;> rfl

omit [Inhabited U] in
theorem Arg.beq_of_iff {a b : Arg U} {r : Bool} (h : a = b ↔ r = true) : Arg.beq a b = r :=
  Bool.eq_iff_iff.mpr (by rw [Arg.beq_iff]; exact h)
end

theorem val_srt (I : Interp) (t : Term) : (val I t).1 = t.srt := rfl

theorem val_bool {I : Interp} {t : Term} (hs : t.srt = .bool) : val I t = ⟨.bool, Arg.bool (val I t)⟩ :=
  (sigma_as (val I t) hs).symm

/-- ptr-eq of two bit-vectors of one width is `=` (`Sem.ptrOp`). -/
theorem ptrEq_beq (I : Interp) (ints : List Int) {s : Srt} {t1 t2 : Term}
    (hwf : opOk (.ptr .eq ints) s ([t1, t2].map Term.srt) = true) :
    Sem.evalOp I.atom I.fn (.ptr .eq ints) .bool [val I t1, val I t2] = (val I t1).beq (val I t2) := by
  simp only [opOk, ptrOk, Bool.and_eq_true, List.map, beq_iff_eq] at hwf
  obtain ⟨-, -, hm⟩ := hwf
  generalize hX : t1.srt = X at hm
  generalize hY : t2.srt = Y at hm
  cases X <;> cases Y <;> simp at hm
  subst hm
  have e : Sem.evalOp I.atom I.fn (.ptr .eq ints) .bool [val I t1, val I t2] =
      decide (Arg.bv t1.srt.width (val I t1) = Arg.bv t1.srt.width (val I t2)) := rfl
  rw [e, hX]
  simp only [Srt.width]
  exact (Arg.beq_of_iff ((bv_val_eq hX hY).trans decide_eq_true_iff.symm)).symm

theorem wf_of {S : Store} (hS : StoreOk S) {m : Nat} {e : Node} (h : S[m]? = some e) : e.term.wf = true :=
  (hS m e h).1

theorem opOk_of_wf {o : Op} {s : Srt} {ts : List Term} (h : (Term.node o s ts).wf = true) :
    opOk o s (ts.map Term.srt) = true := by
  simp only [Term.wf, Bool.and_eq_true] at h; exact h.1

/-- A literal's value. -/
theorem blit_ok (S : Store) (I : Interp) {t : Term} {v : BVal} (hwf : t.wf = true) (h : blit t = some v) :
    val I t = mean S I v ∧ v.ok ∧ (v.isB || v.isK) = true := by
  unfold blit at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    have hok := opOk_of_wf hwf
  · simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨-, rfl, -⟩ := hok
    refine ⟨?_, trivial, rfl⟩
    rw [val_node]; simp [mean, Sem.evalOp, Sem.boolOp]
  · simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨-, rfl, -⟩ := hok
    refine ⟨?_, trivial, rfl⟩
    rw [val_node]; simp [mean, Sem.evalOp, Sem.boolOp]
  · next v w _ =>
    simp only [opOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨?_, hok.2.2, rfl⟩
    rw [val_node]; simp [mean, Sem.evalOp, Sem.bvOp]

theorem litN_ok {S : Store} (hS : StoreOk S) (I : Interp) {m : Nat} {v : BVal} (h : litN S m = some v) :
    val I (tm S m) = mean S I v ∧ v.ok ∧ (v.isB || v.isK) = true := by
  unfold litN at h
  cases he : S[m]? with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.bind_some] at h
    rw [tm_of (term?_of he)]
    exact blit_ok S I (wf_of hS he) h

/-- Two distinct literal values have two meanings. -/
theorem mean_lit_ne {S : Store} {I : Interp} {x y : BVal} (hx : x.ok) (hy : y.ok)
    (hxl : (x.isB || x.isK) = true) (hyl : (y.isB || y.isK) = true) (hne : x ≠ y) :
    mean S I x ≠ mean S I y := by
  intro h
  cases x with
  | c m => simp [BVal.isB, BVal.isK] at hxl
  | b p =>
    cases y with
    | c => simp [BVal.isB, BVal.isK] at hyl
    | b q => simp only [mean] at h; exact hne (by rw [eq_of_heq (Sigma.mk.inj h).2])
    | k => simp only [mean] at h; have := congrArg Sigma.fst h; simp at this
  | k w v =>
    cases y with
    | c => simp [BVal.isB, BVal.isK] at hyl
    | b => simp only [mean] at h; have := congrArg Sigma.fst h; simp at this
    | k w' v' =>
      simp only [mean] at h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      simp only [Srt.bv.injEq] at h1
      subst h1
      have h3 := congrArg BitVec.toNat (eq_of_heq h2)
      simp only [BitVec.toNat_ofNat] at h3
      simp only [BVal.ok] at hx hy
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h3
      exact hne (by rw [h3])

theorem valOf_mean {S : Store} (hS : StoreOk S) (I : Interp) (m : Nat) : mean S I (valOf S m) = val I (tm S m) := by
  unfold valOf
  split
  · next w v h => exact ((litN_ok hS I h).1).symm
  · rfl

theorem asgGet_ok {S : Store} {I : Interp} {asg : Asg} (hc : Cons S I asg) {k : BKey} {b : Bool}
    (h : asgGet asg k = some b) : KeyOk S I k b := by
  exact hc k b h

theorem decGet_ok {S : Store} {I : Interp} {dec : Dec} (hd : DecOk S I dec) {x y : BVal} {b : Bool}
    (h : decGet dec x y = some b) : (mean S I x = mean S I y ↔ b = true) := by
  unfold decGet at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk := List.find?_some he
  have hm := hd e (List.mem_of_find?_eq_some he)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hm
  · rw [← h1, ← h2, eq_comm]; exact hm

/-- An argument's value is the value of its read node. -/
theorem arg_val {S : Store} {V : View} (hV : ViewOk S V) {y : Nat} {ty : Term} (hy : S.term? y = some ty)
    (I : Interp) : val I ty = val I (tm S (rd V y)) := by
  obtain ⟨t, ht, he⟩ := rd_ok hV hy
  rw [tm_of ht]; exact he I

/-! ## Soundness: the evaluator -/

theorem iteOf_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {n c x y : Nat} (h : iteOf S V n = some (c, x, y)) (I : Interp) :
    val I (tm S n) = if Arg.bool (val I (tm S c)) then val I (tm S x) else val I (tm S y) := by
  unfold iteOf at h
  split at h
  · next e he =>
    split at h
    · next hop =>
      split at h
      · next c0 x0 y0 hargs =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ha := hS.args he
        have hwf := wf_of hS he
        rw [hargs] at ha
        rcases het : e.term with ⟨o, s, ts⟩
        rw [het] at ha hwf hop
        simp only [Term.op, beq_iff_eq] at hop; subst hop
        simp only [Term.args] at ha
        cases ha with | @cons _ tc _ _ hc ha =>
        cases ha with | @cons _ tx _ _ hx ha =>
        cases ha with | @cons _ ty _ _ hy hnil =>
        cases hnil
        have hok := opOk_of_wf hwf
        simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map] at hok
        rw [tm_of (term?_of he), het, ite_val I s tc tx ty hok.2.1.2 hok.2.2, arg_val hV hc I,
          arg_val hV hx I, arg_val hV hy I]
      · simp at h
    · simp at h
  · simp at h

section
variable {X : BCtx} {I : Interp}

theorem eqv_ok (hc : Cons X.S I X.asg) (hd : DecOk X.S I X.dec) {x y : BVal} (hx : x.ok) (hy : y.ok) {r : Bool}
    (h : eqv X x y = .val r) : (mean X.S I x = mean X.S I y ↔ r = true) := by
  unfold eqv at h
  split at h
  · next p q =>
    simp only [BR.val.injEq] at h; subst h
    simp only [mean, beq_iff_eq]
    exact ⟨fun h' => eq_of_heq (Sigma.mk.inj h').2, fun h' => by rw [h']⟩
  · split at h
    · simp at h
    next hb =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hb
    unfold eqNB at h
    split at h
    · next hxy => simp only [BR.val.injEq] at h; subst h; simp only [beq_iff_eq] at hxy; subst hxy; simp
    split at h
    · next hxy hk =>
      simp only [BR.val.injEq] at h; subst h
      simp only [beq_iff_eq] at hxy
      simp only [Bool.and_eq_true] at hk
      have := mean_lit_ne (S := X.S) (I := I) hx hy (by simp [hk.1]) (by simp [hk.2]) hxy
      simpa using this
    split at h
    · next d hdg => simp only [BR.val.injEq] at h; subst h; exact decGet_ok hd hdg
    split at h
    · next d ha => simp only [BR.val.injEq] at h; subst h; exact asgGet_ok hc ha
    split at h
    · next d ha =>
      simp only [BR.val.injEq] at h; subst h
      have := asgGet_ok hc ha
      simp only [KeyOk] at this
      rw [eq_comm]; exact this
    · simp at h

/-- The atom of d holds when d = 0. -/
theorem linKey_ok {w : Nat} (d : LForm w) (I : Interp) {b : Bool} :
    KeyOk X.S I (linKey d) b ↔ (d.eval X.S I = 0 ↔ b = true) := by
  have back : ∀ e : LForm w, keyForm w (e.terms.map fun p => (p.1, p.2.toNat)) e.const.toNat = e := by
    intro e
    rcases e with ⟨ts, c⟩
    simp only [keyForm, List.map_map, Function.comp_def, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.map_id']
  have hneg : ((d.neg (Wd.of w)).eval X.S I = 0) ↔ d.eval X.S I = 0 := by
    rw [LForm.eval_neg]
    constructor <;> intro h0 <;> grind
  unfold linKey
  simp only [KeyOk]
  split
  · split
    · rw [back]
    · rw [back, hneg]
  · rw [back]

theorem vnode_ok {x : BVal} {n : Nat} (hx : EvOk X.S I n x) : val I (tm X.S (vnode x n)) = mean X.S I x := by
  cases x
  · exact hx.1
  · exact hx.1
  · rfl

theorem condOf_ok (hS : StoreOk X.S) (hc : Cons X.S I X.asg) {memo : BMemo} (hm : BMemoOk X.S I memo)
    {c : Nat} {b : Bool} (h : condOf X memo c = some b) : Arg.bool (val I (tm X.S c)) = b := by
  unfold condOf at h
  split at h
  · next b' hl =>
    simp only [Option.some.injEq] at h; subst h
    rw [(litN_ok hS I hl).1]; simp [mean]
  · split at h
    · next b' hv =>
      simp only [Option.some.injEq] at h; subst h
      rw [(hm.1 c _ hv).1]; simp [mean]
    · exact asgGet_ok hc h

theorem iteTerm_ok {S : Store} {V : View} {w : Nat} {d : LForm w} {t : Nat} {k : BitVec w} {c x y : Nat}
    (h : iteTerm S V d = some (t, k, c, x, y)) : iteOf S V t = some (c, x, y) := by
  unfold iteTerm at h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  exact hq

/-- `iteSub` keeps the value of the form under I (whose conditions are
the known ones). -/
theorem iteSub_ok (hS : StoreOk X.S) (hV : ViewOk X.S X.V) (hc : Cons X.S I X.asg) {memo : BMemo}
    (hm : BMemoOk X.S I memo) {w : Nat} (K : Wd w) :
    ∀ n (d d' : LForm w), iteSub X memo K n d = .inl d' → d'.eval X.S I = d.eval X.S I := by
  intro n
  induction n with
  | zero => intro d d' h; simp only [iteSub, Sum.inl.injEq] at h; subst h; rfl
  | succ n ih =>
    intro d d' h
    simp only [iteSub] at h
    split at h
    · simp only [Sum.inl.injEq] at h; subst h; rfl
    · next t k c x y ht =>
      split at h
      · simp at h
      · next b hb =>
        split at h
        · next fb m' hf =>
          rw [ih _ _ h]
          obtain ⟨-, tb, htb, -, hfb⟩ := form_ok hS hV _ {} _ fb m' (fun _ _ hn => by simp at hn) hf
          have e : tval (w := w) X.S I t = Arg.bv w (val I tb) := by
            show Arg.bv w (val I (tm X.S t)) = _
            rw [iteOf_ok hS hV (iteTerm_ok ht) I, condOf_ok hS hc hm hb]
            cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at htb ⊢ <;> rw [tm_of htb]
          rw [LForm.eval_add, LForm.eval_scale, LForm.eval_sub, hfb I]
          simp only [LForm.eval, tsum, cnum_eq, e]
          simp
        · simp only [Sum.inl.injEq] at h; subst h; rfl

/-- `cmpv`: a value decides the compare of the two values. -/
theorem cmpv_ok (hS : StoreOk X.S) (hV : ViewOk X.S X.V) (hc : Cons X.S I X.asg) (hd : DecOk X.S I X.dec)
    {memo : BMemo} (hm : BMemoOk X.S I memo)
    {x y : BVal} {n1 n2 : Nat} (hx : EvOk X.S I n1 x) (hy : EvOk X.S I n2 y) {r : Bool}
    (h : cmpv X memo x y n1 n2 = .val r) : (mean X.S I x = mean X.S I y ↔ r = true) := by
  unfold cmpv at h
  split at h
  · split at h
    · next w d hf =>
      obtain ⟨tx, ty, htx, hty, -, -, hv⟩ := cmpForm_ok hS hV hf
      rw [← vnode_ok hx, ← vnode_ok hy, tm_of htx, tm_of hty, hv I]
      split at h
      · next r' hl =>
        simp only [BR.val.injEq] at h; subst h
        exact linDecideF_ok hl I
      · split at h
        · simp at h
        · next d' hs =>
          rw [← iteSub_ok hS hV hc hm _ _ _ _ hs]
          split at h
          · next r' hl =>
            simp only [BR.val.injEq] at h; subst h
            exact linDecideF_ok hl I
          · split at h
            · next r' ha =>
              simp only [BR.val.injEq] at h; subst h
              exact (linKey_ok d' I).mp (asgGet_ok hc ha)
            · simp at h
    · simp at h
  · exact eqv_ok hc hd hx.2 hy.2 h

theorem bleaf_ok (hc : Cons X.S I X.asg) {memo memo' : BMemo} (hm : BMemoOk X.S I memo) {m : Nat} {t : Term}
    (he : X.S.term? m = some t) {v : BVal} (h : bleaf X memo m t.srt = .ok memo' v) :
    BMemoOk X.S I memo' ∧ EvOk X.S I m v := by
  unfold bleaf at h
  split at h
  · next hs =>
    simp only [beq_iff_eq] at hs
    split at h
    · next x hx =>
      simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have hk := asgGet_ok hc hx
      simp only [KeyOk] at hk
      have hv : EvOk X.S I m (.b x) := by
        refine ⟨?_, trivial⟩
        rw [tm_of he] at hk ⊢
        rw [val_bool hs, hk]; rfl
      exact ⟨hm, hv⟩
    · simp at h
  · simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, ⟨rfl, trivial⟩⟩

/-- What `rec` (the evaluator one level down) guarantees: a value is the
node's, and the memo it returns (with a value or a needed atom) holds. -/
def RecOk (X : BCtx) (I : Interp) (rec : BMemo → Nat → ER BVal) : Prop :=
  ∀ memo m, BMemoOk X.S I memo →
    (∀ memo' v, rec memo m = .ok memo' v → BMemoOk X.S I memo' ∧ EvOk X.S I m v) ∧
    (∀ memo' k, rec memo m = .need memo' k → BMemoOk X.S I memo')

theorem RecOk.ok {X : BCtx} {I : Interp} {rec : BMemo → Nat → ER BVal} (h : RecOk X I rec) {memo memo' : BMemo}
    {m : Nat} {v : BVal} (hm : BMemoOk X.S I memo) (hr : rec memo m = .ok memo' v) : BMemoOk X.S I memo' :=
  ((h memo m hm).1 memo' v hr).1

theorem RecOk.need {X : BCtx} {I : Interp} {rec : BMemo → Nat → ER BVal} (h : RecOk X I rec) {memo memo' : BMemo}
    {m : Nat} {k : BKey} (hm : BMemoOk X.S I memo) (hr : rec memo m = .need memo' k) : BMemoOk X.S I memo' :=
  (h memo m hm).2 memo' k hr

theorem bevBs_ok (hV : ViewOk X.S X.V) {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec) (stop : Option Bool) :
    ∀ (ys : List Nat) (ts : List Term) (memo memo' : BMemo) (r : Option (List Bool)),
      All2 (fun y t => X.S.term? y = some t) ys ts → BMemoOk X.S I memo →
      bevBs X.V rec stop ys memo = .ok memo' r →
      BMemoOk X.S I memo' ∧ (∀ bs, r = some bs → ts.map (fun t => Arg.bool (val I t)) = bs) ∧
        (r = none → ∃ t ∈ ts, some (Arg.bool (val I t)) = stop) := by
  intro ys
  induction ys with
  | nil =>
    intro ts memo memo' r hts hm h
    cases hts
    simp only [bevBs, ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, fun bs hb => by simp at hb; subst hb; rfl, fun h => by simp at h⟩
  | cons y ys ih =>
    intro ts memo memo' r hts hm h
    cases hts with | @cons _ ty _ ts' hy hrest =>
    simp only [bevBs] at h
    split at h
    · next memo1 x hr =>
      obtain ⟨hm1, hv⟩ := (hrec _ _ hm).1 _ _ hr
      have hx : Arg.bool (val I ty) = x := by
        rw [arg_val hV hy I, hv.1]; simp [mean]
      split at h
      · next hs =>
        simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [beq_iff_eq] at hs
        exact ⟨hm1, fun bs hb => by simp at hb, fun _ => ⟨ty, List.mem_cons_self .., by rw [hx, hs]⟩⟩
      · split at h
        · next memo2 bs hbs =>
          simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hm2, hb, -⟩ := ih ts' _ _ _ hrest hm1 hbs
          refine ⟨hm2, fun bs' hb' => ?_, fun h => by simp at h⟩
          simp only [Option.some.injEq] at hb'; subst hb'
          simp only [List.map_cons, hx, hb bs rfl]
        · next memo2 hbs =>
          simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hm2, -, hn⟩ := ih ts' _ _ _ hrest hm1 hbs
          obtain ⟨t, ht, htv⟩ := hn rfl
          exact ⟨hm2, fun bs hb => by simp at hb, fun _ => ⟨t, List.mem_cons_of_mem _ ht, htv⟩⟩
        · simp at h
        · simp at h
    · simp at h
    · simp at h
    · simp at h

end

theorem foldl_and_false (l : List Bool) (x : Bool) (h : false ∈ x :: l) : l.foldl (· && ·) x = false := by
  induction l generalizing x with
  | nil => simpa using h
  | cons y l ih =>
    apply ih
    simp only [List.mem_cons] at h ⊢
    rcases h with h | h | h
    · left; rw [← h]; rfl
    · left; rw [← h]; simp
    · right; exact h

theorem foldl_or_true (l : List Bool) (x : Bool) (h : true ∈ x :: l) : l.foldl (· || ·) x = true := by
  induction l generalizing x with
  | nil => simpa using h
  | cons y l ih =>
    apply ih
    simp only [List.mem_cons] at h ⊢
    rcases h with h | h | h
    · left; rw [← h]; rfl
    · left; rw [← h]; simp
    · right; exact h

theorem fold1_and_false (l : List Bool) (h : false ∈ l) : fold1 (· && ·) false l = false := by
  cases l with
  | nil => simp at h
  | cons x l => exact foldl_and_false l x h

theorem fold1_or_true (l : List Bool) (h : true ∈ l) : fold1 (· || ·) false l = true := by
  cases l with
  | nil => simp at h
  | cons x l => exact foldl_or_true l x h

theorem foldl_and_true (l : List Bool) (x : Bool) (hx : x = true) (h : ∀ y ∈ l, y = true) :
    l.foldl (· && ·) x = true := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (by simp [hx, h y (List.mem_cons_self ..)]) (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem foldl_or_false (l : List Bool) (x : Bool) (hx : x = false) (h : ∀ y ∈ l, y = false) :
    l.foldl (· || ·) x = false := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (by simp [hx, h y (List.mem_cons_self ..)]) (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem fold1_and_true (l : List Bool) (hn : l ≠ []) (h : ∀ y ∈ l, y = true) : fold1 (· && ·) false l = true := by
  cases l with
  | nil => exact absurd rfl hn
  | cons x l => exact foldl_and_true l x (h x (List.mem_cons_self ..)) (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem fold1_or_false (l : List Bool) (h : ∀ y ∈ l, y = false) : fold1 (· || ·) false l = false := by
  cases l with
  | nil => rfl
  | cons x l => exact foldl_or_false l x (h x (List.mem_cons_self ..)) (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem All2.getElem? {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l')
    {j : Nat} {a : α} (ha : l[j]? = some a) : ∃ b, l'[j]? = some b ∧ R a b := by
  induction h generalizing j with
  | nil => simp at ha
  | cons hab _ ih =>
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ⊢; subst ha; exact ⟨_, rfl, hab⟩
    | succ j => simp only [List.getElem?_cons_succ] at ha ⊢; exact ih ha

section
variable {X : BCtx} {I : Interp}

theorem fin_ok {memo : BMemo} (hm : BMemoOk X.S I memo) {m : Nat} {v : BVal} (h1 : val I (tm X.S m) = mean X.S I v)
    (h2 : v.ok) : BMemoOk X.S I (memo.insert m v) ∧ EvOk X.S I m v :=
  ⟨hm.insert ⟨h1, h2⟩, ⟨h1, h2⟩⟩

theorem arg_b (hV : ViewOk X.S X.V) {y : Nat} {ty : Term} (hy : X.S.term? y = some ty) {x : Bool}
    (hv : EvOk X.S I (rd X.V y) (.b x)) : val I ty = ⟨.bool, x⟩ := by
  rw [arg_val hV hy I, hv.1]; rfl

theorem bevCmp_ok (hS : StoreOk X.S) (hc : Cons X.S I X.asg) (hd : DecOk X.S I X.dec) (hV : ViewOk X.S X.V)
    {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec) {m : Nat} {o : Op} {s : Srt} {ts : List Term}
    {pos : Bool} {y1 y2 : Nat} {memo memo' : BMemo} {v : BVal}
    (he : X.S.term? m = some (.node o s ts)) (hargs : All2 (fun y t => X.S.term? y = some t) [y1, y2] ts)
    (ho : ∀ t1 t2, ts = [t1, t2] → Sem.evalOp I.atom I.fn o .bool [val I t1, val I t2] =
      if pos then (val I t1).beq (val I t2) else !(val I t1).beq (val I t2))
    (hs : s = .bool) (hm : BMemoOk X.S I memo)
    (h : bevCmp X rec m pos y1 y2 memo = .ok memo' v) : BMemoOk X.S I memo' ∧ EvOk X.S I m v := by
  cases hargs with | @cons _ t1 _ _ h1 hargs =>
  cases hargs with | @cons _ t2 _ _ h2 hnil =>
  cases hnil
  unfold bevCmp at h
  split at h
  · next memo1 x hr =>
    obtain ⟨hm1, hv1⟩ := (hrec _ _ hm).1 _ _ hr
    split at h
    · next memo2 y hr2 =>
      obtain ⟨hm2, hv2⟩ := (hrec _ _ hm1).1 _ _ hr2
      split at h
      · next r hr3 =>
        simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have hxy := cmpv_ok hS hV hc hd hm2 hv1 hv2 hr3
        have hbeq : Arg.beq (val I t1) (val I t2) = r := by
          rw [arg_val hV h1 I, arg_val hV h2 I, hv1.1, hv2.1]; exact Arg.beq_of_iff hxy
        subst hs
        refine fin_ok hm2 ?_ trivial
        rw [tm_of he, val_node]
        simp only [List.map, ho t1 t2 rfl, hbeq, mean]
      all_goals simp at h
    all_goals simp at h
  all_goals simp at h

/-- An order compare of one value with itself is `ordRefl`'s truth. -/
theorem evalOp_ordRefl {o : Op} {r : Bool} (h : ordRefl o = some r) (a : Arg I.U) :
    Sem.evalOp I.atom I.fn o .bool [a, a] = r := by
  cases o <;> simp only [ordRefl, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    (simp [Sem.evalOp, Sem.boolOp, Sem.cmpOp, BitVec.ult_eq_decide, BitVec.ule_eq_decide,
      BitVec.slt_eq_decide, BitVec.sle_eq_decide]; rfl)

theorem ordRefl_srt {o : Op} {r : Bool} (h : ordRefl o = some r) {s : Srt} {ss : List Srt}
    (hwf : opOk o s ss = true) : s = .bool := by
  cases o <;> simp only [ordRefl, reduceCtorEq] at h <;> simp only [opOk] at hwf <;>
    split at hwf <;> simp_all

theorem bevOrd_ok (hS : StoreOk X.S) (hV : ViewOk X.S X.V) (hc : Cons X.S I X.asg)
    {m : Nat} {o : Op} {s : Srt} {ts : List Term} {y1 y2 : Nat} {memo memo' : BMemo} {v : BVal}
    (he : X.S.term? m = some (.node o s ts)) (hargs : All2 (fun y t => X.S.term? y = some t) [y1, y2] ts)
    (hwf : opOk o s (ts.map Term.srt) = true) (hm : BMemoOk X.S I memo)
    (h : bevOrd X memo m s o y1 y2 = .ok memo' v) : BMemoOk X.S I memo' ∧ EvOk X.S I m v := by
  unfold bevOrd at h
  split at h
  · next r hr =>
    split at h
    · next heq =>
      simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      cases hargs with | @cons _ t1 _ _ h1 hargs =>
      cases hargs with | @cons _ t2 _ _ h2 hnil =>
      cases hnil
      have hs := ordRefl_srt hr hwf
      subst hs
      have h12 : val I t1 = val I t2 := by
        rw [arg_val hV h1 I, arg_val hV h2 I, ← valOf_mean hS I, ← valOf_mean hS I, eq_of_beq heq]
      refine fin_ok hm ?_ trivial
      rw [tm_of he, val_node]
      simp only [List.map, h12, evalOp_ordRefl hr, mean]
    · exact bleaf_ok hc hm he h
  · exact bleaf_ok hc hm he h

theorem bevOp_ok (hS : StoreOk X.S) (hV : ViewOk X.S X.V) (hc : Cons X.S I X.asg) (hd : DecOk X.S I X.dec)
    {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec) {m : Nat} {o : Op} {s : Srt} {ts : List Term}
    {ys : List Nat} {memo memo' : BMemo} {v : BVal}
    (he : X.S.term? m = some (.node o s ts)) (hargs : All2 (fun y t => X.S.term? y = some t) ys ts)
    (hwf : opOk o s (ts.map Term.srt) = true) (hm : BMemoOk X.S I memo)
    (h : bevOp X rec m s o ys memo = .ok memo' v) : BMemoOk X.S I memo' ∧ EvOk X.S I m v := by
  have hval : val I (tm X.S m) = ⟨s, Sem.evalOp I.atom I.fn o s (ts.map (val I))⟩ := by
    rw [tm_of he, val_node]
  unfold bevOp at h
  split at h
  · -- not
    next y =>
    cases hargs with | @cons _ ty _ _ hy hnil =>
    cases hnil
    simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨-, rfl, -⟩ := hwf
    split at h
    · next memo1 x hr =>
      simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hm1, hv⟩ := (hrec _ _ hm).1 _ _ hr
      refine fin_ok hm1 ?_ trivial
      rw [hval]; simp [Sem.evalOp, Sem.boolOp, arg_b hV hy hv, mean]
    all_goals simp at h
  · -- xor
    simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨-, ⟨rfl, -⟩, -⟩ := hwf
    dsimp only at h
    split at h
    · next memo1 hr =>
      obtain ⟨-, -, hn⟩ := bevBs_ok hV hrec _ _ _ _ _ _ hargs hm hr
      obtain ⟨t, -, htv⟩ := hn rfl
      simp at htv
    · next memo1 bs hr =>
      simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hm1, hb, -⟩ := bevBs_ok hV hrec _ _ _ _ _ _ hargs hm hr
      refine fin_ok hm1 ?_ trivial
      rw [hval]; simp only [Sem.evalOp, Sem.boolOp, mean, List.map_map, Function.comp_def, hb bs rfl]
    all_goals simp at h
  · -- implies
    next y1 y2 =>
    cases hargs with | @cons _ t1 _ _ h1 hargs =>
    cases hargs with | @cons _ t2 _ _ h2 hnil =>
    cases hnil
    simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨-, rfl, -⟩ := hwf
    split at h
    · next memo1 p hr =>
      obtain ⟨hm1, hv1⟩ := (hrec _ _ hm).1 _ _ hr
      split at h
      · next hp =>
        simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine fin_ok hm1 ?_ trivial
        simp only [Bool.not_eq_true'] at hp; subst hp
        rw [hval]; simp [Sem.evalOp, Sem.boolOp, arg_b hV h1 hv1, mean]
      · next hp =>
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hp; subst hp
        split at h
        · next memo2 q hr2 =>
          simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hm2, hv2⟩ := (hrec _ _ hm1).1 _ _ hr2
          refine fin_ok hm2 ?_ trivial
          rw [hval]; simp [Sem.evalOp, Sem.boolOp, arg_b hV h1 hv1, arg_b hV h2 hv2, mean]
        all_goals simp at h
    all_goals simp at h
  · -- iff
    next y1 y2 =>
    cases hargs with | @cons _ t1 _ _ h1 hargs =>
    cases hargs with | @cons _ t2 _ _ h2 hnil =>
    cases hnil
    simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨-, rfl, -⟩ := hwf
    split at h
    · next memo1 p hr =>
      obtain ⟨hm1, hv1⟩ := (hrec _ _ hm).1 _ _ hr
      split at h
      · next memo2 q hr2 =>
        simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hm2, hv2⟩ := (hrec _ _ hm1).1 _ _ hr2
        refine fin_ok hm2 ?_ trivial
        rw [hval]; simp [Sem.evalOp, Sem.boolOp, arg_b hV h1 hv1, arg_b hV h2 hv2, mean]
      all_goals simp at h
    all_goals simp at h
  · -- eq
    next y1 y2 =>
    have hs : s = .bool := by
      cases hargs with
      | cons _ h =>
        cases h with
        | cons _ h =>
          cases h
          simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map] at hwf
          exact hwf.2.1
    dsimp only at h
    exact bevCmp_ok hS hc hd hV hrec he hargs (fun _ _ _ => rfl) hs hm h
  · -- ptr-eq
    next ints y1 y2 =>
    have hs : s = .bool := by
      simp only [opOk, ptrOk, Bool.and_eq_true, beq_iff_eq] at hwf
      exact hwf.2.1.1
    dsimp only at h
    exact bevCmp_ok hS hc hd hV hrec he hargs
      (fun t1 t2 hts => by subst hts; exact ptrEq_beq I ints hwf) hs hm h
  · -- distinct
    next y1 y2 =>
    have hs : s = .bool := by
      cases hargs with
      | cons _ h =>
        cases h with
        | cons _ h =>
          cases h
          simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map] at hwf
          exact hwf.2.1
    dsimp only at h
    exact bevCmp_ok hS hc hd hV hrec he hargs (fun _ _ _ => rfl) hs hm h
  · -- ite
    next yc y1 y2 =>
    cases hargs with | @cons _ tc _ _ hcy hargs =>
    cases hargs with | @cons _ t1 _ _ h1 hargs =>
    cases hargs with | @cons _ t2 _ _ h2 hnil =>
    cases hnil
    simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map] at hwf
    obtain ⟨-, hs1⟩ := hwf
    split at h
    · next memo1 p hr =>
      obtain ⟨hm1, hvc⟩ := (hrec _ _ hm).1 _ _ hr
      split at h
      · next memo2 w hr2 =>
        simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hm2, hv⟩ := (hrec _ _ hm1).1 _ _ hr2
        refine fin_ok hm2 ?_ hv.2
        rw [tm_of he, ite_val I s tc t1 t2 hs1.1.2 hs1.2, arg_b hV hcy hvc]
        cases p
        · simp only [Arg.bool_mk, Bool.false_eq_true, ite_false]
          rw [arg_val hV h2 I]; exact hv.1
        · simp only [Arg.bool_mk, ite_true]
          rw [arg_val hV h1 I]; exact hv.1
      all_goals simp at h
    all_goals simp at h
  · -- an order (else a leaf)
    exact bevOrd_ok hS hV hc he hargs hwf hm h
  · exact bleaf_ok hc hm he h

/-! The memo a needed atom returns holds (the evaluation below the split
starts from it). -/

theorem bleaf_need {memo memo' : BMemo} {m : Nat} {s : Srt} {k : BKey}
    (h : bleaf X memo m s = .need memo' k) : memo' = memo := by
  unfold bleaf at h
  split at h
  · split at h
    · simp at h
    · simp only [ER.need.injEq] at h; exact h.1.symm
  · simp at h

theorem bevOrd_need {memo memo' : BMemo} {m : Nat} {s : Srt} {o : Op} {y1 y2 : Nat} {k : BKey}
    (h : bevOrd X memo m s o y1 y2 = .need memo' k) : memo' = memo := by
  unfold bevOrd at h
  split at h
  · split at h
    · simp at h
    · exact bleaf_need h
  · exact bleaf_need h

theorem bevBs_need {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec) (stop : Option Bool) :
    ∀ (ys : List Nat) (memo memo' : BMemo) (k : BKey), BMemoOk X.S I memo →
      bevBs X.V rec stop ys memo = .need memo' k → BMemoOk X.S I memo' := by
  intro ys
  induction ys with
  | nil => intro memo memo' k _ h; simp [bevBs] at h
  | cons y ys ih =>
    intro memo memo' k hm h
    simp only [bevBs] at h
    repeat' split at h
    all_goals (try simp at h)
    all_goals (try (obtain ⟨rfl, rfl⟩ := h))
    all_goals solve_by_elim [RecOk.ok hrec, RecOk.need hrec]

theorem bevCmp_need {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec) {m : Nat} {pos : Bool} {y1 y2 : Nat}
    {memo memo' : BMemo} {k : BKey} (hm : BMemoOk X.S I memo)
    (h : bevCmp X rec m pos y1 y2 memo = .need memo' k) : BMemoOk X.S I memo' := by
  unfold bevCmp at h
  repeat' split at h
  all_goals (try simp at h)
  all_goals (try (obtain ⟨rfl, rfl⟩ := h))
  all_goals solve_by_elim [RecOk.ok hrec, RecOk.need hrec]

theorem bevOp_need {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec) {m : Nat} {s : Srt} {o : Op}
    {ys : List Nat} {memo memo' : BMemo} {k : BKey} (hm : BMemoOk X.S I memo)
    (h : bevOp X rec m s o ys memo = .need memo' k) : BMemoOk X.S I memo' := by
  unfold bevOp at h
  dsimp only at h
  repeat' split at h
  all_goals (try simp at h)
  all_goals (try (obtain ⟨rfl, rfl⟩ := h))
  all_goals first
    | exact bevCmp_need hrec hm h
    | (rw [bleaf_need h]; exact hm)
    | (rw [bevOrd_need h]; exact hm)
    | solve_by_elim [RecOk.ok hrec, RecOk.need hrec, bevBs_need hrec]

/-! `and` / `or` with progress. -/

/-- The loop over the arguments from j on, when the first j do not
decide m: `true` finds an argument that decides it, `false` none. -/
theorem bevAO_ok (hV : ViewOk X.S X.V) {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec)
    {m : Nat} {o : Op} {ts : List Term} {stop : Bool} {ys : Array Nat}
    (hargs : All2 (fun y t => X.S.term? y = some t) ys.toList ts) (hstop : stop = !(o == .and)) :
    ∀ n j (memo memo' : BMemo) (r : Bool), BMemoOk X.S I memo →
      (∀ t ∈ ts.take j, Arg.bool (val I t) = (o == .and)) →
      bevAO X.V rec m stop ys n j memo = .ok memo' r →
      BMemoOk X.S I memo' ∧ (r = true → ∃ t ∈ ts, Arg.bool (val I t) = stop) ∧
        (r = false → ∀ t ∈ ts, Arg.bool (val I t) = (o == .and)) := by
  intro n
  induction n with
  | zero => intro j memo memo' r _ _ h; simp [bevAO] at h
  | succ n ih =>
    intro j memo memo' r hm hp h
    simp only [bevAO] at h
    split at h
    · next hj =>
      simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hm, fun h => by simp at h, fun _ => ?_⟩
      have hl : ts.length ≤ j := by
        rw [← hargs.length, Array.length_toList]
        simpa using hj
      rwa [List.take_of_length_le hl] at hp
    · next y hj =>
      obtain ⟨t, ht, hy⟩ := hargs.getElem? (by rw [Array.getElem?_toList]; exact hj)
      split at h
      · next memo1 x hr =>
        obtain ⟨hm1, hv⟩ := (hrec _ _ hm).1 _ _ hr
        have hx : Arg.bool (val I t) = x := by rw [arg_val hV hy I, hv.1]; simp [mean]
        split at h
        · next hxs =>
          simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp only [beq_iff_eq] at hxs
          exact ⟨hm1, fun _ => ⟨t, List.mem_of_getElem? ht, by rw [hx, hxs]⟩, fun h => by simp at h⟩
        · next hxs =>
          refine ih (j + 1) memo1 memo' r hm1 (fun t' ht' => ?_) h
          rw [List.take_add_one, ht] at ht'
          simp only [Option.toList_some, List.mem_append, List.mem_singleton] at ht'
          rcases ht' with ht' | rfl
          · exact hp t' ht'
          · rw [hx]; simp only [beq_iff_eq] at hxs; subst hstop
            generalize (o == Sem.Op.and) = c at hxs ⊢
            cases x <;> cases c <;> simp_all
      all_goals simp at h

theorem bevAO_need (hV : ViewOk X.S X.V) {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec)
    {m : Nat} {o : Op} {s : Srt} {ts : List Term} {stop : Bool} {ys : Array Nat}
    (he : tm X.S m = .node o s ts)
    (hargs : All2 (fun y t => X.S.term? y = some t) ys.toList ts) (hstop : stop = !(o == .and)) :
    ∀ n j (memo memo' : BMemo) (k : BKey), BMemoOk X.S I memo →
      (∀ t ∈ ts.take j, Arg.bool (val I t) = (o == .and)) →
      bevAO X.V rec m stop ys n j memo = .need memo' k → BMemoOk X.S I memo' := by
  intro n
  induction n with
  | zero => intro j memo memo' k _ _ h; simp [bevAO] at h
  | succ n ih =>
    intro j memo memo' k hm hp h
    simp only [bevAO] at h
    split at h
    · simp at h
    · next y hj =>
      obtain ⟨t, ht, hy⟩ := hargs.getElem? (by rw [Array.getElem?_toList]; exact hj)
      split at h
      · next memo1 x hr =>
        obtain ⟨hm1, hv⟩ := (hrec _ _ hm).1 _ _ hr
        have hx : Arg.bool (val I t) = x := by rw [arg_val hV hy I, hv.1]; simp [mean]
        split at h
        · simp at h
        · next hxs =>
          refine ih (j + 1) memo1 memo' k hm1 (fun t' ht' => ?_) h
          rw [List.take_add_one, ht] at ht'
          simp only [Option.toList_some, List.mem_append, List.mem_singleton] at ht'
          rcases ht' with ht' | rfl
          · exact hp t' ht'
          · rw [hx]; simp only [beq_iff_eq] at hxs; subst hstop
            generalize (o == Sem.Op.and) = c at hxs ⊢
            cases x <;> cases c <;> simp_all
      · simp at h
      · next memo1 k1 hr =>
        simp only [ER.need.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine (RecOk.need hrec hm hr).prog ?_
        intro o' s' ts' he'
        rw [he] at he'; cases he'
        exact hp
      · simp at h

/-- The progress the memo records for m holds. -/
theorem prog_ok {memo : BMemo} (hm : BMemoOk X.S I memo) {m : Nat} {o : Op} {s : Srt} {ts : List Term}
    (he : tm X.S m = .node o s ts) :
    ∀ t ∈ ts.take ((memo.p[m]?).getD 0), Arg.bool (val I t) = (o == .and) := by
  cases hp : memo.p[m]? with
  | none => simp
  | some i => exact hm.2 m i hp o s ts he

theorem bevAnd_ok (hV : ViewOk X.S X.V) {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec)
    {m : Nat} {o : Op} {s : Srt} {ts : List Term} {stop : Bool} {ys : Array Nat} {memo memo' : BMemo} {v : BVal}
    (he : X.S.term? m = some (.node o s ts)) (hargs : All2 (fun y t => X.S.term? y = some t) ys.toList ts)
    (hwf : opOk o s (ts.map Term.srt) = true) (ho : (o = .and ∧ stop = false) ∨ (o = .or ∧ stop = true))
    (hm : BMemoOk X.S I memo)
    (h : bevAnd X.V rec m stop ys memo = .ok memo' v) : BMemoOk X.S I memo' ∧ EvOk X.S I m v := by
  have hstop : stop = !(o == .and) := by rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hval : val I (tm X.S m) = ⟨s, Sem.evalOp I.atom I.fn o s (ts.map (val I))⟩ := by
    rw [tm_of he, val_node]
  unfold bevAnd at h
  split at h
  · next memo1 r hr =>
    simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm1, htrue, hfalse⟩ :=
      bevAO_ok hV hrec hargs hstop _ _ _ _ _ hm (prog_ok hm (tm_of he)) hr
    have hne : ts ≠ [] := by
      rintro rfl
      rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [opOk] at hwf
    have hs : s = .bool := by
      rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        (simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hwf; exact hwf.2.1.1)
    subst hs
    refine fin_ok hm1 ?_ trivial
    rw [hval]
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases r
      · have := hfalse rfl
        simp only [Sem.evalOp, Sem.boolOp, mean, ite_false, Bool.not_false, Bool.false_eq_true]
        congr 1
        apply fold1_and_true _ (by simpa using hne)
        simp only [List.map_map, List.mem_map, Function.comp_def]
        rintro _ ⟨t, ht, rfl⟩; simpa using this t ht
      · obtain ⟨t, ht, htv⟩ := htrue rfl
        simp only [Sem.evalOp, Sem.boolOp, mean, ite_true]
        congr 1
        apply fold1_and_false
        simp only [List.map_map, List.mem_map, Function.comp_def]
        exact ⟨t, ht, by simpa using htv⟩
    · cases r
      · have := hfalse rfl
        simp only [Sem.evalOp, Sem.boolOp, mean, ite_false, Bool.not_true, Bool.false_eq_true]
        congr 1
        apply fold1_or_false
        simp only [List.map_map, List.mem_map, Function.comp_def]
        rintro _ ⟨t, ht, rfl⟩; exact (this t ht).trans (by decide)
      · obtain ⟨t, ht, htv⟩ := htrue rfl
        simp only [Sem.evalOp, Sem.boolOp, mean, ite_true]
        congr 1
        apply fold1_or_true
        simp only [List.map_map, List.mem_map, Function.comp_def]
        exact ⟨t, ht, by simpa using htv⟩
  all_goals simp at h

theorem bevAnd_need (hV : ViewOk X.S X.V) {rec : BMemo → Nat → ER BVal} (hrec : RecOk X I rec)
    {m : Nat} {o : Op} {s : Srt} {ts : List Term} {stop : Bool} {ys : Array Nat} {memo memo' : BMemo} {k : BKey}
    (he : X.S.term? m = some (.node o s ts)) (hargs : All2 (fun y t => X.S.term? y = some t) ys.toList ts)
    (hstop : stop = !(o == .and)) (hm : BMemoOk X.S I memo)
    (h : bevAnd X.V rec m stop ys memo = .need memo' k) : BMemoOk X.S I memo' := by
  unfold bevAnd at h
  split at h
  · simp at h
  · next memo1 k1 hr =>
    simp only [ER.need.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact bevAO_need hV hrec (tm_of he) hargs hstop _ _ _ _ _ hm (prog_ok hm (tm_of he)) hr
  · simp at h

end

section
variable {X : BCtx} {I : Interp}

theorem bev_ok (hS : StoreOk X.S) (hV : ViewOk X.S X.V) (hc : Cons X.S I X.asg) (hd : DecOk X.S I X.dec) :
    ∀ fuel, RecOk X I (bev X fuel) := by
  intro fuel
  induction fuel with
  | zero => intro memo m _; exact ⟨fun _ _ h => by simp [bev] at h, fun _ _ h => by simp [bev] at h⟩
  | succ fuel ih =>
    intro memo m hm
    constructor
    · intro memo' v h
      simp only [bev] at h
      split at h
      · next v' hv' =>
        simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm, hm.1 m v' hv'⟩
      · split at h
        · simp at h
        · next e he =>
          split at h
          · next v' hl =>
            simp only [ER.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h1, h2, -⟩ := blit_ok X.S I (wf_of hS he) hl
            exact ⟨hm, by rw [tm_of (term?_of he)]; exact h1, h2⟩
          · split at h
            · have hargs := hS.args he
              have hwf := wf_of hS he
              rcases het : e.term with ⟨o, s, ts⟩
              rw [het] at hargs hwf h
              simp only [Term.args] at hargs
              have ht : X.S.term? m = some (.node o s ts) := by rw [term?_of he, het]
              simp only [Term.op, Term.srt] at h
              split at h
              · exact bevAnd_ok hV ih ht hargs (opOk_of_wf hwf) (.inl ⟨rfl, rfl⟩) hm h
              · exact bevAnd_ok hV ih ht hargs (opOk_of_wf hwf) (.inr ⟨rfl, rfl⟩) hm h
              · exact bevOp_ok hS hV hc hd ih ht hargs (opOk_of_wf hwf) hm h
            · exact bleaf_ok hc hm (term?_of he) h
    · intro memo' k h
      simp only [bev] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · next e he =>
          split at h
          · simp at h
          · split at h
            · have hargs := hS.args he
              rcases het : e.term with ⟨o, s, ts⟩
              rw [het] at hargs h
              simp only [Term.args] at hargs
              have ht : X.S.term? m = some (.node o s ts) := by rw [term?_of he, het]
              simp only [Term.op, Term.srt] at h
              split at h
              · exact bevAnd_need hV ih ht hargs rfl hm h
              · exact bevAnd_need hV ih ht hargs rfl hm h
              · exact bevOp_need ih hm h
            · rw [bleaf_need h]; exact hm

/-- A node of the tree: when both sides are evaluated and agree, they
agree under I. -/
theorem leafEval_ok (hS : StoreOk X.S) (hV : ViewOk X.S X.V) (hc : Cons X.S I X.asg) (hd : DecOk X.S I X.dec)
    {fuel a b : Nat} {memo : BMemo} (hm : BMemoOk X.S I memo) (h : leafEval X fuel memo a b = .agree) :
    val I (tm X.S a) = val I (tm X.S b) := by
  unfold leafEval at h
  split at h
  · next memo1 va ha =>
    obtain ⟨hm1, e1⟩ := (bev_ok hS hV hc hd fuel _ _ hm).1 _ _ ha
    split at h
    · next memo2 vb hb =>
      split at h
      · next hab =>
        simp only [beq_iff_eq] at hab; subst hab
        have e2 := ((bev_ok hS hV hc hd fuel _ _ hm1).1 _ _ hb).2
        rw [e1.1, e2.1]
      · simp at h
    all_goals simp at h
  all_goals (try split at h) <;> simp at h

/-- A node of the tree: the memo handed to the split holds under I. -/
theorem leafEval_need (hS : StoreOk X.S) (hV : ViewOk X.S X.V) (hc : Cons X.S I X.asg) (hd : DecOk X.S I X.dec)
    {fuel a b : Nat} {memo memo' : BMemo} {k : BKey} (hm : BMemoOk X.S I memo)
    (h : leafEval X fuel memo a b = .need memo' k) : BMemoOk X.S I memo' := by
  have hr := bev_ok hS hV hc hd fuel
  unfold leafEval at h
  repeat' split at h
  all_goals (try simp at h)
  all_goals (try (obtain ⟨rfl, rfl⟩ := h))
  all_goals solve_by_elim [RecOk.ok hr, RecOk.need hr]

end

/-- The tree: every leaf agrees, so the sides agree under every
interpretation (the branch that I satisfies; the memo it carries holds
under I). -/
theorem explore_ok {X : BCtx} (hS : StoreOk X.S) (hV : ViewOk X.S X.V) {fuel a b : Nat} :
    ∀ d asg memo cnt c, explore X fuel a b d asg memo cnt = some c →
      ∀ I, DecOk X.S I X.dec → Cons X.S I asg → BMemoOk X.S I memo →
        val I (tm X.S a) = val I (tm X.S b) := by
  intro d
  induction d with
  | zero => intro asg memo cnt c h; simp [explore] at h
  | succ d ih =>
    intro asg memo cnt c h I hd hc hm
    simp only [explore] at h
    split at h
    · next hl => exact leafEval_ok (X := { X with asg }) hS hV hc hd hm hl
    · next memo1 k hl =>
      have hm1 := leafEval_need (X := { X with asg }) hS hV hc hd hm hl
      split at h
      · next c1 h1 =>
        have ext : ∀ x : Bool, KeyOk X.S I k x → Cons X.S I (asg.insert k x) := by
          intro x hx k' b' hk
          rw [HashMap.getElem?_insert] at hk
          split at hk
          · next heq => simp at heq hk; subst heq; subst hk; exact hx
          · exact hc k' b' hk
        cases k with
        | n m =>
          cases hb : Arg.bool (val I (tm X.S m))
          · exact ih _ _ _ _ h1 I hd (ext false hb) hm1
          · exact ih _ _ _ _ h I hd (ext true hb) hm1
        | eq x y =>
          by_cases hxy : mean X.S I x = mean X.S I y
          · exact ih _ _ _ _ h I hd (ext true (by simp [KeyOk, hxy])) hm1
          · exact ih _ _ _ _ h1 I hd (ext false (by simp [KeyOk, hxy])) hm1
        | lin w ts c =>
          by_cases hz : (keyForm w ts c).eval X.S I = 0
          · exact ih _ _ _ _ h I hd (ext true ⟨fun _ => rfl, fun _ => hz⟩) hm1
          · exact ih _ _ _ _ h1 I hd (ext false ⟨fun h0 => absurd h0 hz, fun h0 => by simp at h0⟩) hm1
      · simp at h
    all_goals simp at h

/-! ## Soundness: the decided compares -/

theorem ofInt_zero_iff (w : Nat) (c : Int) : BitVec.ofInt w c = 0 ↔ c % (2 ^ w : Int) = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofInt] at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt, h]

theorem bv_sub_zero_iff {w : Nat} (x y : BitVec w) : x - y = 0 ↔ x = y := by
  constructor
  · intro h; grind
  · intro h; subst h; simp

theorem termsOf_two' {S : Store} {p q : Nat} {ts : List Term} (h : termsOf S [p, q] = some ts) :
    ∃ tp tq, ts = [tp, tq] ∧ S.term? p = some tp ∧ S.term? q = some tq := by
  have h2 := termsOf_all2 h
  cases h2 with | @cons _ tp _ _ hp h2 =>
  cases h2 with | @cons _ tq _ _ hq h2 =>
  cases h2
  exact ⟨tp, tq, rfl, hp, hq⟩

theorem decOf_ok {S : Store} {V : View} {fs : Array Fact} {hints : List Nat} (hS : StoreOk S) (hF : FactsOk S fs)
    (hV : ViewOk S V) (I : Interp) : DecOk S I (decOf S V fs hints) := by
  intro e he
  unfold decOf at he
  obtain ⟨h, -, hfe⟩ := List.mem_filterMap.mp he
  split at hfe
  · next args ints hfs =>
    split at hfe
    · next p q hargs hints' =>
      simp only [Option.some.injEq] at hfe; subst hfe
      obtain ⟨ts, hts, hm⟩ := hF h _ hfs
      rw [hargs] at hts
      obtain ⟨tp, tq, rfl, hp, hq⟩ := termsOf_two' hts
      have hne := hm I
      rw [hints'] at hne
      simp only [atomMeaning] at hne
      simp only [valOf_mean hS, ← arg_val hV hp, ← arg_val hV hq, Bool.false_eq_true, iff_false]
      exact hne
    · simp at hfe
  · next args ints hfs =>
    split at hfe
    · next p q c hargs hints' =>
      split at hfe
      · next o w ts0 hpt =>
        simp only [Option.some.injEq] at hfe; subst hfe
        obtain ⟨ts, hts, hm⟩ := hF h _ hfs
        rw [hargs] at hts
        obtain ⟨tp, tq, rfl, hp, hq⟩ := termsOf_two' hts
        rw [hp] at hpt; cases hpt
        have hd := hm I
        rw [hints'] at hd
        simp only [atomMeaning] at hd
        obtain ⟨w', hw1, hw2, hdiff⟩ := hd
        simp only [Term.srt, Srt.bv.injEq] at hw1; subst hw1
        simp only [valOf_mean hS, ← arg_val hV hp, ← arg_val hV hq, beq_iff_eq]
        rw [← ofInt_zero_iff, ← hdiff, bv_sub_zero_iff]
        exact ⟨fun h => congrArg _ h, fun h => bv_inj _ I _ _ rfl hw2 h⟩
      · simp at hfe
    · simp at hfe
  · simp at hfe

/-! ## Soundness: ite-push -/

/-- n is the compare of l and r under every interpretation. -/
def GoOk (S : Store) (l r n : Nat) : Prop :=
  ∀ I, Arg.bool (val I (tm S n)) = Arg.beq (val I (tm S l)) (val I (tm S r))

def PMemoOk (S : Store) (memo : PMemo) : Prop :=
  ∀ l r n, memo[(l, r, n)]? = some true → GoOk S l r n

theorem PMemoOk.insert {S : Store} {memo : PMemo} (h : PMemoOk S memo) {l r n : Nat} {b : Bool}
    (hb : b = true → GoOk S l r n) : PMemoOk S (memo.insert (l, r, n) b) := by
  intro l' r' n' hn
  rw [HashMap.getElem?_insert] at hn
  split at hn
  · next heq =>
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [Option.some.injEq] at hn
    exact hb hn
  · exact h l' r' n' hn

section
variable {S : Store} {V : View}

theorem arms_ok (hS : StoreOk S) (hV : ViewOk S V) (m c : Nat) (I : Interp) :
    val I (tm S m) = if Arg.bool (val I (tm S c)) then val I (tm S (arms S V m c).1)
      else val I (tm S (arms S V m c).2) := by
  unfold arms
  cases hi : iteOf S V m with
  | none => exact (ite_self _).symm
  | some t =>
    obtain ⟨c', x, y⟩ := t
    dsimp only
    by_cases hc : c' = c
    · subst hc; simp only [beq_self_eq_true, ite_true]; exact iteOf_ok hS hV hi I
    · have : (c' == c) = false := by simpa using hc
      simp only [this, Bool.false_eq_true, ite_false]
      exact (ite_self _).symm

/-- An equation node read through its arguments: `=` is `Arg.beq`, ptr-eq
too (its arguments are bit-vectors of one width), and `iff` (its arguments
are Boolean). -/
theorem eqnode_ok (hS : StoreOk S) (hV : ViewOk S V) {n : Nat} {e : Node} (he : S[n]? = some e)
    (hop : isEqI e.term.op = true) {x0 y0 : Nat} (hargs : e.args.toList = [x0, y0]) :
    e.term.srt = .bool ∧ ∀ I, Arg.bool (val I e.term) = Arg.beq (val I (tm S (rd V x0))) (val I (tm S (rd V y0))) := by
  have ha := hS.args he
  have hwf := wf_of hS he
  rw [hargs] at ha
  rcases het : e.term with ⟨o, s, ts⟩
  rw [het] at ha hwf hop
  simp only [Term.args] at ha
  cases ha with | @cons _ tx _ _ hx ha =>
  cases ha with | @cons _ ty _ _ hy hnil =>
  cases hnil
  have hok := opOk_of_wf hwf
  simp only [Term.op, isEqI, Bool.or_eq_true, beq_iff_eq] at hop
  rcases hop with hop | rfl
  · unfold isEqOp at hop
    split at hop
    · simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map] at hok
      obtain ⟨-, rfl, -⟩ := hok
      refine ⟨rfl, fun I => ?_⟩
      rw [val_node, ← arg_val hV hx I, ← arg_val hV hy I]
      simp [Sem.evalOp, Sem.boolOp]
    · next ints =>
      have hs : s = .bool := by
        simp only [opOk, ptrOk, Bool.and_eq_true, beq_iff_eq] at hok
        exact hok.2.1.1
      subst hs
      refine ⟨rfl, fun I => ?_⟩
      rw [val_node, ← arg_val hV hx I, ← arg_val hV hy I]
      simp only [List.map, ptrEq_beq I ints hok, Arg.bool_mk]
    · simp at hop
  · simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map, List.cons.injEq] at hok
    obtain ⟨-, rfl, h1, h2, -⟩ := hok
    refine ⟨rfl, fun I => ?_⟩
    rw [val_node, ← arg_val hV hx I, ← arg_val hV hy I, Arg.beq_bool _ _ h1 h2]
    simp [Sem.evalOp, Sem.boolOp]

theorem isEq_ok (hS : StoreOk S) (hV : ViewOk S V) {l r n : Nat} (h : isEq S V l r n = true) : GoOk S l r n := by
  unfold isEq at h
  split at h
  · next e he =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hop, h⟩ := h
    split at h
    · next x0 y0 hargs =>
      obtain ⟨-, hv⟩ := eqnode_ok hS hV he hop hargs
      intro I
      rw [tm_of (term?_of he), hv I]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Arg.beq_comm _ _
    · simp at h
  · simp at h

theorem pdec_ok (hS : StoreOk S) (hV : ViewOk S V) {dec : Dec} (hd : ∀ I, DecOk S I dec) {l r : Nat} {d : Bool}
    (h : pdec S V dec l r = some d) (I : Interp) : Arg.beq (val I (tm S l)) (val I (tm S r)) = d := by
  unfold pdec at h
  split at h
  · next hlr =>
    simp only [beq_iff_eq] at hlr; subst hlr
    simp only [Option.some.injEq] at h; subst h
    exact Arg.beq_self _
  · split at h
    · next x y hx hy =>
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨vx, okx, lx⟩ := litN_ok hS I hx
      obtain ⟨vy, oky, ly⟩ := litN_ok hS I hy
      rw [vx, vy]
      by_cases hxy : x = y
      · subst hxy; simp [Arg.beq_self]
      · apply Arg.beq_of_iff
        simp only [beq_iff_eq, hxy, iff_false]
        exact mean_lit_ne okx oky lx ly hxy
    · split at h
      · next d' hg =>
        simp only [Option.some.injEq] at h; subst h
        apply Arg.beq_of_iff
        rw [← valOf_mean hS, ← valOf_mean hS]
        exact decGet_ok (hd I) hg
      · obtain ⟨tx, ty, htx, hty, -, hv⟩ := linDecideV_sound hS hV h
        apply Arg.beq_of_iff
        rw [tm_of htx, tm_of hty]
        exact hv I

theorem pdecK_ok (hS : StoreOk S) (hV : ViewOk S V) {dec : Dec} (hd : ∀ I, DecOk S I dec) {k : Option Bool}
    {l r : Nat} {d : Bool} (h : pdecK S V dec k l r = some d) (I : Interp) :
    Arg.beq (val I (tm S l)) (val I (tm S r)) = d := by
  unfold pdecK at h
  split at h
  · exact pdec_ok hS hV hd h I
  · simp at h

theorem boolLitN_ok (hS : StoreOk S) {n : Nat} {x : Bool} (h : boolLit? S n = some x) (I : Interp) :
    Arg.bool (val I (tm S n)) = x := by
  unfold boolLit? at h
  split at h
  · next y hy =>
    simp only [Option.some.injEq] at h; subst h
    rw [(litN_ok hS I hy).1]; rfl
  · simp at h

/-- Two pushes under the arms of one condition. -/
theorem two_ok {l r n c l1 l2 r1 r2 n1 n2 : Nat}
    (hl : ∀ I, val I (tm S l) = if Arg.bool (val I (tm S c)) then val I (tm S l1) else val I (tm S l2))
    (hr : ∀ I, val I (tm S r) = if Arg.bool (val I (tm S c)) then val I (tm S r1) else val I (tm S r2))
    (hn : ∀ I, val I (tm S n) = if Arg.bool (val I (tm S c)) then val I (tm S n1) else val I (tm S n2))
    (h1 : GoOk S l1 r1 n1) (h2 : GoOk S l2 r2 n2) : GoOk S l r n := by
  intro I
  rw [hl I, hr I, hn I]
  cases Arg.bool (val I (tm S c))
  · exact h2 I
  · exact h1 I

theorem pgo_ok (hS : StoreOk S) (hV : ViewOk S V) {dec : Dec} (hd : ∀ I, DecOk S I dec) :
    ∀ f memo l r n ok memo', PMemoOk S memo → pgo S V dec f memo l r n = (ok, memo') →
      PMemoOk S memo' ∧ (ok = true → GoOk S l r n) := by
  intro f
  induction f with
  | zero =>
    intro memo l r n ok memo' hm h
    simp only [pgo, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, fun h => by simp at h⟩
  | succ f ih =>
    intro memo l r n ok memo' hm h
    simp only [pgo] at h
    split at h
    · next ok' hk =>
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm, fun h => hm l r n (h ▸ hk)⟩
    · split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm, fun h => by simp at h⟩
      · have hm1 : PMemoOk S (memo.insert (l, r, n) false) := hm.insert (fun h => by simp at h)
        split at h
        · next hc =>
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hg : GoOk S l r n := by
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
            rcases hc with ⟨hs, he⟩ | he
            · obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp hs
              rw [hdv] at he
              have hk : boolLit? S n = some dv := by
                cases hk : boolLit? S n with
                | none => rw [hk] at he; simp at he
                | some y => rw [hk] at he; simp only [beq_iff_eq, Option.some.injEq] at he; rw [he]
              intro I
              rw [boolLitN_ok hS hk I, pdecK_ok hS hV hd hdv I]
            · exact isEq_ok hS hV he
          exact ⟨hm1.insert (fun _ => hg), fun _ => hg⟩
        · split at h
          · next c n1 n2 hit =>
            split at h
            · next hp =>
              simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hmp, hgp⟩ := ih _ _ _ _ _ _ hm1 rfl
              obtain ⟨hmq, hgq⟩ := ih _ _ _ _ _ _ hmp rfl
              have hg : _ → GoOk S l r n := fun hq =>
                two_ok (arms_ok hS hV l c) (arms_ok hS hV r c) (iteOf_ok hS hV hit) (hgp hp) (hgq hq)
              exact ⟨hmq.insert hg, hg⟩
            · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨(ih _ _ _ _ _ _ hm1 rfl).1, fun h => by simp at h⟩
          · split at h
            · split at h
              · next c _ _ _ =>
                split at h
                · next hp =>
                  simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨hmp, hgp⟩ := ih _ _ _ _ _ _ hm1 rfl
                  obtain ⟨hmq, hgq⟩ := ih _ _ _ _ _ _ hmp rfl
                  have hg : _ → GoOk S l r n := fun hq =>
                    two_ok (arms_ok hS hV l c) (arms_ok hS hV r c) (fun I => (ite_self _).symm) (hgp hp) (hgq hq)
                  exact ⟨hmq.insert hg, hg⟩
                · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  exact ⟨(ih _ _ _ _ _ _ hm1 rfl).1, fun h => by simp at h⟩
              · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨hm1, fun h => by simp at h⟩
            · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨hm1, fun h => by simp at h⟩

/-- ite-push: the sides are Boolean and equal under every interpretation. -/
theorem pushTop_ok (hS : StoreOk S) (hV : ViewOk S V) {dec : Dec} (hd : ∀ I, DecOk S I dec) {a b : Nat}
    (h : pushTop S V dec a b = true) :
    (∃ t, S.term? a = some t ∧ t.srt = .bool) ∧ ∀ I, Arg.bool (val I (tm S a)) = Arg.bool (val I (tm S b)) := by
  unfold pushTop at h
  split at h
  · next e he =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hop, h⟩ := h
    split at h
    · next l r hargs =>
      obtain ⟨hs, hv⟩ := eqnode_ok hS hV he hop hargs
      have hg := (pgo_ok hS hV hd _ _ _ _ _ _ _ (fun _ _ _ h => by simp at h) rfl).2 h
      refine ⟨⟨e.term, term?_of he, hs⟩, fun I => ?_⟩
      rw [tm_of (term?_of he), hv I, hg I]
    · simp at h
  · simp at h

end

/-! ## The class bool is sound -/

/-- The tree is sound whatever nodes are opened. -/
theorem boolTreeWith_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {dec : Dec}
    (hd : ∀ I, DecOk S I dec) {a b : Nat} {opened : HashSet Nat} (h : boolTreeWith S V dec a b opened = true)
    (I : Interp) : val I (tm S a) = val I (tm S b) := by
  unfold boolTreeWith at h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  exact explore_ok (X := { S, V, dec, opened, asg := {} }) hS hV _ _ _ _ _ hc I (hd I)
    (fun _ _ h => by simp at h) (BMemoOk.empty _ _)

theorem boolTree_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {dec : Dec} (hd : ∀ I, DecOk S I dec)
    {a b D : Nat} (h : boolTree S V dec a b D = true) (I : Interp) : val I (tm S a) = val I (tm S b) := by
  simp only [boolTree, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, h⟩ | h
  · exact boolTreeWith_ok hS hV hd h I
  · exact boolTreeWith_ok hS hV hd h I

theorem boolD_sound (d : Nat) : ClassSound (boolProcD d) := by
  intro x hS hF hV _ hab h
  obtain ⟨ea, eb, ha, hb, hsab⟩ := hab
  obtain ⟨ta, hta, hea⟩ := rd_ok hV (term?_of ha)
  obtain ⟨tb, htb, heb⟩ := rd_ok hV (term?_of hb)
  have hd := decOf_ok (hints := x.hints.toList) hS hF hV
  refine ⟨ea.term, eb.term, term?_of ha, term?_of hb, fun I => ?_⟩
  rw [hea I, heb I]
  have hsrt : ta.srt = tb.srt := by rw [← hea.srt, ← heb.srt]; exact hsab
  simp only [boolProcD, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (h | h) | ⟨i, -, h⟩
  · obtain ⟨⟨t, ht, hs⟩, hv⟩ := pushTop_ok hS hV hd h
    rw [hta] at ht; cases ht
    have := hv I
    rw [tm_of hta, tm_of htb] at this
    exact bool_inj I _ _ hs (show tb.srt = .bool by rw [← hsrt]; exact hs) this
  · obtain ⟨⟨t, ht, hs⟩, hv⟩ := pushTop_ok hS hV hd h
    rw [htb] at ht; cases ht
    have := hv I
    rw [tm_of hta, tm_of htb] at this
    exact bool_inj I _ _ (show ta.srt = .bool by rw [hsrt]; exact hs) hs this.symm
  · have := boolTree_ok hS hV hd h I
    rwa [tm_of hta, tm_of htb] at this

/-- The class bool is sound. -/
theorem bool_sound : ClassSound boolProc := boolD_sound boolDepth

end ArenaReplay.V
