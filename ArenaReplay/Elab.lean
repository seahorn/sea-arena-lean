-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The untrusted elaborator (M1, docs/ElaboratedLog.md): replays a log as
M0 does, with a proof-producing union-find (`St.proofs`: the proof forest),
and emits an elaborated log in which every equality a step relies on is an
explicit step: congruences (`c`) and transitivity chains (`t`) citing
earlier facts, patched nodes re-defined as fresh `d` steps (versions), and
per class step the view it reads its terms through. Then it trims the log
backwards from `q`.

Internally a fact is the index of its step in `El.out`, and a node is an
original id or `VER ||| k` (version k); `Write` assigns the ids of the
elaborated log after trimming.
-/
import ArenaReplay.Check
namespace ArenaReplay

/-- A version node reference: `VER ||| k`. -/
def VER : UInt32 := 0x80000000
/-- The citation of a trivial equality (both sides are one node). -/
def REFL : UInt32 := 0xFFFFFFFE

namespace OK
def d : UInt8 := 0
def e : UInt8 := 1
def c : UInt8 := 2
def t : UInt8 := 3
def f : UInt8 := 4
def q : UInt8 := 5
/-- a version: defines a node with the head of `a` and new arguments, and
states a = it. -/
def v : UInt8 := 6
/-- a drop (w): `a` -> `b`, `view` the definitions and atoms (E, x)
alternating (node refs); states the weak fact. -/
def w : UInt8 := 7
/-- the Ackermann reduction (ack): `a` -> `b`, `view` the node refs of
body, the arrays, the reads (S, V, J) and the lemmas, in that order;
states the weak fact. -/
def ack : UInt8 := 8
end OK

/-- One step of the elaborated log (before ids are assigned).
d: `a` the node, `b` 1 if the input term file defines it. e / f: `a`,
`b` (e), `refs` the hints, `view` triples (node, handle, fact), `src` the
original step. c: `a`, `b`, `refs` one
fact (or REFL) per argument. t: `a`, `b`, `refs` the chain. q: `refs` one
fact per root, `view` the output handles, `src` the original q. -/
structure OStep where
  kind : UInt8
  a : UInt32 := 0
  b : UInt32 := 0
  refs : Array UInt32 := #[]
  view : Array UInt32 := #[]
  src : Nat := 0
  deriving Inhabited

structure El where
  out : Array OStep := #[]
  /-- the original e / f / q steps the output cites (labels, classes, adv). -/
  orig : Array Step := #[]
  /-- per original node: the index of its d step. -/
  dStep : Array UInt32 := #[]
  /-- per original fact id: its step (or REFL). -/
  factOf : Array UInt32 := #[]
  /-- per original fact id of an f step: its nodes. -/
  atomArgs : Std.HashMap Nat (Array Nat) := {}
  -- versions: original node, arguments (node refs), d step, fact node = version
  verNode : Array UInt32 := #[]
  verBeg : Array UInt32 := #[]
  verArgs : Array UInt32 := #[]
  verStep : Array UInt32 := #[]
  verFact : Array UInt32 := #[]
  /-- per original node: its latest shallow version (NIL: none). -/
  curVer : Array UInt32 := #[]
  /-- per congruence reason: its c step (NIL: not emitted yet). -/
  congFact : Array UInt32 := #[]
  /-- explained pairs: (min, max) -> fact. -/
  pairs : Std.HashMap UInt64 UInt32 := {}
  pmark : Array UInt32 := #[]
  pepoch : UInt32 := 0
  nViews : Nat := 0
  nViewEntries : Nat := 0
  /-- the w steps: original a, b, the fact a = a's version, the w step,
  the fact b = b's version. -/
  weak : Array (UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := #[]
  /-- what the elaborator cannot express (the log is not rejected: M0
  accepts it; the elaborated log would be wrong). -/
  issues : Array String := #[]
  deriving Inhabited

namespace El

def push (el : El) (o : OStep) : UInt32 × El :=
  (el.out.size.toUInt32, { el with out := el.out.push o })

def grow (a : Array UInt32) (n : Nat) (v : UInt32) : Array UInt32 := Id.run do
  let mut a := a
  while a.size <= n do a := a.push v
  return a

end El

namespace Elab
abbrev R := Except Rej

@[inline] def dargOf (s : St) (n : UInt32) (j : Nat) : UInt32 := g s.darg (g s.argBeg n + j.toUInt32)
@[inline] def cargOf (s : St) (n : UInt32) (j : Nat) : UInt32 := g s.carg (g s.argBeg n + j.toUInt32)
@[inline] def arityOf (s : St) (n : UInt32) : Nat := (g s.arity n).toNat
@[inline] def opOf (s : St) (n : UInt32) : UInt8 := s.op[n.toNat]!
@[inline] def isLit (s : St) (n : UInt32) : Bool := (s.literal n.toNat).isSome
@[inline] def hasConst (s : St) (n : UInt32) : Bool := s.uf.hasConst[(s.find n).toNat]! != 0
@[inline] def widthOf (s : St) (n : UInt32) : Option Nat := s.nodeWidth n.toNat

/-! ## Explanations -/

partial def markUp (pf pmark : Array UInt32) (n ep : UInt32) : Array UInt32 :=
  if n == NIL then pmark else markUp pf (pmark.set! n.toNat ep) (g pf n) ep

/-- The first marked node on the path from n to its root. -/
partial def firstMarked (pf pmark : Array UInt32) (n ep : UInt32) : UInt32 :=
  if n == NIL || g pmark n == ep then n else firstMarked pf pmark (g pf n) ep

partial def reasonsUp (pf pr : Array UInt32) (n stop : UInt32) (acc : Array UInt32) : Array UInt32 :=
  if n == stop || n == NIL then acc else reasonsUp pf pr (g pf n) stop (acc.push (g pr n))

/-- The reasons of the proof-forest path from x to y, in order from x
(x and y in one class). -/
def path (s : St) (el : El) (x y : UInt32) : Array UInt32 × El :=
  let pm := El.grow el.pmark s.op.size 0
  let el := { el with pmark := #[] }
  let ep := el.pepoch + 1
  let pm := markUp s.pfs.pf pm x ep
  let l := firstMarked s.pfs.pf pm y ep
  let up := reasonsUp s.pfs.pf s.pfs.pr x l #[]
  let down := reasonsUp s.pfs.pf s.pfs.pr y l #[]
  (up ++ down.reverse, { el with pmark := pm, pepoch := ep })

@[inline] def isCong (r : UInt32) : Bool := r &&& RCONG != 0
@[inline] def congIdx (r : UInt32) : Nat := (r &&& (RCONG - 1)).toNat

def reasonFact (el : El) (r : UInt32) : UInt32 :=
  if isCong r then el.congFact[congIdx r]! else el.factOf[r.toNat]!

/-- A fact for x = y from the facts of a chain from x to y. -/
def mkTrans (el : El) (x y : UInt32) (facts : Array UInt32) : UInt32 × El :=
  let fs := facts.filter (· != REFL)
  if fs.isEmpty then (REFL, el)
  else if fs.size == 1 then (fs[0]!, el)
  else el.push { kind := OK.t, a := x, b := y, refs := fs }

@[inline] def pairKey (x y : UInt32) : UInt64 :=
  let (p, q) := if x < y then (x, y) else (y, x)
  (p.toUInt64 <<< 32) ||| q.toUInt64

mutual

/-- Emits the c step of congruence reason k and those it needs first. An
explicit stack: congruences nest as deep as terms. -/
partial def ensureCong (s : St) (el : El) (k0 : Nat) : El := Id.run do
  let mut el := el
  let mut stack : Array Nat := #[k0]
  while h : stack.size > 0 do
    let k := stack[stack.size - 1]
    if el.congFact[k]! != NIL then
      stack := stack.pop
      continue
    let u := s.pfs.rU[k]!
    let w := s.pfs.rW[k]!
    let mut missing := false
    for j in [0:arityOf s u] do
      let x := dargOf s u j
      let y := dargOf s w j
      if x != y then
        let (rs, el') := path s el x y
        el := el'
        for r in rs do
          if isCong r && el.congFact[congIdx r]! == NIL then
            stack := stack.push (congIdx r)
            missing := true
    if missing then continue
    let mut fs : Array UInt32 := #[]
    for j in [0:arityOf s u] do
      let (f, el') := explain s el (dargOf s u j) (dargOf s w j)
      el := el'
      fs := fs.push f
    let (i, el') := el.push { kind := OK.c, a := u, b := w, refs := fs }
    el := { el' with congFact := el'.congFact.set! k i }
    stack := stack.pop
  return el

/-- The facts of the proof-forest path from x to y, congruences emitted. -/
partial def chain (s : St) (el : El) (x y : UInt32) : Array UInt32 × El := Id.run do
  if x == y then return (#[], el)
  let (rs, el) := path s el x y
  let mut el := el
  for r in rs do
    if isCong r then el := ensureCong s el (congIdx r)
  return (rs.map (reasonFact el), el)

/-- A fact x = y (x, y in one class): memoized per pair. -/
partial def explain (s : St) (el : El) (x y : UInt32) : UInt32 × El :=
  if x == y then (REFL, el)
  else
    let k := pairKey x y
    match el.pairs.get? k with
    | some f => (f, el)
    | none =>
      let (fs, el) := chain s el x y
      let (f, el) := mkTrans el x y fs
      (f, { el with pairs := el.pairs.insert k f })

end

/-! ## Versions -/

def patched (s : St) (n : UInt32) : Bool := Id.run do
  let b := g s.argBeg n
  for j in [0:arityOf s n] do
    if g s.carg (b + j.toUInt32) != g s.darg (b + j.toUInt32) then return true
  return false

/-- Adds a version of n with the given arguments (node refs) by the
argument facts fs (darg_j = args_j): one v step, which defines the version
and states n = version. Returns the version's ref and its fact. -/
def newVersion (s : St) (el : El) (n : UInt32) (args fs : Array UInt32) : UInt32 × UInt32 × El :=
  let k := el.verNode.size
  let h := VER ||| k.toUInt32
  let (i, el) := el.push { kind := OK.v, a := n, b := h, refs := fs }
  (h, i, { el with verNode := el.verNode.push n, verBeg := el.verBeg.push el.verArgs.size.toUInt32,
                   verArgs := el.verArgs ++ args, verFact := el.verFact.push i,
                   verStep := el.verStep.push i })

/-- The handle of n's current structure, one level deep: n if no argument
of n was patched, else a version of n whose arguments are n's current
arguments (original ids); with the fact n = handle. -/
def shallow (s : St) (el : El) (n : UInt32) : UInt32 × UInt32 × El := Id.run do
  if !patched s n then return (n, REFL, el)
  let k := arityOf s n
  let cv := el.curVer[n.toNat]!
  if cv != NIL then
    let vb := el.verBeg[cv.toNat]!
    let mut same := true
    for j in [0:k] do
      if el.verArgs[(vb + j.toUInt32).toNat]! != cargOf s n j then same := false
    if same then return (VER ||| cv, el.verFact[cv.toNat]!, el)
  let args := (List.range k).toArray.map (cargOf s n ·)
  let mut el := el
  let mut fs : Array UInt32 := #[]
  for j in [0:k] do
    let (f, el') := explain s el (dargOf s n j) (cargOf s n j)
    el := el'
    fs := fs.push f
  let (h, c, el1) := newVersion s el n args fs
  return (h, c, { el1 with curVer := el1.curVer.set! n.toNat (h &&& (VER - 1)) })

/-- The deep handles of the current structure below the roots: a node
whose d term is the current term (versions all the way down where
anything below was patched), with the fact node = handle. Post-order over
an explicit stack. A node whose arguments' handles are its current
arguments takes its shallow version. -/
def deep (s : St) (el : El) (roots : Array UInt32) :
    Std.HashMap UInt32 (UInt32 × UInt32) × El := Id.run do
  let mut el := el
  let mut memo : Std.HashMap UInt32 (UInt32 × UInt32) := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    if memo.contains n then
      stack := stack.pop
      continue
    let k := arityOf s n
    let mut todo := false
    for j in [0:k] do
      if !memo.contains (cargOf s n j) then
        stack := stack.push (cargOf s n j)
        todo := true
    if todo then continue
    stack := stack.pop
    let mut flat := true
    for j in [0:k] do
      if (memo.get! (cargOf s n j)).1 != cargOf s n j then flat := false
    if flat then
      let (hv, f, el') := shallow s el n
      el := el'
      memo := memo.insert n (hv, f)
      continue
    let args := (List.range k).toArray.map fun j => (memo.get! (cargOf s n j)).1
    let mut fs : Array UInt32 := #[]
    for j in [0:k] do
      let x := dargOf s n j
      let y := cargOf s n j
      let (hy, fy) := memo.get! y
      let (cs, el') := chain s el x y
      let (f, el') := mkTrans el' x hy (cs.push fy)
      el := el'
      fs := fs.push f
    let (hv, c, el') := newVersion s el n args fs
    el := el'
    memo := memo.insert n (hv, c)
  return (memo, el)

/-! ## Views of class steps -/

/-- Role bits of a node a class reads: I (its structure is read), L (it is
compared as a leaf, by identity), N (its class's constant is not read). -/
def RI : UInt8 := 1
def RL : UInt8 := 2
def RN : UInt8 := 4

structure Walk where
  roles : Std.HashMap UInt32 UInt8 := {}
  order : Array UInt32 := #[]
  /-- bool: the orders whose two arguments are one class (`ordSame`); each
  reads as a version over its first argument twice (`ordVersion`). -/
  ordOne : Std.HashSet UInt32 := {}

namespace Walk
/-- Adds bits; true if bit I is new (the caller descends). -/
def mark (w : Walk) (n : UInt32) (bits : UInt8) : Bool × Walk :=
  match w.roles.get? n with
  | none => (bits &&& RI != 0, { w with roles := w.roles.insert n bits, order := w.order.push n })
  | some r => ((bits &&& RI != 0) && (r &&& RI == 0), { w with roles := w.roles.insert n (r ||| bits) })
def markL (w : Walk) (n : UInt32) : Walk := (w.mark n RL).2
end Walk

def acOp (p : String) : UInt8 := (opCodes.get? p).getD Op.undef

/-- ac(op): op nodes are flattened (their constant is not read); the
others are items (leaves); the argument of a not item is a leaf (and,
or). -/
def walkAc (s : St) (op : UInt8) (roots : Array UInt32) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if opOf s n == op then
      let (nw, w') := w.mark n (RI ||| RN)
      w := w'
      if nw then
        for j in [0:arityOf s n] do stack := stack.push (cargOf s n j)
    else
      w := w.markL n
      if (op == Op.and || op == Op.or) && opOf s n == Op.not then
        w := (w.mark n RI).2
        w := w.markL (cargOf s n 0)
  return w

def isLinOp (s : St) (n : UInt32) : Bool :=
  let o := opOf s n
  o == Op.bvadd || o == Op.bvsub || o == Op.bvneg || o == Op.bvnot ||
  (o == Op.bvmul && ((List.range (arityOf s n)).filter fun j => !hasConst s (cargOf s n j)).length <= 1)

/-- lin forms at width wd (arena-check.py `lin_form`). -/
def walkLin (s : St) (roots : Array UInt32) (wd : Nat) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if hasConst s n then w := w.markL n
    else if isLinOp s n && widthOf s n == some wd then
      let (nw, w') := w.mark n RI
      w := w'
      if nw then
        for j in [0:arityOf s n] do stack := stack.push (cargOf s n j)
    else w := w.markL n
  return w

/-- The cone `zero_low` reads below the given nodes. -/
def walkZeroLow (s : St) (roots : Array UInt32) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if hasConst s n then w := w.markL n; continue
    let o := opOf s n
    let kids : Array Nat :=
      if o == Op.bvmul || o == Op.bvadd || o == Op.bvor || o == Op.bvxor || o == Op.bvand then
        (List.range (arityOf s n)).toArray
      else if o == Op.ite then #[1, 2]
      else if o == Op.bvshl then #[0, 1]
      else #[]
    let (nw, w') := w.mark n RI
    w := w'
    if nw then
      for j in kids do stack := stack.push (cargOf s n j)
  return w

/-- slice (arena-check.py `check_slice`, `segments`): concat, extract and
the extensions read as structures; a Boolean side that is an equation as a
structure over its two sides (a side with a class constant reads as its
literal). -/
def walkSlice (s : St) (roots : Array UInt32) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    let o := opOf s n
    if hasConst s n then w := w.markL n
    else if o == Op.concat || o == Op.extract || o == Op.zext || o == Op.sext ||
        (o == Op.eq && arityOf s n == 2) then
      let (nw, w') := w.mark n RI
      w := w'
      if nw then
        for j in [0:arityOf s n] do stack := stack.push (cargOf s n j)
    else w := w.markL n
  return w

/-- eval reads the d structure (arena-check.py `value`): its handles are
the nodes themselves or their class constants. Both arms of an ite. -/
def walkEval (s : St) (roots : Array UInt32) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if hasConst s n || arityOf s n == 0 then w := w.markL n
    else
      let (nw, w') := w.mark n RI
      w := w'
      if nw then
        for j in [0:arityOf s n] do stack := stack.push (dargOf s n j)
  return w

def boolOp (o : UInt8) : Bool :=
  o == Op.not || o == Op.and || o == Op.or || o == Op.xor || o == Op.implies ||
  o == Op.ite || o == Op.eq || o == Op.iff || o == Op.distinct

def isEqN (s : St) (n : UInt32) : Bool :=
  (opOf s n == Op.eq || opOf s n == Op.iff) && arityOf s n == 2

/-- An order (bvult .. bvsge) whose two arguments have one value: one
class, or two classes of one constant (`V.bevOrd` decides it). -/
def ordSame (s : St) (n : UInt32) : Bool :=
  let o := opOf s n
  Op.bvult ≤ o && o ≤ Op.bvsge && arityOf s n == 2 &&
    (let x := cargOf s n 0
     let y := cargOf s n 1
     s.find x == s.find y || (s.classConst x).isSome && s.classConst x == s.classConst y)

/-- bool: the interpreted nodes within depth 6 of a or b, their arguments
as leaves; an order whose arguments have one value as a structure over
its two arguments, read as leaves (any other order is a leaf, as the
atom of its class); the ite trees ite_push walks. -/
def walkBool (s : St) (a b : UInt32) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut frontier := #[a, b]
  for _ in [0:7] do
    let mut next := #[]
    for n in frontier do
      if !hasConst s n && boolOp (opOf s n) then
        let (nw, w') := w.mark n RI
        w := w'
        if nw then
          for j in [0:arityOf s n] do next := next.push (cargOf s n j)
      else if !hasConst s n && ordSame s n then
        w := (w.mark n RI).2
        w := (w.markL (cargOf s n 0)).markL (cargOf s n 1)
        if cargOf s n 0 != cargOf s n 1 && s.find (cargOf s n 0) == s.find (cargOf s n 1) then
          w := { w with ordOne := w.ordOne.insert n }
      else w := w.markL n
    frontier := next
  for n in frontier do
    if !(w.roles.getD n 0 &&& RI != 0) then w := w.markL n
  -- ite_push, both ways
  for (x, y) in [(a, b), (b, a)] do
    if isEqN s x then
      w := (w.mark x RI).2
      let mut stack := #[cargOf s x 0, cargOf s x 1, y]
      while h : stack.size > 0 do
        let n := stack[stack.size - 1]
        stack := stack.pop
        if opOf s n == Op.ite && !hasConst s n then
          let (nw, w') := w.mark n RI
          w := w'.markL (cargOf s n 0)
          if nw then stack := (stack.push (cargOf s n 1)).push (cargOf s n 2)
        else if isEqN s n then
          w := (w.mark n RI).2
          w := (w.markL (cargOf s n 0)).markL (cargOf s n 1)
        else w := w.markL n
  return w

/-- The key of a node for subst (as `V.skey` reads it through the view):
the Boolean of a Boolean class constant (2 + 0 / 1), else the class. -/
def substKey (s : St) (n : UInt32) : UInt64 :=
  match s.classConst n with
  | some v => if s.sort[n.toNat]! == sBool then 2 + (if v != 0 then 1 else 0) else (s.find n).toUInt64 <<< 2
  | none => (s.find n).toUInt64 <<< 2

/-- Batch subst (`adv` [k_1 .. k_m], m >= 2): the hypotheses are read
from b's conjuncts b_kj, so each is read as a structure (its sides as
leaves) and marked first in its class, so that a leaf of its class (a_kj
when the definition is unchanged) reads as its handle; a b_kj that is not
`=`, `iff` or `not` is its own hypothesis and a leaf. Then every conjunct
pair, the definitions included, is walked as eqh walks it under all the
hypotheses. -/
def walkSubstBatch (s : St) (a b : UInt32) (adv : Array Int) (n : Nat) (w : Walk) : Walk := Id.run do
  let mut w := w
  if opOf s a != Op.and || opOf s b != Op.and || arityOf s b != n then return w
  let mut hyps : Std.HashSet (UInt64 × UInt64) := {}
  for k in adv do
    if k < 0 || k.toNat >= n then return w
    let d := cargOf s b k.toNat
    let o := opOf s d
    if (o == Op.eq || o == Op.iff) && arityOf s d == 2 then
      w := (w.mark d (RI ||| RN ||| RL)).2
      let (p, q) := (cargOf s d 0, cargOf s d 1)
      w := (w.markL p).markL q
      hyps := (hyps.insert (substKey s p, substKey s q)).insert (substKey s q, substKey s p)
    else if o == Op.not && arityOf s d == 1 then
      w := (w.mark d (RI ||| RN ||| RL)).2
      w := w.markL (cargOf s d 0)
      hyps := (hyps.insert (substKey s (cargOf s d 0), 2)).insert (2, substKey s (cargOf s d 0))
    else
      w := w.markL d
      hyps := (hyps.insert (substKey s d, 3)).insert (3, substKey s d)
  let mut seen : Std.HashSet (UInt32 × UInt32) := {}
  let mut stack : Array (UInt32 × UInt32) := #[]
  for i in [0:n] do stack := stack.push (cargOf s a i, cargOf s b i)
  while h : stack.size > 0 do
    let (x, y) := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains (x, y) then continue
    seen := seen.insert (x, y)
    let kx := substKey s x
    let ky := substKey s y
    if kx == ky || hyps.contains (kx, ky) then
      w := (w.markL x).markL y
    else if opOf s x == opOf s y && s.p1[x.toNat]! == s.p1[y.toNat]! && s.p2[x.toNat]! == s.p2[y.toNat]! &&
        s.sort[x.toNat]! == s.sort[y.toNat]! && arityOf s x == arityOf s y then
      w := (w.mark x (RI ||| RN)).2
      w := (w.mark y (RI ||| RN)).2
      for j in [0:arityOf s x] do stack := stack.push (cargOf s x j, cargOf s y j)
    else w := (w.markL x).markL y
  return w

/-- subst (arena-check.py `check_subst`): a and b and the defining
conjunct d = a_k are read as structures (d first, so that b_k, a leaf of
its class, reads as d's handle); the sides of d's hypothesis are leaves;
the other conjunct pairs are walked as eqh walks them: a pair of one
class or the hypothesis pair is two leaves, a pair of one head is read as
structures and its arguments walked. -/
def walkSubst (s : St) (a b : UInt32) (adv : Array Int) (w : Walk) : Walk := Id.run do
  let mut w := (w.mark a (RI ||| RN)).2
  w := (w.mark b (RI ||| RN)).2
  let n := arityOf s a
  if adv.size >= 2 then return walkSubstBatch s a b adv n w
  let k := (adv[0]?.getD (-1))
  if opOf s a != Op.and || opOf s b != Op.and || arityOf s b != n || k < 0 || k.toNat >= n then
    return w
  let k := k.toNat
  let d := cargOf s a k
  w := (w.mark d (RI ||| RL)).2
  w := w.markL (cargOf s b k)
  let o := opOf s d
  let (h1, h2) :=
    if (o == Op.eq || o == Op.iff) && arityOf s d == 2 then
      (substKey s (cargOf s d 0), substKey s (cargOf s d 1))
    else if o == Op.not && arityOf s d == 1 then (substKey s (cargOf s d 0), 2)
    else (substKey s d, 3)
  for j in [0:arityOf s d] do w := w.markL (cargOf s d j)
  let mut seen : Std.HashSet (UInt32 × UInt32) := {}
  let mut stack : Array (UInt32 × UInt32) := #[]
  for i in [0:n] do
    if i != k then stack := stack.push (cargOf s a i, cargOf s b i)
  while h : stack.size > 0 do
    let (x, y) := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains (x, y) then continue
    seen := seen.insert (x, y)
    let kx := substKey s x
    let ky := substKey s y
    if kx == ky || (kx == h1 && ky == h2) || (kx == h2 && ky == h1) then
      w := (w.markL x).markL y
    else if opOf s x == opOf s y && s.p1[x.toNat]! == s.p1[y.toNat]! && s.p2[x.toNat]! == s.p2[y.toNat]! &&
        s.sort[x.toNat]! == s.sort[y.toNat]! && arityOf s x == arityOf s y then
      w := (w.mark x (RI ||| RN)).2
      w := (w.mark y (RI ||| RN)).2
      for j in [0:arityOf s x] do stack := stack.push (cargOf s x j, cargOf s y j)
    else w := (w.markL x).markL y
  return w

/-- cmp (arena-check.py `check_cmp`): not / and / or read as structures
down to the atoms; an atom (an order, = or distinct) as a structure, its
numeral as a literal, its other argument as cmp_atom reads it: an extract
as a structure over its argument, a bvadd of a node and one numeral as a
structure (the numeral a literal), the base a leaf. -/
def walkCmp (s : St) (a b : UInt32) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack := #[a, b]
  let isCmp (o : UInt8) : Bool := o == Op.eq || o == Op.distinct || (Op.bvult ≤ o && o ≤ Op.bvsge)
  -- a bvadd of two with exactly one numeral: read as base + offset
  let baseAdd (q : UInt32) : Bool :=
    opOf s q == Op.bvadd && arityOf s q == 2 && (hasConst s (cargOf s q 0) != hasConst s (cargOf s q 1))
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    let o := opOf s n
    if hasConst s n then w := w.markL n
    else if o == Op.not || o == Op.and || o == Op.or then
      let (nw, w') := w.mark n RI
      w := w'
      if nw then
        for j in [0:arityOf s n] do stack := stack.push (cargOf s n j)
    else if isCmp o && arityOf s n == 2 then
      w := (w.mark n RI).2
      for j in [0:2] do
        let y := cargOf s n j
        if hasConst s y then w := w.markL y
        else
          let q ← if opOf s y == Op.extract && arityOf s y == 1 then
              w := (w.mark y RI).2
              pure (cargOf s y 0)
            else pure y
          if baseAdd q then
            w := (w.mark q RI).2
            w := (w.markL (cargOf s q 0)).markL (cargOf s q 1)
          else w := w.markL q
    else w := w.markL n
  return w

/-- array (the sea-mlir arena checker's class array; the checker's fallback with
read-over-write instances): select, store, const-array and the ites of
arrays read as structures, and the Boolean and bit-vector structure
above them (the store-ite conditions, the ites of selects); every other
node is a leaf, compared by class; the indices are read by lin (their
structure as lin reads it), so that the fallback decides index
equalities and differences. -/
def walkArray (s : St) (a b : UInt32) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack := #[a, b]
  let mut idx : Array UInt32 := #[]
  let structural (n : UInt32) : Bool :=
    let o := opOf s n
    isArrOp o || o == Op.ite || ((o == Op.eq || o == Op.not || o == Op.and || o == Op.or) && s.sort[n.toNat]! == sBool)
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if hasConst s n then w := w.markL n
    else if structural n then
      let (nw, w') := w.mark n RI
      w := w'
      if nw then
        let o := opOf s n
        for j in [0:arityOf s n] do
          let y := cargOf s n j
          -- the index of a select or store
          if (o == Op.select || o == Op.store) && j == 1 then
            w := w.markL y
            idx := idx.push y
          else stack := stack.push y
    else
      w := w.markL n
      if isBv s.sort[n.toNat]! then idx := idx.push n
  -- the indices (and the other bit-vector leaves) as lin reads them, per width
  let mut widths : Array Nat := #[]
  for n in idx do
    if let some wd := widthOf s n then
      if !widths.contains wd then widths := widths.push wd
  for wd in widths do
    w := walkLin s (idx.filter fun n => widthOf s n == some wd) wd w
  return w

/-- An order n whose two current arguments x, y are one class, as a
version over x twice (the facts: n's d arguments equal x): both
arguments read as one node, whatever the view makes of x and y elsewhere
in the step (one of them may be read as a structure, the other as the
class's leaf). -/
def ordVersion (s : St) (el : El) (n : UInt32) : UInt32 × UInt32 × El := Id.run do
  let x := cargOf s n 0
  let (f0, el) := explain s el (dargOf s n 0) x
  let (f1, el) := explain s el (dargOf s n 1) x
  return newVersion s el n #[x, x] #[f0, f1]

/-- The view triples of a class step from its walk: each node's handle and
the fact node = handle, where they differ. A node whose class has a
constant reads as the class's literal node (unless N); a node whose
structure is read (I) reads as its current structure (`shallow`, or itself
for eval; an order of `ordOne` as `ordVersion`); a leaf reads as the
handle of its class's first leaf of the walk, so that leaves equal by the
log are one node; a literal leaf comes first (it reads as itself, not as a node of its class that is also read
as a structure, N, which would hide the class's constant from the
checker's keys). -/
def viewOf (s : St) (el : El) (w : Walk) (cur keys : Bool) : Array UInt32 × El := Id.run do
  let mut el := el
  let constApplies (n : UInt32) (r : UInt8) : Bool :=
    hasConst s n && !isLit s n && (r &&& RN == 0)
  -- the representative leaf of each class, a literal first
  let mut rep : Std.HashMap UInt32 UInt32 := {}
  for n in w.order do
    let r := w.roles.getD n 0
    if r &&& RL != 0 && !constApplies n r then
      let c := s.find n
      match rep[c]? with
      | none => rep := rep.insert c n
      | some p => if isLit s n && !isLit s p then rep := rep.insert c n
  -- handles of the nodes with a structure or a constant first
  let mut hd : Std.HashMap UInt32 (UInt32 × UInt32) := {}
  for n in w.order do
    let r := w.roles.getD n 0
    if constApplies n r then
      let k := s.uf.cnode[(s.find n).toNat]!
      let (f, el') := explain s el n k
      el := el'
      hd := hd.insert n (k, f)
    else if r &&& RI != 0 then
      if w.ordOne.contains n then
        let (h, f, el') := ordVersion s el n
        el := el'
        hd := hd.insert n (h, f)
      else if cur then
        let (h, f, el') := shallow s el n
        el := el'
        hd := hd.insert n (h, f)
      else hd := hd.insert n (n, REFL)
  for n in w.order do
    if hd.contains n then continue
    let p := if keys then rep.getD (s.find n) n else n
    if p == n then hd := hd.insert n (n, REFL)
    else
      let (hp, fp) := hd.getD p (p, REFL)
      let (f1, el') := explain s el n p
      let (f, el') := mkTrans el' n hp #[f1, fp]
      el := el'
      hd := hd.insert n (hp, f)
  let mut view : Array UInt32 := #[]
  for n in w.order do
    let (h, f) := hd.getD n (n, REFL)
    if h != n then view := ((view.push n).push h).push f
  return (view, { el with nViews := el.nViews + 1, nViewEntries := el.nViewEntries + view.size / 3 })

/-- The class label of an e step (its class field, else its rule's first
component; `ptr(c)`: c, the class that decides the step, the verifier
reading the pointer operators by their erasure) and the parameter of
ac(op). -/
def classLabel (st : Step) : String :=
  let raw := St.classLabelRaw st
  (St.ptrInner? raw).getD raw

def acParam (label : String) : String :=
  match label.splitOn "(" with
  | [_, r] => ((r.splitOn ")").head!)
  | _ => ""

/-- The operators of class ac (arena-check.py `AC_UNIT` and bvand). -/
def acOps : List String := ["and", "or", "xor", "bvadd", "bvmul", "bvand", "bvor", "bvxor"]

/-- The class an e step has in the elaborated log: `ac(op)`, `lin`,
`slice`, `bool`, `subst`, `cmp`, `eval` or `array` (a closed list, docs/ElaboratedLog.md). -/
def classOut (st : Step) : String :=
  match St.ruleClass st with
  | some "ac" => s!"ac({acParam (classLabel st)})"
  | some c => c
  | none => ""

/-- The view of an e step of class cls, read before the step's union. -/
def viewE (s : St) (el : El) (st : Step) (cls : String) : Array UInt32 × El := Id.run do
  let a := st.a.toUInt32
  let b := st.b.toUInt32
  let mut w : Walk := {}
  if cls == "ac" then
    w := walkAc s (acOp (acParam (classLabel st))) #[a, b] w
  else if cls == "lin" then
    match widthOf s a with
    | some wd => w := walkLin s #[a, b] wd w
    | none =>
      if opOf s a == Op.eq && arityOf s a == 2 then
        w := (w.mark a (RI ||| RN)).2
        match widthOf s (cargOf s a 0) with
        | some wd =>
          w := walkLin s #[cargOf s a 0, cargOf s a 1] wd w
          if opOf s b == Op.eq && arityOf s b == 2 && widthOf s (cargOf s b 0) == some wd then
            w := (w.mark b (RI ||| RN)).2
            w := walkLin s #[cargOf s b 0, cargOf s b 1] wd w
          else
            w := w.markL b
            if hasConst s b && s.classConst b == some 0 then
              let leaves := w.order.filter fun n => w.roles.getD n 0 == RL
              w := walkZeroLow s leaves w
        | none => w := w.markL b
      else w := (w.markL a).markL b
  else if cls == "slice" then
    w := walkSlice s #[a, b] w
  else if cls == "bool" then
    w := walkBool s a b w
    for hf in st.hints do
      for n in el.atomArgs.getD hf #[] do w := w.markL n.toUInt32
  else if cls == "eval" then
    w := walkEval s #[a, b] w
  else if cls == "subst" then
    w := walkSubst s a b st.adv w
  else if cls == "cmp" then
    w := walkCmp s a b w
  else if cls == "array" then
    w := walkArray s a b w
  else return (#[], el)
  viewOf s el w (cls != "eval") (cls != "eval")

/-! ## Steps -/

def growNode (el : El) (n : Nat) : El :=
  { el with dStep := El.grow el.dStep n NIL, curVer := El.grow el.curVer n NIL }

def setFact (el : El) (id : Nat) (f : UInt32) : El :=
  { el with factOf := (El.grow el.factOf id NIL).set! id f }

def growCong (s : St) (el : El) : El :=
  { el with congFact := El.grow el.congFact (s.pfs.rU.size) NIL }

def mapHints (el : El) (hs : Array Nat) : Array UInt32 := hs.map fun h => el.factOf[h]!

def step (p : St × El) (st : Step) : R (St × El) := do
  let (s, el) := p
  let s := { s with curLine := st.line, curSrc := st.src,
                    curName := if st.kind == Kind.q || st.kind == Kind.w || st.kind == Kind.ack then st.kind.name else s!"{st.kind.name} {st.id}" }
  if let some q := s.query then
    throw (s.fail "log.order" s!"a step after q (line {q.line})")
  match st.kind with
  | .d =>
    let s ← s.doD st
    let el := growNode (growCong s el) st.id
    -- b = 1: a node of the input term file (the input by reference)
    let (i, el) := el.push { kind := OK.d, a := st.id.toUInt32, b := if st.src.isEmpty then 0 else 1 }
    return (s, { el with dStep := el.dStep.set! st.id i })
  | .x => return (← s.doX st, el)
  | .e =>
    s.live st.a "e.dead" "a"
    s.live st.b "e.dead" "b"
    let a := st.a.toUInt32
    let b := st.b.toUInt32
    let cls := St.ruleClass st
    -- everything that reads s comes before doE: a reference to s kept
    -- across doE makes its union-find shared, and union copies it
    let (f, view, el) :=
      if cls == some "cong" then
        -- the class holds iff a and b are in one class before the union
        if s.find a == s.find b then
          let (f, el) := explain s el a b
          (f, #[], el)
        else (REFL, #[], el)
      else
        match cls with
        | some c => let (v, el) := viewE s el st c; (NIL, v, el)
        | none => (NIL, #[], el)
    let s' ← s.doE st
    if cls == some "cong" then return (s', growCong s' (setFact el st.id f))
    let el :=
      if cls.isNone then
        { el with issues := el.issues.push (s!"line {st.line}: e step of rule {st.rule} has no class (--allow-unchecked); the classes of an elaborated log are a closed list") }
      else if cls == some "ac" && !acOps.contains (acParam (classLabel st)) then
        { el with issues := el.issues.push (s!"line {st.line}: class {classLabel st}: not an AC operator") }
      else el
    let src := el.orig.size
    let el := { el with orig := el.orig.push st }
    let (i, el) := el.push { kind := OK.e, a, b, refs := mapHints el st.hints, view, src }
    return (s', growCong s' (setFact el st.id i))
  | .f =>
    for n in st.args do s.live n "f.dead" "argument"
    let mut w : Walk := {}
    if st.args.size == 2 then
      match widthOf s st.args[0]!.toUInt32 with
      | some wd => w := walkLin s (st.args.map Nat.toUInt32) wd w
      | none => pure ()
    let (view, el) := viewOf s el w true true
    let s' ← s.doF st
    let el := if st.cls == some "lin" then el else
      { el with issues := el.issues.push (s!"line {st.line}: f step of rule {st.rule} has no class lin (--allow-unchecked); the classes of an elaborated log are a closed list") }
    let src := el.orig.size
    let el := { el with orig := el.orig.push st, atomArgs := el.atomArgs.insert st.id st.args }
    let (i, el) := el.push { kind := OK.f, a := 0, refs := mapHints el st.hints, view, src }
    return (s', setFact el st.id i)
  | .w =>
    let s' ← s.doW st
    -- the w step relates the versions of a and b (their current structure)
    let (memo, el) := deep s el #[st.a.toUInt32, st.b.toUInt32]
    let (ha, fa) := memo.get! st.a.toUInt32
    let (hb, fb) := memo.get! st.b.toUInt32
    let mut dv : Array UInt32 := #[]
    for (e, x) in st.defs do
      dv := (dv.push (memo.getD e.toUInt32 (e.toUInt32, REFL)).1).push (memo.getD x.toUInt32 (x.toUInt32, REFL)).1
    let src := el.orig.size
    let el := { el with orig := el.orig.push st }
    let (i, el) := el.push { kind := OK.w, a := ha, b := hb, view := dv, src }
    return (s', { el with weak := el.weak.push (st.a.toUInt32, st.b.toUInt32, fa, i, fb) })
  | .ack =>
    let s' ← s.doAck st
    let mut refsN : Array Nat := #[st.body] ++ st.arrays
    for (x, v, j) in st.reads do refsN := ((refsN.push x).push v).push j
    refsN := refsN ++ st.lemmas
    let (memo, el) := deep s el ((#[st.a, st.b] ++ refsN).map Nat.toUInt32)
    let (ha, fa) := memo.get! st.a.toUInt32
    let (hb, fb) := memo.get! st.b.toUInt32
    let dv := refsN.map fun n => (memo.getD n.toUInt32 (n.toUInt32, REFL)).1
    let src := el.orig.size
    let el := { el with orig := el.orig.push st }
    let (i, el) := el.push { kind := OK.ack, a := ha, b := hb, view := dv, src }
    return (s', { el with weak := el.weak.push (st.a.toUInt32, st.b.toUInt32, fa, i, fb) })
  | .q =>
    let s ← s.doQ st
    let outs := st.outs.map Nat.toUInt32
    let (memo, el) := deep s el outs
    let mut el := el
    let mut by_ : Array UInt32 := #[]
    let mut hs : Array UInt32 := #[]
    let mut weakOf : Std.HashMap UInt32 (UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := {}
    for w in el.weak do weakOf := weakOf.insert (s.find w.1) w
    for i in [0:st.ins.size] do
      let x := st.ins[i]!.toUInt32
      let y := outs[i]!
      let (hy, fy) := memo.get! y
      -- along the weak edges (a = a', a' -> b', b' = b) to y's class
      let mut cur := x
      let mut fs : Array UInt32 := #[]
      let mut guard := 0
      while s.find cur != s.find y && weakOf.contains (s.find cur) && guard <= el.weak.size do
        let (wa, wb, fa, wi, fb) := weakOf[s.find cur]!
        let (cs, el') := chain s el cur wa
        el := el'
        fs := (((fs ++ cs).push fa).push wi).push fb
        cur := wb
        guard := guard + 1
      let (cs, el') := chain s el cur y
      let (f, el') := mkTrans el' x hy ((fs ++ cs).push fy)
      el := el'
      by_ := by_.push f
      hs := hs.push hy
    let src := el.orig.size
    el := { el with orig := el.orig.push st }
    return (s, (el.push { kind := OK.q, refs := by_, view := hs, src }).2)

/-! ## Trimming -/

/-- The step defining node reference n. -/
@[inline] def defStep (el : El) (n : UInt32) : UInt32 :=
  if n &&& VER != 0 then el.verStep[(n &&& (VER - 1)).toNat]! else el.dStep[n.toNat]!

/-- Marks the steps the q step needs: backwards from q over cited facts,
named nodes and the arguments of the d steps of needed nodes. Every
citation points backwards, so one backward sweep suffices. -/
def trim (s : St) (el : El) : ByteArray := Id.run do
  let n := el.out.size
  let mut need := ByteArray.mk (Array.replicate n 0)
  if n == 0 then return need
  need := need.set! (n - 1) 1
  let mut i := n
  while i > 0 do
    i := i - 1
    if need[i]! == 0 then continue
    let o := el.out[i]!
    let mut deps : Array UInt32 := #[]
    let nodeDep (n : UInt32) : UInt32 := defStep el n
    if o.kind == OK.d then
      for j in [0:arityOf s o.a] do deps := deps.push (nodeDep (dargOf s o.a j))
    else if o.kind == OK.v then
      let k := (o.b &&& (VER - 1)).toNat
      let vb := el.verBeg[k]!
      deps := deps.push (nodeDep o.a)
      for j in [0:arityOf s o.a] do deps := deps.push (nodeDep el.verArgs[(vb + j.toUInt32).toNat]!)
      deps := deps ++ o.refs
    else if o.kind == OK.w || o.kind == OK.ack then
      deps := (deps.push (nodeDep o.a)).push (nodeDep o.b)
      for x in o.view do deps := deps.push (nodeDep x)
    else if o.kind == OK.q then
      let st := el.orig[o.src]!
      for x in st.ins do deps := deps.push (nodeDep x.toUInt32)
      for x in o.view do deps := deps.push (nodeDep x)
      deps := deps ++ o.refs
    else
      if o.kind != OK.f then deps := (deps.push (nodeDep o.a)).push (nodeDep o.b)
      else
        for x in el.orig[o.src]!.args do deps := deps.push (nodeDep x.toUInt32)
      deps := deps ++ o.refs
      let v := o.view
      let mut j := 0
      while j + 2 < v.size do
        deps := ((deps.push (nodeDep v[j]!)).push (nodeDep v[j + 1]!)).push v[j + 2]!
        j := j + 3
    for d in deps do
      if d != REFL && d != NIL then need := need.set! d.toNat 1
  return need

end Elab
end ArenaReplay
