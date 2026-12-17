-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The checker's state: struct-of-arrays node columns, an edge pool with the
current (patched) arguments and intrusive use lists, and a union-find with a
congruence signature table and per-class use lists (arena-check.py
`Checker`; docs/Format.md, "The checker's state").

Every column is an `Array UInt32` (scalars, unboxed in the array cells) or
a `ByteArray`, indexed by node id, edge slot, class or table slot. The
state is threaded linearly (`St → St`), so every `set!` is in place; no
function keeps a reference to a column across an update of it.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import ArenaReplay.Ops
import ArenaReplay.Step
import ArenaReplay.Trees
namespace ArenaReplay

def NIL : UInt32 := 0xFFFFFFFF

@[inline] def g (a : Array UInt32) (i : UInt32) : UInt32 := a[i.toNat]!

/-- Union-find over node ids, with each class's constant, known sort and
use list. Indexed by node id (a class is named by its root). -/
structure UF where
  parent : Array UInt32 := #[]
  size : Array UInt32 := #[]
  hasConst : ByteArray := .empty
  cval : Array Nat := #[]
  /-- a literal node of the class (num / true / false), when it has a
  constant. -/
  cnode : Array UInt32 := #[]
  /-- the class's known sort, or `sUnk`. -/
  csort : Array UInt32 := #[]
  /-- per class root: a circular list (in `useNode` / `useNext`) of the
  nodes with an argument in the class. -/
  useHead : Array UInt32 := #[]
  useNode : Array UInt32 := #[]
  useNext : Array UInt32 := #[]
  deriving Inhabited

/-- The signature table: open addressing, linear probing; `node` holds
node + 1 (0: empty), `hash` the entry's signature hash. -/
structure Sig where
  node : Array UInt32 := #[]
  hash : Array UInt32 := #[]
  count : Nat := 0
  deriving Inhabited

def Sig.init : Sig := { node := Array.replicate 1024 0, hash := Array.replicate 1024 0 }

/-- The proof forest (`St.proofs`): parent and edge reason per node, and the
node pairs of congruence reasons. -/
structure PF where
  pf : Array UInt32 := #[]
  pr : Array UInt32 := #[]
  rU : Array UInt32 := #[]
  rW : Array UInt32 := #[]
  deriving Inhabited

/-- A w step's weak edge (drop-def): a -> b, the definitions es of the
atoms xs replaced by true. -/
structure WEdge where
  a : UInt32
  b : UInt32
  xs : Array UInt32
  es : Array UInt32
  /-- ack steps: the cell values, hidden on the output side -/
  ys : Array UInt32 := #[]
  deriving Inhabited

structure St where
  -- nodes, by id; `op` is `Op.undef` for an id no d step defined
  op : ByteArray := .empty
  sort : Array UInt32 := #[]
  /-- atom: text id; num: id of the value mod 2^w; extract: hi; extensions:
  target width; foreign operator: name id. -/
  p1 : Array UInt32 := #[]
  /-- extract: lo. -/
  p2 : Array UInt32 := #[]
  argBeg : Array UInt32 := #[]
  arity : Array UInt32 := #[]
  dline : Array UInt32 := #[]
  /-- 0: live, else the line of the node's x step. -/
  killed : Array UInt32 := #[]
  -- the edge pool: one slot per argument of a d step
  darg : Array UInt32 := #[]
  carg : Array UInt32 := #[]
  euser : Array UInt32 := #[]
  enext : Array UInt32 := #[]
  eprev : Array UInt32 := #[]
  /-- head of the node's use list (slots whose current argument it is). -/
  firstUse : Array UInt32 := #[]
  uf : UF := {}
  sig : Sig := Sig.init
  /-- The proof forest (only when `proofs`): per node its parent (NIL: a
  root) and the reason of the edge to it. A reason is an e fact id, or
  `RCONG ||| k` for the congruence of nodes `rU[k]`, `rW[k]`. The edges
  join exactly the two nodes a reason equates; `union` reroots the smaller
  class's tree, so each class's tree holds the path that explains any
  two of its nodes. -/
  proofs : Bool := false
  pfs : PF := {}
  /-- Node store only: d steps are checked and stored, no edges, no
  congruence (the checker of elaborated logs). -/
  noClosure : Bool := false
  /-- Every d step needs a known sort: `?` is `d.sort` for every operator
  (the checker of elaborated logs, docs/Format.md, section 3, "Sorts"). -/
  strictSort : Bool := false
  /-- the layer arrays (version 2): array sorts and select, store,
  const-array are read; without it they are refused. -/
  arrays : Bool := false
  /-- the layer ptr-erasure: e steps of class `ptr(<c>)` (class c on the
  sides; the verifier reads pointer operators by their erasure) -/
  ptr : Bool := false
  /-- The term files' trees (the terms binding): they fix the sort of each
  foreign node and atom (`fixSort`); `tid` is each node's tree id in them
  (NIL: not a tree of the files). -/
  trees : Option Trees := none
  tid : Array UInt32 := #[]
  -- the cycle check's visited marks
  mark : Array UInt32 := #[]
  epoch : UInt32 := 0
  -- interned leaves and names
  atomIds : Std.HashMap String UInt32 := {}
  atomText : Array String := #[]
  nameIds : Std.HashMap String UInt32 := {}
  names : Array String := #[]
  numIds : Std.HashMap Nat UInt32 := {}
  numVal : Array Nat := #[]
  -- facts (e and f ids): the line that stated it, 0 if none
  factLine : Array UInt32 := #[]
  -- eval memo (arena-check.py value_memo)
  memo : Std.HashMap UInt32 Nat := {}
  -- counters and claim
  nD : Nat := 0
  nE : Nat := 0
  nF : Nat := 0
  nX : Nat := 0
  nMerges : Nat := 0
  nPatches : Nat := 0
  nRid : Nat := 0
  byClass : Std.HashMap String Nat := {}
  skipped : Std.HashMap String Nat := {}
  unchecked : Std.HashMap String Nat := {}
  premises : Std.HashSet String := {}
  allow : Std.HashSet String := {}
  query : Option Step := none
  /-- the w steps' weak edges, in log order -/
  weak : Array WEdge := #[]
  /-- at q with drops: the hidden atoms (text id, sort), sorted -/
  hidden : Option (Array (UInt32 × UInt32)) := none
  /-- at q with ack steps: the output-side hidden atoms (the cell values) -/
  hiddenOut : Option (Array (UInt32 × UInt32)) := none
  /-- ack steps: steps, cells, pairs of cells, lemmas -/
  ackStats : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
  -- the step being checked, for error messages
  curLine : Nat := 0
  curName : String := ""
  curSrc : String := ""
  deriving Inhabited

/-! ## Union-find -/

/-- The class root of `a` (a read, no compression). Union by size keeps
paths at most log2(n) long. -/
partial def findIn (parent : Array UInt32) (a : UInt32) : UInt32 :=
  let p := g parent a
  if p == a then a else findIn parent p

/-- Points every node on a's path at its root r. -/
partial def compress (parent : Array UInt32) (a r : UInt32) : Array UInt32 :=
  if a == r then parent
  else
    let p := g parent a
    if p == r then parent else compress (parent.set! a.toNat r) p r

namespace St

@[inline] def defined (s : St) (n : Nat) : Bool := n < s.op.size && s.op[n]! != Op.undef

@[inline] def find (s : St) (a : UInt32) : UInt32 := findIn s.uf.parent a

def fail (s : St) (kind msg : String) : Rej :=
  { kind, msg := s!"{if s.curSrc.isEmpty then "" else s.curSrc ++ ":"}line {s.curLine} {s.curName}: {msg}" }

/-! ## Signatures (operator part, argument classes) -/

@[inline] def sigOp (o : UInt8) : UInt8 := if o == Op.iff then Op.eq else o

/-- The sort is part of the signature of atoms, numerals, foreign
operators (a foreign symbol is its name, argument sorts and result sort;
arena-check.py `head`) and const-array (its index width is in its sort
only). -/
@[inline] def sortInSig (o : UInt8) : Bool :=
  o == Op.atom || o == Op.num || o == Op.opaque_ || o == Op.constArray

@[inline] def mix (h x : UInt64) : UInt64 :=
  let h := (h ^^^ x) * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

partial def hashArgs (darg parent : Array UInt32) (e stop : UInt32) (h : UInt64) : UInt64 :=
  if e >= stop then h else hashArgs darg parent (e + 1) stop (mix h (findIn parent (g darg e)).toUInt64)

/-- The hash of n's signature under the classes of `parent`. -/
def sigHashOf (s : St) (parent : Array UInt32) (n : UInt32) : UInt32 :=
  let i := n.toNat
  let o := s.op[i]!
  let h : UInt64 := mix 0x12345 (sigOp o).toUInt64
  let h := mix h (s.p1[i]!).toUInt64
  let h := mix h (s.p2[i]!).toUInt64
  let h := if sortInSig o then mix h (s.sort[i]!).toUInt64 else h
  let b := s.argBeg[i]!
  let k := s.arity[i]!
  let h := hashArgs s.darg parent b (b + k) (mix h k.toUInt64)
  (h ^^^ (h >>> 32)).toUInt32

partial def argsEq (darg parent : Array UInt32) (eu ev stop : UInt32) : Bool :=
  if eu >= stop then true
  else if findIn parent (g darg eu) != findIn parent (g darg ev) then false
  else argsEq darg parent (eu + 1) (ev + 1) stop

/-- u and v have one signature under the classes of `parent`. -/
def sigEq (s : St) (parent : Array UInt32) (u v : UInt32) : Bool :=
  let i := u.toNat
  let j := v.toNat
  let o := s.op[i]!
  let k := s.arity[i]!
  sigOp o == sigOp s.op[j]! && s.p1[i]! == s.p1[j]! && s.p2[i]! == s.p2[j]! &&
  (!sortInSig o || s.sort[i]! == s.sort[j]!) && k == s.arity[j]! &&
  argsEq s.darg parent s.argBeg[i]! s.argBeg[j]! (s.argBeg[i]! + k)

end St

namespace Sig

/-- The node of u's signature in the table, if any. -/
partial def lookup (t : Sig) (s : St) (parent : Array UInt32) (h u : UInt32) : Option UInt32 :=
  let mask := t.node.size - 1
  let rec go (j : Nat) : Option UInt32 :=
    let e := t.node[j]!
    if e == 0 then none
    else if t.hash[j]! == h && s.sigEq parent u (e - 1) then some (e - 1)
    else go ((j + 1) &&& mask)
  go (h.toNat &&& mask)

partial def rawInsert (t : Sig) (h n : UInt32) : Sig :=
  let mask := t.node.size - 1
  let rec go (j : Nat) (t : Sig) : Sig :=
    if t.node[j]! == 0 then { t with node := t.node.set! j (n + 1), hash := t.hash.set! j h }
    else go ((j + 1) &&& mask) t
  go (h.toNat &&& mask) t

def grow (t : Sig) : Sig := Id.run do
  let cap := t.node.size * 2
  let mut u : Sig := { node := Array.replicate cap 0, hash := Array.replicate cap 0, count := t.count }
  for j in [0:t.node.size] do
    let e := t.node[j]!
    if e != 0 then u := u.rawInsert t.hash[j]! (e - 1)
  return u

def insert (t : Sig) (h n : UInt32) : Sig :=
  let t := if (t.count + 1) * 2 > t.node.size then t.grow else t
  let t := t.rawInsert h n
  { t with count := t.count + 1 }

/-- Backward-shift deletion: slot j is free; move up the first later entry
of the cluster whose probe path covers j, and repeat from its slot. -/
partial def shift (t : Sig) (j k : Nat) : Sig :=
  let mask := t.node.size - 1
  let k := (k + 1) &&& mask
  let e := t.node[k]!
  if e == 0 then { t with node := t.node.set! j 0, hash := t.hash.set! j 0 }
  else
    let home := t.hash[k]!.toNat &&& mask
    if ((k + mask + 1 - home) &&& mask) >= ((k + mask + 1 - j) &&& mask) then
      let hk := t.hash[k]!
      shift { t with node := t.node.set! j e, hash := t.hash.set! j hk } k k
    else shift t j k

/-- Removes node n (stored under hash h) if it is in the table. -/
partial def erase (t : Sig) (h n : UInt32) : Sig :=
  let mask := t.node.size - 1
  let rec go (j : Nat) : Option Nat :=
    let e := t.node[j]!
    if e == 0 then none
    else if e == n + 1 then some j
    else go ((j + 1) &&& mask)
  match go (h.toNat &&& mask) with
  | none => t
  | some j => { t.shift j j with count := t.count - 1 }

end Sig

namespace UF

def useAdd (u : UF) (c n : UInt32) : UF :=
  let k := u.useNode.size.toUInt32
  let hd := g u.useHead c
  if hd == NIL then
    { u with useNode := u.useNode.push n, useNext := u.useNext.push k,
             useHead := u.useHead.set! c.toNat k }
  else
    let nx := g u.useNext hd
    { u with useNode := u.useNode.push n, useNext := (u.useNext.push nx).set! hd.toNat k }

/-- The nodes of class c's use list. -/
def usesOf (u : UF) (c : UInt32) : Array UInt32 := Id.run do
  let hd := g u.useHead c
  if hd == NIL then return #[]
  let mut out := #[]
  let mut k := hd
  repeat
    out := out.push (g u.useNode k)
    k := g u.useNext k
    if k == hd then break
  return out

/-- Moves ra's use list into rb's (splice of two circular lists). -/
def splice (u : UF) (ra rb : UInt32) : UF :=
  let ha := g u.useHead ra
  if ha == NIL then u
  else
    let hb := g u.useHead rb
    let u := { u with useHead := u.useHead.set! ra.toNat NIL }
    if hb == NIL then { u with useHead := u.useHead.set! rb.toNat ha }
    else
      let na := g u.useNext ha
      let nb := g u.useNext hb
      { u with useNext := (u.useNext.set! ha.toNat nb).set! hb.toNat na }

end UF

/-- The reason tag of a congruence edge (low bits: its index). -/
def RCONG : UInt32 := 0x80000000

/-- Makes x the root of its proof tree: reverses the edges on the path
from x to the old root. -/
partial def reroot (pf pr : Array UInt32) (x prev prevR : UInt32) : Array UInt32 × Array UInt32 :=
  if x == NIL then (pf, pr)
  else
    let nx := g pf x
    let nr := g pr x
    reroot (pf.set! x.toNat prev) (pr.set! x.toNat prevR) nx x nr

/-- Links x to y with reason r (RCONG: the congruence of x and y, a new
reason), after rerooting x's tree at x. -/
def PF.link (p : PF) (x y r : UInt32) : PF :=
  -- destructure first: projections of a live p would share its arrays
  match p with
  | { pf, pr, rU, rW } =>
    let (r, rU, rW) :=
      if r == RCONG then (RCONG ||| rU.size.toUInt32, rU.push x, rW.push y) else (r, rU, rW)
    let (pf, pr) := reroot pf pr x NIL 0
    { pf := pf.set! x.toNat y, pr := pr.set! x.toNat r, rU, rW }

namespace St

/-! ## Union with congruence closure (arena-check.py `union`) -/

/-- The union-find and the signature table are taken out of `s` for the
loop, so that their updates are in place and `s` is read only. -/
def union (s : St) (a0 b0 : UInt32) (r0 : UInt32) : Except Rej St := do
  let mut uf := s.uf
  let mut sig := s.sig
  -- the proof-forest links, applied after the loop (a forest kept in the
  -- loop state was shared by the loop's closures and copied per union)
  let mut links : Array (UInt32 × UInt32 × UInt32) := #[]
  let s := { s with uf := {}, sig := {} }
  let mut pending : Array (UInt32 × UInt32 × UInt32) := #[(a0, b0, r0)]
  while h : pending.size > 0 do
    let (a, b, r) := pending[pending.size - 1]
    pending := pending.pop
    let ra := findIn uf.parent a
    let rb := findIn uf.parent b
    uf := { uf with parent := compress (compress uf.parent a ra) b rb }
    if ra == rb then continue
    let swap := g uf.size ra > g uf.size rb
    let (ra, rb) := if swap then (rb, ra) else (ra, rb)
    -- the proof-forest link of the node of the smaller class to the other
    -- (a plain assignment: an `if` here made the loop state shared)
    links := links.push (if swap then (b, a, r) else (a, b, r))
    let moved := uf.usesOf ra
    for u in moved do
      sig := sig.erase (s.sigHashOf uf.parent u) u
    let ia := ra.toNat
    let ib := rb.toNat
    let ka := uf.hasConst[ia]! != 0
    let kb := uf.hasConst[ib]! != 0
    if ka && kb && uf.cval[ia]! != uf.cval[ib]! then
      throw { kind := "internal",
              msg := s!"two distinct constants were proved equal ({uf.cval[ia]!}, {uf.cval[ib]!}): a rule class is unsound" }
    let sa := uf.csort[ia]!
    let sb := uf.csort[ib]!
    if sa != sUnk && sb != sUnk && sa != sb then
      throw (s.fail "e.sort"
        s!"nodes {a} ({sortName sa}) and {b} ({sortName sb}) are equal by the log but of different sorts")
    let sz := g uf.size rb + g uf.size ra
    uf := { uf with parent := uf.parent.set! ia rb, size := uf.size.set! ib sz }
    if !kb && ka then
      let c := uf.cval[ia]!
      let cn := uf.cnode[ia]!
      uf := { uf with hasConst := uf.hasConst.set! ib 1, cval := uf.cval.set! ib c,
                      cnode := uf.cnode.set! ib cn }
    if sb == sUnk then uf := { uf with csort := uf.csort.set! ib sa }
    for u in moved do
      let h := s.sigHashOf uf.parent u
      match sig.lookup s uf.parent h u with
      | none => sig := sig.insert h u
      | some m =>
        if findIn uf.parent m != findIn uf.parent u then pending := pending.push (u, m, RCONG)
    uf := uf.splice ra rb
  if !s.proofs then return { s with uf, sig }
  let pfs := s.pfs
  let s := { s with pfs := {} }
  return { s with uf, sig, pfs := links.foldl (fun p (x, y, r) => p.link x y r) pfs }

/-! ## Current structure: edge use lists and patches -/

def edgeAdd (s : St) (e t : UInt32) : St :=
  let hd := g s.firstUse t
  let s := { s with enext := s.enext.set! e.toNat hd, eprev := s.eprev.set! e.toNat NIL,
                    firstUse := s.firstUse.set! t.toNat e }
  if hd != NIL then { s with eprev := s.eprev.set! hd.toNat e } else s

def edgeRemove (s : St) (e : UInt32) : St :=
  let t := g s.carg e
  let p := g s.eprev e
  let nx := g s.enext e
  let s := if p != NIL then { s with enext := s.enext.set! p.toNat nx }
           else { s with firstUse := s.firstUse.set! t.toNat nx }
  if nx != NIL then { s with eprev := s.eprev.set! nx.toNat p } else s

/-- Sets the current argument of every slot of the list from e to b;
returns the slots and the list's last slot. -/
partial def retarget (carg enext : Array UInt32) (e b tail : UInt32) (cnt : Nat) :
    Array UInt32 × UInt32 × Nat :=
  if e == NIL then (carg, tail, cnt)
  else retarget (carg.set! e.toNat b) enext (g enext e) b e (cnt + 1)

/-- Every current use of a becomes a use of b (a = b is proved). -/
def patch (s : St) (a b : UInt32) : St :=
  let hd := g s.firstUse a
  if hd == NIL then s
  else
    let carg := s.carg
    let s := { s with carg := #[] }
    let (carg, tail, cnt) := retarget carg s.enext hd b hd 0
    let hb := g s.firstUse b
    let s := { s with carg, enext := s.enext.set! tail.toNat hb,
                      firstUse := (s.firstUse.set! b.toNat hd).set! a.toNat NIL,
                      nPatches := s.nPatches + cnt }
    if hb != NIL then { s with eprev := s.eprev.set! hb.toNat tail } else s

/-- A depth-first walk of the current structure from the stack, marking
nodes with `ep`; true when it meets dst. -/
partial def walk (s : St) (dst ep : UInt32) (stack mark : Array UInt32) : Bool × Array UInt32 :=
  if stack.isEmpty then (false, mark)
  else
    let n := stack.back!
    let stack := stack.pop
    if n == dst then (true, mark)
    else if g mark n == ep then walk s dst ep stack mark
    else
      let mark := mark.set! n.toNat ep
      let b := g s.argBeg n
      let stack := pushArgs s.carg b (b + g s.arity n) stack
      walk s dst ep stack mark
where
  pushArgs (carg : Array UInt32) (e stop : UInt32) (stack : Array UInt32) : Array UInt32 :=
    if e >= stop then stack else pushArgs carg (e + 1) stop (stack.push (g carg e))

/-- dst is src or reachable from src through the current arguments. -/
def reaches (s : St) (src dst : UInt32) : Bool × St :=
  let mark := s.mark
  let s := { s with mark := #[] }
  let (mark, ep) := if s.epoch == NIL - 1 then (Array.replicate mark.size 0, 1) else (mark, s.epoch + 1)
  let (r, mark) := walk s dst ep #[src] mark
  (r, { s with mark, epoch := ep })

end St
end ArenaReplay
