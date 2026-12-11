-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Log steps, independent of the log's file format. A reader (`JsonLog`, later
the term format, docs/Format.md) yields `Step`s to the checker.
-/
namespace ArenaReplay

inductive Kind where
  | d | e | x | f | q | w
  deriving Inhabited, BEq, Repr

def Kind.name : Kind → String
  | .d => "d" | .e => "e" | .x => "x" | .f => "f" | .q => "q" | .w => "w"

/-- One step. Fields not used by a kind keep their defaults.

d: id, op, opaque, sort, text (atom), val (num), hi lo (extract), args
e: id (fact), a, b, rule, hints, cls, rid
x: id, into
f: id (fact), atom, args, ints, rule, hints, cls, rid
q: ins, outs, premNodes
w: a, b, defs (the definitions E_j and their atoms x_j)
Every step of e / f / q also has premises: "assume:name[n, ..]" keys. -/
structure Step where
  kind : Kind
  line : Nat
  id : Nat := 0
  op : String := ""
  isOpaque : Bool := false
  sort : String := ""
  text : String := ""
  val : Int := 0
  hi : Nat := 0
  lo : Nat := 0
  args : Array Nat := #[]
  a : Nat := 0
  b : Nat := 0
  rule : String := ""
  hints : Array Nat := #[]
  cls : Option String := none
  rid : Option Nat := none
  into : Option Nat := none
  ins : Array Nat := #[]
  outs : Array Nat := #[]
  atom : String := ""
  ints : Array Int := #[]
  /-- e: the advice tape (pick indices, the AC witness). -/
  adv : Array Int := #[]
  premises : Array String := #[]
  /-- q: the nodes of its premises. -/
  premNodes : Array Nat := #[]
  /-- w: the definitions (E, x): E defines the atom x. -/
  defs : Array (Nat × Nat) := #[]
  /-- A node line of a term file of a log with the layer ptr-erasure: a
  foreign operator named as a pointer operator means its erasure
  (`Sem.ptrConv`). -/
  ptrLayer : Bool := false
  /-- The term file a d step comes from ("" for the log). -/
  src : String := ""
  deriving Inhabited

/-- A rejection: a stable kind tag (as arena-check.py's) and the message. -/
structure Rej where
  kind : String
  msg : String
  deriving Inhabited

end ArenaReplay
