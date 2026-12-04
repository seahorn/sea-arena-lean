-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The trees of the two term files of a claim (arena-check.py `Trees`): the
interned trees of the files' nodes, and what they say about the sorts of
foreign nodes and atoms, so that the d steps of a log get a known sort
(`St.fixSort`, docs/Format.md, "Sorts fixed by the term files").
-/
import Std.Data.HashMap
namespace ArenaReplay

/-- A tree: operator, name (atom text or foreign name), sort, parameters
(numeral value mod 2^w; extract hi, lo) and the
tree ids of the arguments (arena-check.py `tree_key`). -/
structure TKey where
  op : UInt8
  name : String
  sort : UInt32
  p1 : Nat
  p2 : Nat
  args : Array UInt32
  deriving BEq, Hashable, Inhabited

/-- The key of a foreign node or atom without its sort: (operator, name,
argument tree ids). -/
structure SKey where
  op : UInt8
  name : String
  args : Array UInt32
  deriving BEq, Hashable, Inhabited

/-- A function symbol without its result sort: name and argument sorts. -/
structure RKey where
  name : String
  argSorts : Array UInt32
  deriving BEq, Hashable, Inhabited

structure Trees where
  table : Std.HashMap TKey UInt32 := {}
  /-- tree key without sort -> the sorts the files give it. -/
  sorts : Std.HashMap SKey (Array UInt32) := {}
  /-- foreign symbol (name, argument sorts) -> its result sorts in the files. -/
  results : Std.HashMap RKey (Array UInt32) := {}
  deriving Inhabited

def addSort {α : Type} [BEq α] [Hashable α] (m : Std.HashMap α (Array UInt32)) (k : α) (s : UInt32) :
    Std.HashMap α (Array UInt32) :=
  let a := m.getD k #[]
  if a.contains s then m else m.insert k (a.push s)

end ArenaReplay
