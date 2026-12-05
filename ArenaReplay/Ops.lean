-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Operators and sorts of the arena log (arena-check.py `OPS`, `width`,
`known`), as small integer codes for the node columns.
-/
import Std.Data.HashMap
namespace ArenaReplay

/-! Sorts: 0 = bool, w = bv(w) for 0 < w < `sOther`, then other, unknown
(`?`) and not-a-sort. -/
def sBool : UInt32 := 0
def sOther : UInt32 := 0xFFFFFFF0
def sUnk : UInt32 := 0xFFFFFFF1
def sInvalid : UInt32 := 0xFFFFFFF2
/-- Widths at or above this are outside M0's representation. -/
def maxWidth : Nat := 0x7FFFFFFF

@[inline] def isBv (s : UInt32) : Bool := s != 0 && s < sOther
/-- A sort, not the unknown `?`: bool, bv(w) or other (the one sort of every
foreign value; arena-check.py). -/
@[inline] def known (s : UInt32) : Bool := s <= sOther

/-- An atom name as printed in a `hidden:` line: as is, or in double
quotes (with `\"` and `\\`) when it holds a blank, a ':' or a quote. -/
def hiddenName (n : String) : String :=
  if n.any (fun c => c == ' ' || c == ':' || c == '"' || c == '\\' || c.toNat < 0x20) then
    "\"" ++ (n.toList.foldl (fun acc c => if c == '"' || c == '\\' then acc.push '\\' |>.push c else acc.push c) "") ++ "\""
  else n

def sortName (s : UInt32) : String :=
  if s == sBool then "bool" else if isBv s then s!"bv{s}"
  else if s == sOther then "other" else if s == sUnk then "?" else "invalid"

/-- The sort code of a sort string; `none` if the width is too large for M0
(a visible limit, not a rejection of the log). -/
def parseSort (t : String) : Option UInt32 :=
  if t == "bool" then some sBool
  else if t == "other" then some sOther
  else if t == "?" then some sUnk
  else if t.startsWith "bv" then
    let d := (t.drop 2).toString
    if d.isEmpty || !d.all Char.isDigit then some sInvalid
    else
      let w := d.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
      if w == 0 then some sInvalid
      else if w >= maxWidth then none
      else some w.toUInt32
  else some sInvalid

/-! Operators. Shapes as in arena-check.py. -/
inductive Shape where
  | leaf | bool | ite | eq | concat | extract | ext | bv | cmp | opaque
  deriving BEq, Inhabited

namespace Op
def atom : UInt8 := 0
def num : UInt8 := 1
def true_ : UInt8 := 2
def false_ : UInt8 := 3
def not : UInt8 := 4
def and : UInt8 := 5
def or : UInt8 := 6
def xor : UInt8 := 7
def implies : UInt8 := 8
def iff : UInt8 := 9
def ite : UInt8 := 10
def eq : UInt8 := 11
def distinct : UInt8 := 12
def concat : UInt8 := 13
def extract : UInt8 := 14
def zext : UInt8 := 15
def sext : UInt8 := 16
def bvnot : UInt8 := 17
def bvneg : UInt8 := 18
def bvadd : UInt8 := 19
def bvmul : UInt8 := 20
def bvand : UInt8 := 21
def bvor : UInt8 := 22
def bvxor : UInt8 := 23
def bvsub : UInt8 := 24
def bvudiv : UInt8 := 25
def bvsdiv : UInt8 := 26
def bvurem : UInt8 := 27
def bvsrem : UInt8 := 28
def bvsmod : UInt8 := 29
def bvshl : UInt8 := 30
def bvlshr : UInt8 := 31
def bvashr : UInt8 := 32
def bvult : UInt8 := 33
def bvule : UInt8 := 34
def bvugt : UInt8 := 35
def bvuge : UInt8 := 36
def bvslt : UInt8 := 37
def bvsle : UInt8 := 38
def bvsgt : UInt8 := 39
def bvsge : UInt8 := 40
/-- A foreign operator (`"opaque":true`); its name is the parameter. -/
def opaque_ : UInt8 := 41
/-- The column value of an undefined id. -/
def undef : UInt8 := 255
end Op

/-- Name, min arity, max arity (none: variadic), shape; indexed by code. -/
def opTable : Array (String × Nat × Option Nat × Shape) := #[
  ("atom", 0, some 0, .leaf), ("num", 0, some 0, .leaf),
  ("true", 0, some 0, .leaf), ("false", 0, some 0, .leaf),
  ("not", 1, some 1, .bool), ("and", 1, none, .bool), ("or", 1, none, .bool),
  ("xor", 1, none, .bool), ("=>", 2, some 2, .bool), ("iff", 2, some 2, .bool),
  ("ite", 3, some 3, .ite), ("=", 2, some 2, .eq), ("distinct", 2, some 2, .eq),
  ("concat", 1, none, .concat), ("extract", 1, some 1, .extract),
  ("zero_extend", 1, some 1, .ext), ("sign_extend", 1, some 1, .ext),
  ("bvnot", 1, some 1, .bv), ("bvneg", 1, some 1, .bv),
  ("bvadd", 1, none, .bv), ("bvmul", 1, none, .bv), ("bvand", 1, none, .bv),
  ("bvor", 1, none, .bv), ("bvxor", 1, none, .bv),
  ("bvsub", 2, some 2, .bv), ("bvudiv", 2, some 2, .bv), ("bvsdiv", 2, some 2, .bv),
  ("bvurem", 2, some 2, .bv), ("bvsrem", 2, some 2, .bv), ("bvsmod", 2, some 2, .bv),
  ("bvshl", 2, some 2, .bv), ("bvlshr", 2, some 2, .bv), ("bvashr", 2, some 2, .bv),
  ("bvult", 2, some 2, .cmp), ("bvule", 2, some 2, .cmp), ("bvugt", 2, some 2, .cmp),
  ("bvuge", 2, some 2, .cmp), ("bvslt", 2, some 2, .cmp), ("bvsle", 2, some 2, .cmp),
  ("bvsgt", 2, some 2, .cmp), ("bvsge", 2, some 2, .cmp),
  ("opaque", 0, none, .opaque)]

def opCodes : Std.HashMap String UInt8 := Id.run do
  let mut m := {}
  for i in [0:Op.opaque_.toNat] do
    m := m.insert opTable[i]!.1 i.toUInt8
  return m

@[inline] def opName (o : UInt8) : String := (opTable[o.toNat]?.map (·.1)).getD "?"
@[inline] def opShape (o : UInt8) : Shape := (opTable[o.toNat]?.map (·.2.2.2)).getD .opaque

end ArenaReplay
