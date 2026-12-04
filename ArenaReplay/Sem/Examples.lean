-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Checks of the semantics on small terms (docs/Semantics.md, "Pinned
cases"): division by zero, extract, concat order, signed operations at
width 1, n-ary folds, the conversion from a term file. Each is decided by
evaluation (`decide` / `rfl`), so a change of meaning breaks the build.
-/
import ArenaReplay.Sem.Denote
import ArenaReplay.Sem.OfFile
import ArenaReplay.Terms
namespace ArenaReplay.Sem.Examples
open ArenaReplay.Sem

/-- An interpretation with U = Nat, every atom the default of its sort
except `x : bv8` = 0xA5 and `p : bool` = true, every function the default. -/
def I0 : Interp where
  U := Nat
  elem := 0
  deq := inferInstance
  atom n s := match n, s with
    | "x", .bv 8 => (0xA5 : BitVec 8)
    | "p", .bool => true
    | _, s => @default _ (@Srt.instInhabitedVal Nat ⟨0⟩ s)
  fn _ r _ := @default _ (@Srt.instInhabitedVal Nat ⟨0⟩ r)

def num (w v : Nat) : Term := .node (.num v) (.bv w) []
def bv (o : Op) (w : Nat) (as : List Term) : Term := .node o (.bv w) as
def bo (o : Op) (as : List Term) : Term := .node o .bool as

/-- The value of a bit-vector term of width w under I0, as a natural. -/
def valBv (w : Nat) (t : Term) : Nat := (Arg.bv w (⟨t.srt, denote I0 t⟩ : Arg I0.U)).toNat
def valB (t : Term) : Bool := holds I0 t

-- division by zero (SMT-LIB 2.7): x / 0 = all ones, x rem 0 = x
example : valBv 8 (bv .bvudiv 8 [num 8 7, num 8 0]) = 255 := by decide
example : valBv 8 (bv .bvurem 8 [num 8 7, num 8 0]) = 7 := by decide
-- signed: x sdiv 0 = -1 for x >= 0, 1 for x < 0; srem x 0 = x; smod x 0 = x
example : valBv 8 (bv .bvsdiv 8 [num 8 7, num 8 0]) = 255 := by decide
example : valBv 8 (bv .bvsdiv 8 [num 8 0xF9, num 8 0]) = 1 := by decide
example : valBv 8 (bv .bvsrem 8 [num 8 0xF9, num 8 0]) = 0xF9 := by decide
example : valBv 8 (bv .bvsmod 8 [num 8 0xF9, num 8 0]) = 0xF9 := by decide
-- signed division and remainders: -7 / 2 = -3, -7 srem 2 = -1, -7 smod 2 = 1
example : valBv 8 (bv .bvsdiv 8 [num 8 0xF9, num 8 2]) = 0xFD := by decide
example : valBv 8 (bv .bvsrem 8 [num 8 0xF9, num 8 2]) = 0xFF := by decide
example : valBv 8 (bv .bvsmod 8 [num 8 0xF9, num 8 2]) = 1 := by decide
-- 7 smod -2 = -1, 7 srem -2 = 1
example : valBv 8 (bv .bvsmod 8 [num 8 7, num 8 0xFE]) = 0xFF := by decide
example : valBv 8 (bv .bvsrem 8 [num 8 7, num 8 0xFE]) = 1 := by decide

-- width 1: the one bit is the sign; 1 is -1
example : valB (bo .bvslt [num 1 1, num 1 0]) = true := by decide
example : valB (bo .bvsgt [num 1 0, num 1 1]) = true := by decide
example : valB (bo .bvult [num 1 1, num 1 0]) = false := by decide
-- -1 sdiv -1 = 1, which is -1 at width 1; -1 sdiv 0 = 1; 0 sdiv 0 = all ones = 1
example : valBv 1 (bv .bvsdiv 1 [num 1 1, num 1 1]) = 1 := by decide
example : valBv 1 (bv .bvsdiv 1 [num 1 1, num 1 0]) = 1 := by decide
example : valBv 1 (bv .bvsdiv 1 [num 1 0, num 1 0]) = 1 := by decide
example : valBv 1 (bv .bvsrem 1 [num 1 1, num 1 1]) = 0 := by decide
example : valBv 1 (bv .bvsmod 1 [num 1 1, num 1 0]) = 1 := by decide
example : valBv 1 (bv .bvashr 1 [num 1 1, num 1 1]) = 1 := by decide

-- extract: bits hi down to lo; of 0xA5 = 1010 0101, bits 7..4 = 1010
example : valBv 4 (bv (.extract 7 4) 4 [.node (.atom "x") (.bv 8) []]) = 0xA := by decide
example : valBv 3 (bv (.extract 2 0) 3 [num 8 0xA5]) = 5 := by decide
-- concat: the first argument most significant; three arguments fold left
example : valBv 8 (bv .concat 8 [num 4 0xA, num 4 0x5]) = 0xA5 := by decide
example : valBv 6 (bv .concat 6 [num 1 1, num 2 0, num 3 3]) = 0b100011 := by decide
-- extensions to the node's width
example : valBv 8 (bv .sign_extend 8 [num 4 0x9]) = 0xF9 := by decide
example : valBv 8 (bv .zero_extend 8 [num 4 0x9]) = 0x09 := by decide
-- shifts by w or more
example : valBv 8 (bv .bvshl 8 [num 8 1, num 8 8]) = 0 := by decide
example : valBv 8 (bv .bvashr 8 [num 8 0x80, num 8 200]) = 0xFF := by decide
example : valBv 8 (bv .bvlshr 8 [num 8 0x80, num 8 7]) = 1 := by decide
-- n-ary: one argument is itself; bvsub is binary; xor is parity
example : valBv 8 (bv .bvadd 8 [num 8 9]) = 9 := by decide
example : valBv 8 (bv .bvadd 8 [num 8 200, num 8 100, num 8 1]) = 45 := by decide
example : valB (bo .xor [bo .true_ [], bo .true_ [], bo .true_ []]) = true := by decide
example : valB (bo .xor [bo .true_ [], bo .true_ []]) = false := by decide
-- = and distinct over bit-vectors; ite
example : valB (bo .eq [num 8 0xA5, .node (.atom "x") (.bv 8) []]) = true := by decide
example : valB (bo .distinct [num 8 1, num 8 1]) = false := by decide
example : valBv 8 (.node .ite (.bv 8) [.node (.atom "p") .bool [], num 8 1, num 8 2]) = 1 := by decide

-- typing: the sort rules
example : (bv (.extract 7 4) 4 [num 8 0]).wf = true := by decide
example : (bv (.extract 7 4) 5 [num 8 0]).wf = false := by decide
example : (bv .concat 8 [num 4 0, num 3 0]).wf = false := by decide
example : (bo .eq [num 8 0, num 4 0]).wf = false := by decide
example : (num 8 256).wf = false := by decide

-- the conversion of a term file (docs/Format.md, the example of section 1, in part):
-- the roots' trees, ids and sharing gone
def file1 : String := "sea-terms 1\n1 atom bv8 \"x\"\n10 num bv8 255\n11 num bv8 1\n" ++
  "12 bvadd bv8 1 10 11\n13 = bool 12 1\nassert 13\n"

def conv (s : String) : Except String TermFile := do
  let (steps, roots) ← (Terms.read s.toUTF8 "f").mapError (·.msg)
  ofFile steps roots

def x8 : Term := .node (.atom "x") (.bv 8) []
example : (match conv file1 with
    | .ok [t] => (t.wf, holds I0 t, t.args.length)
    | _ => (false, false, 0)) = (true, true, 2) := by native_decide

end ArenaReplay.Sem.Examples
