-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Division in the semantics (`Sem.bvOp`) is SMT-LIB 2.7's: Lean's
`BitVec.smtUDiv`, `umod`, `smtSDiv`, `srem` and `smod` equal the theory's
definitions (FixedSizeBitVectors: bvudiv, bvurem over the naturals; the
signed ones as the let-abbreviations of QF_BV), written below as they
read there, with `extract` for the sign bit and `ite` chains.
-/
import ArenaReplay.Sem.Denote
set_option autoImplicit false
namespace ArenaReplay.V.SmtLib

/-- `[[bvudiv]](s, t)`: all ones if t is 0, else the natural quotient. -/
def bvudiv {m : Nat} (s t : BitVec m) : BitVec m :=
  if t.toNat = 0 then BitVec.allOnes m else BitVec.ofNat m (s.toNat / t.toNat)

/-- `[[bvurem]](s, t)`: s if t is 0, else the natural remainder. -/
def bvurem {m : Nat} (s t : BitVec m) : BitVec m :=
  if t.toNat = 0 then s else BitVec.ofNat m (s.toNat % t.toNat)

/-- `((_ extract m-1 m-1) s)`, the sign bit as a bit-vector of width 1. -/
def msb {m : Nat} (s : BitVec m) : BitVec 1 := s.extractLsb' (m - 1) 1

/-- bvsdiv, as the theory abbreviates it. -/
def bvsdiv {m : Nat} (s t : BitVec m) : BitVec m :=
  if msb s = 0#1 ∧ msb t = 0#1 then bvudiv s t
  else if msb s = 1#1 ∧ msb t = 0#1 then -(bvudiv (-s) t)
  else if msb s = 0#1 ∧ msb t = 1#1 then -(bvudiv s (-t))
  else bvudiv (-s) (-t)

/-- bvsrem, as the theory abbreviates it. -/
def bvsrem {m : Nat} (s t : BitVec m) : BitVec m :=
  if msb s = 0#1 ∧ msb t = 0#1 then bvurem s t
  else if msb s = 1#1 ∧ msb t = 0#1 then -(bvurem (-s) t)
  else if msb s = 0#1 ∧ msb t = 1#1 then bvurem s (-t)
  else -(bvurem (-s) (-t))

/-- bvsmod, as the theory abbreviates it. -/
def bvsmod {m : Nat} (s t : BitVec m) : BitVec m :=
  let abs_s := if msb s = 0#1 then s else -s
  let abs_t := if msb t = 0#1 then t else -t
  let u := bvurem abs_s abs_t
  if u = 0#m then u
  else if msb s = 0#1 ∧ msb t = 0#1 then u
  else if msb s = 1#1 ∧ msb t = 0#1 then -u + t
  else if msb s = 0#1 ∧ msb t = 1#1 then u + t
  else -u

theorem msb_eq {m : Nat} (s : BitVec m) : msb s = if s.msb then 1#1 else 0#1 := by
  unfold msb
  ext i hi
  have : i = 0 := by omega
  subst this
  cases h : s.msb <;> simp_all [BitVec.msb_eq_getLsbD_last, BitVec.getElem_extractLsb']

theorem smtUDiv_eq {m : Nat} (s t : BitVec m) : s.smtUDiv t = bvudiv s t := by
  unfold BitVec.smtUDiv bvudiv
  by_cases h : t = 0
  · subst h; simp
  · have : t.toNat ≠ 0 := by
      intro h'; apply h; exact BitVec.eq_of_toNat_eq (by simp [h'])
    simp only [h, ite_false, this]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) s.isLt)]

theorem mod_eq {m : Nat} (s t : BitVec m) : s % t = bvurem s t := by
  unfold bvurem
  apply BitVec.eq_of_toNat_eq
  by_cases h : t.toNat = 0
  · simp [h, BitVec.toNat_umod]
  · simp only [h, ite_false, BitVec.toNat_umod, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) s.isLt)]

theorem umod_eq {m : Nat} (s t : BitVec m) : s.umod t = bvurem s t := mod_eq s t

theorem smtSDiv_eq {m : Nat} (s t : BitVec m) : s.smtSDiv t = bvsdiv s t := by
  unfold BitVec.smtSDiv bvsdiv
  rw [msb_eq s, msb_eq t]
  cases s.msb <;> cases t.msb <;> simp [smtUDiv_eq] <;> rfl

theorem srem_eq {m : Nat} (s t : BitVec m) : s.srem t = bvsrem s t := by
  unfold BitVec.srem bvsrem
  rw [msb_eq s, msb_eq t]
  cases s.msb <;> cases t.msb <;> simp [mod_eq]

theorem smod_eq {m : Nat} (s t : BitVec m) : s.smod t = bvsmod s t := by
  unfold BitVec.smod bvsmod
  rw [msb_eq s, msb_eq t]
  cases s.msb <;> cases t.msb <;> simp [mod_eq]
  · split
    · rfl
    · rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
  · intro h; rw [h]; simp

open Sem in
/-- The semantics' division operators (`Sem.bvOp`) on two arguments are
SMT-LIB 2.7's. -/
theorem bvOp_div {U : Type} [Inhabited U] [DecidableEq U] (w : Nat) (a b : Arg U) :
    bvOp .bvudiv w [a, b] = bvudiv (a.bv w) (b.bv w) ∧ bvOp .bvurem w [a, b] = bvurem (a.bv w) (b.bv w) ∧
    bvOp .bvsdiv w [a, b] = bvsdiv (a.bv w) (b.bv w) ∧ bvOp .bvsrem w [a, b] = bvsrem (a.bv w) (b.bv w) ∧
    bvOp .bvsmod w [a, b] = bvsmod (a.bv w) (b.bv w) := by
  simp only [bvOp, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact ⟨smtUDiv_eq _ _, umod_eq _ _, smtSDiv_eq _ _, srem_eq _ _, smod_eq _ _⟩

end ArenaReplay.V.SmtLib
