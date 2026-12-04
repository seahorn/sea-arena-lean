-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The arithmetic of the `eval` class: SMT-LIB semantics over naturals below
2^w, Booleans as 0 / 1 (arena-check.py `eval_op`).
-/
import ArenaReplay.Ops
namespace ArenaReplay

@[inline] def truth (b : Bool) : Nat := if b then 1 else 0

/-- The value of `op` over `vals`. `w`: the result width (0 for bool),
`ws`: the argument widths (0 for bool arguments), `lo`: an extract's low
bit. `none` if the operator has no evaluation here. -/
def evalOp (op : UInt8) (w : Nat) (vals ws : Array Nat) (lo : Nat) : Option Nat :=
  let pw := 2 ^ w
  let m := if w == 0 then 0 else pw - 1
  let v0 := vals[0]!
  if op == Op.not then some (truth (v0 == 0))
  else if op == Op.and then some (truth (vals.all (· != 0)))
  else if op == Op.or then some (truth (vals.any (· != 0)))
  else if op == Op.xor then some (truth ((vals.filter (· != 0)).size % 2 == 1))
  else if op == Op.implies then some (truth (v0 == 0 || vals[1]! != 0))
  else if op == Op.iff || op == Op.eq then some (truth (v0 == vals[1]!))
  else if op == Op.distinct then some (truth (v0 != vals[1]!))
  else if op == Op.bvnot then some ((m ^^^ v0) &&& m)
  else if op == Op.bvneg then some ((pw - v0 % pw) % pw)
  else if op == Op.bvadd then some (vals.foldl (· + ·) 0 % pw)
  else if op == Op.bvmul then some (vals.foldl (fun r v => (r * v) &&& m) 1)
  else if op == Op.bvand then some (vals.foldl (· &&& ·) m)
  else if op == Op.bvor then some (vals.foldl (· ||| ·) 0)
  else if op == Op.bvxor then some (vals.foldl (· ^^^ ·) 0)
  else if op == Op.concat then
    some ((vals.zip ws).foldl (fun r (v, vw) => (r <<< vw) ||| v) 0)
  else if op == Op.extract then some ((v0 >>> lo) &&& m)
  else if op == Op.zext then some v0
  else if op == Op.sext then
    let aw := ws[0]!
    some (if v0 >>> (aw - 1) != 0 then v0 ||| (m ^^^ (2 ^ aw - 1)) else v0)
  else if op >= Op.bvult && op <= Op.bvsge then
    let aw := ws[0]!
    let sgn (x : Nat) : Int := if x >>> (aw - 1) != 0 then (x : Int) - 2 ^ aw else x
    let signed := op >= Op.bvslt
    let a : Int := if signed then sgn v0 else v0
    let b : Int := if signed then sgn vals[1]! else vals[1]!
    let k := (op - Op.bvult) % 4
    some (truth (if k == 0 then a < b else if k == 1 then a <= b else if k == 2 then a > b else a >= b))
  else
    let a := v0
    let b := vals[vals.size - 1]!
    let neg (x : Nat) : Nat := (pw - x % pw) % pw
    let msb (x : Nat) : Bool := x >>> (w - 1) != 0
    let udiv (x y : Nat) : Nat := if y == 0 then m else x / y
    let urem (x y : Nat) : Nat := if y == 0 then x else x % y
    if op == Op.bvsub then some ((a + pw - b % pw) % pw)
    else if op == Op.bvudiv then some (udiv a b)
    else if op == Op.bvurem then some (urem a b)
    else if op == Op.bvsdiv then
      some (match msb a, msb b with
        | false, false => udiv a b
        | true, false => neg (udiv (neg a) b)
        | false, true => neg (udiv a (neg b))
        | true, true => udiv (neg a) (neg b))
    else if op == Op.bvsrem then
      some (match msb a, msb b with
        | false, false => urem a b
        | true, false => neg (urem (neg a) b)
        | false, true => urem a (neg b)
        | true, true => neg (urem (neg a) (neg b)))
    else if op == Op.bvsmod then
      let sa := msb a
      let sb := msb b
      let u := urem (if sa then neg a else a) (if sb then neg b else b)
      some (if u == 0 || (!sa && !sb) then u
        else if sa && !sb then (neg u + b) % pw
        else if !sa && sb then (u + b) % pw
        else neg u)
    else if op == Op.bvshl then some (if b >= w then 0 else (a <<< b) &&& m)
    else if op == Op.bvlshr then some (if b >= w then 0 else a >>> b)
    else if op == Op.bvashr then
      if msb a then some (if b >= w then m else (a >>> b) ||| (m ^^^ (m >>> b)))
      else some (if b >= w then 0 else a >>> b)
    else none

end ArenaReplay
