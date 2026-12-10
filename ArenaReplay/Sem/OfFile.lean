-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The conversion of a parsed term file (`Terms.read`: its node lines as d
steps and its asserted roots) to terms (`Sem.Term`): the trusted
conversion of M4. It is direct: one node line is one `Term.node` with
the line's operator, sort, parameters and the terms of its argument ids.
It checks only what it needs to build terms (known operator and sort
words, arguments defined by earlier lines, one line per id, defined
roots); the sort rules are the typing judgment `Term.wf`, which the claim
(`TermFile.wf`) requires separately.

Sharing: the term of an id is built once and shared by its users (a
Lean value), so the conversion is linear in the file; the terms are
trees only as mathematical objects.
-/
import ArenaReplay.Step
import ArenaReplay.Ops
import ArenaReplay.Sem.Denote
import Std.Data.HashMap
set_option autoImplicit false
namespace ArenaReplay.Sem

/-- A sort word of the format: `bool`, `other`, `bv<w>` (w > 0, decimal
without leading zeros), `array<bvI,bvE>` (the layer arrays; the readers
accept it only in a file or log that declares the layer). -/
def Srt.ofWord? (t : String) : Option Srt :=
  if t == "bool" then some .bool
  else if t == "other" then some .other
  else if t.startsWith "array<" then (ArenaReplay.arraySortWord? t).map fun (i, e) => .array i e
  else if t.startsWith "bv" then
    let d := (t.drop 2).toString
    if d.isEmpty || !d.all Char.isDigit || (d.length > 1 && d.startsWith "0") then none
    else
      let w := d.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
      if w == 0 then none else some (.bv w)
  else none

/-- The operator of a node line (`Terms.read` puts an `app`'s name in
`op` and `text`, with `isOpaque`). -/
def opOfStep? (s : Step) : Option Op :=
  if s.isOpaque then some (.app s.text)
  else if s.op == "atom" then some (.atom s.text)
  else if s.op == "num" then (if s.val ≥ 0 then some (.num s.val.toNat) else none)
  else if s.op == "extract" then some (.extract s.hi s.lo)
  else (Op.byWord.lookup s.op)

/-- The terms of the asserted roots of a parsed term file, in order. -/
def ofFile (steps : Array Step) (roots : Array Nat) : Except String TermFile := do
  let mut env : Std.HashMap Nat Term := {}
  for s in steps do
    if env.contains s.id then throw s!"node {s.id} is defined twice"
    let some o := opOfStep? s | throw s!"node {s.id}: unknown operator '{s.op}'"
    let some srt := Srt.ofWord? s.sort | throw s!"node {s.id}: '{s.sort}' is not a sort"
    let mut args : Array Term := #[]
    for a in s.args do
      let some t := env.get? a | throw s!"node {s.id}: argument {a} is not defined before"
      args := args.push t
    env := env.insert s.id (.node o srt args.toList)
  let mut out : Array Term := #[]
  for r in roots do
    let some t := env.get? r | throw s!"assert {r}: not defined"
    out := out.push t
  return out.toList

end ArenaReplay.Sem
