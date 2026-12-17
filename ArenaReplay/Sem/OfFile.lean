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

/-- An integer argument's name (arena-check.py `ptr_int`, the Expr
library's print): a decimal with an optional sign, or `0x`, an optional
sign and lowercase hexadecimal digits. -/
def intOfName? (t : String) : Option Int :=
  let digits (d : String) (base : Nat) (ok : Char → Bool) (val : Char → Nat) : Option Nat :=
    if d.isEmpty || !d.all ok then none
    else some (d.foldl (fun acc c => acc * base + val c) 0)
  let dec (c : Char) : Bool := c.isDigit
  let hex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')
  let hv (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  if t.startsWith "0x" then
    let r := (t.drop 2).toString
    if r.startsWith "-" then (digits (r.drop 1).toString 16 hex hv).map fun v => -(v : Int)
    else (digits r 16 hex hv).map fun v => (v : Int)
  else if t.startsWith "-" then (digits (t.drop 1).toString 10 dec (·.toNat - 48)).map fun v => -(v : Int)
  else (digits t 10 dec (·.toNat - 48)).map fun v => (v : Int)

/-- The integer arguments of a pointer operator: every argument of sort
other is an atom named by an integer (else none). -/
def ptrInts? (args : List Term) : Option (List Int) :=
  args.foldr (fun t acc => acc.bind fun l =>
    match t with
    | .node (.atom nm) .other [] => (intOfName? nm).map (· :: l)
    | .node _ .other _ => none
    | _ => some l) (some [])

/-- The layer ptr-erasure: a foreign operator named as a pointer operator
(`PtrOp.byName`) is that pointer operator (`Op.ptr`, its meaning the
erasure), its integer arguments the integer atoms among its arguments;
the names are reserved. A malformed node (an argument of sort other that
is not an integer atom: no integers, or arguments that break `ptrOk`) is
then ill-sorted (`opOk` fails), and a checker rejects it (d.sort). Other
operators are unchanged. -/
def ptrConv (o : Op) (_s : Srt) (args : List Term) : Op :=
  match o with
  | .app name =>
    match PtrOp.byName.lookup name with
    | some p => .ptr p ((ptrInts? args).getD [])
    | none => o
  | _ => o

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
    let o := if s.ptrLayer then ptrConv o srt args.toList else o
    env := env.insert s.id (.node o srt args.toList)
  let mut out : Array Term := #[]
  for r in roots do
    let some t := env.get? r | throw s!"assert {r}: not defined"
    out := out.push t
  return out.toList

end ArenaReplay.Sem
