-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The writer of elaborated logs (docs/ElaboratedLog.md): assigns the ids of
the kept steps (original node ids stay; versions get ids after the largest
original id; facts are numbered densely in order) and prints JSON lines.
-/
import ArenaReplay.Elab
namespace ArenaReplay.Elab

def jsonStr (t : String) : String := Id.run do
  let mut o := "\""
  for c in t.toList do
    if c == '"' then o := o ++ "\\\""
    else if c == '\\' then o := o ++ "\\\\"
    else if c.toNat < 0x20 then
      let h := Nat.toDigits 16 c.toNat
      o := o ++ "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
    else o := o.push c
  return o ++ "\""

def ints (xs : Array Int) : String := "[" ++ ",".intercalate (xs.toList.map toString) ++ "]"

structure Ids where
  /-- per step: its fact id (facts), or 0. -/
  fact : Array Int
  /-- per version: its node id. -/
  ver : Array Nat
  facts : Nat

def assign (s : St) (el : El) (keep : ByteArray) : Ids := Id.run do
  let mut fact : Array Int := Array.replicate el.out.size 0
  let mut ver : Array Nat := Array.replicate el.verNode.size 0
  let mut nf : Nat := 0
  let mut nv := s.op.size
  for i in [0:el.out.size] do
    if keep[i]! == 0 then continue
    let o := el.out[i]!
    if o.kind == OK.v then
      ver := ver.set! (o.b &&& (VER - 1)).toNat nv
      nv := nv + 1
    if o.kind != OK.q && o.kind != OK.d then
      fact := fact.set! i (Int.ofNat nf)
      nf := nf + 1
  return { fact, ver, facts := nf }

@[inline] def nodeId (ids : Ids) (n : UInt32) : Nat :=
  if n &&& VER != 0 then ids.ver[(n &&& (VER - 1)).toNat]! else n.toNat

@[inline] def factId (ids : Ids) (f : UInt32) : Int :=
  if f == REFL then -1 else ids.fact[f.toNat]!

def nodes (ids : Ids) (xs : Array UInt32) : String :=
  "[" ++ ",".intercalate (xs.toList.map fun x => toString (nodeId ids x)) ++ "]"

def factList (ids : Ids) (xs : Array UInt32) : String :=
  "[" ++ ",".intercalate (xs.toList.map fun x => toString (factId ids x)) ++ "]"

/-- The d line of node `orig`'s structure with id `id` and the given args. -/
def dLine (s : St) (orig : Nat) (id : Nat) (args : String) : String :=
  let o := s.op[orig]!
  let srt := sortName s.sort[orig]!
  let p1 := (s.p1[orig]!).toNat
  let head :=
    if o == Op.opaque_ then s!"\"op\":{jsonStr s.names[p1]!},\"opaque\":true"
    else s!"\"op\":{jsonStr (opName o)}"
  let extra :=
    if o == Op.atom then s!",\"text\":{jsonStr s.atomText[p1]!}"
    else if o == Op.num then s!",\"val\":\"{s.numVal[p1]!}\""
    else if o == Op.extract then s!",\"hi\":{p1},\"lo\":{s.p2[orig]!}"
    else ""
  s!"\{\"t\":\"d\",\"id\":{id},{head},\"sort\":\"{srt}\"{extra},\"args\":{args}}"

def viewStr (ids : Ids) (v : Array UInt32) : String := Id.run do
  let mut xs : Array String := #[]
  let mut j := 0
  while j + 2 < v.size do
    xs := ((xs.push (toString (nodeId ids v[j]!))).push (toString (nodeId ids v[j + 1]!))).push
      (toString (factId ids v[j + 2]!))
    j := j + 3
  return "[" ++ ",".intercalate xs.toList ++ "]"

/-- The line of step i. -/
def line (s : St) (el : El) (ids : Ids) (i : Nat) : String :=
  let o := el.out[i]!
  if o.kind == OK.d then
    let k := Elab.arityOf s o.a
    let args := (List.range k).toArray.map (Elab.dargOf s o.a ·)
    dLine s o.a.toNat o.a.toNat (nodes ids args)
  else if o.kind == OK.v then
    let k := (o.b &&& (VER - 1)).toNat
    let vb := el.verBeg[k]!.toNat
    let args := el.verArgs.extract vb (vb + Elab.arityOf s o.a)
    s!"\{\"t\":\"v\",\"id\":{ids.ver[k]!},\"of\":{nodeId ids o.a},\"args\":{nodes ids args},\"by\":{factList ids o.refs}}"
  else if o.kind == OK.c then
    s!"\{\"t\":\"c\",\"a\":{nodeId ids o.a},\"b\":{nodeId ids o.b},\"args\":{factList ids o.refs}}"
  else if o.kind == OK.t then
    s!"\{\"t\":\"t\",\"a\":{nodeId ids o.a},\"b\":{nodeId ids o.b},\"chain\":{factList ids o.refs}}"
  else if o.kind == OK.e then
    let st := el.orig[o.src]!
    let rid := match st.rid with | some r => s!",\"rid\":{r}" | none => ""
    let adv := if st.adv.isEmpty then "" else s!",\"adv\":{ints st.adv}"
    let hints := if o.refs.isEmpty then "" else s!",\"hints\":{factList ids o.refs}"
    let view := if o.view.isEmpty then "" else s!",\"view\":{viewStr ids o.view}"
    s!"\{\"t\":\"e\",\"a\":{nodeId ids o.a},\"b\":{nodeId ids o.b},\"class\":{jsonStr (classOut st)},\"rule\":{jsonStr st.rule}{rid}{adv}{hints}{view}}"
  else if o.kind == OK.f then
    let st := el.orig[o.src]!
    let cls := match st.cls with | some c => s!",\"class\":{jsonStr c}" | none => ""
    let hints := if o.refs.isEmpty then "" else s!",\"hints\":{factList ids o.refs}"
    let view := if o.view.isEmpty then "" else s!",\"view\":{viewStr ids o.view}"
    let args := st.args.map Nat.toUInt32
    s!"\{\"t\":\"f\",\"atom\":{jsonStr st.atom},\"args\":{nodes ids args},\"ints\":{ints st.ints}{cls},\"rule\":{jsonStr st.rule}{hints}{view}}"
  else if o.kind == OK.ack then
    let st := el.orig[o.src]!
    let na := st.arrays.size
    let nr := st.reads.size
    let nd (k : Nat) : String := toString (nodeId ids o.view[k]!)
    let arrays := (List.range na).map fun k => nd (1 + k)
    let reads := (List.range nr).map fun k =>
      s!"[{nd (1 + na + 3 * k)},{nd (2 + na + 3 * k)},{nd (3 + na + 3 * k)}]"
    let lemmas := (List.range st.lemmas.size).map fun k => nd (1 + na + 3 * nr + k)
    s!"\{\"t\":\"ack\",\"a\":{nodeId ids o.a},\"b\":{nodeId ids o.b},\"body\":{nd 0},\"arrays\":[{",".intercalate arrays}],\"reads\":[{",".intercalate reads}],\"lemmas\":[{",".intercalate lemmas}]}"
  else if o.kind == OK.w then
    let st := el.orig[o.src]!
    let rule := if st.rule.isEmpty then "" else s!",\"rule\":{jsonStr st.rule}"
    if o.view.size == 2 then
      s!"\{\"t\":\"w\",\"a\":{nodeId ids o.a},\"b\":{nodeId ids o.b},\"e\":{nodeId ids o.view[0]!},\"var\":{nodeId ids o.view[1]!}{rule}}"
    else
      let pairs := (List.range (o.view.size / 2)).map fun j =>
        s!"[{nodeId ids o.view[2 * j]!},{nodeId ids o.view[2 * j + 1]!}]"
      s!"\{\"t\":\"w\",\"a\":{nodeId ids o.a},\"b\":{nodeId ids o.b},\"defs\":[{",".intercalate pairs}]{rule}}"
  else
    let st := el.orig[o.src]!
    s!"\{\"t\":\"q\",\"in\":{nodes ids (st.ins.map Nat.toUInt32)},\"out\":{nodes ids o.view},\"by\":{factList ids o.refs}}"

/-- Counts of kept steps by kind (d e c t f q v). -/
def counts (el : El) (keep : ByteArray) : Array Nat := Id.run do
  let mut c := Array.replicate 7 0
  for i in [0:el.out.size] do
    if keep[i]! != 0 then
      c := c.modify el.out[i]!.kind.toNat (· + 1)
  return c

/-- Writes the kept steps; returns the bytes written. With the input by
reference (`input`: the file name and hash of the source log's header),
the header names the input term file and the d steps of its nodes are
not written (docs/ElaboratedLog.md, "The input"). -/
def write (s : St) (el : El) (keep : ByteArray) (h : IO.FS.Handle)
    (input : Option (String × String) := none) : IO Nat := do
  let ids := assign s el keep
  let ref := match input with
    | some (f, hash) => s!",\"input\":{jsonStr f},\"input-hash\":{jsonStr hash}"
    | none => ""
  -- the layers ptr-erasure and arrays: version 2 (docs/Format.md, "Versions and layers")
  let layers := ["bv"] ++ (if s.ptr then ["ptr-erasure"] else []) ++ (if s.arrays then ["arrays"] else [])
  let ver := if layers.length > 1 then
      "2,\"layers\":[" ++ ",".intercalate (layers.map fun l => "\"" ++ l ++ "\"") ++ "]"
    else "1"
  let mut buf := s!"\{\"t\":\"arena-elab\",\"version\":{ver}{ref}}\n"
  let mut total := 0
  for i in [0:el.out.size] do
    if keep[i]! == 0 then continue
    if input.isSome && el.out[i]!.kind == OK.d && el.out[i]!.b == 1 then continue
    buf := buf ++ line s el ids i ++ "\n"
    if buf.utf8ByteSize > 65536 then
      total := total + buf.utf8ByteSize
      h.putStr buf
      buf := ""
  total := total + buf.utf8ByteSize
  h.putStr buf
  return total

end ArenaReplay.Elab
