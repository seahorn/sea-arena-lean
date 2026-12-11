-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The reader of elaborated logs (docs/Format.md, section 3) into the steps of
the certified checker (`V.EStep`). Not trusted: the theorem is about every
list of steps, so whatever this reader produces is checked. It rejects
what is not a step of the format (`log.format`, `el.class`).
-/
import ArenaReplay.V.Check
import ArenaReplay.JsonLog
set_option autoImplicit false
namespace ArenaReplay.V
open Json Sem

abbrev RL := Except Rej

def fmt (line : Nat) (msg : String) : Rej := { kind := "log.format", msg := s!"line {line}: {msg}" }

/-- A node id (a natural number); a negative one is no defined node. -/
def nodeF (f : Fields) (k line : Nat) (name : String) : RL Nat :=
  match f[k]! with
  | some (.int i) =>
    if i < 0 then .error (rej line "el.node" s!"{name} {i} is not defined") else .ok i.toNat
  | _ => .error (fmt line s!"field '{name}' is not an integer")

def intsF (f : Fields) (k line : Nat) (name : String) (opt := false) : RL (Array Int) :=
  match f[k]! with
  | some (.ints a) => .ok a
  | some (.arr #[]) => .ok #[]
  | none => if opt then .ok #[] else .error (fmt line s!"no field '{name}'")
  | _ => .error (fmt line s!"field '{name}' is not a list of integers")

def nodesF (f : Fields) (k line : Nat) (name : String) : RL (Array Nat) := do
  let a ← intsF f k line name
  if a.any (· < 0) then throw (rej line "el.node" s!"{name}: a negative node id")
  return a.map Int.toNat

def viewF (f : Fields) (line : Nat) : RL (Array (Nat × Nat × Int)) := do
  let v ← intsF f Key.view line "view" true
  if v.size % 3 != 0 then throw (fmt line "view is not a list of triples")
  let mut out := #[]
  let mut j := 0
  while j + 2 < v.size do
    if v[j]! < 0 || v[j + 1]! < 0 then throw (rej line "el.node" "view: a negative node id")
    out := out.push (v[j]!.toNat, v[j + 1]!.toNat, v[j + 2]!)
    j := j + 3
  return out

def acOps : List String := ["and", "or", "xor", "bvadd", "bvmul", "bvand", "bvor", "bvxor"]

/-- The class of an e step: a closed list. -/
def eClassOf (label : String) : Option EClass :=
  if label == "lin" then some .lin
  else if label == "slice" then some .slice
  else if label == "bool" then some .bool
  else if label == "eval" then some .eval
  else if label == "subst" then some .subst
  else if label == "cmp" then some .cmp
  else if label == "array" then some .array
  else if label.startsWith "ac(" && label.endsWith ")" then
    let o := ((label.drop 3).dropEnd 1).toString
    if acOps.contains o then (Op.byWord.lookup o).map .ac else none
  else none

def stepOfFields (f : Fields) (line : Nat) : RL EStep := do
  match JsonLog.strOf? f Key.t with
  | some "d" =>
    let st ← JsonLog.stepOf f line
    -- a foreign operator's name is its `op` in the log (`text` in a term file's step)
    let st := if st.isOpaque then { st with text := st.op } else st
    -- a numeral is its value mod 2^w (docs/Format.md, section 3)
    let st := match st.op, st.isOpaque, Srt.ofWord? st.sort with
      | "num", false, some (.bv w) => { st with val := st.val % (2 ^ w : Nat) }
      | _, _, _ => st
    let some o := opOfStep? st | throw (rej line "d.op" s!"d {st.id}: unknown operator '{st.op}'")
    let some s := Srt.ofWord? st.sort | throw (rej line "d.sort" s!"d {st.id}: '{st.sort}' is not a sort")
    return .d st.id o s st.args
  | some "v" =>
    let id ← match f[Key.id]! with
      | some (.int i) => if i < 0 then throw (fmt line "v: a negative id") else pure i.toNat
      | _ => throw (fmt line "field 'id' is not an integer")
    return .v id (← nodeF f Key.of line "of") (← nodesF f Key.args line "args") (← intsF f Key.by_ line "by")
  | some "c" =>
    return .c (← nodeF f Key.a line "a") (← nodeF f Key.b line "b") (← intsF f Key.args line "args")
  | some "t" =>
    return .t (← nodeF f Key.a line "a") (← nodeF f Key.b line "b") (← intsF f Key.chain line "chain")
  | some "e" =>
    let a ← nodeF f Key.a line "a"
    let b ← nodeF f Key.b line "b"
    let some label := JsonLog.strOf? f Key.class_ | throw (rej line "el.class" "e without class")
    let some cls := eClassOf label
      | throw (rej line "el.class" s!"class '{label}' is not a class of elaborated logs (ac(op), lin, slice, bool, subst, cmp, eval, array)")
    let rule := (JsonLog.strOf? f Key.rule).getD ""
    let adv ← intsF f Key.adv line "adv" true
    return .e a b cls rule (← intsF f Key.hints line "hints" true) adv (← viewF f line)
  | some "f" =>
    let cls := (JsonLog.strOf? f Key.class_).getD ""
    if cls != "lin" then throw (rej line "el.class" s!"f: class '{cls}' is not a class of f steps (lin)")
    let atom := (JsonLog.strOf? f Key.atom).getD ""
    let some k := (match atom with
        | "ne" => some AtomK.ne | "diff" => some .diff | "range" => some .range | _ => none)
      | throw (fmt line s!"f with an unknown atom '{atom}'")
    let args ← nodesF f Key.args line "args"
    let ints ← match f[Key.ints]! with
      | some (.ints a) => pure a
      | some (.arr #[]) => pure #[]
      | some (.arr vs) => vs.mapM fun v => match JsonLog.intLike v with
          | some i => pure i
          | none => throw (fmt line "f: ints are not decimals")
      | _ => throw (fmt line "f: ints are not decimals")
    let rule := (JsonLog.strOf? f Key.rule).getD ""
    return .f k args ints rule (← intsF f Key.hints line "hints" true) (← viewF f line)
  | some "q" =>
    return .q (← nodesF f Key.in_ line "in") (← nodesF f Key.out line "out") (← intsF f Key.by_ line "by")
  | some "w" =>
    let a ← nodeF f Key.a line "a"
    let b ← nodeF f Key.b line "b"
    -- one definition (`e`, `var`) or a list (`defs`: [[E, x], ..])
    if f[Key.defs]!.isSome && (f[Key.e]!.isSome || f[Key.var]!.isSome) then
      throw (fmt line "w needs e and var, or defs")
    if f[Key.defs]!.isSome then
      match f[Key.defs]! with
      | some (.arr ds) =>
        let mut out := #[]
        for d in ds do
          match d with
          | .ints #[e, x] =>
            if e < 0 || x < 0 then throw (rej line "el.node" "w: a negative node id")
            out := out.push (e.toNat, x.toNat)
          | _ => throw (fmt line "w: defs is not a list of [E, x] pairs")
        return .w a b out
      | _ => throw (fmt line "w: defs is not a list of [E, x] pairs")
    else
      return .w a b #[(← nodeF f Key.e line "e", ← nodeF f Key.var line "var")]
  | some "ack" =>
    let reads ← match f[Key.reads]! with
      | some (.arr rs) => rs.mapM fun r => match r with
        | .ints #[x, v, j] =>
          if x < 0 || v < 0 || j < 0 then throw (rej line "el.node" "ack: a negative node id")
          else pure (x.toNat, v.toNat, j.toNat)
        | _ => throw (fmt line "ack: reads is not a list of [S, V, J] triples")
      | some (.ints #[]) => pure #[]
      | _ => throw (fmt line "ack: reads is not a list of [S, V, J] triples")
    return .ack (← nodeF f Key.a line "a") (← nodeF f Key.b line "b") (← nodeF f Key.body line "body")
      (← nodesF f Key.arrays line "arrays") reads (← nodesF f Key.lemmas line "lemmas")
  | t => throw (fmt line s!"unknown step {repr t}")

/-- An elaborated log, read: its header's input by reference and its
steps with their lines. -/
structure ELog where
  hdr : JsonLog.Meta
  steps : Array (Nat × EStep)

def readLog (b : ByteArray) : RL ELog := do
  let stop := b.size
  let mut i := 0
  let mut line := 1
  let mut header : Option JsonLog.Meta := none
  let mut out : Array (Nat × EStep) := #[]
  while i < stop do
    let e := JsonLog.lineEnd b i stop
    if skipWs b i e != e then
      let f ← match parseLine b i e with
        | .ok (some f) => pure f
        | .ok none => throw (fmt line "not a JSON object")
        | .error m => throw (fmt line s!"not JSON: {m}")
      match header with
      | none =>
        if JsonLog.strOf? f Key.t != some "arena-elab" then
          throw (fmt line "no header {\"t\":\"arena-elab\",\"version\":<n>}")
        let (version, layers) ← JsonLog.headerLayers f line "{\"t\":\"arena-elab\",\"version\":<n>}"
        if !JsonLog.headerRefOk f then throw (fmt line "input and input-hash are a pair of strings")
        header := some { input := JsonLog.strOf? f Key.input, inputHash := JsonLog.strOf? f Key.inputHash,
                         version, layers }
      | some m =>
        let st ← stepOfFields f line
        -- without the layer arrays, its sorts and operators are not read
        if let .d id o s _ := st then
          if !m.layers.contains "arrays" then
            if o == .select || o == .store || o == .constArray then
              throw (rej line "d.op" s!"d {id}: unknown operator (the operators of arrays need the layer arrays)")
            if s matches .array _ _ then
              throw (rej line "d.sort" s!"d {id}: an array sort needs the layer arrays")
        if let .e _ _ .array _ _ _ _ := st then
          if !m.layers.contains "arrays" then
            throw (rej line "el.class" "e: the class array needs the layer arrays")
        out := out.push (line, st)
    i := e + 1
    line := line + 1
  let some m := header | throw { kind := "log.format", msg := "empty log" }
  return { hdr := m, steps := out }

end ArenaReplay.V
