-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Reader of today's JSON-lines arena logs (docs/Format.md,
section 2). The field checks follow arena-check.py's `read_json_log`.
-/
import ArenaReplay.Json
import ArenaReplay.Step
import ArenaReplay.Ops

namespace ArenaReplay.JsonLog
open Json

abbrev R := Except Rej

def fmt (line : Nat) (msg : String) : Rej :=
  { kind := "log.format", msg := s!"line {line}: {msg}" }

def natOf (f : Fields) (k line : Nat) (name : String) : R Nat :=
  match f[k]! with
  | some (.int i) => if i >= 0 then pure i.toNat else throw (fmt line s!"field '{name}' is not a natural number")
  | _ => throw (fmt line s!"field '{name}' is not a natural number")

def idsOf (f : Fields) (k line : Nat) (name : String) : R (Array Nat) :=
  match f[k]! with
  | some (.ints a) =>
    if a.all (· >= 0) then pure (a.map Int.toNat)
    else throw (fmt line s!"field '{name}' is not a list of ids")
  | _ => throw (fmt line s!"field '{name}' is not a list of ids")

def strOf? (f : Fields) (k : Nat) : Option String :=
  match f[k]! with
  | some (.str s) => some s
  | _ => none

/-- A header's `input` and `input-hash` are both absent or both strings
(arena-check.py: a null counts as absent). -/
def headerRefOk (f : Fields) : Bool :=
  let absent (k : Nat) := match f[k]! with | none | some .null => true | _ => false
  (absent Key.input && absent Key.inputHash)
    || ((strOf? f Key.input).isSome && (strOf? f Key.inputHash).isSome)

/-- Python's int() of a decimal string: optional sign, digits, surrounding
blanks. -/
def parseDecimal (s : String) : Option Int :=
  let t := s.trimAscii.toString
  let (neg, d) :=
    if t.startsWith "-" then (true, (t.drop 1).toString)
    else if t.startsWith "+" then (false, (t.drop 1).toString)
    else (false, t)
  if d.isEmpty || !d.all Char.isDigit then none
  else
    let v : Int := d.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
    some (if neg then -v else v)

def intLike (v : JVal) : Option Int :=
  match v with
  | .int i => some i
  | .str s => parseDecimal s
  | _ => none

def premisesOf (f : Fields) (line : Nat) : R (Array String) := do
  let mut out := #[]
  for (k, name) in [(Key.assume, "assume"), (Key.oblige, "oblige")] do
    match f[k]! with
    | none => pure ()
    | some (.ints #[]) => pure ()
    | some (.arr us) =>
      for u in us do
        match u with
        | .arr xs =>
          match (xs[0]? : Option JVal) with
          | some (.str nm) =>
            let mut ns := #[]
            for x in xs[1:] do
              match x with
              | .int i => ns := ns.push i
              | _ => throw (fmt line s!"field '{name}' is not a list of [name, node..]")
            out := out.push s!"{name}:{nm}{ns.toList}"
          | _ => throw (fmt line s!"field '{name}' is not a list of [name, node..]")
        | _ => throw (fmt line s!"field '{name}' is not a list of [name, node..]")
    | _ => throw (fmt line s!"field '{name}' is not a list of [name, node..]")
  return out

/-- The nodes of the premises (q.hidden reads them); the format is checked
by `premisesOf`. -/
def premiseNodes (f : Fields) : Array Nat := Id.run do
  let mut out := #[]
  for k in [Key.assume, Key.oblige] do
    match f[k]! with
    | some (.arr us) =>
      for u in us do
        match u with
        | .arr xs => for x in xs[1:] do
            match x with
            | .int i => if i ≥ 0 then out := out.push i.toNat
            | _ => pure ()
        | _ => pure ()
    | _ => pure ()
  return out

def programFields (s : Step) (f : Fields) (line : Nat) : R Step := do
  let mut s := s
  s := { s with cls := strOf? f Key.class_ }
  if f[Key.rid]!.isSome then s := { s with rid := some (← natOf f Key.rid line "rid") }
  if f[Key.bind]!.isSome then let _ ← idsOf f Key.bind line "bind"
  match f[Key.adv]! with
  | none => pure ()
  | some (.ints a) => s := { s with adv := a }
  | _ => throw (fmt line "field 'adv' is not a list of ints")
  return { s with premises := ← premisesOf f line }

/-- bv<w>, w a natural > 0 without leading zeros (arena-check.py `_BVSORT`). -/
def canonicalBv (s : String) : Bool :=
  let d := (s.drop 2).toString
  !d.isEmpty && d.all Char.isDigit && !d.startsWith "0"

/-- A sort word `bv<w>` whose width is at or above `maxWidth`: outside what
the tools represent (`limit.width`). A visible limit, checked when a file is
read, before any computation on the width. -/
def tooWide (sort : String) : Bool :=
  sort.startsWith "bv" && canonicalBv sort &&
    (sort.drop 2).toString.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0 >= maxWidth

/-- The step of one non-header line. -/
def stepOf (f : Fields) (line : Nat) : R Step := do
  match strOf? f Key.t with
  | some "d" =>
    let id ← natOf f Key.id line "id"
    let (some op, some sort) := (strOf? f Key.op, strOf? f Key.sort)
      | throw (fmt line "d needs op and sort")
    if sort.startsWith "bv" && !canonicalBv sort then
      throw (fmt line s!"d sort '{sort}' is not canonical (bv<w>, w a natural without leading zeros)")
    if tooWide sort then
      throw { kind := "limit.width", msg := s!"line {line}: sort {sort} is wider than M0 supports" }
    let isOpaque := match f[Key.opaque_]! with | some (.bool true) => true | _ => false
    let args ← idsOf f Key.args line "args"
    let mut s : Step := { kind := .d, line, id, op, sort, isOpaque, args }
    if op == "extract" && !isOpaque then
      s := { s with hi := ← natOf f Key.hi line "hi", lo := ← natOf f Key.lo line "lo" }
    if op == "num" && !isOpaque then
      match f[Key.val]!.bind intLike with
      | some v => s := { s with val := v }
      | none => throw (fmt line "num without a decimal val")
    if op == "atom" && !isOpaque then
      match strOf? f Key.text with
      | some t => s := { s with text := t }
      | none => throw (fmt line "atom without text")
    return s
  | some "e" =>
    let id ← natOf f Key.id line "id"
    let a ← natOf f Key.a line "a"
    let b ← natOf f Key.b line "b"
    let some rule := strOf? f Key.rule | throw (fmt line "e without rule")
    let hints ← idsOf f Key.hints line "hints"
    programFields { kind := .e, line, id, a, b, rule, hints } f line
  | some "x" =>
    let id ← natOf f Key.id line "id"
    let into ← if f[Key.into]!.isSome then some <$> natOf f Key.into line "into" else pure none
    return { kind := .x, line, id, into }
  | some "q" =>
    let ins ← idsOf f Key.in_ line "in"
    let outs ← idsOf f Key.out line "out"
    return { kind := .q, line, ins, outs, premises := ← premisesOf f line, premNodes := premiseNodes f }
  | some "w" =>
    let a ← natOf f Key.a line "a"
    let b ← natOf f Key.b line "b"
    let single := f[Key.e]!.isSome || f[Key.var]!.isSome
    if single == f[Key.defs]!.isSome then throw (fmt line "w needs e and var, or defs")
    let defs ← if single then
        pure #[(← natOf f Key.e line "e", ← natOf f Key.var line "var")]
      else match f[Key.defs]! with
        | some (.arr ds) => ds.mapM fun d => match d with
          | .ints #[e, x] =>
            if e < 0 || x < 0 then throw (fmt line "w defs are [E, X] pairs of node ids") else pure (e.toNat, x.toNat)
          | _ => throw (fmt line "w defs are [E, X] pairs")
        | _ => throw (fmt line "w defs are [E, X] pairs")
    if defs.isEmpty then throw (fmt line "w defs are [E, X] pairs")
    return { kind := .w, line, a, b, defs, rule := (strOf? f Key.rule).getD "" }
  | some "ack" =>
    let a ← natOf f Key.a line "a"
    let b ← natOf f Key.b line "b"
    let body ← natOf f Key.body line "body"
    let arrays ← idsOf f Key.arrays line "arrays"
    let lemmas ← idsOf f Key.lemmas line "lemmas"
    let reads ← match f[Key.reads]! with
      | some (.arr rs) => rs.mapM fun r => match r with
        | .ints #[x, v, j] =>
          if x < 0 || v < 0 || j < 0 then throw (fmt line "ack reads are [S, V, J] triples of node ids")
          else pure (x.toNat, v.toNat, j.toNat)
        | _ => throw (fmt line "ack reads are [S, V, J] triples")
      | some (.ints #[]) => pure #[]
      | _ => throw (fmt line "ack reads is a list")
    return { kind := .ack, line, a, b, body, arrays, reads, lemmas, rule := (strOf? f Key.rule).getD "" }
  | some "f" =>
    let id ← natOf f Key.id line "id"
    let atom := (strOf? f Key.atom).getD ""
    let shape : Option (Nat × Nat) :=
      match atom with | "ne" => some (2, 0) | "diff" => some (2, 1) | "range" => some (1, 2) | _ => none
    let some (na, ni) := shape | throw (fmt line "f with an unknown atom")
    let args ← idsOf f Key.args line "args"
    let ints ← match f[Key.ints]! with
      | some (.ints a) => pure a
      | some (.arr vs) =>
        vs.mapM fun v => match intLike v with
          | some i => pure i
          | none => throw (fmt line "f ints are not decimals")
      | _ => throw (fmt line "f ints are not decimals")
    if (args.size, ints.size) != (na, ni) then
      throw (fmt line s!"{atom} takes {na} nodes and {ni} ints")
    let some rule := strOf? f Key.rule | throw (fmt line "f without rule")
    let hints ← idsOf f Key.hints line "hints"
    programFields { kind := .f, line, id, atom, args, ints, rule, hints } f line
  | t => throw (fmt line s!"unknown step {repr t}")

/-- The header's input by reference (docs/Format.md, "The input by
reference"): the file name and its hash, if the log names them; the
format version and the layers beyond `bv` (version 2). -/
structure Meta where
  input : Option String := none
  inputHash : Option String := none
  version : Nat := 1
  layers : List String := []
  /-- the header's rejection (version, layers), if any: the readers of
  the term files report it first -/
  err : Option Rej := none

/-- The layers of format version 2 these tools read: the bit-vector core,
`ptr-erasure` (pointer operators as their bit-vector erasure, `Sem.PtrOp`)
and arrays. -/
def supportedLayers : List String := ["bv", "ptr-erasure", "arrays"]

/-- The version and layers of a header (docs/Format.md, "Versions and
layers"; arena-check.py): version 1 is the bit-vector core and has no
layer list; version 2 lists distinct layers, `bv` among them, each one
these tools support (`log.layer`). Returns the layers beyond `bv`. `what`
names the header in messages. -/
def headerLayers (f : Fields) (line : Nat) (what : String) : R (Nat × List String) := do
  match f[Key.version]! with
  | some (.int 1) =>
    if f[Key.layers]!.isSome || f[Key.ext]!.isSome then
      throw (fmt line "a version 1 header has no layers (they need version 2)")
    return (1, [])
  | some (.int 2) =>
    let ls : Option (List String) := match f[Key.layers]! with
      | some (.arr vs) => vs.toList.mapM fun v => match v with | .str x => some x | _ => none
      | _ => none
    let some ls := ls | throw (fmt line "version 2: layers is a list of distinct strings with bv")
    if ls.eraseDups.length != ls.length || !ls.contains "bv" then
      throw (fmt line "version 2: layers is a list of distinct strings with bv")
    let unknown := ls.filter (!supportedLayers.contains ·)
    if !unknown.isEmpty then
      throw { kind := "log.layer",
              msg := s!"line {line}: the log needs the layer{if unknown.length > 1 then "s" else ""} {", ".intercalate unknown}, which this checker does not support" }
    return (2, ls.filter (· != "bv"))
  | some (.int v) =>
    throw { kind := "log.version", msg := s!"line {line}: version {v}: this checker reads 1 and 2" }
  | _ => throw (fmt line s!"no header {what}")

/-- The index of the newline ending the line at i (or stop). -/
partial def lineEnd (b : ByteArray) (i stop : Nat) : Nat :=
  if i < stop && b[i]! != 10 then lineEnd b (i + 1) stop else i

/-- Folds `step` over the steps of a JSON-lines log in `b`. The header
line is checked, not passed on. A loop, not recursion: logs have millions
of lines. -/
def fold {σ : Type} (b : ByteArray) (init : σ) (step : σ → Step → R σ) : R σ := do
  let stop := b.size
  let mut st := init
  let mut i := 0
  let mut line := 1
  let mut header := false
  while i < stop do
    let e := lineEnd b i stop
    if skipWs b i e != e then
      let f ← match parseLine b i e with
        | .ok (some f) => pure f
        | .ok none => throw (fmt line "not a JSON object")
        | .error m => throw (fmt line s!"not JSON: {m}")
      if !header then
        if strOf? f Key.t != some "arena" then
          throw (fmt line "no header {\"t\":\"arena\",\"version\":<n>}")
        let _ ← headerLayers f line "{\"t\":\"arena\",\"version\":<n>}"
        header := true
        if !headerRefOk f then throw (fmt line "input and input-hash are a pair of strings")
      else
        st ← step st (← stepOf f line)
    i := e + 1
    line := line + 1
  if !header then throw { kind := "log.format", msg := "empty log" }
  return st

/-- The header of a log: its input by reference. Errors in the header line
are left to `fold`. -/
def readMeta (b : ByteArray) : Meta := Id.run do
  let stop := b.size
  let mut i := 0
  while i < stop do
    let e := lineEnd b i stop
    if skipWs b i e != e then
      match parseLine b i e with
      | .ok (some f) =>
        let (version, layers, err) := match headerLayers f 1 "{\"t\":\"arena\",\"version\":<n>}" with
          | .ok (v, l) => (v, l, none)
          | .error r => (1, [], some r)
        return { input := strOf? f Key.input, inputHash := strOf? f Key.inputHash, version, layers, err }
      | _ => return {}
    i := e + 1
  return {}

end ArenaReplay.JsonLog
