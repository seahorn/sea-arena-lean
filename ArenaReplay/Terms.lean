-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The reader of the arena term format (docs/Format.md, section 1,
version 1; arena-check.py `read_terms`) and the loading of a claim's two
term files: each node line becomes a d step with the checks of a log's d
step, and the files' trees fix the sorts of the log's foreign nodes and
atoms (`Trees`, `St.fixSort`).
-/
import ArenaReplay.Check
import ArenaReplay.Sha256
import ArenaReplay.JsonLog
namespace ArenaReplay.Terms

abbrev R := Except Rej

/-- A token: a word, or a quoted name (decoded bytes). -/
inductive Tok where
  | word (s : String)
  | name (b : ByteArray)
  deriving Inhabited

@[inline] def isBlank (c : UInt8) : Bool := c == 32 || c == 9
/-- A printable character other than space (a word's character). -/
@[inline] def isWordCh (c : UInt8) : Bool := c >= 33 && c <= 126 && c != 34
@[inline] def isLowHex (c : UInt8) : Bool := (c >= 48 && c <= 57) || (c >= 97 && c <= 102)
@[inline] def hexOf (c : UInt8) : UInt8 := if c <= 57 then c - 48 else c - 87

/-- The tokens of the line b[i, e) (arena-check.py `_tokens`): blanks
separate tokens, a token is followed by a blank or the end of the line, a
word starting with `;` ends the line. -/
def tokens (b : ByteArray) (i e : Nat) (fail : String → Rej) : R (Array Tok) := do
  let mut out : Array Tok := #[]
  let mut i := i
  while i < e do
    let c := b[i]!
    if isBlank c then
      i := i + 1
      continue
    let start := i
    if c == 34 then
      let mut nm := ByteArray.empty
      i := i + 1
      let mut closed := false
      while i < e do
        let d := b[i]!
        if d == 34 then
          closed := true
          break
        if d == 92 then
          if i + 1 < e && (b[i + 1]! == 34 || b[i + 1]! == 92) then
            nm := nm.push b[i + 1]!
            i := i + 2
          else if i + 3 < e && b[i + 1]! == 120 && isLowHex b[i + 2]! && isLowHex b[i + 3]! then
            nm := nm.push (hexOf b[i + 2]! * 16 + hexOf b[i + 3]!)
            i := i + 4
          else throw (fail s!"bad character at column {start + 1}")
        else if d >= 32 && d <= 126 then
          nm := nm.push d
          i := i + 1
        else throw (fail s!"bad character at column {start + 1}")
      if !closed then throw (fail s!"bad character at column {start + 1}")
      i := i + 1
      out := out.push (.name nm)
    else if isWordCh c then
      while i < e && isWordCh b[i]! do i := i + 1
      let w := String.fromUTF8! (b.extract start i)
      if w.startsWith ";" then return out
      out := out.push (.word w)
    else throw (fail s!"bad character at column {i + 1}")
    if i < e && !isBlank b[i]! then
      throw (fail s!"no blank after the token at column {start + 1}")
  return out

/-- A natural number in decimal without leading zeros. -/
def natOf? (t : Tok) : Option Nat :=
  match t with
  | .word w =>
    if w.isEmpty || !w.all Char.isDigit || (w.length > 1 && w.startsWith "0") then none
    else some (w.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)
  | .name _ => none

def isWord (t : Tok) (w : String) : Bool :=
  match t with | .word x => x == w | .name _ => false

/-- A bit-vector sort word bv<w>, w a natural without leading zeros, w > 0. -/
def bvSortOk (s : String) : Bool :=
  s.startsWith "bv" &&
    (match natOf? (.word (s.drop 2).toString) with | some w => w > 0 | none => false)

/-- The names of the pointer operators: an `app` of one of them needs the
layer ptr-erasure in the file's header (`terms.layer`), ptr-segment
included (arena-check.py PTR_DEFS and PTR_UNDEFINED). -/
def ptrOpNames : List String := Sem.PtrOp.byName.map (·.1) ++ ["ptr-segment"]

/-- The term format's layers (version 2) these tools read. -/
def termLayers : List String := ["bv", "ptr-erasure", "arrays"]

/-- The d steps, the asserted roots and the layers beyond `bv` of a term
file (bytes; docs/Format.md, "Versions and layers"): `sea-terms 1` is the
bit-vector core, `sea-terms 2 <layers>` lists distinct layers with `bv`;
a layer these tools do not read is `terms.layer`. Array sorts and the
operators select, store, const-array need the layer arrays. `src` names
the file in messages; a step's line is its line in the file. -/
def readL (data : ByteArray) (src : String) : R (Array Step × Array Nat × List String) := do
  let mut steps : Array Step := #[]
  let mut roots : Array Nat := #[]
  let mut sorts : Std.HashMap Nat String := {}
  let mut header := false
  let mut layers : List String := []
  let mut i := 0
  let mut lineno := 1
  let stop := data.size
  for j in [0:stop] do
    if data[j]! >= 128 then
      throw { kind := "terms.format", msg := s!"{src}: not ASCII" }
  while i <= stop do
    let e := JsonLog.lineEnd data i stop
    let ln := lineno
    let fail (m : String) : Rej := { kind := "terms.format", msg := s!"{src}:{ln}: {m}" }
    let t ← tokens data i e fail
    i := e + 1
    lineno := lineno + 1
    if t.isEmpty then continue
    if !header then
      if !(t.size >= 2 && isWord t[0]! "sea-terms") then
        throw (fail "no header 'sea-terms <version>'")
      if isWord t[1]! "1" then
        if t.size != 2 then throw (fail "a version 1 header has no layers (they need version 2)")
      else if isWord t[1]! "2" then
        let mut ls : List String := []
        for w in t.extract 2 t.size do
          match w with
          | .word x =>
            if !termLayers.contains x then
              throw { kind := "terms.layer",
                      msg := s!"{src}:{ln}: '{x}' is not a layer this checker supports ({", ".intercalate termLayers})" }
            if ls.contains x then throw (fail s!"layer '{x}' twice")
            ls := ls ++ [x]
          | .name _ => throw (fail "a layer is a word")
        if !ls.contains "bv" then throw (fail "a version 2 header lists the layer bv")
        layers := ls.filter (· != "bv")
      else
        let v := match t[1]! with | .word x => x | .name _ => "(a name)"
        throw (fail s!"version '{v}': this checker reads 1 and 2")
      header := true
      continue
    if isWord t[0]! "assert" then
      if t.size != 2 then throw (fail "assert takes one id")
      let some r := natOf? t[1]! | throw (fail "the id of assert is not a natural number")
      if sorts.get? r != some "bool" then throw (fail s!"assert {r}: not a defined node of sort bool")
      roots := roots.push r
      continue
    if t.size < 3 then throw (fail "a node line is: id op sort parameters arguments")
    let (op, srt) ← match t[1]!, t[2]! with
      | .word op, .word srt => pure (op, srt)
      | _, _ => throw (fail "a node line is: id op sort parameters arguments")
    let some id := natOf? t[0]! | throw (fail "the id is not a natural number")
    let arrays := layers.contains "arrays"
    if !(srt == "bool" || srt == "other" || bvSortOk srt || (arrays && (arraySortWord? srt).isSome)) then
      throw (fail s!"'{srt}' is not a sort")
    if arrays && (match arraySortWord? srt with | some (i, e) => i >= maxArrWidth || e >= maxArrWidth | none => false) then
      throw { kind := "limit.width", msg := s!"{src}:{ln}: sort {srt} is wider than M0 supports" }
    if !arrays && arrayOpWords.contains op then
      throw (fail s!"unknown operator '{op}' (the operators of arrays need the layer arrays)")
    if JsonLog.tooWide srt then
      throw { kind := "limit.width", msg := s!"{src}:{ln}: sort {srt} is wider than M0 supports" }
    let mut s : Step := { kind := .d, line := ln, id, op, sort := srt, src }
    let mut rest := t.extract 3 t.size
    if op == "atom" || op == "app" then
      let some (Tok.name nm) := rest[0]? | throw (fail s!"{op} needs a quoted name")
      let some txt := String.fromUTF8? nm
        | throw { kind := "limit.name", msg := s!"{src}:{ln}: a name that is not UTF-8 (not supported here)" }
      s := { s with text := txt }
      rest := rest.extract 1 rest.size
      if op == "app" then
        if rest.isEmpty then throw (fail "app needs an argument: a constant is an atom")
        if !layers.contains "ptr-erasure" && ptrOpNames.contains txt then
          throw { kind := "terms.layer",
                  msg := s!"{src}:{ln}: the pointer operator '{txt}' needs the layer ptr-erasure in the header" }
        s := { s with op := txt, isOpaque := true }
    else if op == "num" then
      let some v := rest[0]?.bind natOf? | throw (fail "num needs a value")
      if bvSortOk srt && v >>> (srt.drop 2).toString.toNat! != 0 then
        throw (fail s!"{v} does not fit {srt}")
      s := { s with val := v }
      rest := rest.extract 1 rest.size
    else if op == "extract" then
      let (some hi, some lo) := (rest[0]?.bind natOf?, rest[1]?.bind natOf?)
        | throw (fail "extract needs hi and lo")
      s := { s with hi, lo }
      rest := rest.extract 2 rest.size
    let mut args : Array Nat := #[]
    for a in rest do
      let some x := natOf? a | throw (fail "an argument is not a natural number")
      args := args.push x
    s := { s with args }
    if !sorts.contains id then sorts := sorts.insert id srt
    steps := steps.push s
  if !header then throw { kind := "terms.format", msg := s!"{src}: empty file" }
  return (steps, roots, layers)

/-- The d steps and the asserted roots of a term file of the bit-vector
core (`readL` refusing every layer beyond `bv`: version 1, or version 2
with `bv` alone). -/
def read (data : ByteArray) (src : String) : R (Array Step × Array Nat) := do
  let (steps, roots, layers) ← readL data src
  if !layers.isEmpty then
    throw { kind := "terms.layer", msg := s!"{src} has the layer {", ".intercalate layers}, which this tool does not read" }
  return (steps, roots)

/-- The file is a term file: its first line that is not empty or a
comment is the header (arena-check.py `is_terms`). -/
def isTerms (data : ByteArray) : Bool := Id.run do
  let stop := data.size
  let mut i := 0
  while i < stop do
    let e := JsonLog.lineEnd data i stop
    let ws := (String.fromUTF8? (data.extract i e)).map fun l =>
      (l.split (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c')).toList.filter (!·.isEmpty)
    i := e + 1
    match ws with
    | none => return false
    | some [] => continue
    | some (w :: rest) =>
      if w.startsWith ";" then continue
      return w.toString == "sea-terms" && !rest.isEmpty
  return false

/-- The d steps of a term file into s (the checks of a log's d step). -/
def load (s : St) (src : String) (steps : Array Step) : R St := do
  let mut s := s
  for st in steps do
    s := { s with curLine := st.line, curName := s!"d {st.id}", curSrc := src }
    s ← s.doD st
  return { s with curLine := 0, curName := "", curSrc := "" }

/-- Interns the trees of the nodes `ids` of s (defined in this order,
arguments first) into tr; returns the tree id of each node (NIL where
undefined) (arena-check.py `Trees.add`). -/
def addTrees (tr : Trees) (s : St) (ids : Array Nat) : Trees × Array UInt32 := Id.run do
  let mut tr := tr
  let mut memo : Array UInt32 := Array.replicate s.op.size NIL
  for n in ids do
    let args := (List.range (s.arity[n]!).toNat).toArray.map fun j =>
      memo[(g s.darg (s.argBeg[n]! + j.toUInt32)).toNat]!
    let k := s.treeKey n args
    let t ← match tr.table.get? k with
      | some t => pure t
      | none =>
        let t := tr.table.size.toUInt32
        tr := { tr with table := tr.table.insert k t }
        pure t
    memo := memo.set! n t
    let o := s.op[n]!
    if o == Op.atom then
      tr := { tr with sorts := addSort tr.sorts { op := o, name := k.name, args := #[] } k.sort }
    else if o == Op.opaque_ then
      tr := { tr with sorts := addSort tr.sorts { op := o, name := k.name, args } k.sort }
      let as := (List.range (s.arity[n]!).toNat).toArray.map fun j =>
        g s.sort (g s.darg (s.argBeg[n]! + j.toUInt32))
      tr := { tr with results := addSort tr.results { name := k.name, argSorts := as } k.sort }
  return (tr, memo)

/-- The term files of a claim, read. -/
structure Files where
  inSteps : Array Step
  inRoots : Array Nat
  outSteps : Array Step
  outRoots : Array Nat
  /-- the log's layer ptr-erasure: the log's pointer operators are read by
  their erasure -/
  ptr : Bool := false
  /-- each file's layers (beyond `bv`): its pointer operators are read by
  their erasure (their steps' `ptrLayer`) when it lists ptr-erasure -/
  inLayers : List String := []
  outLayers : List String := []

/-- Reads both files: both term files (arena-check.py `check`: one term
file and one other file is `terms.format`). A file's layers are among the
log's `layers` (beyond `bv`; else `terms.layer`); it may list fewer, and
its claim is read with the layers it lists (a pointer operator needs
ptr-erasure in its own header, `readL`). -/
def readFiles (din dout : ByteArray) (inName outName : String) (layers : List String := []) : R Files := do
  if !isTerms din || !isTerms dout then
    throw { kind := "terms.format",
            msg := "--input / --output: not term files (only the terms binding is supported here)" }
  let (inSteps, inRoots, il) ← readL din inName
  let (outSteps, outRoots, ol) ← readL dout outName
  for (nm, fl) in [(inName, il), (outName, ol)] do
    let extra := fl.filter (!layers.contains ·)
    if !extra.isEmpty then
      throw { kind := "terms.layer", msg := s!"{nm} has the layer {", ".intercalate extra}, which the log does not declare" }
  let mark (fl : List String) (a : Array Step) : Array Step :=
    if fl.contains "ptr-erasure" then a.map ({ · with ptrLayer := true }) else a
  return { inSteps := mark il inSteps, inRoots, outSteps := mark ol outSteps, outRoots,
           ptr := layers.contains "ptr-erasure", inLayers := il, outLayers := ol }

/-- The input by reference: the file's SHA-256 is the log's `input-hash`. -/
def checkHash (inName : String) (data : ByteArray) (m : JsonLog.Meta) : R Unit := do
  let h := "sha256:" ++ Sha256.hex data
  if some h != m.inputHash then
    throw { kind := "log.input-hash",
            msg := s!"--input {inName} has {h}, the log names {m.inputHash.getD "?"} ({m.input.getD "?"})" }

/-- The state a log is replayed from, given the files (arena-check.py
`check`, before `chk.run`): both files are loaded and checked; with the
input by reference its nodes are the log's first d steps (folded through
`stepF`, the replay's own d step, with congruence closure), else they are
checked in a node store of their own. Then the trees of both files fix the
sorts of the log's d steps. `st` / `upd` get and set the replay state in
the fold state. -/
def prepare {σ : Type} (x : σ) (st : σ → St) (upd : σ → St → σ) (stepF : σ → Step → R σ)
    (f : Files) (inName outName : String) (byRef : Bool) : R σ := do
  let mut x := x
  let mut tr : Trees := {}
  if byRef then
    for d in f.inSteps do x ← stepF x d
    let s := st x
    let (tr', memo) := addTrees tr s (f.inSteps.map (·.id))
    tr := tr'
    x := upd x { s with tid := memo }
  else
    let fi ← load { noClosure := true, arrays := f.inLayers.contains "arrays", ptr := f.inLayers.contains "ptr-erasure" }
      inName f.inSteps
    tr := (addTrees tr fi (f.inSteps.map (·.id))).1
  let fo ← load { noClosure := true, arrays := f.outLayers.contains "arrays", ptr := f.outLayers.contains "ptr-erasure" }
    outName f.outSteps
  tr := (addTrees tr fo (f.outSteps.map (·.id))).1
  return upd x { st x with trees := some tr, curLine := 0, curName := "", curSrc := "" }

/-- Reads the term files and prepares the replay state (`prepare`); the
input by reference is checked against the log's header. A log that refers
to its input needs `--input` (`log.input-hash`). -/
def setup {σ : Type} (x : σ) (st : σ → St) (upd : σ → St → σ) (stepF : σ → Step → R σ)
    (m : JsonLog.Meta) (files : Option (String × ByteArray × String × ByteArray)) : R σ := do
  if let some r := m.err then throw r
  let x := upd x { st x with arrays := m.layers.contains "arrays", ptr := m.layers.contains "ptr-erasure" }
  match files with
  | none =>
    if let some i := m.input then
      throw { kind := "log.input-hash", msg := s!"the log refers to the input term file {i}: give it as --input" }
    return x
  | some (inName, din, outName, dout) =>
    if !isTerms din || !isTerms dout then
      throw { kind := "terms.format",
              msg := "--input / --output: not term files (only the terms binding is supported here)" }
    if m.input.isSome then checkHash inName din m
    let f ← readFiles din dout inName outName m.layers
    prepare x st upd stepF f inName outName m.input.isSome

end ArenaReplay.Terms
