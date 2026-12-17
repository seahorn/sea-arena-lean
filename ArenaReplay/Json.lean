-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
A small JSON scanner over a byte buffer, for JSON-lines logs.

It parses one object per line into fixed slots for the keys the log reader
knows (`Key`); values of other keys are parsed (validated) and dropped.
Integer arrays get their own constructor so that the common `args` lists do
not allocate one value per element.
-/
namespace ArenaReplay.Json

inductive JVal where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | float
  | str (s : String)
  | ints (a : Array Int)
  | arr (a : Array JVal)
  | obj
  deriving Inhabited

/-- The keys the log reader reads; `keyNames[k]` is the key text. -/
def keyNames : Array String := #[
  "t", "version", "rules", "id", "op", "sort", "opaque", "text", "val",
  "hi", "lo", "args", "a", "b", "rule", "hints", "class", "rid", "bind",
  "adv", "assume", "oblige", "into", "in", "out", "atom", "ints",
  "view", "chain", "by", "of", "input", "input-hash", "e", "var", "defs", "layers", "ext",
  "body", "arrays", "reads", "lemmas"]

namespace Key
def t := 0
def version := 1
def rules := 2
def id := 3
def op := 4
def sort := 5
def opaque_ := 6
def text := 7
def val := 8
def hi := 9
def lo := 10
def args := 11
def a := 12
def b := 13
def rule := 14
def hints := 15
def class_ := 16
def rid := 17
def bind := 18
def adv := 19
def assume := 20
def oblige := 21
def into := 22
def in_ := 23
def out := 24
def atom := 25
def ints := 26
def view := 27
def chain := 28
def by_ := 29
def of := 30
def input := 31
def inputHash := 32
def e := 33
def var := 34
def defs := 35
def layers := 36
def ext := 37
def body := 38
def arrays := 39
def reads := 40
def lemmas := 41
end Key

def keyBytes : Array ByteArray := keyNames.map String.toUTF8

abbrev Fields := Array (Option JVal)

abbrev P := Except String

@[inline] def isWs (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

partial def skipWs (b : ByteArray) (i stop : Nat) : Nat :=
  if i < stop && isWs b[i]! then skipWs b (i + 1) stop else i

/-- b[s, s + n) equals kb[0, n). A pure loop (no allocation). -/
partial def bytesEq (b kb : ByteArray) (s j n : Nat) : Bool :=
  if j >= n then true
  else if kb[j]! != b[s + j]! then false
  else bytesEq b kb s (j + 1) n

partial def keyFrom (b : ByteArray) (s n k : Nat) : Nat :=
  if k >= keyBytes.size then k
  else
    let kb := keyBytes[k]!
    if kb.size == n && bytesEq b kb s 0 n then k else keyFrom b s n (k + 1)

/-- The index of the key b[s, e), or `keyNames.size` if unknown. -/
def keyIndex (b : ByteArray) (s e : Nat) : Nat := keyFrom b s (e - s) 0

def hexVal (c : UInt8) : Option Nat :=
  if c >= 48 && c <= 57 then some (c - 48).toNat
  else if c >= 97 && c <= 102 then some (c - 87).toNat
  else if c >= 65 && c <= 70 then some (c - 55).toNat
  else none

def hex4 (b : ByteArray) (i stop : Nat) : P Nat := do
  if i + 4 > stop then throw "truncated \\u escape"
  let mut v := 0
  for j in [0:4] do
    match hexVal b[i + j]! with
    | some d => v := v * 16 + d
    | none => throw "bad \\u escape"
  return v

def pushUtf8 (out : ByteArray) (c : Nat) : ByteArray :=
  if c < 0x80 then out.push c.toUInt8
  else if c < 0x800 then
    (out.push (0xC0 + c / 64).toUInt8).push (0x80 + c % 64).toUInt8
  else if c < 0x10000 then
    ((out.push (0xE0 + c / 4096).toUInt8).push (0x80 + (c / 64) % 64).toUInt8).push
      (0x80 + c % 64).toUInt8
  else
    (((out.push (0xF0 + c / 262144).toUInt8).push (0x80 + (c / 4096) % 64).toUInt8).push
      (0x80 + (c / 64) % 64).toUInt8).push (0x80 + c % 64).toUInt8

/-- The end of the string token starting at b[i] = '"' (index of the closing
quote) and whether it has escapes. -/
partial def scanString (b : ByteArray) (i stop : Nat) (esc : Bool) : P (Nat × Bool) :=
  if i >= stop then throw "unterminated string"
  else
    let c := b[i]!
    if c == 34 then pure (i, esc)
    else if c == 92 then scanString b (i + 2) stop true
    else if c < 32 then throw "control character in string"
    else scanString b (i + 1) stop esc

partial def unescape (b : ByteArray) (i stop : Nat) (out : ByteArray) : P ByteArray := do
  if i >= stop then return out
  let c := b[i]!
  if c != 92 then return ← unescape b (i + 1) stop (out.push c)
  if i + 1 >= stop then throw "bad escape"
  let d := b[i + 1]!
  match d with
  | 34 => unescape b (i + 2) stop (out.push 34)
  | 92 => unescape b (i + 2) stop (out.push 92)
  | 47 => unescape b (i + 2) stop (out.push 47)
  | 98 => unescape b (i + 2) stop (out.push 8)
  | 102 => unescape b (i + 2) stop (out.push 12)
  | 110 => unescape b (i + 2) stop (out.push 10)
  | 114 => unescape b (i + 2) stop (out.push 13)
  | 116 => unescape b (i + 2) stop (out.push 9)
  | 117 =>
    let u ← hex4 b (i + 2) stop
    if u >= 0xD800 && u < 0xDC00 && i + 12 <= stop && b[i + 6]! == 92 && b[i + 7]! == 117 then
      let l ← hex4 b (i + 8) stop
      if l >= 0xDC00 && l < 0xE000 then
        return ← unescape b (i + 12) stop
          (pushUtf8 out (0x10000 + (u - 0xD800) * 1024 + (l - 0xDC00)))
    unescape b (i + 6) stop (pushUtf8 out u)
  | _ => throw "bad escape"

/-- A string token at b[i] = '"': its text and the index after it. -/
def parseString (b : ByteArray) (i stop : Nat) : P (String × Nat) := do
  let (e, esc) ← scanString b (i + 1) stop false
  let raw ← if esc then unescape b (i + 1) e .empty else pure (b.extract (i + 1) e)
  match String.fromUTF8? raw with
  | some s => return (s, e + 1)
  | none => throw "string is not UTF-8"

@[inline] def isDigit (c : UInt8) : Bool := c >= 48 && c <= 57

partial def digits (b : ByteArray) (i stop : Nat) (acc : Nat) : Nat × Nat :=
  if i < stop && isDigit b[i]! then digits b (i + 1) stop (acc * 10 + (b[i]! - 48).toNat)
  else (acc, i)

/-- A number token: an integer, or a float (fraction or exponent; dropped). -/
def parseNumber (b : ByteArray) (i stop : Nat) : P (JVal × Nat) := do
  let neg := i < stop && b[i]! == 45
  let j := if neg then i + 1 else i
  if !(j < stop && isDigit b[j]!) then throw "bad number"
  if b[j]! == 48 && j + 1 < stop && isDigit b[j + 1]! then throw "leading zero"
  let (v, k) := digits b j stop 0
  let mut k := k
  let mut isFloat := false
  if k < stop && b[k]! == 46 then
    let (_, k2) := digits b (k + 1) stop 0
    if k2 == k + 1 then throw "bad fraction"
    k := k2
    isFloat := true
  if k < stop && (b[k]! == 101 || b[k]! == 69) then
    let mut k3 := k + 1
    if k3 < stop && (b[k3]! == 43 || b[k3]! == 45) then k3 := k3 + 1
    let (_, k4) := digits b k3 stop 0
    if k4 == k3 then throw "bad exponent"
    k := k4
    isFloat := true
  if isFloat then return (.float, k)
  return (.int (if neg then -(v : Int) else v), k)

def lit (b : ByteArray) (i stop : Nat) (s : String) : Bool := Id.run do
  let t := s.toUTF8
  if i + t.size > stop then return false
  for j in [0:t.size] do
    if b[i + j]! != t[j]! then return false
  return true

/-- The fast path of an array of integers after '[': `int (, int)* ]` with
blanks; `none` on anything else (fraction, exponent, non-integer element,
leading zero), and the general parser takes over. A pure loop. -/
partial def parseInts (b : ByteArray) (i stop : Nat) (acc : Array Int) : Option (Array Int × Nat) :=
  let i := skipWs b i stop
  if i >= stop then none
  else
    let neg := b[i]! == 45
    let j := if neg then i + 1 else i
    if !(j < stop && isDigit b[j]!) then none
    else if b[j]! == 48 && j + 1 < stop && isDigit b[j + 1]! then none
    else
      let (v, k) := digits b j stop 0
      if k < stop && (b[k]! == 46 || b[k]! == 101 || b[k]! == 69) then none
      else
        let acc := acc.push (if neg then -(v : Int) else v)
        let k := skipWs b k stop
        if k >= stop then none
        else if b[k]! == 93 then some (acc, k + 1)
        else if b[k]! == 44 then parseInts b (k + 1) stop acc
        else none

mutual
partial def parseValue (b : ByteArray) (i stop : Nat) : P (JVal × Nat) := do
  let i := skipWs b i stop
  if i >= stop then throw "missing value"
  let c := b[i]!
  if c == 34 then
    let (s, j) ← parseString b i stop
    return (.str s, j)
  if c == 45 || isDigit c then return ← parseNumber b i stop
  if c == 91 then return ← parseArray b (i + 1) stop
  if c == 123 then
    let j ← skipObject b (i + 1) stop
    return (.obj, j)
  if lit b i stop "true" then return (.bool true, i + 4)
  if lit b i stop "false" then return (.bool false, i + 5)
  if lit b i stop "null" then return (.null, i + 4)
  throw "unexpected character"

/-- After '['. Integer elements stay in an `Int` array until a non-integer
appears. -/
partial def parseArray (b : ByteArray) (i stop : Nat) : P (JVal × Nat) := do
  let mut i := skipWs b i stop
  if i < stop && b[i]! == 93 then return (.ints #[], i + 1)
  if let some (a, j) := parseInts b i stop #[] then return (.ints a, j)
  let mut is : Array Int := #[]
  let mut vs : Array JVal := #[]
  let mut allInt := true
  repeat
    let (v, j) ← parseValue b i stop
    match v, allInt with
    | .int n, true => is := is.push n
    | v, true =>
      allInt := false
      vs := is.map JVal.int
      vs := vs.push v
    | v, false => vs := vs.push v
    i := skipWs b j stop
    if i >= stop then throw "unterminated array"
    if b[i]! == 93 then break
    if b[i]! != 44 then throw "expected , or ]"
    i := i + 1
  return (if allInt then .ints is else .arr vs, i + 1)

/-- After '{' of a nested object: validates it and returns the index after
the closing brace. -/
partial def skipObject (b : ByteArray) (i stop : Nat) : P Nat := do
  let mut i := skipWs b i stop
  if i < stop && b[i]! == 125 then return i + 1
  repeat
    i := skipWs b i stop
    if !(i < stop && b[i]! == 34) then throw "expected a key"
    let (_, j) ← parseString b i stop
    i := skipWs b j stop
    if !(i < stop && b[i]! == 58) then throw "expected :"
    let (_, j) ← parseValue b (i + 1) stop
    i := skipWs b j stop
    if i >= stop then throw "unterminated object"
    if b[i]! == 125 then break
    if b[i]! != 44 then throw "expected , or }"
    i := i + 1
  return i + 1
end

/-- The top-level object of b[i, stop): the known keys' values by `Key`
index; `none` if the line is a JSON value other than an object. -/
def parseLine (b : ByteArray) (i stop : Nat) : P (Option Fields) := do
  let mut i := skipWs b i stop
  if !(i < stop && b[i]! == 123) then
    let (_, j) ← parseValue b i stop
    if skipWs b j stop != stop then throw "extra data"
    return none
  i := skipWs b (i + 1) stop
  let mut f : Fields := Array.replicate keyNames.size none
  if i < stop && b[i]! == 125 then
    i := i + 1
  else
    repeat
      i := skipWs b i stop
      if !(i < stop && b[i]! == 34) then throw "expected a key"
      let (e, esc) ← scanString b (i + 1) stop false
      let k ← if esc then do
          let (s, _) ← parseString b i stop
          let sb := s.toUTF8
          pure (keyIndex sb 0 sb.size)
        else pure (keyIndex b (i + 1) e)
      i := skipWs b (e + 1) stop
      if !(i < stop && b[i]! == 58) then throw "expected :"
      let (v, j) ← parseValue b (i + 1) stop
      if k < f.size then f := f.set! k (some v)
      i := skipWs b j stop
      if i >= stop then throw "unterminated object"
      if b[i]! == 125 then
        i := i + 1
        break
      if b[i]! != 44 then throw "expected , or }"
      i := i + 1
  if skipWs b i stop != stop then throw "extra data"
  return some f

end ArenaReplay.Json
