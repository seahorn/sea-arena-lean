-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual

/-!
The `fixture` code block: a block whose text must be the text of a file under
`docs/verso/examples` (or, with `excerpt`, lines of it). The examples' term
files, logs and command outputs are files there, written by
`examples/run.py` from real runs of the tools; this block fails the build
when the manual's copy and the file differ, so the manual never shows text
that the tools did not produce.

```fixture "walk/q.in.terms"
sea-terms 1
...
```

With `excerpt`, the block's lines are runs of consecutive lines of the file,
in the file's order; a line `…` separates two runs and is shown as is.
Write it as ```` ```fixture "walk/q.elab" +excerpt ````.
-/

open Lean Elab Verso ArgParse Doc Elab Genre.Manual
open Verso.Output (Html)
open Lean.Doc.Syntax

namespace SeaArena.Manual

/-! ### Step kinds and JSON lines

The step kinds of the logs (`d`, `e`, `x`, `f`, `w`, `ack`, `q`, and `v`, `c`,
`t` of the elaborated log) have one color each, defined in `theme.css` (`.step-d`, ...).
The role `{stepKind}` names a kind in prose; the `fixture` block shows `.log` and
`.elab` files with the same colors. This is rendering only: the check of a
fixture compares the plain text. -/

/-- The step kinds that have a color. -/
def stepKinds : List String := ["d", "e", "x", "f", "q", "v", "c", "t", "w", "ack"]

inline_extension Inline.step (kind : String) where
  data := ToJson.toJson kind
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    some <| fun _ _ data content => do
      let kind := (FromJson.fromJson? data (α := String)).toOption.getD ""
      let body ← content.mapM (fun _ => pure Html.empty)
      pure (.tag "code" #[("class", s!"step step-{kind}")] (.text true kind ++ .seq body))

-- `{stepKind}`d` is the name of a step kind in prose.
@[role]
def stepKind : RoleExpanderOf Unit
  | (), inlines => do
    let #[inl] := inlines | throwError "step: expected one code literal"
    match inl with
    | `(inline| code($s)) =>
      let k := s.getString
      unless stepKinds.contains k do
        throwErrorAt s "step: unknown step kind {k}"
      ``(Verso.Doc.Inline.other (Inline.step $(quote k)) #[])
    | _ => throwErrorAt inl "step: expected a code literal"

/-- One token of a line: its CSS class and its text. -/
abbrev Tok := String × String

/-! ### Terms in prose

`{term}`and(x = 5, y)`` shows a term with light highlighting: function and
operator names, variables, numerals, punctuation. Text that is not made of
these is shown as is. -/

/-- The names of the operators that are shown as functions even without
arguments. -/
def termOps : List String :=
  ["true", "false", "not", "and", "or", "xor", "iff", "ite", "distinct", "bvadd", "bvsub",
   "bvmul", "bvneg", "bvand", "bvor", "bvxor", "bvnot", "bvshl", "bvlshr", "bvashr", "extract",
   "concat", "zero_extend", "sign_extend", "bvult", "bvule", "bvslt", "bvsle", "udiv", "urem"]

/-- Splits a term into tokens (CSS class, text); every character ends up in
some token, so the text is unchanged. -/
def termTokens (src : String) : Array Tok := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Tok := #[]
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c.isAlpha || c == '_' then
      let mut j := i
      while j < n && (cs[j]!.isAlphanum || cs[j]! == '_' || cs[j]! == '.' ||
          (cs[j]! >= '\u2080' && cs[j]! <= '\u2089')) do j := j + 1
      let w := String.ofList (cs.extract i j).toList
      let cls := if (j < n && cs[j]! == '(') || termOps.contains w then "tf" else "tv"
      out := out.push (cls, w)
      i := j
    else if c.isDigit then
      let mut j := i
      while j < n && cs[j]!.isAlphanum do j := j + 1
      out := out.push ("tn", String.ofList (cs.extract i j).toList)
      i := j
    else if c == '(' || c == ')' || c == ',' || c == '[' || c == ']' then
      out := out.push ("tp", c.toString)
      i := i + 1
    else if "=+-*/&|^~<>\u2227\u2228\u2261\u00ac\u2264\u2265".contains c then
      out := out.push ("to", c.toString)
      i := i + 1
    else
      out := out.push ("", c.toString)
      i := i + 1
  return out

inline_extension Inline.term (text : String) where
  data := ToJson.toJson text
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    some <| fun _ _ data _ => do
      let text := (FromJson.fromJson? data (α := String)).toOption.getD ""
      let toks := (termTokens text).map fun (cls, t) =>
        if cls == "" then Html.text true t
        else Html.tag "span" #[("class", cls)] (.text true t)
      pure (.tag "code" #[("class", "term")] (.seq toks))

-- `{term}`and(x = 5, y)` is a term in prose.
@[role]
def term : RoleExpanderOf Unit
  | (), inlines => do
    let #[inl] := inlines | throwError "term: expected one code literal"
    match inl with
    | `(inline| code($s)) => ``(Verso.Doc.Inline.other (Inline.term $(quote s.getString)) #[])
    | _ => throwErrorAt inl "term: expected a code literal"

/-- Splits a line into JSON tokens, or `none` when it is not made of keys,
strings, numbers, `true`, `false`, `null` and punctuation. -/
def jsonTokens (line : String) : Option (Array Tok) := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let mut out : Array Tok := #[]
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c == '"' then
      let mut j := i + 1
      let mut closed := false
      while j < n && !closed do
        if cs[j]! == '\\' then j := j + 2
        else if cs[j]! == '"' then closed := true
        else j := j + 1
      unless closed do return none
      let txt := String.ofList (cs.extract i (j + 1)).toList
      let mut k := j + 1
      while k < n && cs[k]! == ' ' do k := k + 1
      let cls := if k < n && cs[k]! == ':' then "jk" else "js"
      out := out.push (cls, txt)
      i := j + 1
    else if c.isDigit || c == '-' then
      let mut j := i + 1
      while j < n && (cs[j]!.isDigit || cs[j]! == '.' || cs[j]! == 'e' || cs[j]! == 'E' ||
          cs[j]! == '+' || cs[j]! == '-') do j := j + 1
      out := out.push ("jn", String.ofList (cs.extract i j).toList)
      i := j
    else if c == '{' || c == '}' || c == '[' || c == ']' || c == ':' || c == ',' then
      out := out.push ("jp", c.toString)
      i := i + 1
    else if c == ' ' then
      out := out.push ("", " ")
      i := i + 1
    else if c.isAlpha then
      let mut j := i
      while j < n && cs[j]!.isAlpha do j := j + 1
      let w := String.ofList (cs.extract i j).toList
      unless w == "true" || w == "false" || w == "null" do return none
      out := out.push ("jl", w)
      i := j
    else return none
  return some out

/-- The step kind of a log line: the value of the key `"t"`, if it is a
step kind with a color. -/
def lineKind (ts : Array Tok) : Option String := Id.run do
  for i in [0:ts.size] do
    if ts[i]! == ("jk", "\"t\"") then
      let some (_, v) := (ts.extract (i + 1) ts.size).find? (·.1 == "js") | return none
      let k := (v.drop 1).dropEnd 1 |>.toString
      return if stepKinds.contains k then some k else none
  return none

/-- A line with highlighting; a line that is not JSON is shown as is. -/
def jsonLineHtml (line : String) : Html :=
  match jsonTokens line with
  | none => .text true line
  | some ts =>
    let kind := lineKind ts
    let toks := ts.map fun (cls, txt) =>
      if cls == "" then Html.text true txt
      else if cls == "js" && kind.isSome && txt == s!"\"{kind.getD ""}\"" &&
          ts.any (· == ("jk", "\"t\"")) then
        Html.tag "span" #[("class", s!"js jt step-{kind.getD ""}")] (.text true txt)
      else Html.tag "span" #[("class", cls)] (.text true txt)
    let cls := match kind with
      | some k => s!"jl jl-{k}"
      | none => "jl"
    Html.tag "span" #[("class", cls)] (.seq toks)

block_extension Block.jsonLines (text : String) where
  data := ToJson.toJson text
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    some <| fun _ _ _ data _ => do
      let text := (FromJson.fromJson? data (α := String)).toOption.getD ""
      let ls := (text.splitOn "\n").filter (· != "")
      let body := ls.map fun l => Html.seq #[jsonLineHtml l, .text false "\n"]
      pure (.tag "pre" #[("class", "fixture-json")] (.seq body.toArray))

structure FixtureConfig where
  file : String
  excerpt : Bool := false

instance : FromArgs FixtureConfig DocElabM where
  fromArgs := FixtureConfig.mk <$> .positional `file .string <*> .flag `excerpt false

/-- The lines of a text, without trailing blanks and trailing empty lines. -/
def normLines (s : String) : List String :=
  let ls := (s.splitOn "\n").map fun l => l.trimAsciiEnd.toString
  (ls.reverse.dropWhile (·.isEmpty)).reverse

/-- Is `run` a run of consecutive lines of `ls` at some position at or after
`from`? Returns the position after it. -/
def findRun (ls run : List String) (start : Nat) : Option Nat := Id.run do
  let n := ls.length
  let k := run.length
  for i in [start:n + 1] do
    if i + k ≤ n && (ls.drop i).take k == run then return some (i + k)
  return none

/-- The runs of an excerpt, separated by lines `…`. -/
def runs (ls : List String) : List (List String) :=
  (ls.splitBy fun a b => (a == "…") == (b == "…")).filter fun r => r.head? != some "…"

def checkExcerpt (file shown : List String) : Bool := Id.run do
  let mut pos := 0
  for r in runs shown do
    match findRun file r pos with
    | some p => pos := p
    | none => return false
  return true

/-- The directory of the examples: `examples/` of the manual's package, the
nearest directory above the source file that has a `lakefile.lean`. -/
def examplesDir : DocElabM System.FilePath := do
  let src : System.FilePath := (← getFileName)
  let mut dir := src.parent.getD "."
  for _ in [0:4] do
    if ← (dir / "lakefile.lean").pathExists then return dir / "examples"
    dir := dir.parent.getD "."
  throwError m!"fixture: no lakefile.lean above {src}"

@[code_block]
def fixture : CodeBlockExpanderOf FixtureConfig
  | cfg, str => do
    let path := (← examplesDir) / cfg.file
    let text ← try IO.FS.readFile path
      catch e => throwError m!"fixture: cannot read {path}: {e.toMessageData}"
    let file := normLines text
    let shown := normLines str.getString
    let ok := if cfg.excerpt then checkExcerpt file shown else file == shown
    unless ok do
      throwError m!"fixture: the block differs from examples/{cfg.file}; the file is:\n{"\n".intercalate file}"
    let s := "\n".intercalate shown ++ "\n"
    if cfg.file.endsWith ".log" || cfg.file.endsWith ".elab" then
      ``(Verso.Doc.Block.other (Block.jsonLines $(quote s)) #[])
    else
      ``(Verso.Doc.Block.code $(quote s))

end SeaArena.Manual
