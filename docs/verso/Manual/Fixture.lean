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

namespace SeaArena.Manual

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
    ``(Verso.Doc.Block.code $(quote s))

end SeaArena.Manual
