-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
sea-arena-elab: the untrusted elaborator (M1). Replays a JSON-lines arena
log as sea-arena-replay does, with a proof-producing union-find, and
writes the elaborated log (docs/ElaboratedLog.md), trimmed to what q needs.
-/
import ArenaReplay
open ArenaReplay

def usage : String :=
  "usage: sea-arena-elab [--allow-unchecked LABEL]... [--no-trim] [--input IN.terms --output OUT.terms] LOG -o OUT\n       sea-arena-elab --version\n"

structure Opts where
  log : Option String := none
  out : Option String := none
  allow : Array String := #[]
  trim : Bool := true
  input : Option String := none
  output : Option String := none

partial def parseArgs (as : List String) (o : Opts) : Except String Opts :=
  match as with
  | [] => .ok o
  | "--allow-unchecked" :: l :: rest => parseArgs rest { o with allow := o.allow.push l }
  | "--no-trim" :: rest => parseArgs rest { o with trim := false }
  | "-o" :: f :: rest => parseArgs rest { o with out := some f }
  | "--input" :: f :: rest => parseArgs rest { o with input := some f }
  | "--output" :: f :: rest => parseArgs rest { o with output := some f }
  | a :: rest =>
    if a.startsWith "-" || o.log.isSome then .error s!"bad argument {a}"
    else parseArgs rest { o with log := some a }

def secs (a b : Nat) : String :=
  let ms := (b - a) / 1000000
  s!"{ms / 1000}.{toString (1000 + ms % 1000) |>.drop 1}"

def peakKB : IO Nat := do
  try
    let t ← IO.FS.readFile "/proc/self/status"
    for l in t.splitOn "\n" do
      if l.startsWith "VmHWM:" then
        return (String.ofList (l.toList.filter Char.isDigit)).toNat!
    return 0
  catch _ => return 0

def kinds (c : Array Nat) : String :=
  s!"d={c[0]!} v={c[6]!} e={c[1]!} c={c[2]!} t={c[3]!} f={c[4]!} q={c[5]!}"

def main (argv : List String) : IO UInt32 := do
  if argv == ["--version"] then IO.print (ArenaReplay.versionText "sea-arena-elab"); return 0
  let o ← match parseArgs argv {} with
    | .ok o => pure o
    | .error e => IO.eprint s!"sea-arena-elab: {e}\n{usage}"; return 2
  let (some path, some outp) := (o.log, o.out) | IO.eprint usage; return 2
  let t0 ← IO.monoNanosNow
  let bytes ← try IO.FS.readBinFile path catch e =>
    IO.eprintln s!"sea-arena-elab: {e}"; return 2
  let t1 ← IO.monoNanosNow
  let files ← match o.input, o.output with
    | none, none => pure none
    | some i, some f =>
      try pure (some (i, ← IO.FS.readBinFile i, f, ← IO.FS.readBinFile f)) catch e =>
        IO.eprintln s!"sea-arena-elab: {e}"; return 2
    | _, _ => IO.eprint s!"sea-arena-elab: --input and --output go together\n{usage}"; return 2
  let init : St := { allow := o.allow.foldl (·.insert ·) {}, proofs := true }
  let r := Terms.setup (init, ({} : El)) (·.1) (fun p s => (s, p.2)) Elab.step
      (JsonLog.readMeta bytes) files >>= fun x =>
    JsonLog.fold bytes x Elab.step >>= fun (s, el) => do
    let s ← s.finish
    pure (s, el)
  match r with
  | .error r =>
    IO.println s!"error: [{r.kind}] {r.msg}\nverdict: rejected"
    return 1
  | .ok (s, el) =>
    -- every node of an elaborated log has a known sort
    let unk := ((List.range s.op.size).filter fun n => s.defined n && s.sort[n]! == sUnk).toArray
    let el := if unk.isEmpty then el else
      { el with issues := el.issues.push (s!"{unk.size} nodes of the unknown sort ? (first: {unk.toList.take 5}); the term files (--input / --output) fix them") }
    if !el.issues.isEmpty then
      IO.println s!"error: [elab.unsupported] {el.issues[0]!} ({el.issues.size} issues)\nverdict: unsupported"
      return 3
    let t2 ← IO.monoNanosNow
    let all := ByteArray.mk (Array.replicate el.out.size 1)
    let keep := if o.trim then Elab.trim s el else all
    let t3 ← IO.monoNanosNow
    let h ← IO.FS.Handle.mk outp .write
    let m := JsonLog.readMeta bytes
    let input := match m.input, m.inputHash with
      | some f, some hh => some (f, hh)
      | _, _ => none
    let nb ← Elab.write s el keep h input
    h.flush
    let t4 ← IO.monoNanosNow
    let ca := Elab.counts el all
    let ck := Elab.counts el keep
    IO.println s!"input: steps d={s.nD} e={s.nE} x={s.nX} merges={s.nMerges} f={s.nF} bytes={bytes.size}"
    IO.println s!"elab.all: {kinds ca}"
    IO.println s!"elab.kept: {kinds ck}"
    IO.println s!"elab.views: steps={el.nViews} entries={el.nViewEntries}"
    IO.println s!"elab.bytes: {nb}"
    IO.println "verdict: elaborated"
    IO.println s!"time.read: {secs t0 t1}\ntime.elab: {secs t1 t2}\ntime.trim: {secs t2 t3}\ntime.write: {secs t3 t4}\nmem.peak-kb: {← peakKB}"
    return 0
