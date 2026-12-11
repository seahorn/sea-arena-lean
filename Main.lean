-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
sea-arena-replay: untrusted compiled replay of arena certificate logs (M0).
See docs/Replay.md.
-/
import ArenaReplay
open ArenaReplay

def usage : String :=
  "usage: sea-arena-replay [--allow-unchecked LABEL]... [--parse-only] [--input IN.terms --output OUT.terms] LOG\n       sea-arena-replay --version\n"

structure Opts where
  log : Option String := none
  allow : Array String := #[]
  parseOnly : Bool := false
  input : Option String := none
  output : Option String := none

partial def parseArgs (as : List String) (o : Opts) : Except String Opts :=
  match as with
  | [] => .ok o
  | "--allow-unchecked" :: l :: rest => parseArgs rest { o with allow := o.allow.push l }
  | "--parse-only" :: rest => parseArgs rest { o with parseOnly := true }
  | "--input" :: f :: rest => parseArgs rest { o with input := some f }
  | "--output" :: f :: rest => parseArgs rest { o with output := some f }
  | a :: rest =>
    if a.startsWith "-" || o.log.isSome then .error s!"bad argument {a}"
    else parseArgs rest { o with log := some a }

def peakKB : IO Nat := do
  try
    let t ← IO.FS.readFile "/proc/self/status"
    for l in t.splitOn "\n" do
      if l.startsWith "VmHWM:" then
        let d := (l.toList.filter Char.isDigit)
        return (String.ofList d).toNat!
    return 0
  catch _ => return 0

def secs (a b : Nat) : String :=
  let ms := (b - a) / 1000000
  s!"{ms / 1000}.{toString (1000 + ms % 1000) |>.drop 1}"

def kv (m : Std.HashMap String Nat) : String :=
  let l := m.toList.toArray.qsort (fun a b => a.1 < b.1)
  String.join (l.toList.map fun (k, v) => s!" {k}={v}")

def main (argv : List String) : IO UInt32 := do
  if argv == ["--version"] then IO.print (ArenaReplay.versionText "sea-arena-replay"); return 0
  let o ← match parseArgs argv {} with
    | .ok o => pure o
    | .error e => IO.eprint s!"sea-arena-replay: {e}\n{usage}"; return 2
  let some path := o.log | IO.eprint usage; return 2
  let t0 ← IO.monoNanosNow
  let bytes ← try IO.FS.readBinFile path catch e =>
    IO.eprintln s!"sea-arena-replay: {e}"; return 2
  let t1 ← IO.monoNanosNow
  if o.parseOnly then
    let r := JsonLog.fold bytes (0 : Nat) fun n _ => pure (n + 1)
    let t2 ← IO.monoNanosNow
    match r with
    | .ok n => IO.println s!"parsed: {n} steps"
    | .error r => IO.println s!"error: [{r.kind}] {r.msg}"
    IO.println s!"time.read: {secs t0 t1}\ntime.parse: {secs t1 t2}\nmem.peak-kb: {← peakKB}"
    return 0
  let files ← match o.input, o.output with
    | none, none => pure none
    | some i, some f =>
      try pure (some (i, ← IO.FS.readBinFile i, f, ← IO.FS.readBinFile f)) catch e =>
        IO.eprintln s!"sea-arena-replay: {e}"; return 2
    | _, _ => IO.eprint s!"sea-arena-replay: --input and --output go together\n{usage}"; return 2
  let init : St := { allow := o.allow.foldl (·.insert ·) {} }
  let r := Terms.setup init id (fun _ s => s) St.step (JsonLog.readMeta bytes) files >>= fun init =>
    JsonLog.fold bytes init St.step >>= St.finish
  let t2 ← IO.monoNanosNow
  let rc : UInt32 ← match r with
    | .error r =>
      IO.println s!"error: [{r.kind}] {r.msg}\nverdict: rejected"
      pure 1
    | .ok s =>
      IO.println s!"steps: d={s.nD} e={s.nE} x={s.nX} merges={s.nMerges} patches={s.nPatches} f={s.nF}"
      let cls := s.byClass.toList.toArray.qsort (fun a b => a.1 < b.1)
      for (c, n) in cls do IO.println s!"rule.{c}: {n}"
      if !s.skipped.isEmpty then IO.println s!"unchecked.m0:{kv s.skipped}"
      let nun := s.unchecked.fold (fun a _ v => a + v) 0
      IO.println s!"unchecked: {nun}{kv s.unchecked}"
      if s.nRid > 0 then IO.println s!"programs: replayed=0 builtin=0 unchecked={s.nRid}"
      let prem := s.premises.toList.toArray.qsort (· < ·)
      IO.println s!"premises: {if prem.isEmpty then "none" else " ".intercalate prem.toList}"
      let (minOf, ncls, h) := s.classDigest
      let q := s.query.get!
      let cm (n : Nat) : String := toString (minOf[(s.find n.toUInt32).toNat]!)
      IO.println s!"qroots: in={",".intercalate (q.ins.toList.map cm)} out={",".intercalate (q.outs.toList.map cm)}"
      let hx := (Nat.toDigits 16 h.toNat)
      IO.println s!"classes: {ncls} digest={String.ofList (List.replicate (16 - hx.length) '0' ++ hx)}"
      if s.hidden.isSome || s.hiddenOut.isSome then
        let hs := (s.hidden.getD #[]).map fun (t, srt) => s!"{hiddenName s.atomText[t.toNat]!}:{sortName srt}"
        IO.println s!"hidden: {" ".intercalate (hs.qsort (· < ·)).toList}"
      if let some h := s.hiddenOut then
        let hs := h.map fun (t, srt) => s!"{hiddenName s.atomText[t.toNat]!}:{sortName srt}"
        IO.println s!"hidden-out: {" ".intercalate (hs.qsort (· < ·)).toList}"
      IO.println (if s.hiddenOut.isSome then
        "claim: each input root reaches its output root's class by classes and weak edges (exists hidden-out . output <=> exists hidden . input)"
        else if s.hidden.isSome then
        "claim: each input root reaches its output root's class by classes and weak edges (output <=> exists hidden . input)"
        else if files.isSome then
        "claim: each input root is in its output root's class (sorts fixed by the term files; the roots are not bound to them)"
        else "claim: each input root is in its output root's class (unbound: no binding to the queries)")
      IO.println "verdict: partial"
      pure 0
  IO.println s!"time.read: {secs t0 t1}\ntime.check: {secs t1 t2}\nmem.peak-kb: {← peakKB}"
  return rc
