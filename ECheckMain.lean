-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
sea-arena-echeck: the checker of elaborated logs, in the shape of M2 (no
proofs): an id -> term map and local checks, no union-find.
-/
import ArenaReplay
open ArenaReplay

def secs (a b : Nat) : String :=
  let ms := (b - a) / 1000000
  s!"{ms / 1000}.{toString (1000 + ms % 1000) |>.drop 1}"

def kv (m : Std.HashMap String Nat) : String :=
  let l := m.toList.toArray.qsort (fun a b => a.1 < b.1)
  String.join (l.toList.map fun (k, v) => s!" {k}={v}")

def peakKB : IO Nat := do
  try
    let t ← IO.FS.readFile "/proc/self/status"
    for l in t.splitOn "\n" do
      if l.startsWith "VmHWM:" then
        return (String.ofList (l.toList.filter Char.isDigit)).toNat!
    return 0
  catch _ => return 0

def main (argv : List String) : IO UInt32 := do
  if argv == ["--version"] then IO.print (ArenaReplay.versionText "sea-arena-echeck"); return 0
  let usage := "usage: sea-arena-echeck --input IN.terms --output OUT.terms ELAB_LOG\n       sea-arena-echeck --unbound ELAB_LOG   (the steps alone: no claim; verdict unbound)\n       sea-arena-echeck --version\n       exit code: 0 partial, 1 rejected, 2 usage or unreadable file, 3 unbound (no claim)\n"
  let (files, path) ← match argv with
    | ["--unbound", p] => pure (none, p)
    | ["--input", i, "--output", o, p] => pure (some (i, o), p)
    | ["--output", o, "--input", i, p] => pure (some (i, o), p)
    | _ => IO.eprint usage; return 2
  let t0 ← IO.monoNanosNow
  let bytes ← try IO.FS.readBinFile path catch e =>
    IO.eprintln s!"sea-arena-echeck: {e}"; return 2
  let files ← match files with
    | none => pure none
    | some (i, o) => try
        pure (some ({ inName := i, inData := ← IO.FS.readBinFile i,
                      outName := o, outData := ← IO.FS.readBinFile o } : ECheck.Files))
      catch e => IO.eprintln s!"sea-arena-echeck: {e}"; return 2
  let t1 ← IO.monoNanosNow
  let r := ECheck.run bytes files
  let t2 ← IO.monoNanosNow
  let rc : UInt32 ← match r with
    | .error r =>
      IO.println s!"error: [{r.kind}] {r.msg}\nverdict: rejected"
      pure 1
    | .ok c =>
      IO.println s!"steps:{kv c.n}"
      IO.println s!"classes:{kv c.byClass}"
      IO.println s!"unchecked:{kv c.unchecked}"
      let un := (c.unchecked.toList.map (·.1)).toArray.qsort (· < ·)
      let why := if un.isEmpty then "every step checked" else "unchecked: " ++ ", ".intercalate un.toList
      match files with
      | some f =>
        IO.println s!"binding: {c.qin.size} roots; input {f.inName} ({if c.byRef then "by reference: root ids" else "trees"}), output {f.outName} (trees)"
        IO.println s!"claim: {f.inName} is equivalent to {f.outName} ({why})"
      | none =>
        IO.println "binding: none (--unbound)"
        IO.println s!"claim: none: the steps are checked, the roots are bound to no file ({why})"
      match files with
      | some _ => IO.println "verdict: partial"; pure 0
      | none => IO.println "verdict: unbound"; pure 3
  IO.println s!"time.read: {secs t0 t1}\ntime.check: {secs t1 t2}\nmem.peak-kb: {← peakKB}"
  return rc
