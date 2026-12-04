-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
sea-arena-solve: a certified decision procedure for one term file
(docs/Backend.md). It reads the file
(`Terms.read`, `Sem.ofFile`, `loadSteps`), builds the formula "the roots
hold" (`V.rootsFormula`: the fallback's encoding, local constraints,
numerals as constants, the nodes of sort bv that have an expression and
the Boolean connectives and predicates expanded in their readers,
`V.expand`, a Boolean node at most `--bool-share` walks deep, `V.boolKeep`;
`--no-expand`: one variable per node but the constants), bit-blasts it with Std (`BVLogicalExpr.bitblast`,
`relabelNat'`, `AIG.toCNF`), runs CaDiCaL (untrusted), and

- unsat: parses CaDiCaL's LRAT proof, trims it (Lean's `LRAT.trim`,
  untrusted, as bv_decide does) and checks it with Std's verified
  checker (`LRAT.check`). Accepted: `V.solve_unsat_sound` (the roots are
  false together under every interpretation).
- sat: reads CaDiCaL's model, builds an interpretation from the bits of
  the atoms' variables and evaluates every node (`V.evalNodes`, `Sem.evalOp`
  per node). Accepted: `V.solve_sat_sound` (the roots are true under it).

A failed LRAT check or model check is reported as such (verdict
`unknown`, exit 1): either is a bug in an untrusted part (solver,
encoding of the model), never a wrong verdict.
-/
import ArenaReplay
import Std.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim
open ArenaReplay ArenaReplay.Sem Std.Tactic.BVDecide Std.Sat

def cadicalPath : IO String := do
  if let some p ← IO.getEnv "ARENA_CADICAL" then return p
  if let some home ← IO.getEnv "HOME" then
    let p := s!"{home}/.elan/toolchains/leanprover--lean4---v{Lean.versionString}/bin/cadical"
    if ← System.FilePath.pathExists p then return p
  return "cadical"

/-- A child that dies with this process (`setpriv --pdeathsig KILL`, as
sea-arena-vcheck). -/
def dieWithParent (cmd : String) (args : Array String) : IO (String × Array String) := do
  let sp := "/usr/bin/setpriv"
  if ← System.FilePath.pathExists sp then return (sp, #["--pdeathsig", "KILL", "--", cmd] ++ args)
  return (cmd, args)

def tryRemove (p : System.FilePath) : IO Unit :=
  try IO.FS.removeFile p catch _ => pure ()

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

/-- The model of CaDiCaL's `v` lines: DIMACS variable -> value. -/
def parseModel (out : String) : Std.HashMap Nat Bool := Id.run do
  let mut m : Std.HashMap Nat Bool := {}
  for l in out.splitOn "\n" do
    if l.startsWith "v " then
      for w in (l.drop 2).toString.splitOn " " do
        if w.isEmpty then continue
        if w.startsWith "-" then
          if let some v := (w.drop 1).toString.toNat? then m := m.insert v false
        else if let some v := w.toNat? then
          if v != 0 then m := m.insert v true
  return m

/-- The value of bit `idx` of node m's variable of width w in the model
(DIMACS variable = AIG atom + AIG size + 1, as `AIG.toCNF` and `dimacs`
number them); absent: false. -/
def bitIn (model : Std.HashMap Nat Bool) (map : Std.HashMap BVBit Nat) (aigSize w m i : Nat) (h : i < w) : Bool :=
  match map[(BVBit.mk (w := w) m ⟨i, h⟩)]? with
  | some a => model.getD (a + aigSize + 1) false
  | none => false

def bvIn (model : Std.HashMap Nat Bool) (map : Std.HashMap BVBit Nat) (aigSize w m : Nat) : BitVec w :=
  BitVec.ofNat w <| (List.finRange w).foldr (fun i acc => 2 * acc + (if bitIn model map aigSize w m i.1 i.2 then 1 else 0)) 0

/-- The interpretation of a model: each atom (name, sort) the value of its
first node's variable; `other` is `Unit`; foreign functions constant. -/
def modelInterp (vals : Std.HashMap (String × Srt) (Arg Unit)) : Interp :=
  { U := Unit, elem := (), deq := inferInstance,
    atom := fun name s => match vals[(name, s)]? with
      | some v => v.as s
      | none => default
    fn := fun _ _ _ => default }

structure Opts where
  satLimit : Option Nat := none
  trim : Bool := true
  keepCnf : Option String := none
  /-- Tests only: flip every bit of the model, drop the last step of the
  proof; the checks must then reject (verdict unknown, exit 1). -/
  corrupt : Bool := false
  /-- Expand the nodes of sort bv that have an expression, and the Boolean
  nodes `boolDef` expresses (`V.expand`). -/
  expand : Bool := true
  /-- At most this many expansions nested in one expression (`V.expand`;
  not tuned: far below a stack overflow of the bit-blaster's recursion). -/
  expandDepth : Nat := 4096
  /-- Expand a Boolean node when the bit-blaster would walk its expression
  at most this many times (`V.boolKeep`; 0: no Boolean expansion of a
  node reachable from the roots). Not tuned (docs/Backend.md, "Boolean expansions"). -/
  boolShare : Nat := 16

def usage : String :=
  "usage: sea-arena-solve [--sat-limit SECONDS] [--no-trim] [--no-expand] [--expand-depth D] [--bool-share T] [--keep-cnf PATH] [--test-corrupt] FILE.terms\n       sea-arena-solve --version\n" ++
  "  verdict unsat (exit 20), sat (exit 10), unknown (exit 0: the SAT limit; exit 1: a check failed), usage or unreadable file (exit 2)\n"

def parseArgs : Opts → List String → Option (Opts × String)
  | o, "--sat-limit" :: n :: r => n.toNat?.bind fun k => parseArgs { o with satLimit := if k == 0 then none else some k } r
  | o, "--no-trim" :: r => parseArgs { o with trim := false } r
  | o, "--no-expand" :: r => parseArgs { o with expand := false } r
  | o, "--expand-depth" :: n :: r => n.toNat?.bind fun k => parseArgs { o with expandDepth := k } r
  | o, "--bool-share" :: n :: r => n.toNat?.bind fun k => parseArgs { o with boolShare := k } r
  | o, "--keep-cnf" :: p :: r => parseArgs { o with keepCnf := some p } r
  | o, "--test-corrupt" :: r => parseArgs { o with corrupt := true } r
  | o, [f] => some (o, f)
  | _, _ => none

/-- A line, flushed (a run killed by its time limit keeps its lines). -/
def say (s : String) : IO Unit := do
  let o ← IO.getStdout
  o.putStrLn s
  o.flush

def main (argv : List String) : IO UInt32 := do
  if argv == ["--version"] then IO.print (ArenaReplay.versionText "sea-arena-solve"); return 0
  let some (opts, path) := parseArgs {} argv | IO.eprint usage; return 2
  let t0 ← IO.monoNanosNow
  let data ← try IO.FS.readBinFile path catch e => IO.eprintln s!"sea-arena-solve: {e}"; return 2
  -- read: the trusted reader and conversion, the store
  let (steps, roots) ← match Terms.read data path with
    | .ok x => pure x
    | .error r => say s!"error: [{r.kind}] {r.msg}"; return 2
  let tf ← match ofFile steps roots with
    | .ok t => pure t
    | .error m => say s!"error: [terms.format] {m}"; return 2
  let S ← match V.loadSteps {} steps.toList with
    | .ok S => pure S
    | .error r => say s!"error: [{r.kind}] {r.msg}"; return 2
  if !V.rootsBool S roots.toList then say "error: [terms.format] a root is not of sort bool"; return 2
  let t1 ← IO.monoNanosNow
  -- encode
  -- the nodes in file order (a node's arguments before it): the order of the expansion
  let order := if opts.expand then steps.toList.map (·.id) else []
  let enc ← IO.lazyPure fun _ => V.rootsFormula S roots.toList order opts.expandDepth opts.boolShare
  let some (φ, g) := enc | say "error: [solve.encode] a node is not in the store"; return 2
  let t2 ← IO.monoNanosNow
  let ex := V.expand S (V.keepOf S roots.toList order opts.boolShare) opts.expandDepth order ({}, {})
  let nExpB := ex.1.fold (fun k _ x => match x with | .b _ => k + 1 | _ => k) 0
  let nExp := ex.1.size - nExpB
  let maxDepth := ex.2.fold (fun m _ d => max m d) 0
  -- an expanded node's constraint is `true` (`V.nodeC`): not counted
  let nCs := g.cs.foldl (fun k c => match c with | .const true => k | _ => k + 1) 0
  say s!"solve.nodes: file={S.size} roots={roots.size} formula={g.seen.size} constraints={nCs} expanded={nExp} expanded-bool={nExpB} bool-share={opts.boolShare} expand-depth={maxDepth} atoms={g.atoms.size} apps={g.apps.size} terms={tf.length}"
  -- bit-blast
  let entry ← IO.lazyPure fun _ => φ.bitblast
  let aigBlast := entry.aig.decls.size
  let t3 ← IO.monoNanosNow
  -- relabel, CNF
  let (e2, map) ← IO.lazyPure fun _ => entry.relabelNat'
  let cnf ← IO.lazyPure fun _ => AIG.toCNF e2
  let nCl := cnf.clauses.size
  let t4 ← IO.monoNanosNow
  let aigSize := e2.aig.decls.size
  -- DIMACS and the SAT call
  let (h, cnfPath) ← IO.FS.createTempFile
  let (h2, proofPath) ← IO.FS.createTempFile
  let dim ← IO.lazyPure fun _ => cnf.dimacs
  let nVars := ((dim.takeWhile (· != '\n')).toString.splitOn " ")[2]?.bind String.toNat? |>.getD 0
  h.putStr dim
  h.flush
  h2.flush
  if let some p := opts.keepCnf then IO.FS.writeFile p dim
  let t5 ← IO.monoNanosNow
  say s!"solve.size: aig={aigBlast} cnf-vars={nVars} cnf-clauses={nCl}"
  say s!"time.read: {secs t0 t1}\ntime.encode: {secs t1 t2}\ntime.bitblast: {secs t2 t3}\ntime.cnf: {secs t3 t4}\ntime.dimacs: {secs t4 t5}"
  let lim := match opts.satLimit with
    | some n => #["-t", toString n]
    | none => #[]
  let (cmd, args) ← dieWithParent (← cadicalPath)
    (#[cnfPath.toString, proofPath.toString, "--lrat", "--binary=true", "--quiet", "--shrink=0", "--unsat"] ++ lim)
  let out ← IO.Process.output { cmd := cmd, args := args }
  let t6 ← IO.monoNanosNow
  say s!"time.sat: {secs t5 t6}"
  let mut rc : UInt32 := 0
  try
    if out.exitCode == 20 then
      let bytes ← IO.FS.readBinFile proofPath
      let parsed ← IO.lazyPure fun _ => LRAT.parseLRATProof bytes
      let t7 ← IO.monoNanosNow
      match parsed with
      | .error e =>
        say s!"error: [solve.lrat-parse] {e}\nverdict: unknown"
        rc := 1
      | .ok proof =>
        let trimmed ← IO.lazyPure fun _ => if opts.trim then Lean.Meta.Tactic.BVDecide.LRAT.trim proof else .ok proof
        let t8 ← IO.monoNanosNow
        match trimmed with
        | .error e =>
          say s!"time.lrat-parse: {secs t6 t7}\nerror: [solve.lrat-trim] {e}\nverdict: unknown"
          rc := 1
        | .ok p =>
          let p := if opts.corrupt then p.pop else p
          let ok ← IO.lazyPure fun _ => LRAT.check p cnf
          let t9 ← IO.monoNanosNow
          say s!"solve.lrat: bytes={bytes.size} steps={proof.size} trimmed={p.size}"
          say s!"time.lrat-parse: {secs t6 t7}\ntime.lrat-trim: {secs t7 t8}\ntime.lrat-check: {secs t8 t9}"
          if ok then
            say s!"claim: the roots of {path} are unsatisfiable (V.solve_unsat_sound)\nverdict: unsat"
            rc := 20
          else
            say "error: [solve.lrat-check] the LRAT proof does not check\nverdict: unknown"
            rc := 1
    else if out.exitCode == 10 then
      let model ← IO.lazyPure fun _ => parseModel out.stdout
      let model := if opts.corrupt then model.map fun _ b => !b else model
      let mut vals : Std.HashMap (String × Srt) (Arg Unit) := {}
      for ((name, s), m) in g.atoms.toList do
        let v : Arg Unit := match s with
          | .bool => ⟨.bool, bitIn model map aigSize 1 m 0 (by decide)⟩
          | .bv w => ⟨.bv w, bvIn model map aigSize w m⟩
          | .other => ⟨.other, ()⟩
        vals := vals.insert (name, s) v
      let I := modelInterp vals
      let M ← IO.lazyPure fun _ => V.evalNodes I S steps.toList {}
      let ok := match M with
        | some M => V.evalRoots M roots.toList
        | none => false
      let t7 ← IO.monoNanosNow
      say s!"time.model: {secs t6 t7}"
      if ok then
        say s!"claim: the roots of {path} are true under the model (V.solve_sat_sound)\nverdict: sat"
        rc := 10
      else
        say "error: [solve.model] the model does not satisfy the roots\nverdict: unknown"
        rc := 1
    else
      say s!"solve.sat-exit: {out.exitCode}\nverdict: unknown"
      rc := 0
  finally
    tryRemove proofPath
    tryRemove cnfPath
  let t10 ← IO.monoNanosNow
  say s!"time.total: {secs t0 t10}\nmem.peak-kb: {← peakKB}"
  return rc
