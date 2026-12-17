-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
sea-arena-vcheck: the certified checker of elaborated logs (M2). It
reads the log (untrusted reader) and the claim's term files (`Terms.read`,
trusted), then runs `V.check`, the function the soundness theorem
`V.check_sound` is about (docs/Proof.md).
-/
import ArenaReplay
import Std.Sat.CNF.Dimacs
open ArenaReplay

/-! ## The SAT oracle of the fallback (untrusted: its answers are checked)

CaDiCaL (shipped with the Lean toolchain, as `bv_decide` uses it): the
CNF in DIMACS, an LRAT proof (binary) back, parsed by Std's parser. Any
failure is the empty proof, which the LRAT check rejects. Counters for
the report.

Process hygiene: the CNF and the proof are temporary files in `$TMPDIR`
(`IO.FS.createTempFile` honours it; default /tmp), removed when the call
ends. Lean's `IO.Process` has no `prctl`, so CaDiCaL runs under
`setpriv --pdeathsig KILL` when /usr/bin/setpriv exists (util-linux):
it dies with sea-arena-vcheck, even on SIGKILL. Without setpriv a killed
vcheck orphans its CaDiCaL; CaDiCaL stays in vcheck's process group
(no `setsid`), so a driver that kills the group (scripts/fb-measure.py)
kills both. The temporary files of a killed vcheck stay: give it a
`TMPDIR` of its own. -/

initialize fbCalls : IO.Ref Nat ← IO.mkRef 0
initialize fbUnsat : IO.Ref Nat ← IO.mkRef 0
initialize fbNanos : IO.Ref Nat ← IO.mkRef 0
/-- SAT calls per class of the step (`ac`, `lin`, `slice`, `bool`, `subst`, `cmp`, `eval`,
`fact`). -/
initialize fbByClass : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}
/-- Calls stopped by the conflict limit, and whether the last call was
one: a step rejected then was rejected at the limit (its last try, the
complete formula, stopped), not shown false. -/
initialize fbLimitHits : IO.Ref Nat ← IO.mkRef 0
initialize fbLimitPending : IO.Ref Bool ← IO.mkRef false
/-- The most conflicts of one call. -/
initialize fbMaxConflicts : IO.Ref Nat ← IO.mkRef 0

/-- The default conflict limit of a SAT call (`--sat-conflicts`;
docs/Proof.md, "The conflict limit"). -/
def defaultConflicts : Nat := 100000

/-- `--sat-conflicts N`: CaDiCaL's conflict limit (deterministic; a call
over it answers no proof, so the step is rejected and counted as
`limit-hit`); none: no limit (`--sat-conflicts 0` or `unlimited`). -/
initialize fbConflicts : IO.Ref (Option Nat) ← IO.mkRef (some defaultConflicts)

/-- The command line of a child that dies with this process: under
`setpriv --pdeathsig KILL` when it is there. -/
def dieWithParent (cmd : String) (args : Array String) : IO (String × Array String) := do
  let sp := "/usr/bin/setpriv"
  if ← System.FilePath.pathExists sp then return (sp, #["--pdeathsig", "KILL", "--", cmd] ++ args)
  return (cmd, args)

def tryRemove (p : System.FilePath) : IO Unit :=
  try IO.FS.removeFile p catch _ => pure ()

/-- The number of CaDiCaL's statistics line `c conflicts: N`. -/
def conflictsOf (out : String) : Option Nat := do
  let l ← (out.splitOn "\n").find? (·.startsWith "c conflicts:")
  let ws := (l.drop "c conflicts:".length).toString.splitOn " " |>.filter (· ≠ "")
  (← ws.head?).toNat?

def runCadical (cls : String) (cnf : Std.Sat.CNF Nat) : IO (Array Std.Tactic.BVDecide.LRAT.IntAction) := do
  let t0 ← IO.monoNanosNow
  fbCalls.modify (· + 1)
  fbByClass.modify fun m => m.insert cls (m.getD cls 0 + 1)
  fbLimitPending.set false
  let (h, cnfPath) ← IO.FS.createTempFile
  try
    let (h2, proofPath) ← IO.FS.createTempFile
    try
      h.putStr cnf.dimacs
      h.flush
      h2.flush
      let lim := match ← fbConflicts.get with
        | some n => #["-c", toString n]
        | none => #[]
      let (cmd, args) ← dieWithParent (← cadicalPath)
        (#[cnfPath.toString, proofPath.toString, "--lrat", "--binary=true", "--unsat"] ++ lim)
      let out ← IO.Process.output { cmd := cmd, args := args }
      let conf := conflictsOf out.stdout
      if let some k := conf then fbMaxConflicts.modify (max · k)
      if (← IO.getEnv "ARENA_FB_TRACE").isSome then
        let t1 ← IO.monoNanosNow
        IO.eprintln s!"fallback.sat: class={cls} clauses={cnf.clauses.size} exit={out.exitCode} conflicts={conf.getD 0} ms={(t1 - t0) / 1000000}"
      -- exit 0: unknown, CaDiCaL stopped at the conflict limit
      if out.exitCode == 0 && lim.size > 0 then
        fbLimitHits.modify (· + 1)
        fbLimitPending.set true
      if out.exitCode != 20 then return #[]
      fbUnsat.modify (· + 1)
      match Std.Tactic.BVDecide.LRAT.parseLRATProof (← IO.FS.readBinFile proofPath) with
      | .ok p => return p
      | .error _ => return #[]
    finally
      tryRemove proofPath
  finally
    tryRemove cnfPath
    let t1 ← IO.monoNanosNow
    fbNanos.modify (· + (t1 - t0))

unsafe def cadicalOracleImpl : String → V.SatOracle := fun cls cnf =>
  unsafeBaseIO ((runCadical cls cnf).catchExceptions fun _ => pure #[])

/-- The oracle the executable passes to `Procs.vcheckWith` (the step's
class names the counter): the theorems hold for every oracle
(`V.check_sound_vcheckWith`). -/
@[implemented_by cadicalOracleImpl] opaque cadicalOracle : String → V.SatOracle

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

/-- `--survey` (a measurement, outside the theorems): the verified class
procedures run on every step of their class; a step one rejects is
reported on stderr (`survey: <class> rejects ...`) and accepted, so the
run goes on. Every class step is counted as unchecked; verdict `partial` when the log has one. -/
def surveyProcs : V.Procs :=
  let tr (c : String) (ok : Bool) (a b : Nat) (rule : String) : Bool :=
    if ok then true else dbgTrace s!"survey: {c} rejects a={a} b={b} rule={rule}" fun _ => true
  { V.Procs.unverified with
    ac := fun o x => tr (V.EClass.ac o).name (V.acProc o x) x.a x.b x.rule
    slice := fun x => tr "slice" (V.sliceProc x) x.a x.b x.rule
    lin := fun x => tr "lin" (V.linOrBool V.boolDepth x) x.a x.b x.rule
    bool := fun x => tr "bool" (V.boolProc x) x.a x.b x.rule
    subst := fun x => tr "subst" (V.substProc x) x.a x.b x.rule
    cmp := fun x => tr "cmp" (V.cmpProc x) x.a x.b x.rule
    array := fun x => if V.arrProc x then some true else if tr "array" false x.a x.b x.rule then some false else none
    decide := V.linDecide
    linF := fun x => tr "fact.lin" (V.linFProc x) (x.args[0]?.getD 0) (x.args[1]?.getD 0) x.rule }

/-- The class name of `--fast-off` (ac for every ac(op)). -/
def clsKey : V.EClass → String
  | .ac _ => "ac" | c => c.name

/-- A rejection: `e.limit` when the fallback rejected the step and its
last SAT call stopped at the conflict limit (the step is not shown
false; a larger `--sat-conflicts` may accept it). -/
def printRej (r : Rej) : IO Unit := do
  if (← fbLimitPending.get) && (r.msg.splitOn "the fallback reject").length > 1 then
    IO.println s!"error: [e.limit] {r.msg}"
    IO.println s!"fallback: conflict limit reached ({(← fbConflicts.get).getD 0} conflicts): the step is not shown false"
  else IO.println s!"error: [{r.kind}] {r.msg}"
  IO.println "verdict: rejected"

/-- The fallback's counters: SAT calls, refuted, stopped by the conflict
limit, the most conflicts of one call, time, calls per class. -/
def printFb : IO Unit := do
  let m ← fbByClass.get
  let bc := String.join (["ac", "lin", "slice", "bool", "subst", "cmp", "eval", "array", "fact"].map fun k => s!" {k}={m.getD k 0}")
  IO.println s!"fallback: sat-calls={← fbCalls.get} unsat={← fbUnsat.get} limit-hit={← fbLimitHits.get} max-conflicts={← fbMaxConflicts.get} time={secs 0 (← fbNanos.get)} by-class:{bc}"
  if let some l ← cadicalLine then IO.println l

def procsOf (survey : Bool) (cfg : V.FbCfg) : V.Procs :=
  if survey then surveyProcs else V.Procs.vcheckWith cadicalOracle cfg

def runAll (survey : Bool) (cfg : V.FbCfg) (bytes inData outData : ByteArray) (inName outName : String) :
    Except Rej V.Result := do
  let lg ← V.readLog bytes
  let t ← Terms.readFiles inData outData inName outName lg.hdr.layers
  if lg.hdr.input.isSome then Terms.checkHash inName inData lg.hdr
  let P := procsOf survey cfg
  V.check P t lg.hdr.input.isSome lg.steps

/-- `--unbound`: the steps alone (no term files, no claim; outside the
theorem, for tests of single steps). -/
def runUnbound (survey : Bool) (cfg : V.FbCfg) (bytes : ByteArray) : Except Rej V.CS := do
  let lg ← V.readLog bytes
  if let some i := lg.hdr.input then
    throw { kind := "log.input-hash", msg := s!"the log refers to the input term file {i}: give it as --input" }
  let P := procsOf survey cfg
  let c ← V.steps P { ptr := lg.hdr.layers.contains "ptr-erasure" } lg.steps.toList
  if !c.query then throw { kind := "log.order", msg := "the log has no q step: it claims nothing" }
  return c

/-- `--arena`: the direct path (docs/Proof.md, "Direct checking"): the arena
log itself, checked by `V.checkD` (`V.checkD_sound`). -/
def runArena (cfg : V.FbCfg) (cycle : Bool) (bytes inData outData : ByteArray) (inName outName : String) :
    Except Rej V.DResult := do
  let m := JsonLog.readMeta bytes
  let steps ← JsonLog.fold bytes (#[] : Array Step) fun a s => .ok (a.push s)
  if m.layers.contains "arrays" || m.layers.contains "ptr-erasure" then
    throw { kind := "log.layer",
            msg := "the direct path (--arena) does not read the layers arrays and ptr-erasure: elaborate the log (sea-arena-elab) and check the elaborated log" }
  let t ← Terms.readFiles inData outData inName outName m.layers
  if m.input.isSome then Terms.checkHash inName inData m
  V.checkD (procsOf false cfg) t inName outName m.input.isSome steps.toList cycle

/-- A rejection of the direct path that the elaborated path may accept
(kind `fast.*`): exit 5, so that a driver falls back. -/
def isFast (r : Rej) : Bool := r.kind.startsWith "fast."

def mainArena (cfg : V.FbCfg) (cycle : Bool) (i o path : String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let (bytes, din, dout) ← try
      pure (← IO.FS.readBinFile path, ← IO.FS.readBinFile i, ← IO.FS.readBinFile o)
    catch e => IO.eprintln s!"sea-arena-vcheck: {e}"; return 2
  let t1 ← IO.monoNanosNow
  let r := runArena cfg cycle bytes din dout i o
  let t2 ← IO.monoNanosNow
  let rc : UInt32 ← match r with
    | .error r =>
      if isFast r then
        IO.println s!"error: [{r.kind}] {r.msg}"
        IO.println "verdict: outside-fast-path (the elaborated path may accept the log: sea-arena-elab, then sea-arena-vcheck)"
        pure 5
      else
        printRej r
        pure 1
    | .ok res =>
      let st := res.c.stats
      IO.println s!"steps:{kv st.n}"
      IO.println s!"classes:{kv st.byClass}"
      IO.println s!"unchecked:{kv st.unchecked}"
      IO.println s!"direct:{kv res.c.dn}"
      IO.println s!"binding: {res.c.qs.length} roots; input {i}, output {o}"
      -- with drops (w steps) the claim is ClaimUpTo: output <=> exists hidden . input
      let srtWord : Sem.Srt → String := fun | .bool => "bool" | .bv w => s!"bv{w}" | .other => "other" | .array i e => s!"array<bv{i},bv{e}>"
      let hid := ((res.hidden.map fun (n, s) => s!"{hiddenName n}:{srtWord s}").eraseDups).toArray.qsort (· < ·)
      let rel := if res.hidden.isEmpty then s!"{i} is equivalent to {o}"
        else s!"{o} is equivalent to exists hidden . {i}"
      if !res.hidden.isEmpty then IO.println s!"hidden: {" ".intercalate hid.toList}"
      if st.unchecked.isEmpty then
        IO.println s!"claim: {rel} (V.checkD_sound_vcheckWith: direct path, every step checked, no hypothesis)"
        IO.println "verdict: checked"
        pure 0
      else
        IO.println s!"claim: {rel} (V.checkD_sound, under the soundness of the unverified classes)"
        IO.println "verdict: partial"
        pure 4
  printFb
  IO.println s!"time.read: {secs t0 t1}\ntime.check: {secs t1 t2}\nmem.peak-kb: {← peakKB}"
  return rc

def main (argv : List String) : IO UInt32 := do
  if argv == ["--version"] then IO.print (ArenaReplay.versionText "sea-arena-vcheck"); return 0
  let usage := s!"usage: sea-arena-vcheck [--survey] --input IN.terms --output OUT.terms ELAB_LOG\n       sea-arena-vcheck [--survey] --unbound ELAB_LOG   (the steps alone: no claim; verdict unbound, exit 3)\n       sea-arena-vcheck [flags] --arena ARENA_LOG --input IN.terms --output OUT.terms   (the direct path: the arena log itself)\n       --cycle-check (with --arena): reject an e step whose b reaches a through the current structure (e.cycle; a format rule the proof does not use)\n       sea-arena-vcheck --version\n       --no-fallback: the class procedures alone; --fast-off CLASS|all: the fallback alone for CLASS (ac, lin, slice, bool, subst, cmp, array, fact.lin); --bool-depth D: bool's tree to depth D (default 6); --sat-conflicts N: the fallback's SAT calls stop after N conflicts (default {defaultConflicts}; 0 or unlimited: no limit)\n       --survey: report every step a verified class rejects (stderr) and go on; verdict partial\n       exit code: 0 checked, 4 partial (--survey only), 1 rejected, 2 usage or unreadable file, 3 unbound, 5 outside the fast path (--arena: a step relies on an equality the log does not perform, or with --no-fallback a class step its class rejects; the elaborated path decides the log)\n"
  let (survey, argv) := match argv with
    | "--survey" :: r => (true, r)
    | r => (false, r)
  -- measurement flags (every configuration is sound, `V.Procs.vcheckWith`);
  -- none: a bad flag value
  let rec flags (cfg : V.FbCfg) (lim : Option Nat) : List String → Option (V.FbCfg × Option Nat × List String)
    | "--no-fallback" :: r => flags { cfg with fallback := false } lim r
    | "--bool-depth" :: d :: r => d.toNat?.bind fun n => flags { cfg with boolDepth := n } lim r
    | "--sat-conflicts" :: "unlimited" :: r => flags cfg none r
    | "--sat-conflicts" :: n :: r => n.toNat?.bind fun n => flags cfg (if n == 0 then none else some n) r
    | "--fast-off" :: c :: r =>
      if !["ac", "lin", "slice", "bool", "subst", "cmp", "array", "fact.lin", "all"].contains c then none else
      let f := cfg.fast
      flags { cfg with fast := fun k => f k && (c != "all" && clsKey k != c),
                       fastF := cfg.fastF && c != "all" && c != "fact.lin" } lim r
    | r => some (cfg, lim, r)
  let some (cfg, lim, argv) := flags {} (some defaultConflicts) argv | IO.eprint usage; return 2
  fbConflicts.set lim
  if cfg.fallback then
    try discard findCadical catch e => IO.eprintln s!"sea-arena-vcheck: {e}"; return 2
  if let ["--unbound", p] := argv then
    let bytes ← try IO.FS.readBinFile p catch e => IO.eprintln s!"sea-arena-vcheck: {e}"; return 2
    match runUnbound survey cfg bytes with
    | .error r => printRej r; printFb; return 1
    | .ok _ =>
      IO.println "claim: none (--unbound: the steps are checked, the roots are bound to no file)\nverdict: unbound"
      printFb
      return 3
  let cycle := argv.contains "--cycle-check"
  let argv := argv.filter (· != "--cycle-check")
  match argv with
    | ["--arena", p, "--input", i, "--output", o] | ["--arena", p, "--output", o, "--input", i]
    | ["--input", i, "--output", o, "--arena", p] | ["--output", o, "--input", i, "--arena", p] =>
      if survey then IO.eprint usage; return 2
      return ← mainArena cfg cycle i o p
    | _ => if cycle then IO.eprint usage; return 2
  let (i, o, path) ← match argv with
    | ["--input", i, "--output", o, p] => pure (i, o, p)
    | ["--output", o, "--input", i, p] => pure (i, o, p)
    | _ => IO.eprint usage; return 2
  let t0 ← IO.monoNanosNow
  let (bytes, din, dout) ← try
      pure (← IO.FS.readBinFile path, ← IO.FS.readBinFile i, ← IO.FS.readBinFile o)
    catch e => IO.eprintln s!"sea-arena-vcheck: {e}"; return 2
  let t1 ← IO.monoNanosNow
  let r := runAll survey cfg bytes din dout i o
  let t2 ← IO.monoNanosNow
  let rc : UInt32 ← match r with
    | .error r =>
      printRej r
      pure 1
    | .ok res =>
      let st := res.cs.stats
      IO.println s!"steps:{kv st.n}"
      IO.println s!"classes:{kv st.byClass}"
      IO.println s!"unchecked:{kv st.unchecked}"
      if !st.paths.isEmpty then IO.println s!"paths:{kv st.paths}"
      let un := (st.unchecked.toList.map (·.1)).toArray.qsort (· < ·)
      IO.println s!"binding: {res.cs.qs.length} roots; input {i}, output {o}"
      -- `checked` exactly when the hypothesis of `V.check_sound_vcheck`
      -- holds; a plain run always gives it (`V.check_sound_vcheckWith`)
      -- with drops (w steps) the claim is ClaimUpTo: output <=> exists hidden . input
      let srtWord : Sem.Srt → String := fun | .bool => "bool" | .bv w => s!"bv{w}" | .other => "other" | .array i e => s!"array<bv{i},bv{e}>"
      let hid := ((res.hidden.map fun (n, s) => s!"{hiddenName n}:{srtWord s}").eraseDups).toArray.qsort (· < ·)
      let hidO := ((res.hiddenOut.map fun (n, s) => s!"{hiddenName n}:{srtWord s}").eraseDups).toArray.qsort (· < ·)
      -- with ack steps: exists hidden-out . output <=> exists hidden . input (ClaimUpTo2)
      let rel := if !res.hiddenOut.isEmpty then s!"exists hidden-out . {o} is equivalent to exists hidden . {i}"
        else if res.hidden.isEmpty then s!"{i} is equivalent to {o}"
        else s!"{o} is equivalent to exists hidden . {i}"
      if !res.hidden.isEmpty || !res.hiddenOut.isEmpty then IO.println s!"hidden: {" ".intercalate hid.toList}"
      if !res.hiddenOut.isEmpty then IO.println s!"hidden-out: {" ".intercalate hidO.toList}"
      if st.unchecked.isEmpty then
        IO.println s!"claim: {rel} (V.check_sound_vcheckWith: every step checked, no hypothesis)"
        IO.println "verdict: checked"
        pure 0
      else
        IO.println s!"claim: {rel} (V.check_sound, under the soundness of the unverified classes: {", ".intercalate un.toList})"
        IO.println "verdict: partial"
        pure 4
  printFb
  IO.println s!"time.read: {secs t0 t1}\ntime.check: {secs t1 t2}\nmem.peak-kb: {← peakKB}"
  return rc
