-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
sea-arena-solve: a certified decision procedure for one term file
(docs/Backend.md). It reads the file
(`Terms.readL`, `Sem.ofFile`, `loadSteps`; the layer ptr-erasure: the
pointer operators by their definitions; a file that uses arrays is
refused), builds the formula "the roots
hold" (`V.rootsFormula`: the fallback's encoding, local constraints,
numerals as constants, the nodes of sort bv that have an expression and
the Boolean connectives and predicates expanded in their readers,
`V.expand`, a Boolean node at most `--bool-share` walks deep, `V.boolKeep`;
`--no-expand`: one variable per node but the constants; the roots'
conjuncts without the free definitions, `V.freeDefs`), bit-blasts it with Std (`BVLogicalExpr.bitblast`,
`relabelNat'`, `AIG.toCNF`), simplifies the CNF by rounds of units and
equivalent literals (`bcpTrail`, `findEquivs`, untrusted; `V.simplify`
checks each step; `--no-units`: off), runs CaDiCaL (untrusted), and

- unsat: parses CaDiCaL's LRAT proof, trims it (Lean's `LRAT.trim`,
  untrusted, as bv_decide does) and checks it with Std's verified
  checker (`LRAT.check`) against the simplified CNF (a conflict of unit
  propagation: an LRAT proof from its trail, without CaDiCaL). Accepted:
  `V.solve_unsat_sound_units` (`V.solve_unsat_sound` when no step
  applied): the roots are false together under every interpretation.
- sat: reads CaDiCaL's model (the replaced variables from their units and
  equivalences), builds an interpretation from the bits of
  the atoms' variables (`other`: the bit-vectors of its variables' width)
  and of the foreign nodes' variables (`appTable`), extended by the
  dropped free definitions
  (`extendModel`), and evaluates every node (`V.evalNodes`, `Sem.evalOp`
  per node). Accepted: `V.solve_sat_sound` (the roots are true under it).
  When a node reachable from the roots (free definitions included) is a
  foreign function (`app`; the pointer operators are not foreign) or
  reads an atom of sort `other` other than as a pointer operator's
  integer (`foreignUse`), the verdict is `uninterpreted-sat`
  (exit 11), with one `solve.uninterpreted` line per function and atom
  (`termQuote`): the roots are true under an interpretation of the
  format, in which those are any functions and values, not necessarily
  their SMT-LIB meaning (`select` over `store` without the array axioms).

A failed LRAT check or model check is reported as such (verdict
`unknown`, exit 1): either is a bug in an untrusted part (solver,
encoding of the model), never a wrong verdict.
-/
import ArenaReplay
import Std.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim
open ArenaReplay ArenaReplay.Sem Std.Tactic.BVDecide Std.Sat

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

/-- A value of a model: the carrier of `other` is the bit-vectors of width
K (`V.kOf`, as the encoding gives a node of sort `other` a variable of
that width). -/
abbrev MArg (K : Nat) := Arg (BitVec K)

/-- An argument as part of a key of a foreign function's table: its sort
and value; `none` for an array (no value: the tool refuses arrays). -/
def argKey {K : Nat} : MArg K → Option (Srt × Nat)
  | ⟨.bool, b⟩ => some (.bool, if (show Bool from b) then 1 else 0)
  | ⟨.bv w, x⟩ => some (.bv w, (show BitVec w from x).toNat)
  | ⟨.other, u⟩ => some (.other, (show BitVec K from u).toNat)
  | ⟨.array _ _, _⟩ => none

/-- The foreign functions of a model: (name, result sort, the arguments'
keys) -> value. -/
abbrev FnTable (K : Nat) := Std.HashMap (String × Srt × List (Srt × Nat)) (MArg K)

/-- The interpretation of a model: the carrier of `other` is `BitVec K`,
each atom (name, sort) the value of its first node's variable, a foreign
function its table's value at the arguments (`appTable`), the default
elsewhere. -/
def modelInterp (K : Nat) (vals : Std.HashMap (String × Srt) (MArg K)) (tbl : FnTable K) : Interp :=
  { U := BitVec K, elem := 0, deq := inferInstance,
    atom := fun name s => match vals[(name, s)]? with
      | some v => v.as s
      | none => default
    fn := fun name r as => match as.mapM argKey with
      | some ks => match tbl[(name, r, ks)]? with
        | some v => v.as r
        | none => default
      | none => default }

/-- The table of the foreign functions of a model. Every node in file
order (a node's arguments come before it) gets a value: a foreign node
of the formula (`apps`: node -> its variable's value) its variable's
value, any other node `V.evalG` under the atoms' values `vals` (a foreign
node outside the formula: the default; no node of the formula reads it,
`V.gather` visits a foreign node's arguments). A foreign node of the
formula gives its symbol (name, sort, argument sorts) its value at its
arguments' values; the first one wins (Ackermann's constraints make the
others agree). Untrusted: the model check evaluates every node again. -/
def appTable (K : Nat) (S : V.Store) (steps : List Step) (vals : Std.HashMap (String × Srt) (MArg K))
    (apps : Std.HashMap Nat (MArg K)) : FnTable K := Id.run do
  let I := modelInterp K vals {}
  let mut memo : Std.HashMap Nat (MArg K) := {}
  let mut tbl : FnTable K := {}
  for st in steps do
    let some e := S[st.id]? | continue
    match e.term with
    | .node o s _ =>
      let some vs := V.argVals memo e.args.toList | continue
      match o, apps[st.id]? with
      | .app name, some v =>
        memo := memo.insert st.id v
        if let some ks := vs.mapM argKey then
          if !tbl.contains (name, s, ks) then tbl := tbl.insert (name, s, ks) v
      | _, _ => memo := memo.insert st.id ⟨s, V.evalG I o s vs⟩
  return tbl

/-- The value of node n under the atoms' values `vals` and the foreign
functions' table `tbl` (`V.evalG` per node, memoized; an explicit stack,
for deep terms). `none`: a node not in the store, or fuel (steps) out.
Untrusted: the model check evaluates every node again. -/
def evalNode (K : Nat) (S : V.Store) (fuel : Nat) (vals : Std.HashMap (String × Srt) (MArg K))
    (tbl : FnTable K) (memo : Std.HashMap Nat (MArg K)) (n : Nat) :
    Option (MArg K) × Std.HashMap Nat (MArg K) := Id.run do
  let I := modelInterp K vals tbl
  let mut memo := memo
  let mut st : List (Nat × Bool) := [(n, false)]
  for _ in [0:fuel] do
    match st with
    | [] => break
    | (m, done) :: rest =>
      st := rest
      if memo.contains m then continue
      let some e := S[m]? | return (none, memo)
      match e.term with
      | .node o s _ =>
        if done then
          let vs := e.args.toList.filterMap fun k => memo[k]?
          if vs.length != e.args.size then return (none, memo)
          memo := memo.insert m ⟨s, V.evalG I o s vs⟩
        else
          st := (m, true) :: st
          for k in e.args do
            if !memo.contains k then st := (k, false) :: st
  return (memo[n]?, memo)

/-- The model extended by the dropped definitions (`V.freeDefs`): the last
dropped first, its atom the value of its right side (`f`: the identity, or
a flip for `--test-corrupt`). The memo is shared: a definition's right side
reads only atoms of definitions dropped after it (or none). -/
def extendModel (K : Nat) (S : V.Store) (defs : Array V.FreeDef) (f : MArg K → MArg K) (tbl : FnTable K)
    (vals : Std.HashMap (String × Srt) (MArg K)) : Std.HashMap (String × Srt) (MArg K) := Id.run do
  let mut vals := vals
  let mut memo : Std.HashMap Nat (MArg K) := {}
  -- each node is pushed once per reader and once to be evaluated
  let fuel := S.fold (fun k _ e => k + e.args.size + 2) 2
  for d in defs.reverse do
    let some k := V.atomKey S d.atom | continue
    let v ← match d.rhs with
      | .const b => pure (some (⟨.bool, b⟩ : MArg K))
      | .node t =>
        let (v, m) := evalNode K S fuel vals tbl memo t
        memo := m
        pure v
    if let some v := v then vals := vals.insert k (f v)
  return vals

/-- Flip a value (`--test-corrupt`). -/
def flipArg {U : Type} : Arg U → Arg U
  | ⟨.bool, b⟩ => ⟨.bool, !b⟩
  | ⟨.bv w, x⟩ => ⟨.bv w, show BitVec w from ~~~(show BitVec w from x)⟩
  | a => a

/-- A name in the term format's quoting (docs/Format.md): `"`, the name
with `"` as `\"`, `\` as `\\` and every byte outside the printable
ASCII range as `\xHH`, then `"`. The term reader reads it back. -/
def termQuote (n : String) : String := Id.run do
  let mut o := "\""
  for b in n.toUTF8.toList do
    if b == 34 then o := o ++ "\\\""
    else if b == 92 then o := o ++ "\\\\"
    else if b >= 32 && b <= 126 then o := o.push (Char.ofNat b.toNat)
    else
      let h := Nat.toDigits 16 b.toNat
      o := o ++ "\\x" ++ String.ofList (if h.length < 2 then '0' :: h else h)
  return o ++ "\""

/-- What a model of the roots interprets beyond the format's fixed
meaning, each sorted by name, over every node reachable from the roots
through the arguments (the free definitions included, whatever
`--free-defs` drops, so the verdict does not depend on the options): the
foreign functions (`app` nodes; the pointer operators of ptr-erasure are
`Op.ptr`, not foreign), and the atoms of sort `other` that a node other
than a pointer operator reads (a pointer operator reads its `other`
arguments only as integers, by their names: `Sem.ptrConv`). A model of
the format gives those any functions and values; the SMT-LIB query need
not have such a model. Conservative: `x = f(y)` with a dropped bv atom x
still counts f. `none`: the walk ran out of fuel (an internal error). -/
def foreignUse (S : V.Store) (roots : List Nat) : Option (List String × List String) := Id.run do
  let mut fs : Std.HashSet String := {}
  let mut as : Std.HashSet String := {}
  let mut seen : Std.HashSet Nat := Std.HashSet.ofList roots
  let mut st : List Nat := roots
  -- each node is pushed once (`seen`), a root once per occurrence: one step per push
  for _ in [0:S.size + roots.length + 1] do
    match st with
    | [] => break
    | n :: rest =>
      st := rest
      let some e := S[n]? | continue
      match e.term with
      | .node (.app name) _ _ => fs := fs.insert name
      | _ => pure ()
      let isPtr := match e.term with
        | .node (.ptr _ _) _ _ => true
        | _ => false
      for k in e.args do
        if !isPtr then
          if let some a := S[k]? then
            if let .node (.atom name) .other _ := a.term then as := as.insert name
        if !seen.contains k then
          seen := seen.insert k
          st := k :: st
  -- a guard, not reached: the fuel covers every push. A walk that stops early must not
  -- yield a partial answer (it could miss a foreign node and give plain sat)
  if !st.isEmpty then return none
  return some (fs.toList.mergeSort (· < ·), as.toList.mergeSort (· < ·))

/-- The code 2 v + polarity of literal j of clause c (the polarity byte
read directly: `CNF.Clause.polarity` is not inlined). -/
@[inline] def litCode (c : CNF.Clause Nat) (j : Nat) : Nat :=
  2 * c.atoms[j]! + (if c.polarities.get! j == 1 then 1 else 0)

/-- The literal of a code. -/
@[inline] def codeLit (code : Nat) : Literal Nat := (code / 2, code % 2 == 1)

/-- Lists by key in one flat array (CSR): the entries of key k are
`data[start[k]]`, ..., `data[start[k+1] - 1]`. `start` from the number
of entries per key: one array instead of an array per key. -/
def csrStart (cnt : Array Nat) : Array Nat := Id.run do
  let mut start := Array.replicate (cnt.size + 1) 0
  for k in [0:cnt.size] do
    start := start.set! (k + 1) (start[k]! + cnt[k]!)
  return start

/-- Unit propagation at level 0 on a CNF (untrusted: `V.checkTrail`
checks each step): the trail of fixed literals with the index of each
one's reason clause, and the clause it falsifies if it reaches a conflict
(then the reasons and that clause are an LRAT refutation, `bcpProof`). Each false literal rescans its clauses; Tseitin clauses
are short. Without a unit clause nothing propagates and the occurrence
lists are not built (after the first round, the common case). -/
def bcpTrail (cnf : CNF Nat) : Array (Literal Nat × Nat) × Option Nat := Id.run do
  let cls := cnf.clauses
  -- the unit clauses, the number of variables
  let mut units : Array Nat := #[]
  let mut nv := 0
  for i in [0:cls.size] do
    let c := cls[i]!
    if c.atoms.size == 1 then units := units.push i
    for a in c.atoms do nv := max nv (a + 1)
  if units.isEmpty then return (#[], none)
  -- 0 unknown, 1 false, 2 true
  let mut val : Array UInt8 := Array.replicate nv 0
  let mut tr : Array (Literal Nat × Nat) := #[]
  for i in units do
    let c := cls[i]!
    let v := c.atoms[0]!
    let p := c.polarity 0
    let cur := val[v]!
    if cur == 0 then
      val := val.set! v (if p then 2 else 1)
      tr := tr.push ((v, p), i)
    else if (cur == 2) != p then return (tr, some i)
  -- the clauses of each literal code, in index order (CSR)
  let mut cnt : Array Nat := Array.replicate (2 * nv) 0
  for c in cls do
    for j in [0:c.atoms.size] do
      let k := litCode c j
      cnt := cnt.set! k (cnt[k]! + 1)
  let start := csrStart cnt
  let mut fill := start.pop
  let mut occ : Array Nat := Array.replicate start.back! 0
  for i in [0:cls.size] do
    let c := cls[i]!
    for j in [0:c.atoms.size] do
      let k := litCode c j
      let q := fill[k]!
      occ := occ.set! q i
      fill := fill.set! k (q + 1)
  let mut qi := 0
  while qi < tr.size do
    let ((v0, p0), _) := tr[qi]!
    qi := qi + 1
    -- the clauses with the literal made false
    let k0 := 2 * v0 + (if p0 then 0 else 1)
    for q in [start[k0]!:start[k0 + 1]!] do
      let ci := occ[q]!
      let c := cls[ci]!
      let mut sat := false
      let mut n := 0
      let mut un : Literal Nat := (0, false)
      for j in [0:c.atoms.size] do
        let v := c.atoms[j]!
        let p := c.polarities.get! j == 1
        let cur := val[v]!
        if cur == 0 then
          n := n + 1
          un := (v, p)
        else if (cur == 2) == p then
          sat := true
          break
      if sat then continue
      if n == 0 then return (tr, some ci)
      if n == 1 then
        val := val.set! un.1 (if un.2 then 2 else 1)
        tr := tr.push (un, ci)
  return (tr, none)

/-- The root of literal k under the equivalences so far (as
`V.findLit`, without its fuel bound: the parents point to smaller
variables); `par[v]`: 0 for a root, else 1 + the code of v's literal. -/
partial def findRoot (par : Array Nat) (k : Literal Nat) : Literal Nat :=
  match par[k.1]? with
  | some c => if c == 0 then k else
    let l := codeLit (c - 1)
    findRoot par (l.1, k.2 == l.2)
  | none => k

/-- Equivalent literals of a CNF (untrusted: `V.checkEquivs` checks
each, in order): a pair of binary clauses `(x ∨ y)`, `(¬x ∨ ¬y)` makes x
and ¬y equivalent; their roots are joined, the larger variable under the
smaller. Each equivalence names its two clauses, which read through the
earlier ones are `(¬v ∨ l)` and `(v ∨ ¬l)`. The binary clauses are found
through the binary implication lists of their literals (CSR), not a map
of all binary clauses. -/
def findEquivs (cnf : CNF Nat) : Array V.Equiv := Id.run do
  let cls := cnf.clauses
  let mut bins : Array Nat := #[]
  let mut nv := 0
  for i in [0:cls.size] do
    let c := cls[i]!
    if c.atoms.size == 2 then
      bins := bins.push i
      nv := max nv (max c.atoms[0]! c.atoms[1]! + 1)
  -- the binary clauses of each literal code x: (the other literal's code, clause index), in index order;
  -- a clause (x ∨ x) once
  let mut cnt : Array Nat := Array.replicate (2 * nv) 0
  for i in bins do
    let c := cls[i]!
    let x := litCode c 0
    let y := litCode c 1
    cnt := cnt.set! x (cnt[x]! + 1)
    if y != x then cnt := cnt.set! y (cnt[y]! + 1)
  let start := csrStart cnt
  let mut fill := start.pop
  let mut oth : Array Nat := Array.replicate start.back! 0
  let mut cid : Array Nat := Array.replicate start.back! 0
  for i in bins do
    let c := cls[i]!
    let x := litCode c 0
    let y := litCode c 1
    let q := fill[x]!
    oth := oth.set! q y
    cid := cid.set! q i
    fill := fill.set! x (q + 1)
    if y != x then
      let q := fill[y]!
      oth := oth.set! q x
      cid := cid.set! q i
      fill := fill.set! y (q + 1)
  let mut out : Array V.Equiv := #[]
  let mut par : Array Nat := Array.replicate nv 0
  for i in bins do
    let c := cls[i]!
    let x := litCode c 0
    let y := litCode c 1
    -- (x ∨ y) here, (¬x ∨ ¬y) at j: x ≡ ¬y; each pair once, from its clause with the smaller index
    -- (j: the last clause (¬x ∨ ¬y), searched in the shorter list of ¬x and ¬y)
    let (a, b) := if start[(x ^^^ 1) + 1]! - start[x ^^^ 1]! ≤ start[(y ^^^ 1) + 1]! - start[y ^^^ 1]!
      then (x ^^^ 1, y ^^^ 1) else (y ^^^ 1, x ^^^ 1)
    let mut found := false
    let mut j := 0
    for q in [start[a]!:start[a + 1]!] do
      if oth[q]! == b then
        found := true
        j := max j cid[q]!
    if !found || j < i then continue
    let rx := findRoot par (codeLit x)
    let ry := findRoot par (codeLit y)
    if rx.1 == ry.1 then continue
    -- a: the root with the larger variable (replaced), b: the other; a ≡ ¬b
    let (a, b) := if rx.1 > ry.1 then (rx, ry) else (ry, rx)
    -- v ≡ l: l = ¬b when a is positive, b when a is negative
    let (l, ci, cj) : Literal Nat × Nat × Nat := if a.2 then ((b.1, !b.2), j, i) else (b, i, j)
    out := out.push { v := a.1, l, i := ci, j := cj }
    par := par.set! a.1 (2 * l.1 + (if l.2 then 1 else 0) + 1)
  return out

/-- The LRAT refutation of a conflict of unit propagation: the empty
clause, by unit propagation over the reasons in order and the falsified
clause (LRAT clause ids are 1-based). -/
def bcpProof (nClauses : Nat) (tr : Array (Literal Nat × Nat)) (conflict : Nat) : Array LRAT.IntAction :=
  #[.addEmpty (nClauses + 1) ((tr.map (·.2 + 1)).push (conflict + 1))]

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
  /-- Simplify the CNF by units and equivalent literals before the SAT
  solver (`V.simplify`). -/
  units : Bool := true
  /-- At most this many rounds of unit propagation and equivalent-literal
  substitution (`V.simplify`; not tuned); after the first, a round goes
  on only if unit propagation found new units. -/
  rounds : Nat := 16
  /-- Substitute equivalent literals between the rounds of units. -/
  equivs : Bool := true
  /-- Drop the free definitions among the roots (`V.freeDefs`), searching
  the roots at most this many times (0: drop none; not tuned). -/
  freeDefs : Nat := 1000000
  /-- Test hook: recompute `V.simplify cnf0 csteps` and compare it with the
  loop's CNF (internal error, exit 2, on a mismatch). -/
  selfCheck : Bool := false

def usage : String :=
  "usage: sea-arena-solve [--sat-limit SECONDS] [--no-trim] [--no-expand] [--expand-depth D] [--bool-share T] [--free-defs P] [--no-units] [--units-rounds R] [--no-equivs] [--keep-cnf PATH] [--test-corrupt] FILE.terms\n       sea-arena-solve --version\n" ++
  "  verdict unsat (exit 20), sat (exit 10), uninterpreted-sat (exit 11: true with foreign functions or values of sort other uninterpreted), unknown (exit 0: the SAT limit; exit 1: a check failed), usage or unreadable file (exit 2)\n"

def parseArgs : Opts → List String → Option (Opts × String)
  | o, "--sat-limit" :: n :: r => n.toNat?.bind fun k => parseArgs { o with satLimit := if k == 0 then none else some k } r
  | o, "--no-trim" :: r => parseArgs { o with trim := false } r
  | o, "--no-expand" :: r => parseArgs { o with expand := false } r
  | o, "--expand-depth" :: n :: r => n.toNat?.bind fun k => parseArgs { o with expandDepth := k } r
  | o, "--bool-share" :: n :: r => n.toNat?.bind fun k => parseArgs { o with boolShare := k } r
  | o, "--free-defs" :: n :: r => n.toNat?.bind fun k => parseArgs { o with freeDefs := k } r
  | o, "--no-units" :: r => parseArgs { o with units := false } r
  | o, "--units-rounds" :: n :: r => n.toNat?.bind fun k => parseArgs { o with rounds := k } r
  | o, "--no-equivs" :: r => parseArgs { o with equivs := false } r
  | o, "--keep-cnf" :: p :: r => parseArgs { o with keepCnf := some p } r
  | o, "--self-check" :: r => parseArgs { o with selfCheck := true } r
  | o, "--test-corrupt" :: r => parseArgs { o with corrupt := true } r
  | o, [f] => some (o, f)
  | _, _ => none

/-- The first node line that uses arrays: an array operator, or an
argument of array sort (an array atom that nothing reads is no use).
Not part of any proof: a refusal. -/
def arrayUse? (steps : Array Step) : Option Step := Id.run do
  let mut arr : Std.HashSet Nat := {}
  for st in steps do
    if (!st.isOpaque && Op.arrayWords.contains st.op) || st.args.any arr.contains then return some st
    if (arraySortWord? st.sort).isSome then arr := arr.insert st.id
  return none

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
  let (steps, roots, layers) ← match Terms.readL data path with
    | .ok x => pure x
    | .error r => say s!"error: [{r.kind}] {r.msg}"; return 2
  -- the layer ptr-erasure: the pointer operators are read by their definitions (`ptrConv`
  -- in `ofFile` and `loadSteps`, as sea-arena-vcheck marks a term file's steps)
  let steps := if layers.contains "ptr-erasure" then steps.map ({ · with ptrLayer := true }) else steps
  -- the layer arrays: the encoding has no constraints for arrays, the model no array values
  if let some st := arrayUse? steps then
    say s!"error: [terms.layer] {path}:{st.line}: node {st.id} uses arrays, which this tool does not decide"
    return 2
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
  let fd ← IO.lazyPure fun _ => V.freeDefs S roots.toList opts.freeDefs
  let sel := if opts.freeDefs == 0 then none else some fd.drop
  let enc ← IO.lazyPure fun _ => V.rootsFormula S roots.toList order opts.expandDepth opts.boolShare sel
  let some (φ, g) := enc | say "error: [solve.encode] a node is not in the store"; return 2
  let t2 ← IO.monoNanosNow
  let ex := V.expand S (V.keepOf S (V.keptRoots S roots.toList sel) order opts.boolShare) opts.expandDepth order ({}, {})
  let nExpB := ex.1.fold (fun k _ x => match x with | .b _ => k + 1 | _ => k) 0
  let nExp := ex.1.size - nExpB
  let maxDepth := ex.2.fold (fun m _ d => max m d) 0
  -- an expanded node's constraint is `true` (`V.nodeC`): not counted
  let nCs := g.cs.foldl (fun k c => match c with | .const true => k | _ => k + 1) 0
  say s!"solve.nodes: file={S.size} roots={roots.size} formula={g.seen.size} constraints={nCs} expanded={nExp} expanded-bool={nExpB} bool-share={opts.boolShare} expand-depth={maxDepth} atoms={g.atoms.size} apps={g.apps.size} terms={tf.length} free-defs={fd.defs.size} free-def-passes={fd.rounds}"
  -- bit-blast
  let entry ← IO.lazyPure fun _ => φ.bitblast
  let aigBlast := entry.aig.decls.size
  let t3 ← IO.monoNanosNow
  -- relabel, CNF
  let (e2, map) ← IO.lazyPure fun _ => entry.relabelNat'
  let cnf0 ← IO.lazyPure fun _ => AIG.toCNF e2
  let nCl0 := cnf0.clauses.size
  let t4 ← IO.monoNanosNow
  -- rounds of units and equivalences (untrusted search, each step checked: `V.simplify`)
  let rounds := if opts.units then opts.rounds else 0
  let mut cnf := cnf0
  let mut csteps : Array V.CStep := #[]
  -- for the model: the replaced variables, in order (CNF variable, value or literal)
  let mut undo : Array (Nat × (Bool ⊕ Literal Nat)) := #[]
  let mut nUnits := 0
  let mut nEqs := 0
  let mut nRounds := 0
  let mut conflictAt : Option (Array (Literal Nat × Nat) × Nat) := none
  -- invariant: `cnf` is `V.simplify cnf0 csteps.toList` (the theorem `solve_unsat_sound_units`
  -- is about that CNF): every change of `cnf` below is paired with the push of its step, in order
  for _ in [0:rounds] do
    nRounds := nRounds + 1
    let (trA, conflict) ← IO.lazyPure fun _ => bcpTrail cnf
    if let some ci := conflict then
      conflictAt := some (trA, ci)
      break
    -- after the first round, go on only while substitution yields new units
    if nRounds > 1 && trA.isEmpty then break
    if !trA.isEmpty then
      csteps := csteps.push (.units trA.toList)
      cnf ← IO.lazyPure fun _ => V.reduceBy cnf trA.toList
      undo := undo ++ trA.map fun ((v, b), _) => (v, .inl b)
      nUnits := nUnits + trA.size
    if !opts.equivs then break
    let es ← IO.lazyPure fun _ => findEquivs cnf
    if es.isEmpty then break
    csteps := csteps.push (.equivs es.toList)
    cnf ← IO.lazyPure fun _ => V.substBy cnf es.toList
    undo := undo ++ es.map fun e => (e.v, .inr e.l)
    nEqs := nEqs + es.size
  let t4b ← IO.monoNanosNow
  if opts.selfCheck then
    let c' ← IO.lazyPure fun _ => V.simplify cnf0 csteps.toList
    if c'.dimacs != cnf.dimacs then
      say "error: [internal] the simplified CNF differs from V.simplify of the steps"
      return 2
  -- the theorem of an unsat verdict: the CNF of step 3, or the simplified one
  let thm := if csteps.isEmpty then "V.solve_unsat_sound" else "V.solve_unsat_sound_units"
  if let some (trA, ci) := conflictAt then
    -- refuted by unit propagation: an LRAT proof from the trail, against the CNF of the steps so far
    let p := bcpProof cnf.clauses.size trA ci
    let p := if opts.corrupt then p.pop else p
    let ok ← IO.lazyPure fun _ => LRAT.check p cnf
    let t4u ← IO.monoNanosNow
    say s!"solve.size: aig={aigBlast} cnf-clauses={cnf.clauses.size} cnf-clauses-blasted={nCl0} units={nUnits + trA.size} equivs={nEqs} rounds={nRounds} units-conflict=1"
    say s!"solve.lrat: bytes=0 steps={p.size} trimmed={p.size}"
    say s!"time.read: {secs t0 t1}\ntime.encode: {secs t1 t2}\ntime.bitblast: {secs t2 t3}\ntime.cnf: {secs t3 t4}\ntime.units: {secs t4 t4u}"
    let rc : UInt32 ← if ok then do
        say s!"claim: the roots of {path} are unsatisfiable ({thm})\nverdict: unsat"
        pure 20
      else do
        say "error: [solve.lrat-check] the unit propagation refutation does not check\nverdict: unknown"
        pure 1
    say s!"time.total: {secs t0 (← IO.monoNanosNow)}\nmem.peak-kb: {← peakKB}"
    return rc
  -- CaDiCaL is looked up only when it runs (a refutation by unit propagation needs none)
  let cadPath ← try cadicalPath catch e => IO.eprintln s!"sea-arena-solve: {e}"; return 2
  let nCl := cnf.clauses.size
  let t4u ← IO.monoNanosNow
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
  say s!"solve.size: aig={aigBlast} cnf-vars={nVars} cnf-clauses={nCl} cnf-clauses-blasted={nCl0} units={nUnits} equivs={nEqs} rounds={nRounds}"
  say s!"time.read: {secs t0 t1}\ntime.encode: {secs t1 t2}\ntime.bitblast: {secs t2 t3}\ntime.cnf: {secs t3 t4}\ntime.units: {secs t4 t4b}\ntime.dimacs: {secs t4u t5}"
  let lim := match opts.satLimit with
    | some n => #["-t", toString n]
    | none => #[]
  let (cmd, args) ← dieWithParent cadPath
    (#[cnfPath.toString, proofPath.toString, "--lrat", "--binary=true", "--quiet", "--shrink=0", "--unsat"] ++ lim)
  if let some l ← cadicalLine then say l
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
            say s!"claim: the roots of {path} are unsatisfiable ({thm})\nverdict: unsat"
            rc := 20
          else
            say "error: [solve.lrat-check] the LRAT proof does not check\nverdict: unknown"
            rc := 1
    else if out.exitCode == 10 then
      -- the replaced variables, the last first: a unit's value, an equivalent literal's value
      let model ← IO.lazyPure fun _ => undo.foldr (fun (v, x) m => match x with
        | .inl b => m.insert (v + 1) b
        | .inr (u, p) => m.insert (v + 1) (m.getD (u + 1) false == p)) (parseModel out.stdout)
      let model := if opts.corrupt then model.map fun _ b => !b else model
      -- the carrier of `other`: the bit-vectors of the width of its variables
      let K := V.kOf S
      -- node m's variable's value at sort s (an array has no variable)
      let varVal (m : Nat) : Srt → MArg K
        | .bool => ⟨.bool, bitIn model map aigSize 1 m 0 (by decide)⟩
        | .bv w => ⟨.bv w, bvIn model map aigSize w m⟩
        | .other => ⟨.other, bvIn model map aigSize K m⟩
        | .array i e => ⟨.array i e, fun _ => 0⟩
      let mut vals : Std.HashMap (String × Srt) (MArg K) := {}
      for ((name, s), m) in g.atoms.toList do
        vals := vals.insert (name, s) (varVal m s)
      -- the foreign nodes of the formula: their variables' values
      let mut apps : Std.HashMap Nat (MArg K) := {}
      for m in g.apps do
        if let some e := S[m]? then apps := apps.insert m (varVal m e.term.srt)
      let tbl ← IO.lazyPure fun _ => appTable K S steps.toList vals apps
      -- the dropped definitions' atoms: their values, last dropped first
      let vals' ← IO.lazyPure fun _ => extendModel K S fd.defs (if opts.corrupt then flipArg else id) tbl vals
      let I := modelInterp K vals' tbl
      let M ← IO.lazyPure fun _ => V.evalNodes I S steps.toList {}
      let ok := match M with
        | some M => V.evalRoots M roots.toList
        | none => false
      let t7 ← IO.monoNanosNow
      say s!"time.model: {secs t6 t7}"
      -- what the model gives a meaning the SMT-LIB query need not have (`foreignUse`)
      let fu := foreignUse S roots.toList
      let (ufs, uas) := fu.getD ([], [])
      if ok && fu.isNone then
        say "error: [solve.internal] foreign-use walk incomplete\nverdict: unknown"
        rc := 1
      else if ok && ufs.isEmpty && uas.isEmpty then
        say s!"claim: the roots of {path} are true under the model (V.solve_sat_sound)\nverdict: sat"
        rc := 10
      else if ok then
        for f in ufs do say s!"solve.uninterpreted: function {termQuote f}"
        for a in uas do say s!"solve.uninterpreted: atom other {termQuote a}"
        say s!"claim: the roots of {path} are true under the model, the foreign functions and values uninterpreted (V.solve_sat_sound, the format's semantics)\nverdict: uninterpreted-sat"
        rc := 11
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
