-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The direct checker of arena logs (docs/Proof.md, "Direct checking"): the
arena log (docs/Format.md, section 2) checked line by line, without an
elaborated log, a union-find or congruence closure. The concrete instance
of `DirectModel`; its theorem is `V.checkD_sound` (V/DirectSound.lean).

The proved state: the node store of the certified checker (`V.Store`),
holding every d node and one version node per patched user; the view
(node -> its current version), so that a class reads the current
structure through the view by node identity; the facts; the eval memo;
the forward edges (a -> b after `e a b` and the merge `x a into b`); the
claimed pairs. Each entry is a proved equality: the invariant `DInv`.

The rest is untrusted bookkeeping, checked where it matters: the M0 node
table without closure (`St`, `noClosure`) fixes the sorts of foreign
nodes and atoms from the term files and checks a d step's arity, sort
rules and liveness as M0 does; the users of each node (which nodes a patch
visits: any subset is sound); the map of the log's fact ids; counters.

Steps the direct path cannot certify are rejected with a kind `fast.*`
(docs/Format.md, "The direct path"): a merge or a `cong` step whose
nodes are not one head over arguments joined by forward edges, a q root
pair not joined by forward edges, a class step its procedure and the
fallback reject. A driver then runs the elaborated path.
-/
import ArenaReplay.V.Check
import ArenaReplay.V.Log
import ArenaReplay.Terms
import ArenaReplay.Elab
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-- The first id of version nodes: above every node id M0's table accepts
(`St.doD` rejects ids at or above `NIL`). The version node of user u is
`VBASE + u`; log node ids are below `VBASE` (checked). -/
def VBASE : Nat := 2 ^ 32

abbrev Fwd := HashMap Nat (Array Nat)

/-- The placeholder of the state's M0 table while a step updates the table
(a constant: building a fresh default table on every step allocates its
signature table). -/
def stNil : St := { noClosure := true }

/-- The direct checker's state. -/
structure DS where
  store : Store := {}
  view : View := {}
  facts : Array Fact := #[]
  memo : Memo := {}
  fwd : Fwd := {}
  qs : List (Nat × Nat) := []
  /-- the atoms hidden per root of q (its weak edges), in root order -/
  qx : List (List Sym) := []
  /-- the w steps' weak edges a -> b hiding the atoms -/
  weak : List (Nat × Nat × List Sym) := []
  -- untrusted
  /-- a w step was checked: the final phase (only d, w, x, q follow) -/
  dropped : Bool := false
  st : St := { noClosure := true }
  users : HashMap Nat (Array Nat) := {}
  fid : HashMap Nat Nat := {}
  nver : Nat := 0
  nEdges : Nat := 0
  premises : HashSet String := {}
  query : Bool := false
  qline : Nat := 0
  stats : Stats := {}
  /-- counters of the direct path: versions, patches, merges (local:
  identical current arguments; fwd: joined by forward edges) -/
  dn : HashMap String Nat := {}
  /-- the cycle check's visit marks and epoch -/
  marks : Array UInt32 := #[]
  epoch : UInt32 := 0
  /-- the cycle check runs (`--cycle-check`; a format rule the proof does not use) -/
  cycle : Bool := false
  deriving Inhabited

/-! ## Forward edges -/

/-- The nodes reached from the stack through forward edges (a depth-first
walk; `fuel` bounds the pops). -/
def reachSet (fwd : Fwd) : Nat → List Nat → HashSet Nat → HashSet Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | k + 1, z :: st, seen =>
    if seen.contains z then reachSet fwd k st seen
    else reachSet fwd k ((fwd.getD z #[]).toList ++ st) (seen.insert z)

/-- A node of R is reached from the stack through forward edges. -/
def hits (fwd : Fwd) (R : HashSet Nat) : Nat → List Nat → HashSet Nat → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | k + 1, z :: st, seen =>
    if R.contains z then true
    else if seen.contains z then hits fwd R k st seen
    else hits fwd R k ((fwd.getD z #[]).toList ++ st) (seen.insert z)

def DS.fuel (c : DS) : Nat := c.nEdges + 2

/-- x and y are one node or forward to a common node. -/
def DS.joined (c : DS) (x y : Nat) : Bool :=
  x == y || hits c.fwd (reachSet c.fwd c.fuel [x] {}) c.fuel [y] {}

def DS.allJoined (c : DS) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => c.joined x y && c.allJoined xs ys
  | _, _ => false

/-- n and v have one head (operator with parameters, `iff` as `=`, and
sort) and current arguments joined by forward edges: the local check of
a merge and of a `cong` step. -/
def DS.sameCur (c : DS) (n v : Nat) : Bool :=
  match c.store[rd c.view n]?, c.store[rd c.view v]? with
  | some en, some ev => headEq en.term ev.term && c.allJoined en.args.toList ev.args.toList
  | _, _ => false

/-- The current arguments are identical (a counter only). -/
def DS.identCur (c : DS) (n v : Nat) : Bool :=
  match c.store[rd c.view n]?, c.store[rd c.view v]? with
  | some en, some ev => en.args == ev.args
  | _, _ => false

/-! The updates below take a field out of the state before they change
it (`let F := c.fwd; let c := { c with fwd := {} }`), so that the field is
not shared and Lean updates it in place (a shared `HashMap` or `Array` is
copied on update). -/

def DS.addFwd (c : DS) (a b : Nat) : DS :=
  let F := c.fwd
  let c := { c with fwd := {} }
  { c with fwd := F.insert a ((F.getD a #[]).push b), nEdges := c.nEdges + 1 }

/-! ## The patch -/

def repl (a b : Nat) (x : Nat) : Nat := if x == a then b else x

def DS.killed (c : DS) (n : Nat) : Bool := n < c.st.killed.size && c.st.killed[n]! != 0

/-- Sets node id to the operator over the terms of args (defined), with
the sort rules; an existing node id is replaced (a version node). -/
def setNode (S : Store) (id : Nat) (o : Op) (s : Srt) (args : Array Nat) (line : Nat) : R Store :=
  match termsOf S args.toList with
  | none => .error (rej line "internal" s!"version {id}: an argument is not defined")
  | some ts =>
    if opOk o s (ts.map Term.srt) then .ok (S.insert id ⟨.node o s ts, args⟩)
    else .error (rej line "internal" s!"version {id}: breaks the sort rules")

/-- User u replaces its current uses of a by b (a = b proved): a new
version of u with the patched arguments, and the view points u at it. -/
def DS.patchOne (c : DS) (a b line u : Nat) : R DS :=
  if c.killed u then .ok c else
  match c.store[rd c.view u]? with
  | none => .ok c
  | some eh =>
    if !eh.args.contains a || !(u < VBASE && b < VBASE) then .ok c else
    -- u's version node: one per user, overwritten by each patch
    let id := VBASE + u
    let S0 := c.store
    let V0 := c.view
    let U0 := c.users
    let M0 := c.memo
    let c := { c with store := {}, view := {}, users := {}, memo := {} }
    match setNode S0 id eh.term.op eh.term.srt (eh.args.map (repl a b)) line with
    | .error r => .error { r with kind := "internal" }
    | .ok S =>
      .ok { c with store := S, view := V0.insert u id, memo := M0.erase id, nver := c.nver + 1,
                   users := U0.insert b ((U0.getD b #[]).push u),
                   dn := bump c.dn "versions" }

def DS.patchList (c : DS) (a b line : Nat) : List Nat → R DS
  | [] => .ok c
  | u :: us => match c.patchOne a b line u with
    | .ok c' => c'.patchList a b line us
    | .error r => .error r

/-- Every current use of a becomes a use of b (a = b proved). -/
def DS.patch (c : DS) (a b line : Nat) : R DS :=
  match c.patchList a b line (c.users.getD a #[]).toList with
  | .ok c' =>
    let U := c'.users
    let c' := { c' with users := {} }
    .ok { c' with users := U.insert a #[] }
  | .error r => .error r

/-- b reaches a through the current structure (the cycle check; untrusted,
a format rule: not needed for soundness). -/
def reachesM (S : Store) (V : View) (b a : Nat) (marks : Array UInt32) (ep : UInt32) :
    Bool × Array UInt32 := Id.run do
  let mut marks := marks
  let mut stack := #[b]
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if n == a then return (true, marks)
    if n < marks.size && marks[n]! == ep then continue
    while marks.size <= n do marks := marks.push 0
    marks := marks.set! n ep
    match S[rd V n]? with
    | some e => for x in e.args do stack := stack.push x
    | none => pure ()
  return (false, marks)

/-- b reaches a through the current structure (the cycle check of M0, with
its visit marks per node id and an epoch per walk; untrusted, a format
rule: not needed for soundness). -/
def DS.reaches (c : DS) (b a : Nat) : Bool × DS :=
  let m := c.marks
  let c := { c with marks := #[], epoch := c.epoch + 1 }
  let res := reachesM c.store c.view b a m c.epoch
  (res.1, { c with marks := res.2 })

/-- The cycle check of an `e a b` step when it is on: a = b, or b reaches a
through the current structure. -/
def DS.cycleCheck (c : DS) (a b : Nat) : Bool × DS :=
  if c.cycle then (if a == b then (true, c) else c.reaches b a) else (false, c)

/-- A current user of n that is live. -/
def DS.usedBy (c : DS) (n : Nat) : Option Nat :=
  (c.users.getD n #[]).find? fun u =>
    !c.killed u && match c.store[rd c.view u]? with
      | some e => e.args.contains n
      | none => false

/-! ## Steps -/

def frej (line : Nat) (kind msg : String) : Rej := rej line kind msg

/-- The operator and sort of a d step whose sort M0's table fixed to
`srt`: a foreign operator's name is its `op`, a numeral is its value mod
2^w (as `V.Log` reads an elaborated log). -/
def dOp (s : Step) (srt : UInt32) : Option (Op × Srt) :=
  let s := { s with sort := sortName srt }
  let s := if s.isOpaque then { s with text := s.op } else s
  match Srt.ofWord? s.sort with
  | none => none
  | some so =>
    let s := match s.op, s.isOpaque, so with
      | "num", false, .bv w => { s with val := s.val % (2 ^ w : Nat) }
      | _, _, _ => s
    (opOfStep? s).map (·, so)

def DS.withLine (c : DS) (s : Step) : St :=
  { c.st with curLine := s.line, curSrc := s.src,
              curName := if s.kind == Kind.q || s.kind == Kind.w then s.kind.name else s!"{s.kind.name} {s.id}" }

def addUsers (us : HashMap Nat (Array Nat)) (n : Nat) (args : Array Nat) : HashMap Nat (Array Nat) :=
  args.foldl (fun m a => let l := m.getD a #[]; if l.back? == some n then m else m.insert a (l.push n)) us

def DS.dD (c : DS) (s : Step) : R DS :=
  if !(s.id < VBASE && s.args.all (· < VBASE)) then
    .error (frej s.line "limit.id" s!"d {s.id}: node ids at or above 2^32 are not supported") else
  let st0 := c.st
  let S0 := c.store
  let U0 := c.users
  let c := { c with st := stNil, store := {}, users := {} }
  let st0 := { st0 with curLine := s.line, curSrc := s.src, curName := s!"d {s.id}" }
  match st0.doD s with
  | .error r => .error r
  | .ok st' =>
    match dOp s (st'.sort[s.id]!) with
    | none => .error (frej s.line "d.op" s!"d {s.id}: operator '{s.op}' of sort {sortName (st'.sort[s.id]!)} is not a term of the format")
    | some (o, so) =>
      match addNode S0 s.id o so s.args s.line with
      | .error r => .error r
      | .ok S => .ok { c with store := S, st := st', users := addUsers U0 s.id s.args,
                              stats := { c.stats with n := bump c.stats.n "d" } }

/-- The kind of a class step its procedure rejects: with the fallback
behind it, a rejection of the step (`e.class`, exit 1: the fallback
encodes the operators' semantics, so the elaborated path's classes have
nothing more to offer); with the class procedures alone
(`--no-fallback`), `fast.class` (exit 5: the elaborated path's views,
which read classes and their constants, may decide it). -/
def classKind (P : Procs) : String := if P.withFallback then "e.class" else "fast.class"

def mapHints (fid : HashMap Nat Nat) (hs : Array Nat) : Option (Array Int) :=
  hs.mapM fun h => (fid[h]?).map Int.ofNat

/-- The class step's decision: e a b holds; returns the eval memo and
whether the class is unverified. The view is the current structure. -/
def DS.classE (P : Procs) (c : DS) (s : Step) (hs : Array Int) (memo0 : Memo) : R (Memo × String × Bool) :=
  let a := s.a
  let b := s.b
  let line := s.line
  match St.ruleClass s with
  | none => .error (frej line "e.rule-unknown" s!"e {s.id}: rule {s.rule} has no rule class")
  | some "cong" =>
    if c.sameCur a b then .ok (memo0, "cong", false)
    else .error (frej line "fast.cong" s!"e {s.id}: {a} and {b} are not one head over arguments joined by forward edges (an equality the log does not perform)")
  | some _ =>
    match eClassOf (Elab.classOut s) with
    | none => .error (frej line "e.rule-unknown" s!"e {s.id}: class {Elab.classOut s} is not a class of sea-arena-vcheck")
    | some cls =>
      let inp : ClassIn := { store := c.store, facts := c.facts, view := c.view, a, b, rule := s.rule,
                             hints := hs.map Int.toNat, adv := s.adv }
      match cls with
      | .eval =>
        let fuel := c.store.size + 1
        let r : R Memo :=
          match ev c.store c.view line fuel memo0 (rd c.view a) with
          | .error r => .error r
          | .ok (memo, va) =>
            match ev c.store c.view line fuel memo (rd c.view b) with
            | .error r => .error r
            | .ok (memo, vb) =>
              if va != vb then .error (frej line "e.eval" s!"e {s.id}: the sides evaluate to two values")
              else .ok memo
        match r with
        | .ok memo => .ok (memo, "eval", false)
        | .error r =>
          if P.eval inp then .ok (memo0, "eval", !P.verified .eval)
          else .error { kind := classKind P, msg := r.msg ++ (if P.withFallback then "; the fallback rejects the step" else "") }
      | _ =>
        let ok := match cls with
          | .ac o => P.ac o inp | .lin => P.lin inp | .slice => P.slice inp | .bool => P.bool inp
          | .subst => P.subst inp | .cmp => P.cmp inp | .array => (P.array inp).isSome | .eval => false
        if !ok then .error (frej line (classKind P) s!"e {s.id}: class {cls.name}{fbRej P}the step")
        else .ok (memo0, cls.name, !P.verified cls)

def DS.live (c : DS) (s : Step) (n : Nat) (kind role : String) : R Unit := (c.withLine s).live n kind role

def addPremises (p : HashSet String) (l : Array String) : HashSet String := l.foldl (·.insert ·) p

/-- The fact of an e step, its counters. -/
def DS.addEq (c : DS) (s : Step) (memo : Memo) (cname : String) (unch : Bool) : DS :=
  let F := c.facts
  let I := c.fid
  let n := F.size
  let c := { c with facts := #[], fid := {} }
  { c with facts := F.push (.eq s.a s.b), fid := I.insert s.id n, memo := memo,
           premises := addPremises c.premises s.premises,
           stats := { c.stats with n := bump c.stats.n "e", byClass := bump c.stats.byClass cname,
                                   unchecked := if unch then bump c.stats.unchecked cname else c.stats.unchecked } }

def DS.dE (P : Procs) (c : DS) (s : Step) : R DS :=
  if c.dropped then .error (frej s.line "w.phase" "a step after a w step (drops are the final phase)") else
  match c.live s s.a "e.dead" "a", c.live s s.b "e.dead" "b" with
  | .error r, _ | _, .error r => .error r
  | .ok _, .ok _ =>
  if !(s.a < VBASE && s.b < VBASE) then .error (frej s.line "e.dead" s!"e {s.id}: a side is not defined") else
  if c.fid.contains s.id then .error (frej s.line "e.fact" s!"fact {s.id} is already stated") else
  match mapHints c.fid s.hints with
  | none => .error (frej s.line "e.fact" s!"e {s.id}: a hint is not an earlier fact")
  | some hs =>
  if !hintsOk c.facts hs then .error (frej s.line "e.fact" s!"e {s.id}: a hint is not an earlier fact") else
  match c.store[s.a]?, c.store[s.b]? with
  | some ea, some eb =>
    if ea.term.srt != eb.term.srt then .error (frej s.line "e.sort" s!"e {s.id}: two sorts") else
    let m0 := c.memo
    let c := { c with memo := {} }
    match c.classE P s hs m0 with
    | .error r => .error r
    | .ok r =>
      let c1 := c.addEq s r.1 r.2.1 r.2.2
      let r1 := c1.cycleCheck s.a s.b
      let c1 := r1.2
      if r1.1 then
        .error (frej s.line "e.cycle" s!"e {s.id}: b {s.b} reaches a {s.a} through the current structure")
      else
        match c1.patch s.a s.b s.line with
        | .error r => .error r
        | .ok c2 => .ok (c2.addFwd s.a s.b)
  | _, _ => .error (frej s.line "e.dead" s!"e {s.id}: a side is not defined")

/-- The fact of an f step, its counters. -/
def DS.addAtom (c : DS) (s : Step) (k : AtomK) (verified : Bool) : DS :=
  let F := c.facts
  let I := c.fid
  let n := F.size
  let c := { c with facts := #[], fid := {} }
  { c with facts := F.push (.atom k s.args s.ints), fid := I.insert s.id n,
           premises := addPremises c.premises s.premises,
           stats := { c.stats with n := bump c.stats.n "f", byClass := bump c.stats.byClass "fact.lin",
                                   unchecked := if verified then c.stats.unchecked else bump c.stats.unchecked "fact.lin" } }

def DS.dF (P : Procs) (c : DS) (s : Step) : R DS :=
  if c.dropped then .error (frej s.line "w.phase" "a step after a w step (drops are the final phase)") else
  match s.args.toList.mapM (fun n => c.live s n "f.dead" "argument") with
  | .error r => .error r
  | .ok _ =>
  if !s.args.all (· < VBASE) then .error (frej s.line "f.dead" s!"f {s.id}: an argument is not defined") else
  if c.fid.contains s.id then .error (frej s.line "f.fact" s!"fact {s.id} is already stated") else
  match mapHints c.fid s.hints with
  | none => .error (frej s.line "f.fact" s!"f {s.id}: a hint is not an earlier fact")
  | some hs =>
  if !hintsOk c.facts hs then .error (frej s.line "f.fact" s!"f {s.id}: a hint is not an earlier fact") else
  if s.cls != some "lin" then .error (frej s.line "f.rule-unknown" s!"f {s.id}: lemma {s.rule} has no class lin") else
  let k : Option AtomK := match s.atom with | "ne" => some .ne | "diff" => some .diff | "range" => some .range | _ => none
  match k with
  | none => .error (frej s.line "log.format" s!"f {s.id}: unknown atom {s.atom}")
  | some k =>
  if (s.args.size, s.ints.size) != atomShape k then .error (frej s.line "log.format" s!"f {s.id}: {s.atom} with {s.args.size} nodes and {s.ints.size} ints") else
  if !bvOneWidth c.store s.args.toList then .error (frej s.line "f.sort" s!"f {s.id}: the nodes are not bit-vectors of one width") else
  let inp : FactIn := { store := c.store, facts := c.facts, view := c.view, k, args := s.args, ints := s.ints,
                        rule := s.rule, hints := hs.map Int.toNat }
  if !P.linF inp then .error (frej s.line (classKind P) s!"f {s.id}: class lin{fbRej P}the atom") else
  .ok (c.addAtom s k P.verifiedF)

def DS.kill (c : DS) (n line : Nat) : DS :=
  let st := c.st
  let c := { c with st := stNil }
  let k := st.killed
  let st := { st with killed := #[] }
  { c with st := { st with killed := k.set! n line.toUInt32 } }

def DS.countMerge (c : DS) (n v : Nat) : DS :=
  { c with dn := bump c.dn (if c.identCur n v then "merge.local" else "merge.fwd"),
           stats := { c.stats with n := bump c.stats.n "x" } }

def DS.countX (c : DS) : DS := { c with stats := { c.stats with n := bump c.stats.n "x" } }

def DS.dX (c : DS) (s : Step) : R DS :=
  let n := s.id
  match c.live s n "x.dead" "node" with
  | .error r => .error r
  | .ok _ =>
  match s.into with
  | some v =>
    match c.live s v "x.dead" "survivor" with
    | .error r => .error r
    | .ok _ =>
    if v == n then .error (frej s.line "x.merge" s!"node {n} is merged into itself") else
    if !(n < VBASE && v < VBASE) then .error (frej s.line "x.dead" s!"x {n}: not defined") else
    if !c.sameCur n v then
      .error (frej s.line "fast.merge" s!"x {n} into {v}: not one head over current arguments joined by forward edges (an equality the log does not perform)")
    else
      match (c.countMerge n v).patch n v s.line with
      | .error r => .error r
      | .ok c2 => .ok ((c2.addFwd n v).kill n s.line)
  | none =>
    match c.usedBy n with
    | some u => .error (frej s.line "x.used" s!"node {n} is used (by {u}) and the x names no survivor")
    | none => .ok (c.countX.kill n s.line)

/-- drop-def (docs/Format.md, the `w` step): the checks of the certified
checker (`dropCheck`, over the current structure through the view), and a
without live users; a weak edge a -> b. -/
def DS.dW (c : DS) (s : Step) : R DS :=
  match c.live s s.a "w.shape" "a", c.live s s.b "w.shape" "b" with
  | .error r, _ | _, .error r => .error r
  | .ok _, .ok _ =>
  match s.defs.toList.mapM (fun d => match c.live s d.1 "w.shape" "e" with
      | .ok _ => c.live s d.2 "w.shape" "var"
      | .error r => .error r) with
  | .error r => .error r
  | .ok _ =>
  if !(s.a < VBASE && s.b < VBASE) then .error (frej s.line "w.shape" "w: a node is not defined") else
  match c.store[s.a]?, c.store[s.b]? with
  | some _, some _ =>
    -- a format rule (not needed by the proof): one weak edge out of a node
    -- and the nodes forward edges join it, as the arena checkers' classes
    if c.weak.any (fun w => c.joined w.1 s.a) then
      .error (frej s.line "w.shape" s!"w: a second w step out of the class of node {s.a}") else
    match dropCheck c.store c.view s.a s.b s.defs.toList with
    | .error (k, m) => .error (frej s.line k s!"w: {m}")
    | .ok syms =>
      -- a format rule (not needed by the proof)
      match c.usedBy s.a with
      | some u => .error (frej s.line "w.used" s!"w: node {s.a} has users (by {u})")
      | none => .ok { c with weak := (s.a, s.b, syms) :: c.weak, dropped := true,
                             stats := { c.stats with n := bump c.stats.n "w" } }
  | _, _ => .error (frej s.line "w.shape" "w: a node is not defined")

/-- A path from x to y: forward edges, and a weak edge from a node they
reach (its atoms hidden), again; the hidden atoms in path order. -/
def DS.qPath (c : DS) : Nat → Nat → Nat → Option (List Sym)
  | 0, _, _ => none
  | k + 1, x, y =>
    let R := reachSet c.fwd c.fuel [x] {}
    if x == y || R.contains y then some [] else
    match c.weak.find? (fun w => R.contains w.1) with
    | some (_, b, X) => (c.qPath k b y).map (X ++ ·)
    | none => none

/-- The root pairs of q, each joined by forward edges (and weak edges)
from its input root to its output root: the hidden atoms per root. -/
def DS.qPaths (c : DS) : List Nat → List Nat → Option (List (List Sym))
  | [], [] => some []
  | x :: xs, y :: ys =>
    match c.qPath (c.weak.length + 1) x y, c.qPaths xs ys with
    | some X, some Xs => some (X :: Xs)
    | _, _ => none
  | _, _ => none

def DS.dQ (c : DS) (s : Step) : R DS :=
  if s.ins.size != s.outs.size then
    .error (frej s.line "q.shape" s!"{s.ins.size} input roots, {s.outs.size} output roots") else
  if !(s.ins.toList.all fun x => x < VBASE && (c.store.term? x).isSome) then
    .error (frej s.line "q.shape" "an input root is not defined") else
  if !s.outs.all (· < VBASE) then .error (frej s.line "q.dead" "an output root is not defined") else
  match s.outs.toList.mapM (fun n => c.live s n "q.dead" "output root") with
  | .error r => .error r
  | .ok _ =>
  let listed : HashSet String := addPremises {} s.premises
  let missing := c.premises.toList.filter (!listed.contains ·)
  if !missing.isEmpty then .error (frej s.line "q.premise" s!"the steps used premises that q does not list: {missing}") else
  match c.qPaths s.ins.toList s.outs.toList with
  | none => .error (frej s.line "fast.q" "an output root is not reached from its input root through forward edges (e steps and merges) and weak edges (w steps)")
  | some qx =>
    -- a format rule (not needed by the proof): no hidden atom in a premise
    if !qx.all List.isEmpty &&
        (noOccList c.store {} (HashSet.ofList qx.flatten) (c.store.size + 1) {} s.premNodes.toList).isNone then
      .error (frej s.line "q.hidden" "a hidden atom in a premise")
    else .ok { c with qs := s.ins.toList.zip s.outs.toList, qx, query := true, qline := s.line }

/-- One line of the arena log. -/
def dstep (P : Procs) (c : DS) (s : Step) : R DS :=
  if c.query then .error (frej s.line "log.order" "a step after q") else
  match s.kind with
  | .d => c.dD s
  | .e => c.dE P s
  | .f => c.dF P s
  | .x => c.dX s
  | .q => c.dQ s
  | .w => c.dW s
  | .ack => .error (frej s.line "log.layer" "an ack step (the layer arrays): the direct path reads the layer bv only")

def dsteps (P : Procs) (c : DS) : List Step → R DS
  | [] => .ok c
  | s :: l => match dstep P c s with
    | .ok c' => dsteps P c' l
    | .error r => .error r

/-! ## The binding: output roots through the current structure -/

mutual
/-- Node n of S read through the view, recursively, and node f of F have
one tree. Memoized pairs. -/
def teqV (S : Store) (V : View) (F : Store) (fuel : Nat) (memo : PairSet) (n f : Nat) : Option PairSet :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if memo.contains (n, f) then some memo else
    match S[rd V n]?, F[f]? with
    | some en, some ef =>
      if en.term.op == ef.term.op && en.term.srt == ef.term.srt then
        match teqVList S V F fuel memo en.args.toList ef.args.toList with
        | some memo => some (memo.insert (n, f))
        | none => none
      else none
    | _, _ => none
  termination_by (fuel, 0)

def teqVList (S : Store) (V : View) (F : Store) (fuel : Nat) (memo : PairSet) (xs ys : List Nat) : Option PairSet :=
  match xs, ys with
  | [], [] => some memo
  | x :: xs, y :: ys =>
    match teqV S V F fuel memo x y with
    | some memo => teqVList S V F fuel memo xs ys
    | none => none
  | _, _ => none
  termination_by (fuel, xs.length + 1)
end

/-- The result of a direct check. -/
structure DResult where
  tin : TermFile
  tout : TermFile
  c : DS
  /-- the atoms projected away (empty: the claim is equivalence) -/
  hidden : List Sym := []

/-- The state before the log's lines: with the input by reference, the
input file's node lines are the first d steps; the term files' trees fix
the sorts of the log's foreign nodes and atoms (in M0's node table: untrusted). -/
def dinit (F : Terms.Files) (inName outName : String) (byRef : Bool) (cycle : Bool) : R DS :=
  let ids := F.inSteps.map (·.id)
  let c0 : R (DS × Trees) :=
    if byRef then
      if !(F.inSteps.toList.all fun x => x.id < VBASE && x.args.all (· < VBASE)) then
        .error { kind := "limit.id", msg := "input: node ids at or above 2^32 are not supported" } else
      match loadSteps {} F.inSteps.toList, Terms.load { noClosure := true } inName F.inSteps with
      | .ok S, .ok st =>
        let (tr, memo) := Terms.addTrees {} st ids
        .ok ({ store := S, st := { st with tid := memo },
               users := F.inSteps.foldl (fun u x => addUsers u x.id x.args) {} }, tr)
      | .error r, _ | _, .error r => .error r
    else
      match Terms.load { noClosure := true } inName F.inSteps with
      | .ok fi => .ok ({}, (Terms.addTrees {} fi ids).1)
      | .error r => .error r
  match c0 with
  | .error r => .error r
  | .ok (c, tr) =>
    match Terms.load { noClosure := true } outName F.outSteps with
    | .error r => .error r
    | .ok fo =>
      let tr := (Terms.addTrees tr fo (F.outSteps.map (·.id))).1
      .ok { c with st := { c.st with trees := some tr, curLine := 0, curName := "", curSrc := "" }, cycle := cycle }

/-- Checks an arena log (its steps, as `JsonLog.stepOf` reads them)
against the claim's term files: the input file's terms and the output
file's terms are equivalent (`V.checkD_sound`), under the soundness of the
classes `P`. -/
def checkD (P : Procs) (F : Terms.Files) (inName outName : String) (byRef : Bool) (log : List Step)
    (cycle : Bool := false) : R DResult := do
  let tin ← match ofFile F.inSteps F.inRoots with
    | .ok t => pure t
    | .error m => throw { kind := "terms.format", msg := s!"input: {m}" }
  let tout ← match ofFile F.outSteps F.outRoots with
    | .ok t => pure t
    | .error m => throw { kind := "terms.format", msg := s!"output: {m}" }
  let FI ← loadSteps {} F.inSteps.toList
  let FO ← loadSteps {} F.outSteps.toList
  if !rootsBool FI F.inRoots.toList then throw { kind := "terms.format", msg := "input: a root is not of sort bool" }
  if !rootsBool FO F.outRoots.toList then throw { kind := "terms.format", msg := "output: a root is not of sort bool" }
  let c0 ← dinit F inName outName byRef cycle
  let c ← dsteps P c0 log
  if !c.query then throw { kind := "log.order", msg := "the log has no q step: it claims nothing" }
  let qin := c.qs.map (·.1)
  let qout := c.qs.map (·.2)
  let pre := s!"line {c.qline} q: "
  if byRef then
    if qin != F.inRoots.toList then
      throw { kind := "q.bind-in", msg := pre ++ s!"the input roots {qin} are not the file's root nodes {F.inRoots.toList} (the input by reference)" }
  else
    if (teqList c.store FI (FI.size + 1) {} qin F.inRoots.toList).isNone then
      throw { kind := "q.bind-in", msg := pre ++ "the input roots are not the input file's roots (as trees, in order)" }
  if (teqVList c.store c.view FO (FO.size + 1) {} qout F.outRoots.toList).isNone then
    throw { kind := "q.bind-out", msg := pre ++ "the output roots' current structure is not the output file's roots (as trees, in order)" }
  if !hiddenOk c.store c.view c.qs c.qx then
    throw { kind := "q.hidden", msg := pre ++ "a hidden atom of one root is hidden by another root, occurs in another root's input or in an output root" }
  return { tin, tout, c, hidden := c.qx.flatten }

end ArenaReplay.V
