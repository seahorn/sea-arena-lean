-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The checker of elaborated logs (docs/ElaboratedLog.md), in the shape of
the certified checker M2, without proofs: an id -> term map (the d steps,
immutable), a table of facts, and local checks of each step. No
union-find, no congruence closure, no current structure. Classes cong
(as c steps) and eval are checked; ac, lin, slice, bool are counted (their
verified decision procedures are M2/M3 work), with their views checked.
Every node has a known sort and every equality relates two nodes of one
sort (docs/Format.md, section 3, "Sorts").
-/
import ArenaReplay.Check
import ArenaReplay.JsonLog
import ArenaReplay.Terms
namespace ArenaReplay.ECheck
open Json

abbrev R := Except Rej

structure CS where
  st : St := { noClosure := true, strictSort := true }
  /-- per fact id: its sides (equalities), NIL for an atom fact; `fk`: 0
  not stated, 1 equality, 2 atom. -/
  fa : Array UInt32 := #[]
  fb : Array UInt32 := #[]
  fk : ByteArray := .empty
  memo : Std.HashMap UInt32 Nat := {}
  n : Std.HashMap String Nat := {}
  byClass : Std.HashMap String Nat := {}
  unchecked : Std.HashMap String Nat := {}
  query : Bool := false
  /-- q's roots (the binding compares them with the term files). -/
  qin : Array UInt32 := #[]
  qout : Array UInt32 := #[]
  /-- The log refers to its input term file. -/
  byRef : Bool := false
  /-- The line of q. -/
  qline : Nat := 0
  line : Nat := 0
  deriving Inhabited

def bump (m : Std.HashMap String Nat) (k : String) (by_ : Nat := 1) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + by_)

def CS.fail (c : CS) (kind msg : String) : Rej := { kind, msg := s!"line {c.line}: {msg}" }

def CS.node (c : CS) (n : Int) (role : String) : R UInt32 := do
  if n < 0 || !c.st.defined n.toNat then throw (c.fail "el.node" s!"{role} {n} is not defined")
  return n.toNat.toUInt32

/-- The sides of fact f, which must be a stated equality. -/
def CS.eq (c : CS) (f : Int) : R (UInt32 × UInt32) := do
  if f < 0 || f.toNat >= c.fk.size || c.fk[f.toNat]! != 1 then
    throw (c.fail "el.fact" s!"fact {f} is not a stated equality")
  return (c.fa[f.toNat]!, c.fb[f.toNat]!)

/-- f proves x = y (either way); -1 proves x = x. -/
def CS.proves (c : CS) (f : Int) (x y : UInt32) (what : String) : R Unit := do
  if f == -1 then
    if x != y then throw (c.fail "el.refl" s!"{what}: -1 cites {x} = {y}, which are not one node")
    return
  let (p, q) ← c.eq f
  if !((p == x && q == y) || (p == y && q == x)) then
    throw (c.fail "el.cite" s!"{what}: fact {f} states {p} = {q}, not {x} = {y}")

/-- States the next fact (fact ids are implicit: 0, 1, .. in order). -/
def CS.addFact (c : CS) (a b : UInt32) (kind : UInt8) : R CS := do
  return { c with fa := c.fa.push a, fb := c.fb.push b, fk := c.fk.push kind }

def natF (f : Fields) (k : Nat) (c : CS) (name : String) : R Int :=
  match f[k]! with
  | some (.int i) => pure i
  | _ => throw (c.fail "log.format" s!"field '{name}' is not an integer")

def intsF (f : Fields) (k : Nat) (c : CS) (name : String) (opt := false) : R (Array Int) :=
  match f[k]! with
  | some (.ints a) => pure a
  | some (.arr #[]) => pure #[]
  | none => if opt then pure #[] else throw (c.fail "log.format" s!"no field '{name}'")
  | _ => throw (c.fail "log.format" s!"field '{name}' is not a list of integers")

@[inline] def argOf (s : St) (n : UInt32) (j : Nat) : UInt32 := g s.darg (g s.argBeg n + j.toUInt32)

/-- u and v have one head: operator (iff as =), parameters, sort and
arity. -/
def sameHead (s : St) (u v : UInt32) : Bool :=
  let i := u.toNat
  let j := v.toNat
  let o := s.op[i]!
  St.sigOp o == St.sigOp s.op[j]! && s.p1[i]! == s.p1[j]! && s.p2[i]! == s.p2[j]! &&
  s.sort[i]! == s.sort[j]! && s.arity[i]! == s.arity[j]!

/-- An equality between x and y needs one known sort (d steps have known
sorts, so this compares them). -/
def CS.sameSort (c : CS) (x y : UInt32) (what : String) : R Unit := do
  let sx := c.st.sort[x.toNat]!
  let sy := c.st.sort[y.toNat]!
  if sx != sy || !known sx then
    throw (c.fail "el.sort" s!"{what}: {x} is {sortName sx}, {y} is {sortName sy}")

/-- The view of a step: node -> handle, each entry proved by its fact. -/
def readView (c : CS) (v : Array Int) : R (Std.HashMap UInt32 UInt32) := do
  if v.size % 3 != 0 then throw (c.fail "log.format" "view is not a list of triples")
  let mut m : Std.HashMap UInt32 UInt32 := {}
  let mut j := 0
  while j + 2 < v.size do
    let n ← c.node v[j]! "view node"
    let h ← c.node v[j + 1]! "view handle"
    if m.contains n then throw (c.fail "el.view" s!"node {n} is in the view twice")
    c.sameSort n h s!"view entry {n} -> {h}"
    c.proves v[j + 2]! n h s!"view entry {n} -> {h}"
    m := m.insert n h
    j := j + 3
  return m

@[inline] def rd (m : Std.HashMap UInt32 UInt32) (n : UInt32) : UInt32 := m.getD n n

/-- The value of handle n under the view (arena-check.py `value` over the
d structure, with the view instead of the classes): a literal's value, or
the operator applied to the values of its read arguments; an ite takes
its read condition's branch. none if not ground. The memo is sound
across steps: a handle's value is proved whatever view computed it.
Reading must be well-founded (docs/ElaboratedLog.md, "Termination"): a
node met again while its arguments are being read is a cycle of the view,
`el.cycle`. -/
def value (c : CS) (m : Std.HashMap UInt32 UInt32) (n0 : UInt32) : R (Option Nat × CS) := do
  let s := c.st
  let mut memo := c.memo
  let c := { c with memo := {} }
  let mut stack := #[n0]
  let mut opened : Std.HashSet UInt32 := {}
  let mut fail := false
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    if memo.contains n then
      stack := stack.pop
      continue
    match s.literal n.toNat with
    | some v =>
      memo := memo.insert n v
      stack := stack.pop
      continue
    | none => pure ()
    let o := s.op[n.toNat]!
    let k := (g s.arity n).toNat
    let arg (j : Nat) : UInt32 := rd m (argOf s n j)
    if o == Op.ite then
      match memo.get? (arg 0) with
      | none =>
        if g s.arity (arg 0) == 0 && (s.literal (arg 0).toNat).isNone then fail := true; break
        if opened.contains (arg 0) then
          throw (c.fail "el.cycle" s!"reading node {n} through the view reaches {arg 0} again")
        opened := opened.insert n
        stack := stack.push (arg 0)
      | some cv =>
        let pick := if cv != 0 then arg 1 else arg 2
        match memo.get? pick with
        | some v =>
          memo := memo.insert n v
          stack := stack.pop
        | none =>
          if g s.arity pick == 0 && (s.literal pick.toNat).isNone then fail := true; break
          if opened.contains pick then
            throw (c.fail "el.cycle" s!"reading node {n} through the view reaches {pick} again")
          opened := opened.insert n
          stack := stack.push pick
      continue
    if k == 0 || o == Op.opaque_ then fail := true; break
    let mut todo := #[]
    for j in [0:k] do
      if !memo.contains (arg j) then todo := todo.push (arg j)
    if !todo.isEmpty then
      if todo.any fun a => g s.arity a == 0 && (s.literal a.toNat).isNone then fail := true; break
      if let some a := todo.find? opened.contains then
        throw (c.fail "el.cycle" s!"reading node {n} through the view reaches {a} again")
      opened := opened.insert n
      stack := stack ++ todo
      continue
    let srt := s.sort[n.toNat]!
    let asorts := (List.range k).toArray.map fun j => g s.sort (arg j)
    if (srt != sBool && !isBv srt) || asorts.any (fun a => a != sBool && !isBv a) then
      fail := true; break
    let w := if isBv srt then srt.toNat else 0
    let ws := asorts.map fun a => if isBv a then a.toNat else 0
    let vals := (List.range k).toArray.map fun j => memo.getD (arg j) 0
    match evalOp o w vals ws (s.p2[n.toNat]!).toNat with
    | none => fail := true; break
    | some v =>
      memo := memo.insert n v
      stack := stack.pop
  let r := if fail then none else memo.get? n0
  return (r, { c with memo })

/-- The classes of e steps in an elaborated log: a closed list. `ac` names
its operator. -/
def acOps : List String := ["and", "or", "xor", "bvadd", "bvmul", "bvand", "bvor", "bvxor"]

def eClassOk (label : String) : Option String :=
  if ["lin", "slice", "bool", "eval", "subst", "cmp", "array"].contains label then some label
  else if label.startsWith "ac(" && label.endsWith ")" &&
      acOps.contains ((label.drop 3).dropEnd 1).toString then some "ac"
  else none

def step (c : CS) (f : Fields) (line : Nat) : R CS := do
  let c := { c with line }
  if c.query then throw (c.fail "log.order" "a step after q")
  match JsonLog.strOf? f Key.t with
  | some "d" =>
    let st ← JsonLog.stepOf f line
    let s := { c.st with curLine := line, curName := s!"d {st.id}" }
    let s ← s.doD st
    return { c with st := s, n := bump c.n "d" }
  | some "c" =>
    let id := c.fk.size
    let a ← c.node (← natF f Key.a c "a") "a"
    let b ← c.node (← natF f Key.b c "b") "b"
    let args ← intsF f Key.args c "args"
    let s := c.st
    if !sameHead s a b then throw (c.fail "el.cong" s!"c {id}: {a} and {b} differ in operator, parameters, sort or arity")
    let k := (g s.arity a).toNat
    if args.size != k then throw (c.fail "el.cong" s!"c {id}: {args.size} argument facts for arity {k}")
    for j in [0:k] do
      c.proves args[j]! (argOf s a j) (argOf s b j) s!"c {id} argument {j}"
    let c ← c.addFact a b 1
    return { c with n := bump c.n "c" }
  | some "v" =>
    let id ← natF f Key.id c "id"
    let n ← c.node (← natF f Key.of c "of") "of"
    let args ← intsF f Key.args c "args"
    let by_ ← intsF f Key.by_ c "by"
    let s := c.st
    let i := n.toNat
    let o := s.op[i]!
    let p1 := (s.p1[i]!).toNat
    if id < 0 then throw (c.fail "log.format" "v: a negative id")
    let st : Step := {
      kind := .d, line, id := id.toNat, args := args.map Int.toNat,
      op := if o == Op.opaque_ then s.names[p1]! else opName o, isOpaque := o == Op.opaque_,
      sort := sortName s.sort[i]!,
      text := if o == Op.atom then s.atomText[p1]! else "",
      val := if o == Op.num then s.numVal[p1]! else 0,
      hi := if o == Op.extract then p1 else 0, lo := if o == Op.extract then (s.p2[i]!).toNat else 0 }
    if args.any (· < 0) then throw (c.fail "log.format" "v: a negative argument")
    let s ← { s with curLine := line, curName := s!"v {id}" }.doD st
    let c := { c with st := s }
    let v := id.toNat.toUInt32
    let fid := c.fk.size
    if !sameHead s n v then throw (c.fail "el.cong" s!"v {fid}: {n} and {v} differ in operator, parameters, sort or arity")
    let k := (g s.arity n).toNat
    if by_.size != k then throw (c.fail "el.cong" s!"v {fid}: {by_.size} argument facts for arity {k}")
    for j in [0:k] do
      c.proves by_[j]! (argOf s n j) (argOf s v j) s!"v {fid} argument {j}"
    let c ← c.addFact n v 1
    return { c with n := bump c.n "v" }
  | some "t" =>
    let id := c.fk.size
    let a ← c.node (← natF f Key.a c "a") "a"
    let b ← c.node (← natF f Key.b c "b") "b"
    let ch ← intsF f Key.chain c "chain"
    if ch.isEmpty then throw (c.fail "el.trans" s!"t {id}: an empty chain")
    c.sameSort a b s!"t {id}"
    let mut x := a
    let mut weak := false
    for fi in ch do
      if fi ≥ 0 && fi.toNat < c.fk.size && c.fk[fi.toNat]! == 3 then
        -- a weak edge (w step): forward only
        if c.fa[fi.toNat]! != x then
          throw (c.fail "el.trans" s!"t {id}: weak fact {fi} does not leave the chain at {x}")
        x := c.fb[fi.toNat]!
        weak := true
        continue
      let (p, q) ← c.eq fi
      if p == x then x := q
      else if q == x then x := p
      else throw (c.fail "el.trans" s!"t {id}: fact {fi} ({p} = {q}) does not continue the chain at {x}")
    if x != b then throw (c.fail "el.trans" s!"t {id}: the chain ends at {x}, not {b}")
    let c ← c.addFact a b (if weak then 3 else 1)
    return { c with n := bump c.n "t" }
  | some "e" =>
    let id := c.fk.size
    let a ← c.node (← natF f Key.a c "a") "a"
    let b ← c.node (← natF f Key.b c "b") "b"
    let some label := JsonLog.strOf? f Key.class_ | throw (c.fail "el.class" s!"e {id} without class")
    let some cls := eClassOk label
      | throw (c.fail "el.class" s!"e {id}: class '{label}' is not a class of elaborated logs (ac(op), lin, slice, bool, subst, cmp, eval)")
    c.sameSort a b s!"e {id}"
    let m ← readView c (← intsF f Key.view c "view" true)
    for h in ← intsF f Key.hints c "hints" true do
      if h < 0 || h.toNat >= c.fk.size then throw (c.fail "el.fact" s!"hint {h} is not an earlier fact")
    let mut c := c
    if cls == "eval" then
      let (va, c1) ← value c m (rd m a)
      let (vb, c2) ← value c1 m (rd m b)
      c := c2
      let sa := c.st.sort[a.toNat]!
      let sb := c.st.sort[b.toNat]!
      match va, vb with
      | some x, some y =>
        if (sa, x) != (sb, y) then
          throw (c.fail "e.eval" s!"e {id}: a evaluates to {x}:{sortName sa}, b to {y}:{sortName sb}")
      | _, _ => throw (c.fail "e.eval" s!"e {id}: a side has no constant value under the view")
      c := { c with byClass := bump c.byClass "eval" }
    else
      c := { c with byClass := bump c.byClass cls, unchecked := bump c.unchecked cls }
    let c' ← c.addFact a b 1
    return { c' with n := bump c'.n "e" }
  | some "f" =>
    let id := c.fk.size
    let cls := (JsonLog.strOf? f Key.class_).getD ""
    if cls != "lin" then
      throw (c.fail "el.class" s!"f {id}: class '{cls}' is not a class of f steps (lin)")
    let atom := (JsonLog.strOf? f Key.atom).getD ""
    let args ← intsF f Key.args c "args"
    let some (na, ni) := (match atom with
        | "ne" => some (2, 0) | "diff" => some (2, 1) | "range" => some (1, 2) | _ => none)
      | throw (c.fail "log.format" s!"f {id} with an unknown atom '{atom}'")
    let ints ← match f[Key.ints]! with
      | some (.ints a) => pure a
      | some (.arr #[]) => pure #[]
      | some (.arr vs) => vs.mapM fun v => match JsonLog.intLike v with
          | some i => pure i
          | none => throw (c.fail "log.format" s!"f {id}: ints are not decimals")
      | _ => throw (c.fail "log.format" s!"f {id}: ints are not decimals")
    if (args.size, ints.size) != (na, ni) then
      throw (c.fail "log.format" s!"f {id}: {atom} takes {na} nodes and {ni} ints")
    let mut ws : Array UInt32 := #[]
    for n in args do ws := ws.push c.st.sort[(← c.node n "argument").toNat]!
    if ws.any (fun w => !isBv w || w != ws[0]!) then
      throw (c.fail "el.sort" s!"f {id}: {atom} over nodes {args.toList} of sorts {ws.toList.map sortName}: not bit-vectors of one width")
    let _ ← readView c (← intsF f Key.view c "view" true)
    for h in ← intsF f Key.hints c "hints" true do
      if h < 0 || h.toNat >= c.fk.size then throw (c.fail "el.fact" s!"hint {h} is not an earlier fact")
    let c ← c.addFact NIL NIL 2
    return { c with n := bump c.n "f", byClass := bump c.byClass s!"fact.{cls}",
                    unchecked := bump c.unchecked s!"fact.{cls}" }
  | some "w" =>
    -- drop-def: a weak edge a -> b; counted, not checked here (the
    -- certified checker decides it, docs/Proof.md "Drops")
    let a ← c.node (← natF f Key.a c "a") "a"
    let b ← c.node (← natF f Key.b c "b") "b"
    let c ← c.addFact a b 3
    return { c with n := bump c.n "w", unchecked := bump c.unchecked "w" }
  | some "ack" =>
    -- Ackermann reduction: a weak edge a -> b; counted, not checked here
    -- (the certified checker decides it, docs/Proof.md "Ackermann")
    let a ← c.node (← natF f Key.a c "a") "a"
    let b ← c.node (← natF f Key.b c "b") "b"
    let c ← c.addFact a b 3
    return { c with n := bump c.n "ack", unchecked := bump c.unchecked "ack" }
  | some "q" =>
    let ins ← intsF f Key.in_ c "in"
    let outs ← intsF f Key.out c "out"
    let by_ ← intsF f Key.by_ c "by"
    if ins.size != outs.size || ins.size != by_.size then
      throw (c.fail "q.shape" s!"{ins.size} input roots, {outs.size} output roots, {by_.size} facts")
    let mut qin := #[]
    let mut qout := #[]
    for i in [0:ins.size] do
      let x ← c.node ins[i]! "input root"
      let y ← c.node outs[i]! "output root"
      c.sameSort x y s!"q root {i}"
      let fi := by_[i]!
      if fi ≥ 0 && fi.toNat < c.fk.size && c.fk[fi.toNat]! == 3 then
        if c.fa[fi.toNat]! != x || c.fb[fi.toNat]! != y then
          throw (c.fail "el.cite" s!"q root {i}: weak fact {fi} does not lead from {x} to {y}")
      else c.proves fi x y s!"q root {i}"
      qin := qin.push x
      qout := qout.push y
    return { c with query := true, qin, qout, qline := line }
  | t => throw (c.fail "log.format" s!"unknown step {repr t}")

/-- The claim's term files (docs/Format.md, section 1): names and bytes. -/
structure Files where
  inName : String
  inData : ByteArray
  outName : String
  outData : ByteArray

/-- The input by reference: the header names the input term file and its
hash; the file's node lines are the log's first d steps, with the checks
of a d step (docs/Format.md, section 3, "The input"). `files`: the claim's
term files, read (none: `--unbound`, which a log by reference cannot
be). -/
def loadInput (c : CS) (m : JsonLog.Meta) (files : Option (Files × Terms.Files)) : R CS := do
  match m.input, files with
  | none, _ => return c
  | some f, none =>
    throw { kind := "log.input-hash", msg := s!"the log refers to the input term file {f}: give it as --input" }
  | some _, some (fs, t) =>
    Terms.checkHash fs.inName fs.inData m
    let mut s := c.st
    for st in t.inSteps do
      s := { s with curLine := st.line, curName := s!"d {st.id}", curSrc := fs.inName }
      s ← s.doD st
    return { c with st := { s with curLine := 0, curName := "", curSrc := "" },
                    n := bump c.n "input" t.inSteps.size }

/-! ## The binding (docs/Format.md, "The claim and the binding")

The claim of a checked log is about the two term files: q's input roots
are the input file's roots and q's output roots the output file's, in
order and as trees (operator, sort, parameters, arguments, recursively;
ids and sharing do not matter). The tree of a node of the elaborated log
is its d or v structure. -/

/-- The tree id (in `tr`) of each node reachable from `roots` in the
log's store, through d / v arguments; NIL for a node whose tree is not a
tree of the files (then it equals no file root). Arguments are defined
before their users, so the walk ends. -/
def logTrees (s : St) (tr : Trees) (roots : Array UInt32) : Array UInt32 := Id.run do
  let mut memo : Array UInt32 := Array.replicate s.op.size NIL
  let mut done : ByteArray := ByteArray.mk (Array.replicate s.op.size 0)
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    if done[n.toNat]! != 0 then
      stack := stack.pop
      continue
    let k := (g s.arity n).toNat
    let mut todo := #[]
    for j in [0:k] do
      let a := argOf s n j
      if done[a.toNat]! == 0 then todo := todo.push a
    if !todo.isEmpty then
      stack := stack ++ todo
      continue
    let args := (List.range k).toArray.map fun j => memo[(argOf s n j).toNat]!
    let t := if args.contains NIL then NIL else (tr.table.get? (s.treeKey n.toNat args)).getD NIL
    memo := memo.set! n.toNat t
    done := done.set! n.toNat 1
    stack := stack.pop
  return memo

/-- The head of node n (its tree key without the arguments) and its
arity, for messages. -/
def headOf (s : St) (n : UInt32) : TKey × Nat :=
  ({ s.treeKey n.toNat #[] with args := #[] }, (g s.arity n).toNat)

def showHead (s : St) (n : UInt32) : String :=
  let (k, a) := headOf s n
  let prm := if k.name != "" then s!" \"{k.name}\"" else ""
  let prm := if k.op == Op.num then s!" {k.p1}" else if k.op == Op.extract then s!" {k.p1} {k.p2}" else prm
  let nm := if k.op == Op.opaque_ then "app" else opName k.op
  s!"{nm} {sortName k.sort}{prm}, {a} arguments"

/-- The log's roots are the file's roots: equal in number and, in order,
the same trees (arena-check.py `bind_terms`). `lt`: the log's tree ids,
`ft`: the file store's. On a difference, the message names the first
node pair that differs. -/
def bindRoots (kind side : String) (s : St) (roots : Array UInt32) (lt : Array UInt32)
    (fs : St) (froots : Array Nat) (ft : Array UInt32) : R Unit := do
  if roots.size != froots.size then
    throw { kind, msg := s!"the log has {roots.size} {side} roots, the file {froots.size}" }
  for i in [0:roots.size] do
    let r := roots[i]!
    let fr := froots[i]!.toUInt32
    let a := lt[r.toNat]!
    if a != NIL && a == ft[fr.toNat]! then continue
    -- descend to the first difference
    let mut m := r
    let mut f := fr
    for _ in [0:s.op.size + 1] do
      if headOf s m != headOf fs f then break
      let k := (g s.arity m).toNat
      let some j := (List.range k).find? (fun j =>
          let x := lt[(argOf s m j).toNat]!
          x == NIL || x != ft[(argOf fs f j).toNat]!)
        | break
      m := argOf s m j
      f := argOf fs f j
    throw { kind, msg := s!"{side} root {i}: log node {m} ({showHead s m}) is not file node {f} ({showHead fs f})" }

/-- The binding of a checked log (after q) to its term files. The output
file's roots are, as trees, q's output roots. The input file's roots are,
as trees, q's input roots; with the input by reference, q's input roots
are the file's root nodes themselves (ids): the file's lines are the
log's first d steps, so the root node is the file's tree. -/
def bind (c : CS) (fs : Files) (t : Terms.Files) (byRef : Bool) : R Unit := do
  let fo ← Terms.load { noClosure := true, strictSort := true } fs.outName t.outSteps
  let (tr, ot) := Terms.addTrees {} fo (t.outSteps.map (·.id))
  if byRef then
    if c.qin.size != t.inRoots.size then
      throw { kind := "q.bind-in", msg := s!"the log has {c.qin.size} input roots, the file {t.inRoots.size}" }
    for i in [0:c.qin.size] do
      if c.qin[i]!.toNat != t.inRoots[i]! then
        throw { kind := "q.bind-in",
                msg := s!"input root {i}: log node {c.qin[i]!} is not file node {t.inRoots[i]!} (the input by reference: the roots are the file's nodes)" }
  else
    let fi ← Terms.load { noClosure := true, strictSort := true } fs.inName t.inSteps
    let (tr, it) := Terms.addTrees tr fi (t.inSteps.map (·.id))
    bindRoots "q.bind-in" "input" c.st c.qin (logTrees c.st tr c.qin) fi t.inRoots it
  bindRoots "q.bind-out" "output" c.st c.qout (logTrees c.st tr c.qout) fo t.outRoots ot

/-- Folds the checker over an elaborated log and binds it to the claim's
term files (input, output). `files = none` is `--unbound`: the steps are
checked, the claim is about no file. -/
def run (b : ByteArray) (files : Option Files := none) : R CS := do
  let stop := b.size
  let mut c : CS := {}
  let terms ← match files with
    | none => pure none
    | some fs =>
      let t ← Terms.readFiles fs.inData fs.outData fs.inName fs.outName (JsonLog.readMeta b).layers
      pure (some (fs, t))
  let mut i := 0
  let mut line := 1
  let mut header := false
  while i < stop do
    let e := JsonLog.lineEnd b i stop
    if skipWs b i e != e then
      let f ← match parseLine b i e with
        | .ok (some f) => pure f
        | .ok none => throw (JsonLog.fmt line "not a JSON object")
        | .error m => throw (JsonLog.fmt line s!"not JSON: {m}")
      if !header then
        if JsonLog.strOf? f Key.t != some "arena-elab" then
          throw (JsonLog.fmt line "no header {\"t\":\"arena-elab\",\"version\":<n>}")
        let (version, layers) ← JsonLog.headerLayers f line "{\"t\":\"arena-elab\",\"version\":<n>}"
        header := true
        if !JsonLog.headerRefOk f then throw (JsonLog.fmt line "input and input-hash are a pair of strings")
        let m : JsonLog.Meta := { input := JsonLog.strOf? f Key.input, inputHash := JsonLog.strOf? f Key.inputHash,
                                  version, layers }
        c := { c with st := { c.st with arrays := layers.contains "arrays", ptr := layers.contains "ptr-erasure" } }
        c ← loadInput { c with byRef := m.input.isSome } m terms
      else
        c ← step c f line
    i := e + 1
    line := line + 1
  if !c.query then throw { kind := "log.order", msg := "the log has no q step: it claims nothing" }
  if let some (fs, t) := terms then
    match bind c fs t c.byRef with
    | .ok () => pure ()
    | .error r => throw { r with msg := s!"line {c.qline} q: {r.msg}" }
  return c

end ArenaReplay.ECheck
