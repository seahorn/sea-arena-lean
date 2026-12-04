-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The replay of d / e / x / f / q steps (arena-check.py `Checker.do_*`), with
the `cong` and `eval` classes. The classes ac, lin, slice and bool (and the
lin class of f steps) are recognised and counted, not checked (M0).
-/
import ArenaReplay.State
import ArenaReplay.Eval
namespace ArenaReplay
namespace St

abbrev R := Except Rej

/-- Ids index the columns; an id far beyond the defined ones would make
them huge. M0 rejects such a log visibly (`limit.id`) instead. -/
def idLimit (s : St) : Nat := 2 * s.nD + (1 <<< 22)

def live (s : St) (n : Nat) (kind role : String) : R Unit := do
  if !s.defined n then throw (s.fail kind s!"{role} {n} is not defined")
  let k := s.killed[n]!
  if k != 0 then throw (s.fail kind s!"{role} {n} was killed at line {k}")

def describe (s : St) (n : Nat) : String :=
  let o := s.op[n]!
  let nm := if o == Op.opaque_ then s.names[(s.p1[n]!).toNat]! else opName o
  s!"node {n} ({nm} {sortName s.sort[n]!})"

/-- Grows the node columns to hold id n. -/
def growNodes (s : St) (n : Nat) : St := Id.run do
  let mut s := s
  let mut uf := s.uf
  let mut pfs := s.pfs
  s := { s with uf := {}, pfs := {} }
  while s.op.size <= n do
    s := { s with
      op := s.op.push Op.undef, sort := s.sort.push sInvalid, p1 := s.p1.push 0,
      p2 := s.p2.push 0, argBeg := s.argBeg.push 0, arity := s.arity.push 0,
      dline := s.dline.push 0, killed := s.killed.push 0, firstUse := s.firstUse.push NIL,
      mark := s.mark.push 0 }
    if s.proofs then pfs := { pfs with pf := pfs.pf.push NIL, pr := pfs.pr.push 0 }
    uf := { uf with
      parent := uf.parent.push NIL, size := uf.size.push 0, hasConst := uf.hasConst.push 0,
      cval := uf.cval.push 0, cnode := uf.cnode.push NIL, csort := uf.csort.push sUnk,
      useHead := uf.useHead.push NIL }
  return { s with uf, pfs }

def intern (m : Std.HashMap String UInt32) (a : Array String) (t : String) :
    UInt32 × Std.HashMap String UInt32 × Array String :=
  match m.get? t with
  | some i => (i, m, a)
  | none => let i := a.size.toUInt32; (i, m.insert t i, a.push t)

def internNum (s : St) (v : Nat) : UInt32 × St :=
  match s.numIds.get? v with
  | some i => (i, s)
  | none =>
    let i := s.numVal.size.toUInt32
    (i, { s with numIds := s.numIds.insert v i, numVal := s.numVal.push v })

/-! ## d -/

/-- arena-check.py `check_sort`: the node's sort fits its operator and the
argument sorts (an argument of unknown sort passes). -/
def checkSort (s : St) (st : Step) (o : UInt8) (srt : UInt32) (args : Array UInt32) : R Unit := do
  let as := args.map fun a => g s.sort a
  let opn := if o == Op.opaque_ then s!"opaque:{st.op}" else opName o
  let bad (why : String) : R Unit :=
    throw (s.fail "d.sort"
      s!"{opn} of sort {st.sort}: {why} (arguments: {if as.isEmpty then "none" else " ".intercalate (as.toList.map sortName)})")
  if srt == sInvalid then return ← bad "not a sort"
  if s.strictSort && srt == sUnk then
    return ← bad "the sort ? is not allowed: every node's sort must be known"
  if o == Op.opaque_ then return
  if srt == sUnk && o != Op.atom then
    return ← bad "only atoms and foreign operators may have the unknown sort ?"
  let shape := opShape o
  let wOf (x : UInt32) : Option Nat := if isBv x then some x.toNat else none
  if o == Op.num then
    if !isBv srt then bad "a numeral needs a bit-vector sort"
  else if o == Op.true_ || o == Op.false_ || shape == .bool || shape == .eq || shape == .cmp then
    if srt != sBool then return ← bad "the sort is bool"
    if shape == .bool && as.any (fun a => known a && a != sBool) then
      return ← bad "arguments must be bool"
    if shape == .eq && known as[0]! && known as[1]! && as[0]! != as[1]! then
      return ← bad "arguments of different sorts"
    if shape == .cmp then
      let ws := as.filterMap wOf
      if as.any (fun a => known a && !isBv a) || ws.any (· != ws[0]!) then
        return ← bad "arguments must be bit-vectors of one width"
  else if shape == .ite then
    if known as[0]! && as[0]! != sBool then return ← bad "the condition must be bool"
    for a in as[1:] do
      if known a && known srt && a != srt then return ← bad "a branch differs from the sort"
  else if shape == .bv then
    if !isBv srt || as.any (fun a => known a && a != srt) then
      return ← bad "arguments and result must be bit-vectors of one width"
  else if shape == .concat then
    let allW := as.all isBv
    let sum := as.foldl (fun acc a => acc + a.toNat) 0
    if as.any (fun a => known a && !isBv a) || !isBv srt || (allW && srt.toNat != sum) then
      return ← bad "the width must be the sum of the argument widths"
  else if shape == .extract then
    let a := as[0]!
    if (known a && !isBv a) || st.lo > st.hi || (isBv a && st.hi >= a.toNat)
        || !isBv srt || srt.toNat != st.hi - st.lo + 1 then
      return ← bad "needs lo <= hi < width and the width hi - lo + 1"
  else if shape == .ext then
    let a := as[0]!
    if (known a && !isBv a) || !isBv srt || (isBv a && srt < a) then
      return ← bad "needs an argument width at most the result width"

/-- The tree key of node n (arena-check.py `tree_key`), its arguments'
tree ids given. -/
def treeKey (s : St) (n : Nat) (args : Array UInt32) : TKey :=
  let o := s.op[n]!
  let p1 := (s.p1[n]!).toNat
  let name := if o == Op.atom then s.atomText[p1]! else if o == Op.opaque_ then s.names[p1]! else ""
  let (a, b) :=
    if o == Op.num then (s.numVal[p1]!, 0)
    else if o == Op.extract then (p1, (s.p2[n]!).toNat)
    else if o == Op.opaque_ then ((s.p2[n]!).toNat, 0)
    else (0, 0)
  { op := o, name, sort := s.sort[n]!, p1 := a, p2 := b, args }

/-- The tree id in the files of log node n (defined), or NIL
(arena-check.py `Trees.find`). -/
def findTree (s : St) (tr : Trees) (n : Nat) : UInt32 := Id.run do
  let b := s.argBeg[n]!
  let mut args : Array UInt32 := #[]
  for j in [0:(s.arity[n]!).toNat] do
    let a := (g s.darg (b + j.toUInt32)).toNat
    let t := if a < s.tid.size then s.tid[a]! else NIL
    if t == NIL then return NIL
    args := args.push t
  return (tr.table.get? (s.treeKey n args)).getD NIL

/-- The sort of the log's foreign node or atom (d step `st`, arguments
defined), arena-check.py `Trees.fix_sort`: a tree of the files has their
sort (`?` becomes it, another sort is d.sort); a foreign node that is not
a tree, the one result sort of its symbol (name, argument sorts) in the
files. A `?` that neither fixes is d.sort. -/
def fixSort (s : St) (tr : Trees) (st : Step) (o : UInt8) (srt : UInt32) : R UInt32 := do
  let name := if o == Op.atom then st.text else st.op
  let opn := if o == Op.opaque_ then s!"opaque:{st.op}" else opName o
  let argS := st.args.map fun a => s.sort[a]!
  let argT := st.args.map fun a => if a < s.tid.size then s.tid[a]! else NIL
  let mut cand : Array UInt32 :=
    if argT.contains NIL then #[] else tr.sorts.getD { op := o, name, args := argT } #[]
  let mut what := "the term files' tree"
  if cand.isEmpty && o != Op.atom then
    cand := tr.results.getD { name, argSorts := argS } #[]
    what := "its symbol in the term files"
  let shown := if argS.isEmpty then "none" else " ".intercalate (argS.toList.map sortName)
  let sorted := " ".intercalate ((cand.map sortName).qsort (· < ·)).toList
  if srt == sUnk then
    if cand.size == 1 then return cand[0]!
    throw (s.fail "d.sort" (s!"{opn} of sort ?: " ++
      (if cand.isEmpty then "not in the term files, its sort is not fixed"
       else s!"{what} has the sorts {sorted}") ++ s!" (arguments: {shown})"))
  if !cand.isEmpty && !cand.contains srt then
    throw (s.fail "d.sort" s!"{opn} of sort {st.sort}: {what} has the sorts {sorted}")
  return srt

def literal (s : St) (n : Nat) : Option Nat :=
  let o := s.op[n]!
  if o == Op.num then some s.numVal[(s.p1[n]!).toNat]!
  else if o == Op.true_ then some 1
  else if o == Op.false_ then some 0
  else none

/-- arena-check.py `congruence_add`. -/
def congruenceAdd (s : St) (n : UInt32) : R St := do
  let i := n.toNat
  let lit := s.literal i
  let srt := s.sort[i]!
  let mut uf := s.uf
  let mut sig := s.sig
  let s := { s with uf := {}, sig := {} }
  uf := { uf with parent := uf.parent.set! i n, size := uf.size.set! i 1,
                  useHead := uf.useHead.set! i NIL,
                  hasConst := uf.hasConst.set! i (if lit.isSome then 1 else 0),
                  cval := uf.cval.set! i (lit.getD 0),
                  cnode := uf.cnode.set! i (if lit.isSome then n else NIL),
                  csort := uf.csort.set! i (if known srt then srt else sUnk) }
  let b := s.argBeg[i]!
  let k := s.arity[i]!
  -- the distinct argument classes (sorted: wide and/or nodes have
  -- thousands of arguments)
  let roots := ((List.range k.toNat).toArray.map fun j =>
    findIn uf.parent (g s.darg (b + j.toUInt32))).qsort (· < ·)
  for j in [0:roots.size] do
    if j == 0 || roots[j]! != roots[j - 1]! then uf := uf.useAdd roots[j]! n
  let h := s.sigHashOf uf.parent n
  match sig.lookup s uf.parent h n with
  | none => return { s with uf, sig := sig.insert h n }
  | some m => ({ s with uf, sig } : St).union n m RCONG

/-- Records the tree id of the new node n (with the term files). -/
def setTid (s : St) (n : Nat) : St := Id.run do
  let some tr := s.trees | return s
  let t := s.findTree tr n
  let mut tid := s.tid
  let s := { s with tid := #[] }
  while tid.size <= n do tid := tid.push NIL
  return { s with tid := tid.set! n t }

def doD (s : St) (st : Step) : R St := do
  let n := st.id
  if s.defined n then
    throw (s.fail "d.redefined" s!"node {n} is already defined at line {s.dline[n]!}")
  let o ← if st.isOpaque then pure Op.opaque_ else
    match opCodes.get? st.op with
    | some o => pure o
    | none => throw (s.fail "d.arity" s!"unknown operator '{st.op}'")
  if o != Op.opaque_ then
    let (_, lo, hi, _) := opTable[o.toNat]!
    if st.args.size < lo || (match hi with | some h => st.args.size > h | none => false) then
      throw (s.fail "d.arity" s!"{st.op} with {st.args.size} arguments")
  for a in st.args do s.live a "d.dead-arg" "argument"
  let some srt := parseSort st.sort
    | throw { kind := "limit.width", msg := s!"line {st.line}: sort {st.sort} is wider than M0 supports" }
  if n >= s.idLimit || n >= NIL.toNat then
    throw { kind := "limit.id", msg := s!"line {st.line}: node id {n} is too far beyond the defined ids for M0" }
  let args := st.args.map Nat.toUInt32
  let srt ← match s.trees with
    | some tr => if o == Op.opaque_ || o == Op.atom then s.fixSort tr st o srt else pure srt
    | none => pure srt
  s.checkSort st o srt args
  let mut s := s.growNodes n
  -- parameters
  let mut p1 : UInt32 := 0
  let mut p2 : UInt32 := 0
  if o == Op.atom then
    let (i, m, a) := intern s.atomIds s.atomText st.text
    s := { s with atomIds := m, atomText := a }
    p1 := i
  else if o == Op.num then
    let v := (st.val % ((2 : Int) ^ srt.toNat)).toNat
    let (i, s') := s.internNum v
    s := s'
    p1 := i
  else if o == Op.extract then
    if st.hi >= maxWidth then
      throw { kind := "limit.width", msg := s!"line {st.line}: extract bound {st.hi} too large for M0" }
    p1 := st.hi.toUInt32
    p2 := st.lo.toUInt32
  else if o == Op.zext || o == Op.sext then
    p1 := srt
  else if o == Op.opaque_ then
    let (i, m, a) := intern s.nameIds s.names st.op
    s := { s with nameIds := m, names := a }
    p1 := i
  let base := s.darg.size.toUInt32
  s := { s with
    op := s.op.set! n o, sort := s.sort.set! n srt, p1 := s.p1.set! n p1, p2 := s.p2.set! n p2,
    argBeg := s.argBeg.set! n base, arity := s.arity.set! n args.size.toUInt32,
    dline := s.dline.set! n st.line.toUInt32 }
  let nn := n.toUInt32
  if s.noClosure then
    s := { s with darg := s.darg ++ args }
    return { s.setTid n with nD := s.nD + 1 }
  for j in [0:args.size] do
    let a := args[j]!
    let e := base + j.toUInt32
    s := { s with darg := s.darg.push a, carg := s.carg.push a, euser := s.euser.push nn,
                  enext := s.enext.push NIL, eprev := s.eprev.push NIL }
    s := s.edgeAdd e a
  s := s.setTid n
  s ← s.congruenceAdd nn
  return { s with nD := s.nD + 1 }

/-! ## eval -/

def blocked (s : St) (n : UInt32) : Bool :=
  g s.arity n == 0 && s.uf.hasConst[(s.find n).toNat]! == 0

def classConst (s : St) (n : UInt32) : Option Nat :=
  let r := (s.find n).toNat
  if s.uf.hasConst[r]! != 0 then some s.uf.cval[r]! else none

/-- arena-check.py `Checker.value`: the constant n denotes, or none. The
memo persists across steps. An explicit stack, not recursion. -/
def value (s : St) (n : UInt32) : Option Nat × St := Id.run do
  let mut memo := s.memo
  let s := { s with memo := {} }
  let mut stack := #[n]
  let mut res : Option Nat := none
  let mut done := false
  while h : stack.size > 0 do
    let m := stack[stack.size - 1]
    if memo.contains m then
      stack := stack.pop
      continue
    match s.classConst m with
    | some c =>
      memo := memo.insert m c
      stack := stack.pop
      continue
    | none => pure ()
    let o := s.op[m.toNat]!
    let b := g s.argBeg m
    let k := (g s.arity m).toNat
    let arg (j : Nat) : UInt32 := g s.darg (b + j.toUInt32)
    if o == Op.ite then
      let c0 := arg 0
      let c := match memo.get? c0 with | some v => some v | none => s.classConst c0
      match c with
      | none =>
        if s.blocked c0 then done := true; break
        stack := stack.push c0
      | some c =>
        let pick := if c != 0 then arg 1 else arg 2
        match memo.get? pick with
        | some v =>
          memo := memo.insert m v
          stack := stack.pop
        | none =>
          if s.blocked pick then done := true; break
          stack := stack.push pick
      continue
    if k == 0 || o == Op.opaque_ then done := true; break
    let mut todo : Array UInt32 := #[]
    for j in [0:k] do
      if !memo.contains (arg j) then todo := todo.push (arg j)
    if !todo.isEmpty then
      if todo.any s.blocked then done := true; break
      stack := stack ++ todo
      continue
    let srt := s.sort[m.toNat]!
    let w := if isBv srt then srt.toNat else 0
    let asorts := (List.range k).toArray.map fun j => g s.sort (arg j)
    if (srt != sBool && !isBv srt) || asorts.any (fun a => a != sBool && !isBv a) then
      done := true; break
    let ws := asorts.map fun a => if isBv a then a.toNat else 0
    let vals := (List.range k).toArray.map fun j => memo.getD (arg j) 0
    match evalOp o w vals ws (s.p2[m.toNat]!).toNat with
    | none => done := true; break
    | some v =>
      memo := memo.insert m v
      stack := stack.pop
  if !done then res := memo.get? n
  return (res, { s with memo })

/-! ## e and f -/

/-- The class named by an e step: its class field, else the label's first
dot-separated component; `ac(op)` gives ac. -/
def ruleClass (st : Step) : Option String :=
  let label := match st.cls with
    | some c => if c.isEmpty then (st.rule.splitOn ".").head! else c
    | none => (st.rule.splitOn ".").head!
  let name := (label.takeWhile Char.isLower).toString
  let rest := (label.drop name.length).toString
  let okRest := rest.isEmpty ||
    (rest.startsWith "(" && rest.endsWith ")" && rest.length >= 2 &&
      !(((rest.drop 1).dropEnd 1).toString.any fun c => c == '(' || c == ')'))
  if !name.isEmpty && okRest && ["cong", "eval", "ac", "lin", "slice", "bool", "subst", "cmp"].contains name then
    some name
  else none

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

def factStated (s : St) (f : Nat) : Bool := f < s.factLine.size && s.factLine[f]! != 0

def checkFact (s : St) (st : Step) (kind : String) : R Unit := do
  if s.factStated st.id then
    throw (s.fail kind s!"fact {st.id} is already stated at line {s.factLine[st.id]!}")
  for h in st.hints do
    if !s.factStated h then throw (s.fail kind s!"hint {h} is not an earlier fact")

def addFact (s : St) (st : Step) : R St := do
  if st.id >= 2 * (s.nE + s.nF) + (1 <<< 22) then
    throw { kind := "limit.id", msg := s!"line {st.line}: fact id {st.id} is too far beyond the stated ones for M0" }
  let mut fl := s.factLine
  while fl.size <= st.id do fl := fl.push 0
  return { s with factLine := fl.set! st.id st.line.toUInt32 }

def doE (s : St) (st : Step) : R St := do
  s.live st.a "e.dead" "a"
  s.live st.b "e.dead" "b"
  s.checkFact st "e.fact"
  let sa := s.sort[st.a]!
  let sb := s.sort[st.b]!
  if known sa && known sb && sa != sb then
    throw (s.fail "e.sort" s!"a {st.a} is {sortName sa}, b {st.b} is {sortName sb}")
  let mut s := s
  if st.rid.isSome then s := { s with nRid := s.nRid + 1 }
  s := { s with premises := st.premises.foldl (·.insert ·) s.premises }
  let a := st.a.toUInt32
  let b := st.b.toUInt32
  match ruleClass st with
  | none =>
    if !s.allow.contains st.rule then
      throw (s.fail "e.rule-unknown"
        s!"rule {st.rule} has no rule class (--allow-unchecked {st.rule} trusts it)")
    s := { s with unchecked := bump s.unchecked st.rule }
  | some cls =>
    if cls == "cong" then
      if s.find a != s.find b then
        throw (s.fail "e.cong" s!"rule {st.rule} [cong]: {s.describe st.a} and {s.describe st.b} are in different classes")
    else if cls == "eval" then
      let (va, s1) := s.value a
      let (vb, s2) := s1.value b
      s := s2
      match va, vb with
      | some x, some y =>
        if x != y then
          throw (s.fail "e.eval" s!"rule {st.rule} [eval]: a = {s.describe st.a} evaluates to {x}, b = {s.describe st.b} to {y}")
      | _, _ =>
        let side := if va.isNone then st.a else st.b
        throw (s.fail "e.eval" s!"rule {st.rule} [eval]: {s.describe side} has no constant value (not ground)")
    else
      s := { s with skipped := bump s.skipped cls }
    s := { s with byClass := bump s.byClass cls }
  s ← s.addFact st
  s ← s.union a b st.id.toUInt32
  let (cyc, s') := s.reaches b a
  s := s'
  if cyc then
    throw (s.fail "e.cycle"
      s!"b {st.b} reaches a {st.a} through the current structure: patching a to b would make a cycle")
  s := s.patch a b
  return { s with nE := s.nE + 1 }

/-- The width of a bit-vector node: its d sort's. A node of the unknown
sort `?` has none: its class's sort is not read (a `?` node must not reach
a class as if it had a bit-vector sort; the legacy binding cannot fix it). -/
def nodeWidth (s : St) (n : Nat) : Option Nat :=
  let srt := s.sort[n]!
  if isBv srt then some srt.toNat else none

def doF (s : St) (st : Step) : R St := do
  s.checkFact st "f.fact"
  for n in st.args do s.live n "f.dead" "argument"
  let ws := st.args.map s.nodeWidth
  if ws.any Option.isNone || ws.any (· != ws[0]!) then
    throw (s.fail "f.sort"
      s!"{st.atom} over nodes {st.args.toList} of widths {ws.toList.map fun w => match w with | some x => toString x | none => "None"}: not bit-vectors of one width")
  let mut s := s
  if st.rid.isSome then s := { s with nRid := s.nRid + 1 }
  s := { s with premises := st.premises.foldl (·.insert ·) s.premises }
  match st.cls with
  | some "lin" =>
    s := { s with skipped := bump s.skipped "fact.lin", byClass := bump s.byClass "fact.lin" }
  | _ =>
    if !s.allow.contains st.rule then
      throw (s.fail "f.rule-unknown"
        s!"lemma {st.rule} has no class that checks {st.atom} (--allow-unchecked {st.rule} trusts it)")
    s := { s with unchecked := bump s.unchecked st.rule }
  s ← s.addFact st
  return { s with nF := s.nF + 1 }

/-! ## x and q -/

def doX (s : St) (st : Step) : R St := do
  let n := st.id
  s.live n "x.dead" "node"
  let mut s := s
  match st.into with
  | some v =>
    s.live v "x.dead" "survivor"
    if v == n then throw (s.fail "x.merge" s!"node {n} is merged into itself")
    if s.find n.toUInt32 != s.find v.toUInt32 then
      throw (s.fail "x.merge" s!"node {n} and its survivor {v} are not equal by the log")
    s := s.patch n.toUInt32 v.toUInt32
    s := { s with nMerges := s.nMerges + 1 }
  | none =>
    let hd := s.firstUse[n]!
    if hd != NIL then
      throw (s.fail "x.used" s!"node {n} is used (by {g s.euser hd}) and the x names no survivor")
  let b := s.argBeg[n]!
  for j in [0:(s.arity[n]!).toNat] do
    s := s.edgeRemove (b + j.toUInt32)
  return { s with killed := s.killed.set! n st.line.toUInt32, nX := s.nX + 1 }

def doQ (s : St) (st : Step) : R St := do
  if st.ins.size != st.outs.size then
    throw (s.fail "q.shape" s!"{st.ins.size} input roots, {st.outs.size} output roots")
  for n in st.ins do
    if !s.defined n then throw (s.fail "q.shape" s!"input root {n} is not defined")
  for n in st.outs do s.live n "q.dead" "output root"
  for i in [0:st.ins.size] do
    if s.find st.ins[i]!.toUInt32 != s.find st.outs[i]!.toUInt32 then
      throw (s.fail "q.class" s!"root {i}: input {st.ins[i]!} and output {st.outs[i]!} are not equal by the log")
  let listed : Std.HashSet String := st.premises.foldl (·.insert ·) {}
  let missing := s.premises.toList.filter (!listed.contains ·)
  if !missing.isEmpty then
    throw (s.fail "q.premise" s!"the steps used premises that q does not list: {missing}")
  return { s with query := some st }

/-- One step. -/
def step (s : St) (st : Step) : R St := do
  let s := { s with curLine := st.line, curSrc := st.src,
                    curName := if st.kind == Kind.q then "q" else s!"{st.kind.name} {st.id}" }
  if let some q := s.query then
    throw (s.fail "log.order" s!"a step after q (line {q.line})")
  match st.kind with
  | .d => s.doD st
  | .e => s.doE st
  | .x => s.doX st
  | .f => s.doF st
  | .q => s.doQ st

/-- After the last step: the log must claim something. -/
def finish (s : St) : R St := do
  if s.query.isNone then
    throw { kind := "log.order", msg := "the log has no q step: it claims nothing" }
  return s

/-! ## Agreement keys -/

/-- Per defined node, the minimum id of its class; the number of classes
and an FNV-1a 64 digest over (id, min id) pairs (scripts/py-ref.py). -/
def classDigest (s : St) : Array UInt32 × Nat × UInt64 := Id.run do
  let mut minOf : Array UInt32 := Array.replicate s.op.size NIL
  let mut ncls := 0
  let mut h : UInt64 := 0xCBF29CE484222325
  for n in [0:s.op.size] do
    if s.defined n then
      let r := (s.find n.toUInt32).toNat
      if minOf[r]! == NIL then
        minOf := minOf.set! r n.toUInt32
        ncls := ncls + 1
      let m := minOf[r]!
      for w in [n.toUInt32, m] do
        for k in [0:4] do
          h := (h ^^^ ((w >>> (8 * k).toUInt32) &&& 0xFF).toUInt64) * 0x100000001B3
  return (minOf, ncls, h)

end St
end ArenaReplay
