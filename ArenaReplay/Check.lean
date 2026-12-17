-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The replay of d / e / x / f / q steps (arena-check.py `Checker.do_*`), with
the `cong` and `eval` classes. The classes ac, lin, slice and bool (and the
lin class of f steps) are recognised and counted, not checked (M0).
-/
import ArenaReplay.State
import ArenaReplay.Eval
import ArenaReplay.Sem.OfFile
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

/-- A known sort as a `Sem.Srt` (the sort rules of the pointer operators,
`Sem.ptrOk`). -/
def semSrt (x : UInt32) : Sem.Srt :=
  if x == sBool then .bool else if isBv x then .bv x.toNat
  else if x == sOther then .other else .array 0 0

/-- The value of an integer argument of a pointer operator: an atom named by
an integer (`Sem.intOfName?`). -/
def intArg? (s : St) (a : UInt32) : Option Int :=
  if s.op[a.toNat]! == Op.atom then Sem.intOfName? s.atomText[(g s.p1 a).toNat]! else none

/-- arena-check.py `check_sort`: the node's sort fits its operator and the
argument sorts (an argument of unknown sort passes). -/
def checkSort (s : St) (st : Step) (o : UInt8) (srt : UInt32) (args : Array UInt32) : R Unit := do
  let as := args.map fun a => g s.sort a
  let opn := if o == Op.opaque_ then s!"opaque:{st.op}" else opName o
  let bad (why : String) : R Unit :=
    throw (s.fail "d.sort"
      s!"{opn} of sort {st.sort}: {why} (arguments: {if as.isEmpty then "none" else " ".intercalate (as.toList.map sortName)})")
  if srt == sInvalid || (isArr srt && !s.arrays) then return ← bad "not a sort"
  if s.strictSort && srt == sUnk then
    return ← bad "the sort ? is not allowed: every node's sort must be known"
  if o == Op.opaque_ then
    if s.ptr then
      if let some p := Sem.PtrOp.byName.lookup st.op then
        -- the layer ptr-erasure reserves the names of the pointer operators
        -- (`Sem.ptrConv`): a malformed node is d.sort (sorts known)
        if known srt && as.all known then
          let mut ints : List Int := []
          for a in args do
            if g s.sort a == sOther then
              let some v := s.intArg? a | return ← bad s!"argument {a} of the pointer operator is not an integer atom"
              ints := ints ++ [v]
          if !Sem.ptrOk p ints (semSrt srt) (as.toList.map semSrt) then
            return ← bad "breaks the sort rules of the pointer operator"
    return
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
  else if o == Op.select then
    -- the sort rules of the layer arrays (the sea-mlir arena checker's)
    let a := as[0]!
    if known a && !isArr a then return ← bad "the first argument must be an array"
    if !isBv srt then return ← bad "the result must be a bit-vector"
    if known as[1]! && !isBv as[1]! then return ← bad "the index must be a bit-vector"
    if isArr a && ((known as[1]! && as[1]! != arrIdx a) || srt != arrElem a) then
      return ← bad "index and result must be the array's index and element sorts"
  else if o == Op.store then
    if !isArr srt then return ← bad "the sort is an array"
    if known as[0]! && as[0]! != srt then return ← bad "the array argument must have the result sort"
    if known as[1]! && as[1]! != arrIdx srt then return ← bad "the index must have the array's index sort"
    if known as[2]! && as[2]! != arrElem srt then return ← bad "the value must have the array's element sort"
  else if o == Op.constArray then
    if !isArr srt then return ← bad "the sort is an array"
    if known as[0]! && as[0]! != arrElem srt then return ← bad "the value must have the array's element sort"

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
    | some o => if isArrOp o && !s.arrays then throw (s.fail "d.arity" s!"unknown operator '{st.op}'") else pure o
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

/-- `ptr(<c>)` (the layer ptr-erasure): the class label c. -/
def ptrInner? (label : String) : Option String :=
  if label.startsWith "ptr(" && label.endsWith ")" && label.length > 5 then
    some ((label.drop 4).dropEnd 1).toString
  else none

/-- The label of an e step's class as written: its class field, else the
label's first dot-separated component. -/
def classLabelRaw (st : Step) : String :=
  match st.cls with
  | some c => if c.isEmpty then (st.rule.splitOn ".").head! else c
  | none => (st.rule.splitOn ".").head!

/-- The e step's class is `ptr(<c>)`. -/
def isPtrClass (st : Step) : Bool := (ptrInner? (classLabelRaw st)).isSome

/-- The class named by an e step: its class field, else the label's first
dot-separated component; `ac(op)` gives ac; `ptr(c)` gives c's class (the
layer ptr-erasure: class c decides the sides, the pointer operators read
by their erasure; `doE` checks the layer). -/
def ruleClass (st : Step) : Option String :=
  let raw := classLabelRaw st
  let label := (ptrInner? raw).getD raw
  let name := (label.takeWhile Char.isLower).toString
  let rest := (label.drop name.length).toString
  let okRest := rest.isEmpty ||
    (rest.startsWith "(" && rest.endsWith ")" && rest.length >= 2 &&
      !(((rest.drop 1).dropEnd 1).toString.any fun c => c == '(' || c == ')'))
  if !name.isEmpty && okRest && ["cong", "eval", "ac", "lin", "slice", "bool", "subst", "cmp", "array"].contains name then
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

/-- After the first w step only d, w and x steps may follow, then q. -/
def phase (s : St) : R Unit := do
  if !s.weak.isEmpty then throw (s.fail "w.phase" "a step after a w or ack step (the final phase)")

def doE (s : St) (st : Step) : R St := do
  s.phase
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
  -- the class array is a class of the layer arrays only
  -- the class ptr(c) is a class of the layer ptr-erasure only; ptr(cong)
  -- is not read (cong is the replay's union-find, which does not erase)
  let rc := match ruleClass st with
    | some "array" => if s.arrays then some "array" else none
    | c => c
  let rc := if isPtrClass st && (!s.ptr || rc == some "cong") then none else rc
  match rc with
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
  s.phase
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

/-! ## w (drop-def) -/

/-- The current arguments of node n. -/
def curArgs (s : St) (n : Nat) : Array Nat := Id.run do
  let b := s.argBeg[n]!
  let mut out := #[]
  for j in [0:(s.arity[n]!).toNat] do out := out.push (g s.carg (b + j.toUInt32)).toNat
  return out

/-- The d arguments of node n. -/
def dArgs (s : St) (n : Nat) : Array Nat := Id.run do
  let b := s.argBeg[n]!
  let mut out := #[]
  for j in [0:(s.arity[n]!).toNat] do out := out.push (g s.darg (b + j.toUInt32)).toNat
  return out

/-- The symbol of an atom node: its name and sort. -/
@[inline] def atomSym (s : St) (n : Nat) : UInt32 × UInt32 := (s.p1[n]!, s.sort[n]!)

/-- The atom symbols in the cones of roots (current or d arguments), not
below the nodes stop. -/
def symbols (s : St) (roots : Array Nat) (cur : Bool) (stop : Std.HashSet Nat := {}) :
    Std.HashSet (UInt32 × UInt32) := Id.run do
  let mut out : Std.HashSet (UInt32 × UInt32) := {}
  let mut seen : Std.HashSet Nat := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let m := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains m || stop.contains m || !s.defined m then continue
    seen := seen.insert m
    if s.op[m]! == Op.atom then out := out.insert (s.atomSym m)
    stack := stack ++ (if cur then s.curArgs m else s.dArgs m)
  return out

/-- Every path from a to a node of es is positive: through and, or, the
consequent of =>, the branches of ite; not and the antecedent of => flip
the polarity; any other position is mixed (0). -/
def positive (s : St) (a : Nat) (es : Std.HashSet Nat) : Bool := Id.run do
  let mut seen : Std.HashSet (Nat × Int) := {}
  let mut stack : Array (Nat × Int) := #[(a, 1)]
  while h : stack.size > 0 do
    let (n, pol) := stack[stack.size - 1]
    stack := stack.pop
    if es.contains n then
      if pol != 1 then return false
      continue
    if seen.contains (n, pol) then continue
    seen := seen.insert (n, pol)
    let o := s.op[n]!
    let args := s.curArgs n
    for i in [0:args.size] do
      let m := args[i]!
      if o == Op.and || o == Op.or || (o == Op.implies && i == 1) || (o == Op.ite && i != 0) then
        stack := stack.push (m, pol)
      else if o == Op.not || o == Op.implies then stack := stack.push (m, -pol)
      else stack := stack.push (m, 0)
  return true

/-- drop-def (docs/Format.md, the `w` step): b is a with every occurrence
of the definitions E_j replaced by `true`; E_j = (x_j = t_j) (or iff);
the symbols x_j distinct, in no t_k and in a only inside the E_j; each E_j
positive in a; a without users; one weak edge out of a class. -/
def doW (s : St) (st : Step) : R St := do
  let a := st.a
  let b := st.b
  if st.defs.isEmpty then throw (s.fail "w.shape" "no definition")
  s.live a "w.shape" "a"
  s.live b "w.shape" "b"
  for (e, x) in st.defs do
    s.live e "w.shape" "e"
    s.live x "w.shape" "var"
  let es : Std.HashSet Nat := st.defs.foldl (fun m d => m.insert d.1) {}
  -- the parallel walk
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut stack : Array (Nat × Nat) := #[(a, b)]
  while h : stack.size > 0 do
    let (u, v) := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains (u, v) || (es.contains u && s.op[v]! == Op.true_) then continue
    seen := seen.insert (u, v)
    let cu := s.curArgs u
    let cv := s.curArgs v
    let su := s.sort[u]!
    let sv := s.sort[v]!
    if es.contains u || sigOp s.op[u]! != sigOp s.op[v]! || s.p1[u]! != s.p1[v]! || s.p2[u]! != s.p2[v]! ||
        (known su && known sv && su != sv) || cu.size != cv.size then
      throw (s.fail "w.shape" s!"b is not a with the definitions replaced by true")
    stack := stack ++ cu.zip cv
  if s.weak.any (fun w => s.find w.a == s.find a.toUInt32) then
    throw (s.fail "w.shape" s!"a second w step out of the class of node {a}")
  let mut ts : Array Nat := #[]
  let mut syms : Std.HashSet (UInt32 × UInt32) := {}
  for (e, x) in st.defs do
    let ce := s.curArgs e
    if s.op[x]! != Op.atom || !(s.op[e]! == Op.eq || s.op[e]! == Op.iff) || !ce.contains x then
      throw (s.fail "w.def" s!"node {e} is not = / iff with the atom {x}")
    ts := ts.push (if ce[0]! == x then ce[1]! else ce[0]!)
    syms := syms.insert (s.atomSym x)
  if es.size != st.defs.size || syms.size != st.defs.size then
    throw (s.fail "w.def" "the definitions or their atoms are not distinct")
  let inT := s.symbols ts true
  let outside := s.symbols #[a] true es
  if syms.toList.any (fun y => inT.contains y || outside.contains y) then
    throw (s.fail "w.occurs" "a dropped atom occurs in a definition's term or outside the definitions")
  if !s.positive a es then
    throw (s.fail "w.polarity" s!"a definition is not positive in node {a}")
  if s.firstUse[a]! != NIL then throw (s.fail "w.used" s!"node {a} has users")
  return { s with weak := s.weak.push { a := a.toUInt32, b := b.toUInt32,
                                        xs := st.defs.map (·.2.toUInt32), es := st.defs.map (·.1.toUInt32) } }

/-- A linear form mod 2^w: coefficients by class (nonzero) and a constant. -/
abbrev LinF := Std.HashMap UInt32 Nat × Nat

/-- Pointer operator node x of width w as a linear combination of its
bit-vector arguments (pairs (argument, coefficient) and a constant, mod
2^w), by its definition under the layer ptr-erasure (`Sem.ptrOp`): a
pointer index is its base plus its indices times their strides plus the
constant and K; offset the same without a base; ptr-diff p - q; a marker
its argument. None: no such node, ptr-eq or overlap (of sort bool), or the
node breaks the sort rules of its operator (`Sem.ptrOk`). -/
def ptrLin (s : St) (w : Nat) (x : Nat) : Option (Array (Nat × Nat) × Nat) := Id.run do
  if !s.ptr || s.op[x]! != Op.opaque_ then return none
  let some p := Sem.PtrOp.byName.lookup s.names[(s.p1[x]!).toNat]! | return none
  let args := s.curArgs x
  let mut ints : List Int := []
  let mut bvs : Array Nat := #[]
  for a in args do
    if s.sort[a]! == sOther then
      let some v := s.intArg? a.toUInt32 | return none
      ints := ints ++ [v]
    else bvs := bvs.push a
  if s.nodeWidth x != some w ||
      !Sem.ptrOk p ints (semSrt s.sort[x]!) (args.toList.map fun a => semSrt s.sort[a]!) then
    return none
  let md : Nat := 2 ^ w
  let co (i : Int) : Nat := (i % (md : Int)).toNat
  -- Sem.ptrOp: the strides, then the constant and K
  let k := ints.length - 2
  let ss := (ints.take k).toArray.map co
  let ck := co (ints.drop k).sum
  match p with
  | .index | .indexNusw | .indexNuw => return some (#[(bvs[0]!, 1)] ++ (bvs.extract 1 bvs.size).zip ss, ck)
  | .offset => return some (bvs.zip ss, ck)
  | .diff => return some (#[(bvs[0]!, 1), (bvs[1]!, md - 1)], 0)
  | .addr | .toInt | .fromInt | .toBits | .fromBits => return some (#[(bvs[0]!, 1)], 0)
  | .eq | .overlap => return none

/-- Node x of width w as a linear combination of its arguments (pairs
(argument, coefficient) and a constant, mod 2^w): bvadd, bvsub, bvneg,
bvnot (-x - 1), bvmul with at most one argument that is not a class
constant, and under the layer ptr-erasure the pointer operators of
bit-vector value (`ptrLin`). None: a leaf. -/
def linParts (s : St) (w : Nat) (x : Nat) : Option (Array (Nat × Nat) × Nat) :=
  let md := 2 ^ w
  let o := s.op[x]!
  let args := s.curArgs x
  if s.nodeWidth x != some w then none
  else if o == Op.bvadd then some (args.map (·, 1), 0)
  else if o == Op.bvsub && args.size == 2 then some (#[(args[0]!, 1), (args[1]!, md - 1)], 0)
  else if o == Op.bvneg && args.size == 1 then some (#[(args[0]!, md - 1)], 0)
  else if o == Op.bvnot && args.size == 1 then some (#[(args[0]!, md - 1)], md - 1)
  else if o == Op.bvmul then
    let ys := args.filter fun y => (s.classConst y.toUInt32).isNone
    if ys.size > 1 then none
    else
      let k := args.foldl (fun k y => match s.classConst y.toUInt32 with
        | some c => (k * c) % md
        | none => k) 1
      some (ys.map (·, k), if ys.isEmpty then k else 0)
  else s.ptrLin w x

/-- n as a linear form mod 2^w over the classes (arena-check.py
`lin_form`, with the erasure of arena_arrays.py `decide`): read through
the nodes of `linParts`; a class constant is its numeral, any other node a
leaf by class. None on a cycle of the current structure. -/
def linForm (s : St) (w : Nat) (root : Nat) : Option LinF := Id.run do
  let md := 2 ^ w
  let mut memo : Std.HashMap Nat LinF := {}
  let mut opened : Std.HashSet Nat := {}
  let mut stack : Array (Nat × Bool) := #[(root, false)]
  while h : stack.size > 0 do
    let (x, done) := stack[stack.size - 1]
    stack := stack.pop
    if memo.contains x then continue
    if let some c := s.classConst x.toUInt32 then
      memo := memo.insert x ({}, c % md)
      continue
    let some (parts, c0) := s.linParts w x
      | memo := memo.insert x (({} : Std.HashMap UInt32 Nat).insert (s.find x.toUInt32) 1, 0)
        continue
    if !done then
      if opened.contains x then return none
      opened := opened.insert x
      stack := stack.push (x, true)
      for (y, _) in parts do
        if !memo.contains y then stack := stack.push (y, false)
      continue
    let mut terms : Std.HashMap UInt32 Nat := {}
    let mut const := c0 % md
    for (y, k) in parts do
      let (t, c) := memo[y]!
      const := (const + k * c) % md
      for (cl, co) in t.toList do
        terms := terms.insert cl ((terms.getD cl 0 + k * co) % md)
    memo := memo.insert x (terms, const)
  return memo[root]?

/-- The trailing zeros of c (below w; w for 0 mod 2^w). -/
def tzW (w c : Nat) : Nat := Id.run do
  let mut t := 0
  let mut c := c % 2 ^ w
  if c == 0 then return w
  while c % 2 == 0 do
    c := c / 2
    t := t + 1
  return t

/-- An index pair (arena_arrays.py `decide` without hints; under the layer
ptr-erasure the pointer operators read by their definitions, `linParts`):
some true (one class, or lin(i) - lin(j) = 0 mod 2^w), some false
(lin(i) - lin(j) = c, c not 0 mod 2^t, t the least trailing-zero count of
the coefficients), none (undecided). -/
def decideIdx (s : St) (i j : Nat) : Option Bool := Id.run do
  if s.find i.toUInt32 == s.find j.toUInt32 then return some true
  let some w := s.nodeWidth i | return none
  if s.nodeWidth j != some w then return none
  let md := 2 ^ w
  let (some (ti, ci), some (tj, cj)) := (s.linForm w i, s.linForm w j) | return none
  let mut terms := ti
  for (cl, co) in tj.toList do
    terms := terms.insert cl ((terms.getD cl 0 + md - co) % md)
  let c := (ci + md - cj) % md
  let t := terms.fold (fun t _ co => if co == 0 then t else min t (tzW w co)) w
  if t == w && c == 0 then return some true
  if c % 2 ^ t != 0 then return some false
  return none

/-- The Ackermann reduction of base arrays (docs/Format.md, the `ack`
step; arena-check.py `do_ack`, arena_arrays.py `check_ack`): the arrays M
occur in a only as the array of the listed reads S; body is a with each S
replaced by its cell value V, J is S's index with the reads below
replaced; b is and(body, lemmas) (body without lemmas); each lemma
not(E) or F (or E => F), F an equation of the values of two cells of one
array, E an equation (or ptr-eq) of their indices (up to the classes); no
V in a, no M in b; a without users; one weak edge out of a class. Index
pairs (reads sharing a cell: equal; cells of one array without a lemma:
distinct) are decided by `decideIdx`; a pair decided wrong is rejected;
with the layer ptr-erasure an undecided pair is counted as skipped
`ack.pair` (`decideIdx` reads the pointer operators only through linear
nodes, the reference erases below any node), else it is rejected. -/
def doAck (s : St) (st : Step) : R St := do
  if !s.arrays then throw (s.fail "ack.layer" "an ack step in a log without the layer arrays")
  let a := st.a
  let b := st.b
  if s.weak.any (fun w => s.find w.a == s.find a.toUInt32) then
    throw (s.fail "ack.shape" s!"a second weak step out of the class of node {a}")
  let mut nodes : Array Nat := #[a, b, st.body] ++ st.arrays ++ st.lemmas
  for (x, v, j) in st.reads do nodes := ((nodes.push x).push v).push j
  for n in nodes do s.live n "ack.shape" "node"
  -- the arrays: atoms of an array sort, listed once
  let mut arrs : Std.HashMap (UInt32 × UInt32) UInt32 := {}
  for m in st.arrays do
    if s.op[m]! != Op.atom || !isArr s.sort[m]! then throw (s.fail "ack.def" s!"node {m} is not an array atom")
    if arrs.contains (s.atomSym m) then throw (s.fail "ack.def" s!"array {m} is listed twice")
    arrs := arrs.insert (s.atomSym m) s.sort[m]!
  -- the reads and their cells (by the value's symbol)
  let mut sel : Std.HashMap Nat ((UInt32 × UInt32) × Nat) := {}
  let mut cells : Std.HashMap (UInt32 × UInt32) ((UInt32 × UInt32) × Nat × Nat) := {}
  let mut cellOrder : Array (UInt32 × UInt32) := #[]
  let mut skippedPairs := 0
  for (x, v, j) in st.reads do
    let ca := s.curArgs x
    if s.op[x]! != Op.select || ca.size != 2 || s.op[ca[0]!]! != Op.atom || !arrs.contains (s.atomSym ca[0]!) then
      throw (s.fail "ack.def" s!"node {x} is not a read of a listed array")
    if sel.contains x then throw (s.fail "ack.def" s!"read {x} is listed twice")
    let ah := s.atomSym ca[0]!
    let srt := arrs[ah]!
    if s.op[v]! != Op.atom || s.sort[v]! != arrElem srt then
      throw (s.fail "ack.def" s!"the value {v} is not an atom of the cell sort")
    if s.sort[j]! != arrIdx srt then
      throw (s.fail "ack.def" s!"the index {j} is not of the array's index sort")
    let vh := s.atomSym v
    match cells[vh]? with
    | some (ca', cj, _) =>
      if ca' != ah then throw (s.fail "ack.def" s!"the value {v} is a cell of two arrays")
      match s.decideIdx cj j with
      | some true => pure ()
      | none =>
        if s.ptr then skippedPairs := skippedPairs + 1
        else throw (s.fail "ack.pair" s!"reads {x} share the cell {v} but their indices {cj}, {j} are not decided equal")
      | some false =>
        throw (s.fail "ack.pair" s!"reads {x} share the cell {v} but their indices {cj}, {j} are decided distinct")
    | none =>
      cells := cells.insert vh (ah, j, v)
      cellOrder := cellOrder.push vh
    sel := sel.insert x (vh, j)
  -- body = a with each read replaced by its value; J = its index with the
  -- reads below replaced
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut stack : Array (Nat × Nat) := #[(a, st.body)]
  for (x, _, j) in st.reads do stack := stack.push ((s.curArgs x)[1]!, j)
  while h : stack.size > 0 do
    let (u, v) := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains (u, v) then continue
    seen := seen.insert (u, v)
    if let some (vh, _) := sel[u]? then
      if s.op[v]! != Op.atom || s.atomSym v != vh then
        throw (s.fail "ack.shape" s!"read {u} is not replaced by its value")
      continue
    if s.op[u]! == Op.atom && arrs.contains (s.atomSym u) then
      throw (s.fail "ack.occurs" s!"array {u} occurs outside a listed read")
    let cu := s.curArgs u
    let cv := s.curArgs v
    let su := s.sort[u]!
    let sv := s.sort[v]!
    if sigOp s.op[u]! != sigOp s.op[v]! || s.p1[u]! != s.p1[v]! || s.p2[u]! != s.p2[v]! ||
        (known su && known sv && su != sv) || cu.size != cv.size then
      throw (s.fail "ack.shape" s!"node {v} is not node {u} with the reads replaced")
    stack := stack ++ cu.zip cv
  if st.lemmas.isEmpty then
    if b != st.body then throw (s.fail "ack.shape" "b is not the body (no lemmas)")
  else if s.op[b]! != Op.and || s.curArgs b != #[st.body] ++ st.lemmas then
    throw (s.fail "ack.shape" "b is not and(body, lemmas)")
  let aSyms := s.symbols #[a] true
  if cellOrder.any aSyms.contains then throw (s.fail "ack.occurs" "a cell value occurs in a (not fresh)")
  let bSyms := s.symbols #[b] true
  if arrs.toList.any (fun (m, _) => bSyms.contains m) then throw (s.fail "ack.occurs" "a reduced array occurs in b")
  -- the lemmas: one per covered pair of cells
  let isEqOp (n : Nat) : Bool :=
    s.op[n]! == Op.eq || (s.ptr && s.op[n]! == Op.opaque_ && s.names[(s.p1[n]!).toNat]! == "ptr-eq")
  let mut covered : Std.HashSet ((UInt32 × UInt32) × (UInt32 × UInt32)) := {}
  for n in st.lemmas do
    let cn := s.curArgs n
    let ef : Option (Nat × Nat) :=
      if s.op[n]! == Op.or && cn.size == 2 && s.op[cn[0]!]! == Op.not then some ((s.curArgs cn[0]!)[0]!, cn[1]!)
      else if s.op[n]! == Op.implies && cn.size == 2 then some (cn[0]!, cn[1]!)
      else none
    let bad := s.fail "ack.lemma" s!"lemma {n} is not not(i = j) or v = w"
    let some (e, f) := ef | throw bad
    let ce := s.curArgs e
    let cf := s.curArgs f
    if !isEqOp e || ce.size != 2 || s.op[f]! != Op.eq || cf.size != 2 then throw bad
    let atomH (x : Nat) : Option (UInt32 × UInt32) := if s.op[x]! == Op.atom then some (s.atomSym x) else none
    let (some vc, some vd) := (atomH cf[0]!, atomH cf[1]!)
      | throw (s.fail "ack.lemma" s!"lemma {n} does not equate two cells")
    let (some (ac, jc, _), some (ad, jd, _)) := (cells[vc]?, cells[vd]?)
      | throw (s.fail "ack.lemma" s!"lemma {n} does not equate two cells")
    if vc == vd then throw (s.fail "ack.lemma" s!"lemma {n} does not equate two cells")
    if ac != ad then throw (s.fail "ack.lemma" s!"lemma {n} relates cells of two arrays")
    let (fc, fd) := (s.find jc.toUInt32, s.find jd.toUInt32)
    let (f0, f1) := (s.find ce[0]!.toUInt32, s.find ce[1]!.toUInt32)
    if !((f0 == fc && f1 == fd) || (f0 == fd && f1 == fc)) then
      throw (s.fail "ack.lemma" s!"lemma {n}: its equation is not of the cells' indices")
    covered := (covered.insert (vc, vd)).insert (vd, vc)
  let mut pairs := 0
  for i in [0:cellOrder.size] do
    for k in [i+1:cellOrder.size] do
      let (ai, ji, _) := cells[cellOrder[i]!]!
      let (ak, jk, _) := cells[cellOrder[k]!]!
      if ai != ak then continue
      pairs := pairs + 1
      if covered.contains (cellOrder[i]!, cellOrder[k]!) then continue
      match s.decideIdx ji jk with
      | some false => pure ()
      | none =>
        if s.ptr then skippedPairs := skippedPairs + 1
        else throw (s.fail "ack.pair" s!"cells {cellOrder[i]!.1} and {cellOrder[k]!.1}: no lemma and the indices {ji}, {jk} are not decided distinct")
      | some true =>
        throw (s.fail "ack.pair" s!"cells {cellOrder[i]!.1} and {cellOrder[k]!.1}: no lemma and the indices {ji}, {jk} are decided equal")
  if s.firstUse[a]! != NIL then throw (s.fail "ack.used" s!"node {a} has users")
  let (n1, n2, n3, n4) := s.ackStats
  let ys := cellOrder.map fun vh => (cells[vh]!).2.2.toUInt32
  let s := if skippedPairs == 0 then s else
    { s with skipped := (List.range skippedPairs).foldl (fun m _ => bump m "ack.pair") s.skipped }
  return { s with weak := s.weak.push { a := a.toUInt32, b := b.toUInt32, xs := st.arrays.map (·.toUInt32),
                                        es := #[], ys },
                  ackStats := (n1 + 1, n2 + cellOrder.size, n3 + pairs, n4 + st.lemmas.size) }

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
  -- each root: its class, or a walk along weak edges (one out of a class)
  let mut weakOf : Std.HashMap UInt32 WEdge := {}
  for w in s.weak do weakOf := weakOf.insert (s.find w.a) w
  let mut hid : Array (Std.HashSet (UInt32 × UInt32)) := #[]
  let mut hout : Array (Std.HashSet (UInt32 × UInt32)) := #[]
  for i in [0:st.ins.size] do
    let target := s.find st.outs[i]!.toUInt32
    let mut c := s.find st.ins[i]!.toUInt32
    let mut xs : Std.HashSet (UInt32 × UInt32) := {}
    let mut ys : Std.HashSet (UInt32 × UInt32) := {}
    let mut seenC : Std.HashSet UInt32 := {}
    while c != target && weakOf.contains c && !seenC.contains c do
      seenC := seenC.insert c
      let w := weakOf[c]!
      for x in w.xs do xs := xs.insert (s.atomSym x.toNat)
      for y in w.ys do ys := ys.insert (s.atomSym y.toNat)
      c := s.find w.b
    if c != target then
      throw (s.fail "q.class" s!"root {i}: input {st.ins[i]!} and output {st.outs[i]!} are not equal by the log")
    hid := hid.push xs
    hout := hout.push ys
  let mut s := s
  if !s.weak.isEmpty then
    for i in [0:hid.size] do
      for j in [0:st.ins.size] do
        if j != i then
          let other := s.symbols #[st.ins[j]!] false
          if hid[i]!.toList.any (fun y => hid[j]!.contains y || other.contains y) then
            throw (s.fail "q.hidden" s!"a hidden atom of root {i} in root {j}")
    let all : Std.HashSet (UInt32 × UInt32) := hid.foldl (fun m h => h.fold (·.insert ·) m) {}
    let outSyms := s.symbols st.outs true
    let premSyms := s.symbols st.premNodes false
    if all.toList.any (fun y => outSyms.contains y || premSyms.contains y) then
      throw (s.fail "q.hidden" "a hidden atom in the output or a premise")
    if !all.isEmpty then
      s := { s with hidden := some (all.toArray.qsort (fun p q => p.1 < q.1 || (p.1 == q.1 && p.2 < q.2))) }
    -- output-side atoms (ack): fresh (in no input root and no premise),
    -- one root's own (in no other root's hidden-out or output)
    let inSyms := s.symbols st.ins false
    for i in [0:hout.size] do
      if hout[i]!.toList.any (fun y => inSyms.contains y || premSyms.contains y) then
        throw (s.fail "q.hidden" s!"an output-side hidden atom of root {i} in an input root or a premise")
      for j in [0:st.outs.size] do
        if j != i then
          let other := s.symbols #[st.outs[j]!] true
          if hout[i]!.toList.any (fun y => hout[j]!.contains y || other.contains y) then
            throw (s.fail "q.hidden" s!"an output-side hidden atom of root {i} in root {j}")
    let allOut : Std.HashSet (UInt32 × UInt32) := hout.foldl (fun m h => h.fold (·.insert ·) m) {}
    if !allOut.isEmpty then
      s := { s with hiddenOut := some (allOut.toArray.qsort (fun p q => p.1 < q.1 || (p.1 == q.1 && p.2 < q.2))) }
  let listed : Std.HashSet String := st.premises.foldl (·.insert ·) {}
  let missing := s.premises.toList.filter (!listed.contains ·)
  if !missing.isEmpty then
    throw (s.fail "q.premise" s!"the steps used premises that q does not list: {missing}")
  return { s with query := some st }

/-- One step. -/
def step (s : St) (st : Step) : R St := do
  let s := { s with curLine := st.line, curSrc := st.src,
                    curName := if st.kind == Kind.q || st.kind == Kind.w || st.kind == Kind.ack then st.kind.name else s!"{st.kind.name} {st.id}" }
  if let some q := s.query then
    throw (s.fail "log.order" s!"a step after q (line {q.line})")
  match st.kind with
  | .d => s.doD st
  | .e => s.doE st
  | .x => s.doX st
  | .f => s.doF st
  | .q => s.doQ st
  | .w => s.doW st
  | .ack => s.doAck st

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
