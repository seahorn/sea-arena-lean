-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The term language of the arena term format (docs/Format.md,
section 1, version 1), the start of the certified
checker M2: sorts, operators one for one with the format's, terms as
trees, and the typing judgment (the format's sort rules). The meaning is
in `Sem/Denote.lean`; docs/Semantics.md explains both.

Trusted: these definitions are the statement of what a checked
certificate claims. No `partial def`: every definition here is total and
usable in proofs.
-/
set_option autoImplicit false
namespace ArenaReplay.Sem

/-- A sort of the format: `bool`, `bv<w>` and `other` (one sort for every
foreign sort); with the layer `arrays` (version 2) also `array<bvI,bvE>`,
arrays of bit-vectors indexed by bit-vectors. `Sort` is a Lean keyword,
hence `Srt`. `bv 0` is a value of the type, not a sort of the format:
`Srt.ok` rules it out. -/
inductive Srt where
  | bool
  | bv (w : Nat)
  | other
  | array (i e : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A sort of the format: a bit-vector sort has a positive width, an array
sort positive index and element widths. -/
def Srt.ok : Srt → Bool
  | .bv w => w > 0
  | .array i e => i > 0 && e > 0
  | _ => true

/-- The pointer operators of the layer ptr-erasure (sea-mlir's pointer
theory as the solver boundary erases it): ptr-index, ptr-index-nusw,
ptr-index-nuw, offset, ptr-diff, ptr-eq, overlap, and the markers addr,
ptr-to-int, ptr-from-int, ptr-to-bits, ptr-from-bits. ptr-segment is not
among them: it stays a foreign operator. -/
inductive PtrOp where
  | index | indexNusw | indexNuw | offset | diff | eq | overlap
  | addr | toInt | fromInt | toBits | fromBits
  deriving DecidableEq, Repr, Inhabited

/-- The names of the pointer operators in the files (foreign operators'
names). -/
def PtrOp.byName : List (String × PtrOp) := [
  ("ptr-index", .index), ("ptr-index-nusw", .indexNusw), ("ptr-index-nuw", .indexNuw),
  ("offset", .offset), ("ptr-diff", .diff), ("ptr-eq", .eq), ("overlap", .overlap),
  ("addr", .addr), ("ptr-to-int", .toInt), ("ptr-from-int", .fromInt),
  ("ptr-to-bits", .toBits), ("ptr-from-bits", .fromBits)]

/-- The operators of the format, one for one, with their parameters
(docs/Format.md, "Operators and their meaning", "The foreign layer"). The
sort of a node is not a parameter: every node carries it (`Term.node`). -/
inductive Op where
  -- Boolean
  | true_ | false_ | not | and | or | xor | implies | iff | ite | eq | distinct
  -- bit-vectors
  | num (v : Nat)
  | bvnot | bvneg | bvadd | bvmul | bvand | bvor | bvxor
  | bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod
  | bvshl | bvlshr | bvashr
  | concat
  | extract (hi lo : Nat)
  | zero_extend | sign_extend
  | bvult | bvule | bvugt | bvuge | bvslt | bvsle | bvsgt | bvsge
  -- the foreign layer: a name is the format's quoted name (decoded)
  | atom (name : String)
  | app (name : String)
  -- the layer arrays (version 2): SMT-LIB's select, store, const-array
  | select | store | constArray
  /-- the layer ptr-erasure (version 2): a pointer operator, its integer
  arguments' values (`ints`: the arguments of sort other, atoms named by
  integers, in order) as a parameter; the arguments stay the node's -/
  | ptr (p : PtrOp) (ints : List Int)
  deriving DecidableEq, Repr, Inhabited

/-- The operator words of the format without parameters, as written in a
node line (`num`, `extract`, `atom` and `app` take parameters and are read
by `Sem.ofStep`). -/
def Op.byWord : List (String × Op) := [
  ("true", .true_), ("false", .false_), ("not", .not), ("and", .and), ("or", .or),
  ("xor", .xor), ("=>", .implies), ("iff", .iff), ("ite", .ite), ("=", .eq),
  ("distinct", .distinct),
  ("bvnot", .bvnot), ("bvneg", .bvneg), ("bvadd", .bvadd), ("bvmul", .bvmul),
  ("bvand", .bvand), ("bvor", .bvor), ("bvxor", .bvxor), ("bvsub", .bvsub),
  ("bvudiv", .bvudiv), ("bvurem", .bvurem), ("bvsdiv", .bvsdiv), ("bvsrem", .bvsrem),
  ("bvsmod", .bvsmod), ("bvshl", .bvshl), ("bvlshr", .bvlshr), ("bvashr", .bvashr),
  ("concat", .concat), ("zero_extend", .zero_extend), ("sign_extend", .sign_extend),
  ("bvult", .bvult), ("bvule", .bvule), ("bvugt", .bvugt), ("bvuge", .bvuge),
  ("bvslt", .bvslt), ("bvsle", .bvsle), ("bvsgt", .bvsgt), ("bvsge", .bvsge),
  ("select", .select), ("store", .store), ("const-array", .constArray)]

/-- The operator words of the layer arrays: a reader accepts them only in
a file or log that declares the layer. -/
def Op.arrayWords : List String := ["select", "store", "const-array"]

/-- A term: a node line read as a tree (operator, sort, arguments). Ids and
sharing are not part of a term: two nodes with one tree are one term
(docs/Format.md, "Semantics": "Terms are equal when they are the same
tree"). -/
inductive Term where
  | node (op : Op) (srt : Srt) (args : List Term)
  deriving Inhabited

namespace Term
def op : Term → Op | .node o _ _ => o
def srt : Term → Srt | .node _ s _ => s
def args : Term → List Term | .node _ _ a => a
end Term

/-- All elements of the list are bit-vectors of width w. -/
def allBv (w : Nat) (l : List Srt) : Bool := l.all (· == .bv w)

/-- The width of a bit-vector sort, 0 otherwise. -/
def Srt.width : Srt → Nat
  | .bv w => w
  | _ => 0

/-- The argument sorts of the index part of a pointer index: k pairs
(index bv w, stride other), then the constant and K (other). -/
def ptrIdxSorts (w k : Nat) : List Srt :=
  (List.replicate k [Srt.bv w, Srt.other]).flatten ++ [.other, .other]

/-- The sort rules of a pointer operator (arena-check.py `PTR_DEFS`): the
pointers are bit-vectors of one width; the integer arguments are of sort
other, one integer each. -/
def ptrOk (p : PtrOp) (ints : List Int) (s : Srt) (as : List Srt) : Bool :=
  match p with
  | .index | .indexNusw | .indexNuw => match s with
    | .bv w => ints.length ≥ 2 && as == .bv w :: ptrIdxSorts w (ints.length - 2)
    | _ => false
  | .offset => match s with
    | .bv w => ints.length ≥ 3 && as == ptrIdxSorts w (ints.length - 2)
    | _ => false
  | .diff => match s with
    | .bv w => ints.isEmpty && as == [.bv w, .bv w]
    | _ => false
  | .eq => s == .bool && ints.isEmpty && (match as with
    | [.bv v, .bv v'] => v == v'
    | _ => false)
  | .overlap => s == .bool && (match as, ints with
    | [.bv v, .other, .bv v', .other], [n, m] => v == v' && n ≥ 1 && m ≥ 1
    | _, _ => false)
  | .addr | .toInt | .fromInt | .toBits | .fromBits => match s with
    | .bv w => ints.isEmpty && as == [.bv w]
    | _ => false

/-- The sort rules of one node (the tables of docs/Format.md, arena-check.py
`check_sort` with every sort known): the operator `o` with result sort `s`
and argument sorts `as`. Arities are the tables' (n-ary: one or more). -/
def opOk (o : Op) (s : Srt) (as : List Srt) : Bool :=
  s.ok && as.all Srt.ok &&
  match o with
  | .true_ | .false_ => s == .bool && as.isEmpty
  | .not => s == .bool && as == [.bool]
  | .and | .or | .xor => s == .bool && !as.isEmpty && as.all (· == .bool)
  | .implies | .iff => s == .bool && as == [.bool, .bool]
  | .ite => match as with
    | [c, a, b] => c == .bool && a == s && b == s
    | _ => false
  | .eq | .distinct => match as with
    | [a, b] => s == .bool && a == b
    | _ => false
  | .num v => match s with
    | .bv w => as.isEmpty && v < 2 ^ w
    | _ => false
  | .bvnot | .bvneg => match s with
    | .bv w => as == [.bv w]
    | _ => false
  | .bvadd | .bvmul | .bvand | .bvor | .bvxor => match s with
    | .bv w => !as.isEmpty && allBv w as
    | _ => false
  | .bvsub | .bvudiv | .bvurem | .bvsdiv | .bvsrem | .bvsmod
  | .bvshl | .bvlshr | .bvashr => match s with
    | .bv w => as == [.bv w, .bv w]
    | _ => false
  | .concat => match s with
    | .bv w => !as.isEmpty && as.all (fun a => a matches .bv _) &&
        (as.map Srt.width).sum == w
    | _ => false
  | .extract hi lo => match s, as with
    | .bv w, [.bv v] => lo ≤ hi && hi < v && w == hi - lo + 1
    | _, _ => false
  | .zero_extend | .sign_extend => match s, as with
    | .bv w, [.bv v] => v ≤ w
    | _, _ => false
  | .bvult | .bvule | .bvugt | .bvuge | .bvslt | .bvsle | .bvsgt | .bvsge =>
    match as with
    | [.bv v, .bv v'] => s == .bool && v == v'
    | _ => false
  | .atom _ => as.isEmpty
  | .app _ => !as.isEmpty
  -- select : array<I,E> x bvI -> bvE; store : array<I,E> x bvI x bvE ->
  -- array<I,E>; const-array : bvE -> array<I,E>
  | .select => match s, as with
    | .bv w, [.array i e, .bv v] => e == w && v == i
    | _, _ => false
  | .store => match s with
    | .array i e => as == [.array i e, .bv i, .bv e]
    | _ => false
  | .constArray => match s with
    | .array _ e => as == [.bv e]
    | _ => false
  | .ptr p ints => ptrOk p ints s as

/-- The typing judgment: every node of the term fits its operator's sort
rules (`opOk`). A term of a file the checker accepts is well-sorted. -/
def Term.wf : Term → Bool
  | .node o s args => opOk o s (args.map Term.srt) && wfList args
where
  wfList : List Term → Bool
    | [] => true
    | a :: as => a.wf && wfList as

end ArenaReplay.Sem
