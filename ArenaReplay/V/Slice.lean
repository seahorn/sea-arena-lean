-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class slice (M3; docs/Proof.md, "The verified classes", slice): bit-vector
sides a and b have one list of segments (arena-check.py `check_slice`,
`segments`, `seg_cut`, `seg_norm`, run on the step's view).

A node read through the view is a list of segments, most significant
first: constants (`k`, a bit-vector) and slices of a node (`t n hi lo`,
bits hi..lo of node n), read through concat, extract, zero_extend,
sign_extend and the pointer markers of the layer ptr-erasure; any other
node is the slice of all its bits. Adjacent
constants merge, adjacent slices of one node with contiguous bits merge.
The meaning of a list is the bit function `bits`; `segs_ok` proves that
the list of a node has the node's width and its bits.

Boolean sides (`sliceEq`): each is `true`, `false` or an equation S = T
with T's list all constant, read bit by bit as literals on the bits of S
(section "Equations against a constant"); `slice_sound` covers both.
-/
import ArenaReplay.V.Cmp
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-- A segment: a constant, or bits hi..lo of a node. -/
inductive Seg where
  | k (w : Nat) (v : BitVec w)
  | t (n hi lo : Nat)
  deriving DecidableEq

def Seg.w : Seg → Nat
  | .k w _ => w
  | .t _ hi lo => hi - lo + 1

/-- The width of a segment list. -/
def segsW : List Seg → Nat
  | [] => 0
  | g :: r => g.w + segsW r

/-- Bit j of a segment, G n i the bit i of node n. -/
def Seg.bit (G : Nat → Nat → Bool) : Seg → Nat → Bool
  | .k _ v, j => v.getLsbD j
  | .t n hi lo, j => decide (j < hi - lo + 1) && G n (lo + j)

/-- Bit i of a segment list (the last segment holds the low bits). -/
def bits (G : Nat → Nat → Bool) : List Seg → Nat → Bool
  | [], _ => false
  | g :: r, i => if i < segsW r then bits G r i else g.bit G (i - segsW r)

/-- seg_norm, one segment of positive width: g in front of a normalized list. -/
def push1 (g : Seg) : List Seg → List Seg
  | [] => [g]
  | h :: r => match g, h with
    | .k w1 v1, .k w2 v2 => .k (w1 + w2) (v1 ++ v2) :: r
    | .t n1 hi1 lo1, .t n2 hi2 lo2 =>
      if n1 = n2 ∧ lo1 = hi2 + 1 ∧ lo1 ≤ hi1 ∧ lo2 ≤ hi2 then .t n1 hi1 lo2 :: r else g :: h :: r
    | _, _ => g :: h :: r

/-- seg_norm, one segment: a constant of width 0 (an extension by 0) is
dropped, as it holds no bits. -/
def push (g : Seg) (l : List Seg) : List Seg :=
  match g with
  | .k 0 _ => l
  | _ => push1 g l

/-- seg_norm: zero-width constants are dropped; adjacent constants merge; adjacent slices of one node with
contiguous bits merge. -/
def norm (l : List Seg) : List Seg := l.foldr push []

/-- The part of segment g (its low bit at base) in bits hi..lo. -/
def piece (g : Seg) (base hi lo : Nat) : List Seg :=
  if lo + 1 ≤ base + g.w ∧ base ≤ hi then
    let a := max lo base - base
    let cnt := min (hi + 1) (base + g.w) - max lo base
    match g with
    | .k _ v => [.k cnt (v.extractLsb' a cnt)]
    | .t n _ glo => [.t n (glo + a + cnt - 1) (glo + a)]
  else []

/-- seg_cut with the width of the list. -/
def cutW (hi lo : Nat) : List Seg → List Seg × Nat
  | [] => ([], 0)
  | g :: r => let p := cutW hi lo r; (piece g p.2 hi lo ++ p.1, p.2 + g.w)

/-- seg_cut: bits hi..lo of a segment list. -/
def cut (l : List Seg) (hi lo : Nat) : List Seg := (cutW hi lo l).1

/-! ## The meaning of segment lists -/

section
variable (G : Nat → Nat → Bool)

theorem Seg.bit_ge (g : Seg) (j : Nat) (h : g.w ≤ j) : g.bit G j = false := by
  cases g with
  | k w v => exact BitVec.getLsbD_of_ge v j h
  | t n hi lo => simp only [Seg.w] at h; simp [Seg.bit]; omega

theorem bits_ge (l : List Seg) (i : Nat) (h : segsW l ≤ i) : bits G l i = false := by
  induction l generalizing i with
  | nil => rfl
  | cons g r ih =>
    simp only [segsW] at h
    simp only [bits]
    rw [if_neg (by omega)]
    exact Seg.bit_ge G g _ (by omega)

theorem segsW_append (l l' : List Seg) : segsW (l ++ l') = segsW l + segsW l' := by
  induction l with
  | nil => simp [segsW]
  | cons g r ih => simp [segsW, ih]; omega

theorem bits_append (l l' : List Seg) (i : Nat) :
    bits G (l ++ l') i = if i < segsW l' then bits G l' i else bits G l (i - segsW l') := by
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append, bits]
    split
    · rfl
    · exact bits_ge G l' i (by omega)
  | cons g r ih =>
    simp only [List.cons_append, bits, segsW_append, ih]
    by_cases h1 : i < segsW l'
    · simp [h1, show i < segsW r + segsW l' by omega]
    · simp only [h1, if_false]
      by_cases h2 : i - segsW l' < segsW r
      · simp [h2, show i < segsW r + segsW l' by omega]
      · simp only [h2, if_false, show ¬ i < segsW r + segsW l' by omega]
        congr 1; omega

theorem push1_ok (g : Seg) (l : List Seg) :
    segsW (push1 g l) = segsW (g :: l) ∧ ∀ i, bits G (push1 g l) i = bits G (g :: l) i := by
  cases l with
  | nil => simp [push1]
  | cons h r =>
    cases g with
    | k w1 v1 =>
      cases h with
      | k w2 v2 =>
        simp only [push1]
        refine ⟨by simp [segsW, Seg.w]; omega, fun i => ?_⟩
        simp only [bits, segsW, Seg.w, Seg.bit, BitVec.getLsbD_append]
        by_cases h1 : i < segsW r
        · simp [h1, show i < w2 + segsW r by omega]
        · simp only [h1, if_false]
          by_cases h2 : i < w2 + segsW r
          · simp [h2, show i - segsW r < w2 by omega]
          · simp only [h2, if_false, show ¬ i - segsW r < w2 by omega]
            congr 1; omega
      | t => simp [push1]
    | t n1 hi1 lo1 =>
      cases h with
      | k => simp [push1]
      | t n2 hi2 lo2 =>
        simp only [push1]
        split
        · next hc =>
          obtain ⟨rfl, rfl, h1, h2⟩ := hc
          refine ⟨by simp [segsW, Seg.w]; omega, fun i => ?_⟩
          simp only [bits, segsW, Seg.w, Seg.bit]
          by_cases h3 : i < segsW r
          · simp [h3, show i < hi2 - lo2 + 1 + segsW r by omega]
          · simp only [h3, if_false]
            by_cases h4 : i < hi2 - lo2 + 1 + segsW r
            · simp only [h4, if_true]
              congr 1
              · simp only [decide_eq_decide]; omega
            · simp only [h4, if_false]
              have e1 : (i - (hi2 - lo2 + 1 + segsW r) < hi1 - (hi2 + 1) + 1) = (i - segsW r < hi1 - lo2 + 1) :=
                propext (by omega)
              have e2 : hi2 + 1 + (i - (hi2 - lo2 + 1 + segsW r)) = lo2 + (i - segsW r) := by omega
              simp only [e1, e2]
        · exact ⟨rfl, fun _ => rfl⟩

theorem push_ok (g : Seg) (l : List Seg) :
    segsW (push g l) = segsW (g :: l) ∧ ∀ i, bits G (push g l) i = bits G (g :: l) i := by
  match g with
  | .k 0 v =>
    refine ⟨by simp [push, segsW, Seg.w], fun i => ?_⟩
    simp only [push, bits]
    split
    · rfl
    · rw [bits_ge G l i (by omega)]; simp [Seg.bit]
  | .k (w + 1) v => exact push1_ok G _ l
  | .t n hi lo => exact push1_ok G _ l

theorem norm_ok (l : List Seg) : segsW (norm l) = segsW l ∧ ∀ i, bits G (norm l) i = bits G l i := by
  induction l with
  | nil => simp [norm]
  | cons g r ih =>
    have hn : norm (g :: r) = push g (norm r) := rfl
    rw [hn]
    obtain ⟨p1, p2⟩ := push_ok G g (norm r)
    refine ⟨by rw [p1]; simp [segsW, ih.1], fun i => ?_⟩
    rw [p2]
    simp only [bits, ih.1, ih.2]

theorem piece_ok (g : Seg) (base hi lo : Nat) (hlo : lo ≤ hi) :
    segsW (piece g base hi lo) = min (hi + 1) (base + g.w) - lo - (min (hi + 1) base - lo) ∧
    ∀ j, bits G (piece g base hi lo) j =
      (decide (j < segsW (piece g base hi lo)) && g.bit G (max lo base - base + j)) := by
  by_cases hc : lo + 1 ≤ base + g.w ∧ base ≤ hi
  · cases g with
    | k w v =>
      have hp : piece (.k w v) base hi lo =
          [.k (min (hi + 1) (base + w) - max lo base) (v.extractLsb' (max lo base - base)
            (min (hi + 1) (base + w) - max lo base))] := by
        simp only [Seg.w] at hc; simp [piece, Seg.w, hc]
      rw [hp]
      simp only [Seg.w] at hc
      refine ⟨by simp [segsW, Seg.w]; omega, fun j => ?_⟩
      simp only [bits, segsW, Seg.w, Seg.bit, BitVec.getLsbD_extractLsb', Nat.add_zero,
        Nat.not_lt_zero, if_false, Nat.sub_zero]
      exact rfl
    | t n ghi glo =>
      have hp : piece (.t n ghi glo) base hi lo =
          [.t n (glo + (max lo base - base) + (min (hi + 1) (base + (ghi - glo + 1)) - max lo base) - 1)
            (glo + (max lo base - base))] := by
        simp only [Seg.w] at hc; simp [piece, Seg.w, hc]
      rw [hp]
      simp only [Seg.w] at hc ⊢
      have hcnt : 1 ≤ min (hi + 1) (base + (ghi - glo + 1)) - max lo base := by omega
      refine ⟨by simp [segsW, Seg.w]; omega, fun j => ?_⟩
      simp only [bits, segsW, Seg.w, Seg.bit, Nat.add_zero, Nat.not_lt_zero, if_false, Nat.sub_zero]
      by_cases hj : j < min (hi + 1) (base + (ghi - glo + 1)) - max lo base
      · have h1 : j < glo + (max lo base - base) + (min (hi + 1) (base + (ghi - glo + 1)) - max lo base) - 1 -
            (glo + (max lo base - base)) + 1 := by omega
        have h2 : max lo base - base + j < ghi - glo + 1 := by omega
        simp [h2, Nat.add_assoc]
      · have h1 : ¬ j < glo + (max lo base - base) + (min (hi + 1) (base + (ghi - glo + 1)) - max lo base) - 1 -
            (glo + (max lo base - base)) + 1 := by omega
        simp [h1]
  · have hp : piece g base hi lo = [] := by simp [piece, hc]
    rw [hp]
    refine ⟨by simp only [segsW]; omega, fun j => by simp [bits, segsW]⟩

/-- seg_cut: bits hi..lo, within the list's width. -/
theorem cut_ok (hi lo : Nat) (hlo : lo ≤ hi) (l : List Seg) :
    (cutW hi lo l).2 = segsW l ∧ segsW (cut l hi lo) = min (hi + 1) (segsW l) - lo ∧
    ∀ i, bits G (cut l hi lo) i = (decide (i < min (hi + 1) (segsW l) - lo) && bits G l (lo + i)) := by
  induction l with
  | nil => simp [cutW, cut, segsW, bits]
  | cons g r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hc : cutW hi lo (g :: r) = (piece g (segsW r) hi lo ++ cut r hi lo, segsW r + g.w) := by
      simp only [cutW, cut, h1]
    obtain ⟨p1, p2⟩ := piece_ok G g (segsW r) hi lo hlo
    have hw : segsW (piece g (segsW r) hi lo ++ cut r hi lo) = min (hi + 1) (segsW r + g.w) - lo := by
      rw [segsW_append, p1, h2]; omega
    have hcut : cut (g :: r) hi lo = piece g (segsW r) hi lo ++ cut r hi lo := by
      show (cutW hi lo (g :: r)).1 = _; rw [hc]
    rw [hcut, show (cutW hi lo (g :: r)).2 = segsW r + g.w by rw [hc]]
    refine ⟨by simp [segsW]; omega, by rw [hw]; simp [segsW]; omega, fun i => ?_⟩
    have hW : segsW (g :: r) = segsW r + g.w := by simp [segsW]; omega
    rw [hW, bits_append, h2]
    simp only [bits]
    by_cases hi1 : i < min (hi + 1) (segsW r) - lo
    · rw [if_pos hi1, h3, if_pos (show lo + i < segsW r by omega)]
      simp [hi1, show i < min (hi + 1) (segsW r + g.w) - lo by omega]
    · rw [if_neg hi1, p2, p1]
      by_cases hi2 : i < min (hi + 1) (segsW r + g.w) - lo
      · rw [if_neg (show ¬ lo + i < segsW r by omega)]
        have e : max lo (segsW r) - segsW r + (i - (min (hi + 1) (segsW r) - lo)) = lo + i - segsW r := by
          omega
        rw [e]
        simp [hi2, show i - (min (hi + 1) (segsW r) - lo) <
          min (hi + 1) (segsW r + g.w) - lo - (min (hi + 1) (segsW r) - lo) by omega]
      · simp [hi2, show ¬ i - (min (hi + 1) (segsW r) - lo) <
          min (hi + 1) (segsW r + g.w) - lo - (min (hi + 1) (segsW r) - lo) by omega]

end

/-! ## Segments of a node -/

/-- The segments of the nodes read so far in a step (`none`: being read;
a node met again while it is read is a cycle of the view). -/
abbrev SMemo := HashMap Nat (Option (List Seg))

/-- The markers of the layer ptr-erasure: addr, ptr-to-int, ptr-from-int,
ptr-to-bits, ptr-from-bits (`Sem.ptrOp`: the value of a marker is its
argument's). -/
def isMarker : PtrOp → Bool
  | .addr | .toInt | .fromInt | .toBits | .fromBits => true
  | _ => false

section
variable (S : Store) (V : View)

/-- The segment list of an op node m of sort bv w over its arguments ys
(terms targs), `rec` reading an argument (read through the view); a
pointer marker is its argument. -/
def segsOp (rec : SMemo → Nat → Option (List Seg × SMemo)) (m w : Nat) (o : Op) (ys : List Nat)
    (targs : List Term) (memo1 : SMemo) : Option (List Seg × SMemo) :=
  match o, ys, targs with
  | .num v, _, _ => some ([.k w (BitVec.ofNat w v)], memo1)
  | .concat, ys, _ =>
    ys.foldlM (fun acc y => (rec acc.2 (rd V y)).map fun p => (acc.1 ++ p.1, p.2)) ([], memo1)
  | .extract hi lo, [y], _ => (rec memo1 (rd V y)).map fun p => (cut p.1 hi lo, p.2)
  | .zero_extend, [y], [ty] =>
    (rec memo1 (rd V y)).map fun p => (.k (w - ty.srt.width) 0 :: p.1, p.2)
  | .sign_extend, [y], [ty] =>
    (rec memo1 (rd V y)).map fun p =>
      ((List.replicate (w - ty.srt.width) (cut p.1 (ty.srt.width - 1) (ty.srt.width - 1))).flatten ++ p.1, p.2)
  | .ptr p _, [y], _ => if isMarker p then rec memo1 (rd V y) else some ([.t m (w - 1) 0], memo1)
  | _, _, _ => some ([.t m (w - 1) 0], memo1)

/-- The segment list of node m (read already): a numeral is a constant;
concat, extract, zero_extend, sign_extend and the pointer markers are
read through (their arguments read through the view); any other node of sort bv w is the
slice w-1..0 of itself. Memoized per step; fuel bounds the depth. -/
def segs : Nat → SMemo → Nat → Option (List Seg × SMemo)
  | 0, _, _ => none
  | fuel + 1, memo, m =>
    match memo[m]? with
    | some (some r) => some (r, memo)
    | some none => none
    | none =>
      match S[m]? with
      | none => none
      | some e =>
        match e.term with
        | .node o (.bv w) targs =>
          match segsOp V (segs fuel) m w o e.args.toList targs (memo.insert m none) with
          | some (r, mm) => let r := norm r; some (r, mm.insert m (some r))
          | none => none
        | _ => none

/-- The class slice, bit-vector sides: a and b (read) have one segment list. -/
def sliceSeg (x : ClassIn) : Bool :=
  let a := rd x.view x.a
  let b := rd x.view x.b
  let fuel := x.store.size + 1
  match segs x.store x.view fuel {} a with
  | some (sa, memo) =>
    match segs x.store x.view fuel memo b with
    | some (sb, _) => decide (sa = sb)
    | none => false
  | none => false
end

/-! ## Soundness -/

/-- The width sum of bit-vectors with their widths. -/
def catW (xs : List (Σ n, BitVec n)) : Nat := (xs.map (·.1)).sum

/-- Bit i of their concatenation (the first most significant). -/
def catBits : List (Σ n, BitVec n) → Nat → Bool
  | [], _ => false
  | x :: r, i => if i < catW r then catBits r i else x.2.getLsbD (i - catW r)

theorem catBits_ge (xs : List (Σ n, BitVec n)) (i : Nat) (h : catW xs ≤ i) : catBits xs i = false := by
  induction xs generalizing i with
  | nil => rfl
  | cons x r ih =>
    simp only [catW, List.map_cons, List.sum_cons] at h
    simp only [catBits]
    rw [if_neg (by simp only [catW]; omega)]
    exact BitVec.getLsbD_of_ge _ _ (by simp only [catW] at *; omega)

theorem foldl_cat (xs : List (Σ n, BitVec n)) (acc : Σ n, BitVec n) :
    (xs.foldl (fun acc y => ⟨acc.1 + y.1, acc.2 ++ y.2⟩) acc).1 = acc.1 + catW xs ∧
    ∀ i, (xs.foldl (fun acc y => ⟨acc.1 + y.1, acc.2 ++ y.2⟩) acc).2.getLsbD i =
      if i < catW xs then catBits xs i else acc.2.getLsbD (i - catW xs) := by
  induction xs generalizing acc with
  | nil => simp [catW]
  | cons x r ih =>
    obtain ⟨h1, h2⟩ := ih ⟨acc.1 + x.1, acc.2 ++ x.2⟩
    simp only [List.foldl_cons]
    refine ⟨by rw [h1]; simp [catW]; omega, fun i => ?_⟩
    rw [h2]
    simp only [catBits, BitVec.getLsbD_append]
    have hw : catW (x :: r) = x.1 + catW r := by simp [catW]
    rw [hw]
    by_cases h3 : i < catW r
    · simp [h3, show i < x.1 + catW r by omega]
    · simp only [h3, if_false]
      by_cases h4 : i - catW r < x.1
      · simp [h4, show i < x.1 + catW r by omega]
      · simp only [h4, if_false, show ¬ i < x.1 + catW r by omega]
        congr 1; omega

theorem concatAll_ok (xs : List (Σ n, BitVec n)) :
    (concatAll xs).1 = catW xs ∧ ∀ i, (concatAll xs).2.getLsbD i = catBits xs i := by
  cases xs with
  | nil => simp [concatAll, catW, catBits]
  | cons x r =>
    obtain ⟨h1, h2⟩ := foldl_cat r x
    simp only [concatAll]
    refine ⟨by rw [h1]; simp [catW], fun i => ?_⟩
    rw [h2]
    simp only [catBits]

theorem castBv_getLsbD {n : Nat} (w : Nat) (x : BitVec n) (h : n = w) (i : Nat) :
    (castBv w x).getLsbD i = x.getLsbD i := by
  subst h; simp [castBv]

theorem rep_ok (G : Nat → Nat → Bool) (c : List Seg) (hc : segsW c = 1) (k : Nat) :
    segsW (List.replicate k c).flatten = k ∧
    ∀ i, bits G (List.replicate k c).flatten i = (decide (i < k) && bits G c 0) := by
  induction k with
  | zero => simp [segsW, bits]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    refine ⟨by rw [segsW_append, ih.1, hc]; omega, fun i => ?_⟩
    rw [bits_append, ih.1, ih.2]
    by_cases h : i < k
    · simp [h, show i < k + 1 by omega]
    · simp only [h, if_false]
      by_cases h' : i = k
      · subst h'; simp
      · rw [bits_ge G c _ (by omega)]; simp; omega

theorem srt_ok_of_wf {t : Term} (h : t.wf = true) : t.srt.ok = true := by
  rcases t with ⟨o, s, ts⟩
  simp only [Term.wf, opOk, Bool.and_eq_true] at h
  exact h.1.1.1

/-- Bit i of node n's value, at its own width. -/
def nbit (S : Store) (I : Interp) (n i : Nat) : Bool :=
  let t := (S.term? n).getD default
  (Arg.bv t.srt.width (val I t)).getLsbD i

/-- The segment list r is node m's: m is a bit-vector of width w, r has
width w and m's bits. -/
def SegOk (S : Store) (m : Nat) (r : List Seg) : Prop :=
  ∃ t w, S.term? m = some t ∧ t.srt = .bv w ∧ segsW r = w ∧
    ∀ I i, bits (nbit S I) r i = (Arg.bv w (val I t)).getLsbD i

def SMemoOk (S : Store) (memo : SMemo) : Prop :=
  ∀ n r, memo[n]? = some (some r) → SegOk S n r

theorem SMemoOk.insert_none {S : Store} {memo : SMemo} (h : SMemoOk S memo) (m : Nat) :
    SMemoOk S (memo.insert m none) := by
  intro n r hn
  rw [HashMap.getElem?_insert] at hn
  split at hn
  · simp at hn
  · exact h n r hn

theorem SMemoOk.insert_some {S : Store} {memo : SMemo} (h : SMemoOk S memo) {m : Nat} {r : List Seg}
    (hr : SegOk S m r) : SMemoOk S (memo.insert m (some r)) := by
  intro n r' hn
  rw [HashMap.getElem?_insert] at hn
  split at hn
  · next heq => simp at heq hn; subst heq; subst hn; exact hr
  · exact h n r' hn

/-- An argument's segments, read through a proved view, are the
argument's bits. -/
theorem arg_seg {S : Store} {V : View} (hV : ViewOk S V) {y : Nat} {ty : Term} (hy : S.term? y = some ty)
    {s : List Seg} (h : SegOk S (rd V y) s) :
    ∃ w, ty.srt = .bv w ∧ segsW s = w ∧ ∀ I i, bits (nbit S I) s i = (Arg.bv w (val I ty)).getLsbD i := by
  obtain ⟨t', ht', he⟩ := rd_ok hV hy
  obtain ⟨t, w, ht, hs, hw, hb⟩ := h
  rw [ht'] at ht; cases ht
  exact ⟨w, by rw [he.srt]; exact hs, hw, fun I i => by rw [hb, he I]⟩

section
variable {U : Type} [Inhabited U]
@[simp] theorem Arg.bv_mk' (w : Nat) (x : BitVec w) : Arg.bv w (⟨.bv w, x⟩ : Arg U) = x := by
  simp [Arg.bv, Arg.as]
end

/-- The value of an op node of sort bv w. -/
theorem bv_val (I : Interp) (o : Op) (w : Nat) (ts : List Term) :
    Arg.bv w (val I (.node o (.bv w) ts)) = Arg.bv w ⟨.bv w, Sem.evalOp I.atom I.fn o (.bv w) (ts.map (val I))⟩ := by
  simp [val, denote_node, Term.srt]

/-- The leaf: all bits of m. -/
theorem leaf_ok {S : Store} (hS : StoreOk S) {m w : Nat} {t : Term} (he : S.term? m = some t)
    (hs : t.srt = .bv w) : SegOk S m [.t m (w - 1) 0] := by
  have hw : w > 0 := by
    have := srt_ok_of_wf (hS.wf he); rw [hs] at this; simpa [Srt.ok] using this
  refine ⟨t, w, he, hs, by simp [segsW, Seg.w]; omega, fun I i => ?_⟩
  have hn : nbit S I m i = (Arg.bv w (val I t)).getLsbD i := by
    unfold nbit; rw [he]; simp only [Option.getD_some]; rw [hs]; rfl
  simp only [bits, segsW, Seg.bit, Nat.not_lt_zero, if_false, Nat.sub_zero, Nat.zero_add, hn]
  by_cases hi : i < w
  · have : i < w - 1 + 1 := by omega
    simp only [this, decide_true, Bool.true_and]
  · have : ¬ i < w - 1 + 1 := by omega
    simp only [this, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge _ i (by omega)).symm

/-- The arguments' bit-vectors under I, each at its own width. -/
def xsOf (I : Interp) (ts : List Term) : List (Σ n, BitVec n) :=
  ts.map fun t => ⟨t.srt.width, Arg.bv t.srt.width (val I t)⟩

/-- The width sum of terms. -/
def tW (ts : List Term) : Nat := (ts.map fun t => t.srt.width).sum

theorem catW_xsOf (I : Interp) (ts : List Term) : catW (xsOf I ts) = tW ts := by
  simp [catW, xsOf, tW, Function.comp_def]

/-- concat: the arguments' segment lists, in order, are the bits of the
concatenation. -/
theorem concat_fold {S : Store} {V : View} (hV : ViewOk S V)
    {rec : SMemo → Nat → Option (List Seg × SMemo)}
    (hrec : ∀ memo y r memo', SMemoOk S memo → rec memo y = some (r, memo') → SMemoOk S memo' ∧ SegOk S y r) :
    ∀ (ys : List Nat) (targs : List Term) (acc res : List Seg × SMemo),
      All2 (fun a t => S.term? a = some t) ys targs → SMemoOk S acc.2 →
      ys.foldlM (fun acc y => (rec acc.2 (rd V y)).map fun p => (acc.1 ++ p.1, p.2)) acc = some res →
      SMemoOk S res.2 ∧ segsW res.1 = segsW acc.1 + tW targs ∧
      ∀ I i, bits (nbit S I) res.1 i =
        if i < tW targs then catBits (xsOf I targs) i else bits (nbit S I) acc.1 (i - tW targs) := by
  intro ys
  induction ys with
  | nil =>
    intro targs acc res hargs hm h
    cases hargs
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨hm, by simp [tW], fun I i => by simp [tW]⟩
  | cons y ys ih =>
    intro targs acc res hargs hm h
    cases hargs with | cons hy hrest =>
    rename_i ty targs'
    simp only [List.foldlM_cons] at h
    cases hr : rec acc.2 (rd V y) with
    | none => simp [hr] at h
    | some p =>
    obtain ⟨s, mm⟩ := p
    simp only [hr, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨hmm, hseg⟩ := hrec _ _ _ _ hm hr
    obtain ⟨wy, hwy, hsw, hbits⟩ := arg_seg hV hy hseg
    obtain ⟨r1, r2, r3⟩ := ih targs' _ res hrest hmm h
    have hw : ty.srt.width = wy := by rw [hwy]; rfl
    have htW : tW (ty :: targs') = wy + tW targs' := by simp [tW, hw]
    refine ⟨r1, by rw [r2, segsW_append, htW, hsw]; omega, fun I i => ?_⟩
    rw [r3, htW, bits_append, hsw, hbits]
    simp only [xsOf, List.map_cons, catBits]
    rw [show catW (List.map (fun t => (⟨t.srt.width, Arg.bv t.srt.width (val I t)⟩ : Σ n, BitVec n)) targs') =
      tW targs' from catW_xsOf I targs']
    have hb : ∀ j, (Arg.bv ty.srt.width (val I ty)).getLsbD j = (Arg.bv wy (val I ty)).getLsbD j := by
      intro j; rw [hw]
    by_cases h1 : i < tW targs'
    · simp [h1, show i < wy + tW targs' by omega]
    · simp only [h1, if_false]
      by_cases h2 : i - tW targs' < wy
      · simp [h2, show i < wy + tW targs' by omega, hb]
      · simp only [h2, if_false, show ¬ i < wy + tW targs' by omega]
        congr 1; omega

/-- The segments of an op node are its bits, when its arguments' are. -/
theorem segsOp_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V)
    {rec : SMemo → Nat → Option (List Seg × SMemo)}
    (hrec : ∀ memo y r memo', SMemoOk S memo → rec memo y = some (r, memo') → SMemoOk S memo' ∧ SegOk S y r)
    {m w : Nat} {o : Op} {ys : List Nat} {targs : List Term} {memo1 mm : SMemo} {r : List Seg}
    (he : S.term? m = some (.node o (.bv w) targs)) (hargs : All2 (fun a t => S.term? a = some t) ys targs)
    (hwf : opOk o (.bv w) (targs.map Term.srt) = true) (hm : SMemoOk S memo1)
    (h : segsOp V rec m w o ys targs memo1 = some (r, mm)) : SMemoOk S mm ∧ SegOk S m r := by
  unfold segsOp at h
  split at h
  · -- num
    next v _ _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hm, _, w, he, rfl, by simp [segsW, Seg.w], fun I i => ?_⟩
    rw [bv_val]
    simp [bits, segsW, Seg.bit, Sem.evalOp, Sem.bvOp]
  · -- concat
    obtain ⟨r1, r2, r3⟩ := concat_fold hV hrec _ _ _ (r, mm) hargs hm h
    simp only [segsW, Nat.zero_add] at r2
    simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map_map] at hwf
    have hsum : tW targs = w := by
      have := hwf.2.2; simp only [tW]; rw [← this]; rfl
    refine ⟨r1, _, w, he, rfl, by rw [r2, hsum], fun I i => ?_⟩
    rw [r3, bv_val]
    simp only [Sem.evalOp, Sem.bvOp, Arg.bv_mk']
    have hx : bvsOf (targs.map (val I)) = xsOf I targs := by simp [bvsOf, xsOf]
    rw [hx]
    obtain ⟨c1, c2⟩ := concatAll_ok (xsOf I targs)
    rw [castBv_getLsbD w _ (by rw [c1, catW_xsOf, hsum]), c2, hsum]
    split
    · rfl
    · rw [catBits_ge _ _ (by rw [catW_xsOf, hsum]; omega)]; rfl
  · -- extract
    next _ _ _ hi lo y =>
    cases hargs with | cons hy hnil =>
    rename_i ty _
    cases hnil
    obtain ⟨⟨s0, mm0⟩, hr, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hmm, hseg⟩ := hrec _ _ _ _ hm hr
    obtain ⟨wx, hwx, hsw, hbits⟩ := arg_seg hV hy hseg
    simp only [opOk, List.map, hwx, Srt.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hwf
    have hlo : lo ≤ hi := by omega
    refine ⟨hmm, _, w, he, rfl, ?_, fun I i => ?_⟩
    · rw [(cut_ok (fun _ _ => false) hi lo hlo s0).2.1, hsw]; omega
    · rw [(cut_ok (nbit S I) hi lo hlo s0).2.2, hsw, hbits, bv_val]
      have hw : ty.srt.width = wx := by rw [hwx]; rfl
      simp only [Sem.evalOp, Sem.bvOp, Arg.bv_mk', List.map]
      rw [if_pos (by omega)]
      simp only [val, BitVec.getLsbD_extractLsb']
      have e : min (hi + 1) wx - lo = w := by omega
      rw [e, hw]
  · -- zero_extend
    next _ _ _ y ty =>
    cases hargs with | cons hy hnil =>
    cases hnil
    obtain ⟨⟨s0, mm0⟩, hr, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hmm, hseg⟩ := hrec _ _ _ _ hm hr
    obtain ⟨wx, hwx, hsw, hbits⟩ := arg_seg hV hy hseg
    simp only [opOk, List.map, hwx, Srt.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hwf
    refine ⟨hmm, _, w, he, rfl, ?_, fun I i => ?_⟩
    · simp only [segsW, Seg.w, hsw, hwx, Srt.width]; omega
    · have hw : ty.srt.width = wx := by rw [hwx]; rfl
      rw [bv_val]
      simp only [bits, Seg.bit, hsw, hbits, Sem.evalOp, Sem.bvOp, Arg.bv_mk', List.map, val,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
      rw [hw]
      by_cases hi : i < wx
      · simp [hi, show i < w by omega]
      · simp only [hi, if_false]
        rw [BitVec.getLsbD_of_ge (Arg.bv wx _) i (by omega)]; simp
  · -- sign_extend
    next _ _ _ y ty =>
    cases hargs with | cons hy hnil =>
    cases hnil
    obtain ⟨⟨s0, mm0⟩, hr, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hmm, hseg⟩ := hrec _ _ _ _ hm hr
    obtain ⟨wx, hwx, hsw, hbits⟩ := arg_seg hV hy hseg
    have hwx0 : wx > 0 := by
      have := srt_ok_of_wf (hS.wf hy); rw [hwx] at this; simpa [Srt.ok] using this
    simp only [opOk, List.map, hwx, Srt.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hwf
    have hw0 : ty.srt.width = wx := by rw [hwx]; rfl
    simp only [hw0]
    have hc := cut_ok (fun _ _ => false) (wx - 1) (wx - 1) (Nat.le_refl _) s0
    have hc1 : segsW (cut s0 (wx - 1) (wx - 1)) = 1 := by rw [hc.2.1, hsw]; omega
    refine ⟨hmm, _, w, he, rfl, ?_, fun I i => ?_⟩
    · rw [segsW_append, (rep_ok (fun _ _ => false) _ hc1 _).1, hsw]; omega
    · rw [bits_append, (rep_ok (nbit S I) _ hc1 _).2, hsw, hbits, bv_val,
        (cut_ok (nbit S I) (wx - 1) (wx - 1) (Nat.le_refl _) s0).2.2, hsw, hbits]
      have hw : ty.srt.width = wx := by rw [hwx]; rfl
      simp only [Sem.evalOp, Sem.bvOp, Arg.bv_mk', List.map, val, hw, BitVec.getLsbD_signExtend,
        BitVec.msb_eq_getLsbD_last, Nat.add_zero]
      rw [hw]
      by_cases hi : i < wx
      · simp [hi, show i < w by omega]
      · simp only [hi, if_false]
        have h1 : 0 < min (wx - 1 + 1) wx - (wx - 1) := by omega
        by_cases hw : i < w
        · simp [hw, h1, show i - wx < w - wx by omega]
        · simp [hw, show ¬ i - wx < w - wx by omega]
  · -- a pointer marker
    next _ p ints y =>
    split at h
    · next hp =>
      cases hargs with | cons hy hnil =>
      rename_i ty _
      cases hnil
      obtain ⟨hmm, hseg⟩ := hrec _ _ _ _ hm h
      obtain ⟨wx, hwx, hsw, hbits⟩ := arg_seg hV hy hseg
      have hpm : p = .addr ∨ p = .toInt ∨ p = .fromInt ∨ p = .toBits ∨ p = .fromBits := by
        cases p <;> simp_all [isMarker]
      have hwe : wx = w := by
        simp only [opOk, ptrOk, List.map, hwx, Bool.and_eq_true] at hwf
        rcases hpm with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Srt.bv.injEq, and_true] at hwf;
           exact hwf.2.2)
      subst hwe
      refine ⟨hmm, _, wx, he, rfl, hsw, fun I i => ?_⟩
      rw [hbits, ptr_val, List.map, List.map, ptrOp_marker' p hpm]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm, leaf_ok hS he rfl⟩
  · -- any other node
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, leaf_ok hS he rfl⟩

theorem SegOk.norm {S : Store} {m : Nat} {r : List Seg} (h : SegOk S m r) : SegOk S m (norm r) := by
  obtain ⟨t, w, ht, hs, hw, hb⟩ := h
  exact ⟨t, w, ht, hs, by rw [(norm_ok (fun _ _ => false) r).1, hw],
    fun I i => by rw [(norm_ok (nbit S I) r).2, hb]⟩

/-- The segments of a node are its bits. -/
theorem segs_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) :
    ∀ fuel memo m r memo', SMemoOk S memo → segs S V fuel memo m = some (r, memo') →
      SMemoOk S memo' ∧ SegOk S m r := by
  intro fuel
  induction fuel with
  | zero => intro memo m r memo' _ h; simp [segs] at h
  | succ fuel ih =>
    intro memo m r memo' hm h
    simp only [segs] at h
    split at h
    · next r0 hr0 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm, hm m r0 hr0⟩
    · simp at h
    · split at h
      · simp at h
      · next e he =>
        split at h
        · next o w targs het =>
          split at h
          · next r0 mm hop =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hargs := hS.args he
            have hwf := (hS m e he).1
            rw [het] at hargs hwf
            simp only [Term.args] at hargs
            simp only [Term.wf, Bool.and_eq_true] at hwf
            have ht : S.term? m = some (.node o (.bv w) targs) := by rw [term?_of he, het]
            obtain ⟨h1, h2⟩ := segsOp_ok hS hV ih ht hargs hwf.1 (hm.insert_none m) hop
            exact ⟨h1.insert_some h2.norm, h2.norm⟩
          · simp at h
        · simp at h

/-- The class slice on bit-vector sides is sound. -/
theorem sliceSeg_sound : ClassSound sliceSeg := by
  intro x hS _ hV _ hab h
  obtain ⟨ea, eb, ha, hb, hsab⟩ := hab
  obtain ⟨ta', hta', hea⟩ := rd_ok hV (term?_of ha)
  obtain ⟨tb', htb', heb⟩ := rd_ok hV (term?_of hb)
  simp only [sliceSeg] at h
  split at h
  · next sa memo hsa =>
    split at h
    · next sb _ hsb =>
      have hab : sa = sb := of_decide_eq_true h
      subst hab
      obtain ⟨hm1, ok1⟩ := segs_ok hS hV _ _ _ _ _ (fun n r hn => by simp at hn) hsa
      obtain ⟨-, ok2⟩ := segs_ok hS hV _ _ _ _ _ hm1 hsb
      obtain ⟨t1, w1, h1, hs1, hw1, hb1⟩ := ok1
      obtain ⟨t2, w2, h2, hs2, hw2, hb2⟩ := ok2
      rw [hta'] at h1; cases h1
      rw [htb'] at h2; cases h2
      have hw : w1 = w2 := by rw [← hw1, ← hw2]
      subst hw
      refine ⟨ea.term, eb.term, term?_of ha, term?_of hb, fun I => ?_⟩
      rw [hea I, heb I]
      have hx : Arg.bv w1 (val I ta') = Arg.bv w1 (val I tb') :=
        BitVec.eq_of_getLsbD_eq fun i _ => by rw [← hb1 I i, ← hb2 I i]
      rw [← sigma_as (val I ta') hs1, ← sigma_as (val I tb') hs2]
      exact congrArg _ hx
    · simp at h
  · simp at h


/-! ## Equations against a constant

A Boolean side is `true`, `false` or an equation S = T of bit-vectors
whose one side T (y first, else x) has a segment list of constants only.
The equation is read bit by bit through the segments of S: a constant bit
of S other than T's bit makes it false; a bit j of a node n in S is the
literal (n, j, T's bit). The literals of one node bit required 0 and 1
make it false (a sign_extend copies a bit). `true` is no literal. The
equation holds iff its literals hold, so sides with one set of literals
are equal, and so are two false sides. -/

/-- A bit of a segment list: a constant, or bit j of node n. -/
inductive SBit where
  | c (b : Bool)
  | r (n j : Nat)

def SBit.ev (G : Nat → Nat → Bool) : SBit → Bool
  | .c b => b
  | .r n j => G n j

def Seg.bitAt : Seg → Nat → SBit
  | .k _ v, j => .c (v.getLsbD j)
  | .t n hi lo, j => if j < hi - lo + 1 then .r n (lo + j) else .c false

/-- Bit i of a segment list, as `bits` reads it. Linear in the list per
bit, as `conflict` and `EqV.same` are quadratic in the literals: costly
only for very wide extensions. -/
def bitAt : List Seg → Nat → SBit
  | [], _ => .c false
  | g :: r, i => if i < segsW r then bitAt r i else g.bitAt (i - segsW r)

def Seg.isK : Seg → Bool
  | .k _ _ => true
  | .t _ _ _ => false

/-- A literal (n, j, v): bit j of node n is v. -/
abbrev Lit := Nat × Nat × Bool

def Lit.holds (G : Nat → Nat → Bool) (x : Lit) : Prop := G x.1 x.2.1 = x.2.2

/-- Bit b of S required to be v: no literal (some none), a literal, or
none when b is a constant other than v. -/
def bitLit (b : SBit) (v : Bool) : Option (Option Lit) :=
  match b with
  | .c c => if c = v then some none else none
  | .r n j => some (some (n, j, v))

/-- The literals of bits 0..k-1 of S (segments s) against the bits tb of
T; none when a constant bit differs. -/
def eqLits (s : List Seg) (tb : Nat → Bool) : Nat → Option (List Lit)
  | 0 => some []
  | k + 1 => match eqLits s tb k, bitLit (bitAt s k) (tb k) with
    | some l, some none => some l
    | some l, some (some x) => some (x :: l)
    | _, _ => none

/-- Two literals of one node bit with both values. -/
def conflict (l : List Lit) : Bool := l.any fun x => l.contains (x.1, x.2.1, !x.2.2)

/-- An equation's reading: false, or its literals. -/
inductive EqV where
  | fls
  | lits (l : List Lit)

/-- S = T read through the segments s of S, t of T (constants only). -/
def eqRes (s t : List Seg) : EqV :=
  match eqLits s (bits (fun _ _ => false) t) (segsW t) with
  | none => .fls
  | some l => if conflict l then .fls else .lits l

/-- A read Boolean node: `true`, `false` or S = T with T constant. -/
def eqSide (S : Store) (V : View) (n : Nat) : Option EqV :=
  match S[n]? with
  | none => none
  | some e => match e.term.op, e.args.toList with
    | .true_, _ => some (.lits [])
    | .false_, _ => some .fls
    | .eq, [x, y] =>
      let fuel := S.size + 1
      match segs S V fuel {} (rd V x) with
      | some (sx, memo) =>
        match segs S V fuel memo (rd V y) with
        | some (sy, _) =>
          if sy.all Seg.isK then some (eqRes sx sy)
          else if sx.all Seg.isK then some (eqRes sy sx) else none
        | none => none
      | none => none
    | _, _ => none

/-- Two readings decide one truth: both false, or one set of literals. -/
def EqV.same : EqV → EqV → Bool
  | .fls, .fls => true
  | .lits la, .lits lb => la.all (lb.contains ·) && lb.all (la.contains ·)
  | _, _ => false

/-- The class slice, Boolean sides: a and b (read) are `true`, `false` or
equations against a constant, with one reading. -/
def sliceEq (x : ClassIn) : Bool :=
  match eqSide x.store x.view (rd x.view x.a), eqSide x.store x.view (rd x.view x.b) with
  | some ra, some rb => ra.same rb
  | _, _ => false

/-- The class slice (arena-check.py `check_slice`). -/
def sliceProc (x : ClassIn) : Bool := sliceSeg x || sliceEq x

/-! ### Soundness of the equations -/

theorem bitAt_ev (G : Nat → Nat → Bool) (l : List Seg) (i : Nat) : (bitAt l i).ev G = bits G l i := by
  induction l generalizing i with
  | nil => rfl
  | cons g r ih =>
    simp only [bitAt, bits]
    split
    · exact ih i
    · cases g with
      | k w v => rfl
      | t n hi lo =>
        simp only [Seg.bitAt, Seg.bit]
        split <;> simp [SBit.ev, *]

theorem bits_k (G G' : Nat → Nat → Bool) (l : List Seg) (h : l.all Seg.isK = true) (i : Nat) :
    bits G l i = bits G' l i := by
  induction l generalizing i with
  | nil => rfl
  | cons g r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [bits]
    split
    · exact ih h.2 i
    · cases g with
      | k w v => rfl
      | t => simp [Seg.isK] at h

theorem eqLits_ok (G : Nat → Nat → Bool) (s : List Seg) (tb : Nat → Bool) :
    ∀ k, (eqLits s tb k = none → ¬ ∀ i < k, bits G s i = tb i) ∧
      ∀ l, eqLits s tb k = some l → ((∀ i < k, bits G s i = tb i) ↔ ∀ x ∈ l, x.holds G) := by
  intro k
  induction k with
  | zero => simp [eqLits]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsplit : (∀ i < k + 1, bits G s i = tb i) ↔ (∀ i < k, bits G s i = tb i) ∧ (bitAt s k).ev G = tb k := by
      rw [bitAt_ev]
      exact ⟨fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩,
       fun ⟨h1, h2⟩ i hi => if hik : i < k then h1 i hik else by rw [show i = k by omega]; exact h2⟩
    simp only [eqLits]
    cases hk : eqLits s tb k with
    | none =>
      refine ⟨fun _ h => ih1 hk (hsplit.mp h).1, fun l h => ?_⟩
      simp at h
    | some l =>
      rw [hsplit, ih2 l hk]
      cases hb : bitAt s k with
      | c c =>
        simp only [bitLit, SBit.ev]
        by_cases hc : c = tb k
        · simp [hc]
        · simp [hc]
      | r n j =>
        simp only [bitLit, SBit.ev]
        refine ⟨fun h => by simp at h, fun l' h => ?_⟩
        simp only [Option.some.injEq] at h; subst h
        rw [List.forall_mem_cons]
        exact and_comm

theorem conflict_ok (G : Nat → Nat → Bool) (l : List Lit) (h : conflict l = true) : ¬ ∀ x ∈ l, x.holds G := by
  intro hall
  simp only [conflict, List.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨x, hx, hx'⟩ := h
  have h1 := hall x hx
  have h2 := hall _ hx'
  simp only [Lit.holds] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by cases x.2.2 <;> decide)

/-- The meaning of an equation's reading for P, the equation's truth. -/
def EqV.ok (G : Nat → Nat → Bool) (P : Prop) : EqV → Prop
  | .fls => ¬ P
  | .lits l => P ↔ ∀ x ∈ l, x.holds G

theorem eqRes_ok (G : Nat → Nat → Bool) (s t : List Seg) (ht : t.all Seg.isK = true) :
    (eqRes s t).ok G (∀ i < segsW t, bits G s i = bits G t i) := by
  have hT : ∀ i, bits G t i = bits (fun _ _ => false) t i := bits_k G _ t ht
  simp only [hT]
  obtain ⟨h1, h2⟩ := eqLits_ok G s (bits (fun _ _ => false) t) (segsW t)
  unfold eqRes
  split
  · next hn => exact h1 hn
  · next l hl =>
    split
    · next hc => simp only [EqV.ok]; rw [h2 l hl]; exact conflict_ok G l hc
    · exact h2 l hl

theorem eqV_iff {G : Nat → Nat → Bool} {P Q : Prop} (h : P ↔ Q) (r : EqV) (hq : r.ok G Q) : r.ok G P := by
  cases r with
  | fls => exact fun hp => hq (h.mp hp)
  | lits l => exact h.trans hq

theorem eq_bv {U : Type} [Inhabited U] [DecidableEq U] {w : Nat} (X Y : BitVec w) :
    Sem.boolOp .eq [(⟨.bv w, X⟩ : Arg U), ⟨.bv w, Y⟩] = decide (X = Y) := by
  simp [Sem.boolOp, Arg.beq]
  exact Iff.rfl

theorem bv_eq_iff {w : Nat} (X Y : BitVec w) {G : Nat → Nat → Bool} {s t : List Seg}
    (hs : ∀ i, bits G s i = X.getLsbD i) (ht : ∀ i, bits G t i = Y.getLsbD i) (hw : segsW t = w) :
    decide (X = Y) = true ↔ ∀ i < segsW t, bits G s i = bits G t i := by
  rw [hw, decide_eq_true_iff]
  constructor
  · rintro rfl i _; rw [hs, ht]
  · intro h; exact BitVec.eq_of_getLsbD_eq fun i hi => by rw [← hs, ← ht]; exact h i hi

section
variable {S : Store} {V : View}

/-- A read operand's segments: its width and bits. -/
theorem seg_val (hV : ViewOk S V) {x : Nat} {s : List Seg} (h : SegOk S (rd V x) s) :
    ∃ w, (tm S x).srt = .bv w ∧ segsW s = w ∧
      ∀ I i, bits (nbit S I) s i = (Arg.bv w (val I (tm S x))).getLsbD i := by
  obtain ⟨t, w, ht, hs, hw, hb⟩ := h
  refine ⟨w, ?_, hw, fun I i => ?_⟩
  · rw [← rd_srt hV, tm_of ht, hs]
  · rw [hb, ← tm_of ht, rd_val hV]

/-- A read Boolean side's reading is its meaning. -/
theorem eqSide_ok (hS : StoreOk S) (hV : ViewOk S V) {n : Nat} {r : EqV} (h : eqSide S V n = some r) :
    ∃ e, S[n]? = some e ∧ e.term.srt = .bool ∧ ∀ I, r.ok (nbit S I) (Arg.bool (val I e.term) = true) := by
  unfold eqSide at h
  split at h
  · simp at h
  · next e he =>
    have hwf := wf_of hS he
    split at h
    · next hop =>
      simp only [Option.some.injEq] at h; subst h
      rcases hte : e.term with ⟨o, srt, ts⟩
      rw [hte] at hwf hop; simp only [Term.op] at hop; subst hop
      have hok := opOk_of_wf hwf
      simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨-, rfl, -⟩ := hok
      refine ⟨e, he, hte ▸ rfl, fun I => ?_⟩
      rw [hte, val_node]; simp [EqV.ok, Sem.evalOp, Sem.boolOp, Arg.bool, Arg.as]
    · next hop =>
      simp only [Option.some.injEq] at h; subst h
      rcases hte : e.term with ⟨o, srt, ts⟩
      rw [hte] at hwf hop; simp only [Term.op] at hop; subst hop
      have hok := opOk_of_wf hwf
      simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨-, rfl, -⟩ := hok
      refine ⟨e, he, hte ▸ rfl, fun I => ?_⟩
      rw [hte, val_node]; simp [EqV.ok, Sem.evalOp, Sem.boolOp, Arg.bool, Arg.as]
    · next x y hop hargs =>
      obtain ⟨hsb, -, -, hxy, hval⟩ := cmp_node hS he (by rw [hop]; rfl) hargs
      refine ⟨e, he, hsb, fun I => ?_⟩
      rw [hval I, hop]
      dsimp only at h
      split at h
      · next sx memo hsx =>
        split at h
        · next sy _ hsy =>
          obtain ⟨hm1, okx⟩ := segs_ok hS hV _ _ _ _ _ (fun n r hn => by simp at hn) hsx
          obtain ⟨-, oky⟩ := segs_ok hS hV _ _ _ _ _ hm1 hsy
          obtain ⟨wx, hwx, hsx', hbx⟩ := seg_val hV okx
          obtain ⟨wy, hwy, hsy', hby⟩ := seg_val hV oky
          have hw : wx = wy := by rw [hxy, hwy] at hwx; cases hwx; rfl
          subst hw
          rw [tm_bv (I := I) hwy, tm_bv (I := I) (hxy.trans hwy), eq_bv]
          split at h
          · next hk =>
            simp only [Option.some.injEq] at h; subst h
            exact eqV_iff (bv_eq_iff _ _ (hbx I) (hby I) hsy') _ (eqRes_ok _ sx sy hk)
          · split at h
            · next hk =>
              simp only [Option.some.injEq] at h; subst h
              refine eqV_iff ?_ _ (eqRes_ok _ sy sx hk)
              rw [decide_eq_decide.mpr eq_comm]
              exact bv_eq_iff _ _ (hby I) (hbx I) hsx'
            · simp at h
        · simp at h
      · simp at h
    · simp at h
end

theorem EqV.same_ok {G : Nat → Nat → Bool} {ba bb : Bool} {ra rb : EqV} (ha : ra.ok G (ba = true))
    (hb : rb.ok G (bb = true)) (h : ra.same rb = true) : ba = bb := by
  cases ra with
  | fls =>
    cases rb with
    | fls => simp only [EqV.ok, Bool.not_eq_true] at ha hb; rw [ha, hb]
    | lits => simp [EqV.same] at h
  | lits la =>
    cases rb with
    | fls => simp [EqV.same] at h
    | lits lb =>
      simp only [EqV.same, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      simp only [EqV.ok] at ha hb
      rw [Bool.eq_iff_iff, ha, hb]
      exact ⟨fun hx x hm => hx x (h.2 x hm), fun hx x hm => hx x (h.1 x hm)⟩

/-- The class slice on Boolean sides is sound. -/
theorem sliceEq_sound : ClassSound sliceEq := by
  intro x hS _ hV _ hab h
  obtain ⟨ea, eb, ha, hb, -⟩ := hab
  unfold sliceEq at h
  split at h
  · next ra rb hra hrb =>
    obtain ⟨ea', hea', hsa, oka⟩ := eqSide_ok hS hV hra
    obtain ⟨eb', heb', hsb, okb⟩ := eqSide_ok hS hV hrb
    refine ⟨ea.term, eb.term, term?_of ha, term?_of hb, fun I => ?_⟩
    have va : val I ea.term = val I ea'.term := by
      rw [← tm_of (term?_of ha), ← rd_val hV, tm_of (term?_of hea')]
    have vb : val I eb.term = val I eb'.term := by
      rw [← tm_of (term?_of hb), ← rd_val hV, tm_of (term?_of heb')]
    rw [va, vb, val_bool hsa, val_bool hsb, EqV.same_ok (oka I) (okb I) h]
  · simp at h

/-- The class slice is sound: bit-vector sides with one segment list,
Boolean sides with one reading as equations against constants. -/
theorem slice_sound : ClassSound sliceProc := by
  intro x hS hF hV hh hab h
  simp only [sliceProc, Bool.or_eq_true] at h
  rcases h with h | h
  · exact sliceSeg_sound x hS hF hV hh hab h
  · exact sliceEq_sound x hS hF hV hh hab h

end ArenaReplay.V
