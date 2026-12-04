-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class ac(op) (M3; docs/Proof.md, "The verified classes", ac(op)): a = b by
associativity and commutativity of op, its unit, its zero, idempotence,
cancellation of pairs and the complement law, and the fold of its
numerals (arena-check.py `check_ac`, run on the step's view).

Both sides are read through the view (`rd`) and flattened through op
nodes into items (node ids); an item whose node is a literal (`num`,
`true`, `false`) is folded into the constant, the others are compared as
a multiset (or a set, or by parity) of node ids. The procedure is generic
in the operator's algebra (`ACAlg`): an algebra with its laws
(`ACAlg.Lawful`) gives a sound procedure (`acWith_sound`), and each of the
eight operators has a lawful algebra.
-/
import ArenaReplay.V.Sound
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## Commutative folds -/

/-- An AC operator at one sort, on the values α of that sort: the
operation, its unit, its zero (absorbing element, if any), which laws hold
(idempotence, x op x = unit, the complement law), how a literal node reads
as a value and how a value of the sort reads as an α. -/
structure ACAlg (α : Type) where
  f : α → α → α
  u : α
  zero : Option α
  idem : Bool
  parity : Bool
  cmpl : Bool
  lit : Term → Option α
  proj : (I : Interp) → Arg I.U → α

namespace ACAlg
variable {α : Type} (A : ACAlg α)

/-- The fold of a list of values (right fold; with comm and assoc, every
order). -/
def sum : List α → α
  | [] => A.u
  | x :: l => A.f x (sum l)

/-- The laws of an algebra for operator o at sort s. -/
structure Lawful (o : Op) (s : Srt) : Prop where
  assoc : ∀ a b c, A.f (A.f a b) c = A.f a (A.f b c)
  comm : ∀ a b, A.f a b = A.f b a
  unit : ∀ a, A.f A.u a = a
  zero_ok : ∀ z, A.zero = some z → ∀ a, A.f z a = z
  idem_ok : A.idem = true → ∀ a, A.f a a = a
  parity_ok : A.parity = true → ∀ a, A.f a a = A.u
  /-- and, or: x op (not x) is the zero; a `not` node reads as the negation. -/
  cmpl_ok : A.cmpl = true → ∃ (neg : α → α) (z : α), A.zero = some z ∧ (∀ a, A.f a (neg a) = z) ∧
    ∀ (I : Interp) (t : Term), A.proj I (val I (.node .not s [t])) = neg (A.proj I (val I t))
  /-- A well-sorted op node has arguments, all of its sort. -/
  args_ok : ∀ ts : List Term, opOk o s (ts.map Term.srt) = true → ts ≠ [] ∧ ∀ t ∈ ts, t.srt = s
  /-- An op node is the fold of its arguments. -/
  sem : ∀ (I : Interp) (ts : List Term), ts ≠ [] →
    A.proj I (val I (.node o s ts)) = A.sum (ts.map fun t => A.proj I (val I t))
  lit_ok : ∀ (I : Interp) (t : Term) (c : α), t.srt = s → A.lit t = some c → A.proj I (val I t) = c
  /-- Values of sort s are equal when their projections are. -/
  inj : ∀ (I : Interp) (a b : Arg I.U), a.1 = s → b.1 = s → A.proj I a = A.proj I b → a = b

variable {A} {o : Op} {s : Srt}

theorem Lawful.assocI (L : A.Lawful o s) : Std.Associative A.f := ⟨L.assoc⟩
theorem Lawful.commI (L : A.Lawful o s) : Std.Commutative A.f := ⟨L.comm⟩

theorem sum_append (L : A.Lawful o s) (l l' : List α) : A.sum (l ++ l') = A.f (A.sum l) (A.sum l') := by
  induction l with
  | nil => simp [sum, L.unit]
  | cons x l ih => simp [sum, ih, L.assoc]

theorem sum_perm (L : A.Lawful o s) {l l' : List α} (h : l.Perm l') : A.sum l = A.sum l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sum, ih]
  | swap x y l => simp only [sum]; rw [← L.assoc, ← L.assoc, L.comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The left fold is the fold, for an associative operation with a
two-sided unit (the format's n-ary operators are left folds). -/
theorem foldl_sum' {f : α → α → α} {u : α} (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hl : ∀ a, f u a = a) (hr : ∀ a, f a u = a) (a : α) (l : List α) :
    l.foldl f a = f a (l.foldr f u) := by
  induction l generalizing a with
  | nil => simp [hr]
  | cons x l ih => simp [ih, hassoc]

theorem fold1_sum' {f : α → α → α} {u : α} (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hl : ∀ a, f u a = a) (hr : ∀ a, f a u = a) (d : α) {l : List α} (h : l ≠ []) :
    fold1 f d l = l.foldr f u := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l => simp [fold1, foldl_sum' hassoc hl hr]

theorem sum_eq_foldr (l : List α) : A.sum l = l.foldr A.f A.u := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sum, ih]

theorem f_zero (L : A.Lawful o s) {z : α} (hz : A.zero = some z) (a : α) : A.f a z = z := by
  rw [L.comm]; exact L.zero_ok z hz a

end ACAlg

/-! ## Normal forms -/

/-- A side's normal form: a constant, or the items (sorted; as a set for
an idempotent operator, by parity for xor and bvxor) with the folded
numerals (none for the unit). -/
inductive NF (α : Type) where
  | const (c : α)
  | terms (key : List Nat) (acc : Option α)
  deriving DecidableEq

/-- Removes adjacent duplicates (of a sorted list: a set). -/
def dedupAdj : List Nat → List Nat
  | x :: y :: l => if x = y then dedupAdj (y :: l) else x :: dedupAdj (y :: l)
  | l => l

/-- Cancels adjacent pairs (of a sorted list: the elements of odd
count). -/
def cancelAdj : List Nat → List Nat
  | x :: y :: l => if x = y then cancelAdj l else x :: cancelAdj (y :: l)
  | l => l

section
variable {α : Type} (A : ACAlg α) (S : Store) (V : View)

/-- The literal value of node n, if it is a literal. -/
def litOf (n : Nat) : Option α :=
  match S[n]? with
  | some e => A.lit e.term
  | none => none

/-- Splits items into the fold of the literals and the other items. -/
def splitLit (acc : α) (ts : List Nat) : List Nat → α × List Nat
  | [] => (acc, ts)
  | n :: l => match litOf A S n with
    | some c => splitLit (A.f acc c) ts l
    | none => splitLit acc (n :: ts) l

/-- The complement law: an item `not x` with x read through the view
another item. -/
def hasCmpl (ts : List Nat) : Bool :=
  let set : HashSet Nat := HashSet.ofList ts
  ts.any fun n => match S[n]? with
    | some e => e.term.op == .not && match e.args.toList with
      | [y] => rd V y != n && set.contains (rd V y)
      | _ => false
    | none => false

def nf [DecidableEq α] (items : List Nat) : NF α :=
  let (acc, ts) := splitLit A S A.u [] items
  match A.zero with
  | some z => if acc = z then .const z else nf2 z acc ts
  | none => nf3 acc ts
where
  nf2 (z : α) (acc : α) (ts : List Nat) : NF α :=
    if A.cmpl && hasCmpl S V ts then .const z else nf3 acc ts
  nf3 (acc : α) (ts : List Nat) : NF α :=
    let sorted := ts.mergeSort (fun x y => decide (x ≤ y))
    let key := if A.idem then dedupAdj sorted else if A.parity then cancelAdj sorted else sorted
    if key.isEmpty then .const acc else .terms key (if acc = A.u then none else some acc)

/-- Flattens node m (read already) through op nodes; items are added to
acc. `path`: the op nodes being flattened (a node met again is a cycle of
the view, rejected); fuel bounds the depth. -/
def flat (o : Op) : Nat → HashSet Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, path, m, acc =>
    match S[m]? with
    | none => none
    | some e =>
      if e.term.op == o then
        if path.contains m then none
        else e.args.toList.foldlM (fun acc y => flat o fuel (path.insert m) (rd V y) acc) acc
      else some (m :: acc)

/-- The class ac(op) with the algebra A at sort s: the side a (read) is an
op node of sort s; both sides flatten and have one normal form. -/
def acWith [DecidableEq α] (o : Op) (s : Srt) (x : ClassIn) : Bool :=
  let a := rd x.view x.a
  let b := rd x.view x.b
  match x.store[a]? with
  | none => false
  | some ea =>
    if ea.term.op == o && ea.term.srt == s then
      let fuel := x.store.size + 1
      match flat x.store x.view o fuel {} a [], flat x.store x.view o fuel {} b [] with
      | some la, some lb => decide (nf A x.store x.view la = nf A x.store x.view lb)
      | _, _ => false
    else false
end

/-! ## Soundness of the generic procedure -/

section
variable {α : Type} {A : ACAlg α} {o : Op} {s : Srt} (L : A.Lawful o s)
variable {S : Store} {V : View}

/-- The value of node n under I, projected. -/
def gv (A : ACAlg α) (S : Store) (I : Interp) (n : Nat) : α :=
  A.proj I (val I ((S.term? n).getD default))

/-- The items' values. -/
def isum (A : ACAlg α) (S : Store) (I : Interp) (l : List Nat) : α := A.sum (l.map (gv A S I))

/-- Node n is defined, of sort s. -/
def Def (S : Store) (s : Srt) (n : Nat) : Prop := ∃ t, S.term? n = some t ∧ t.srt = s

theorem isum_cons (I : Interp) (n : Nat) (l : List Nat) : isum A S I (n :: l) = A.f (gv A S I n) (isum A S I l) := rfl

theorem gv_of {I : Interp} {n : Nat} {t : Term} (h : S.term? n = some t) : gv A S I n = A.proj I (val I t) := by
  simp [gv, h]

include L in
/-- Flattening: the items found are acc's items and the read node's
value. -/
theorem flat_ok (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) :
    ∀ (fuel : Nat) (path : HashSet Nat) (m : Nat) (acc res : List Nat) (tm : Term),
      S.term? m = some tm → tm.srt = s → flat S V o fuel path m acc = some res →
      isum A S I res = A.f (isum A S I acc) (A.proj I (val I tm)) ∧
      ∀ n ∈ res, n ∈ acc ∨ Def S s n := by
  intro fuel
  induction fuel with
  | zero => intro path m acc res tm _ _ h; simp [flat] at h
  | succ fuel ih =>
    intro path m acc res tm hm hs h
    simp only [flat] at h
    obtain ⟨e, he, rfl⟩ : ∃ e, S[m]? = some e ∧ e.term = tm := by
      simp only [Store.term?, Option.map_eq_some_iff] at hm; exact hm
    rw [he] at h
    simp only at h
    split at h
    · next hop =>
      split at h
      · simp at h
      -- the op node: its arguments, read, each flattened
      have hargs := hS.args he
      have hwf := (hS m e he).1
      rcases e with ⟨⟨o', s', ts⟩, args⟩
      simp only [Term.op, Term.srt, Term.args, beq_iff_eq] at hop hs hargs hwf
      subst o' s'
      simp only [Term.wf, Bool.and_eq_true] at hwf
      obtain ⟨hne, hsrt⟩ := L.args_ok ts hwf.1
      have key : ∀ (ys : List Nat) (us : List Term) (acc res : List Nat),
          All2 (fun a t => S.term? a = some t) ys us → (∀ t ∈ us, t.srt = s) →
          ys.foldlM (fun acc y => flat S V o fuel (path.insert m) (rd V y) acc) acc = some res →
          isum A S I res = A.f (isum A S I acc) (A.sum (us.map fun t => A.proj I (val I t))) ∧
          ∀ n ∈ res, n ∈ acc ∨ Def S s n := by
        intro ys
        induction ys with
        | nil =>
          intro us acc res hu _ h
          cases hu
          simp only [List.foldlM_nil] at h
          cases h
          exact ⟨by simp [ACAlg.sum, L.comm _ A.u, L.unit], fun n hn => Or.inl hn⟩
        | cons y ys ihy =>
          intro us acc res hu hus h
          cases hu with
          | cons hy hrest =>
          rename_i u us'
          simp only [List.foldlM_cons] at h
          cases h1 : flat S V o fuel (path.insert m) (rd V y) acc with
          | none => simp [h1] at h
          | some acc1 =>
          simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨t', ht', he'⟩ := rd_ok hV hy
          have hu_s : u.srt = s := hus u (by simp)
          have ht's : t'.srt = s := by rw [← he'.srt]; exact hu_s
          obtain ⟨e1, d1⟩ := ih (path.insert m) (rd V y) acc acc1 t' ht' ht's h1
          obtain ⟨e2, d2⟩ := ihy us' acc1 res hrest (fun t ht => hus t (by simp [ht])) h
          refine ⟨?_, ?_⟩
          · rw [e2, e1, ← he' I]
            simp only [List.map_cons, ACAlg.sum, L.assoc]
          · intro n hn
            rcases d2 n hn with h2 | h2
            · exact d1 n h2
            · exact Or.inr h2
      obtain ⟨e1, d1⟩ := key args.toList ts acc res hargs hsrt h
      refine ⟨?_, d1⟩
      rw [e1, L.sem I ts hne]
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, ?_⟩
      · rw [isum_cons, gv_of (term?_of he), L.comm]
      · intro n hn
        simp only [List.mem_cons] at hn
        rcases hn with rfl | hn
        · exact Or.inr ⟨e.term, term?_of he, hs⟩
        · exact Or.inl hn

/-- The value a normal form stands for. -/
def evalNF (A : ACAlg α) (S : Store) (I : Interp) : NF α → α
  | .const c => c
  | .terms key acc => A.f (acc.getD A.u) (isum A S I key)

include L in
theorem splitLit_ok (I : Interp) :
    ∀ (l : List Nat) (acc : α) (ts : List Nat), (∀ n ∈ l, Def S s n) →
      A.f (splitLit A S acc ts l).1 (isum A S I (splitLit A S acc ts l).2) =
        A.f (A.f acc (isum A S I ts)) (isum A S I l) ∧
      ∀ n ∈ (splitLit A S acc ts l).2, n ∈ ts ∨ n ∈ l := by
  intro l
  induction l with
  | nil => intro acc ts _; simp [splitLit, isum, ACAlg.sum, L.comm _ A.u, L.unit]
  | cons n l ih =>
    intro acc ts hl
    have hl' : ∀ k ∈ l, Def S s k := fun k hk => hl k (by simp [hk])
    simp only [splitLit]
    split
    · next c hc =>
      obtain ⟨e1, d1⟩ := ih (A.f acc c) ts hl'
      refine ⟨?_, fun k hk => ?_⟩
      · rw [e1]
        obtain ⟨t, ht, hts⟩ := hl n (by simp)
        have hgv : gv A S I n = c := by
          simp only [litOf] at hc
          split at hc
          · next e he =>
            rw [gv_of ht]
            have : t = e.term := by simp [Store.term?, he] at ht; exact ht.symm
            subst this
            exact L.lit_ok I _ c hts hc
          · simp at hc
        simp only [isum, List.map_cons, ACAlg.sum] at *
        rw [hgv]
        haveI := L.assocI; haveI := L.commI; ac_rfl
      · rcases d1 k hk with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
    · obtain ⟨e1, d1⟩ := ih acc (n :: ts) hl'
      refine ⟨?_, fun k hk => ?_⟩
      · rw [e1]
        simp only [isum, List.map_cons, ACAlg.sum]
        haveI := L.assocI; haveI := L.commI; ac_rfl
      · rcases d1 k hk with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inr (by simp)
          · exact Or.inl h
        · exact Or.inr (by simp [h])

include L in
theorem isum_perm (I : Interp) {l l' : List Nat} (h : l.Perm l') : isum A S I l = isum A S I l' :=
  ACAlg.sum_perm L (h.map _)

include L in
theorem isum_dedupAdj (I : Interp) (hi : A.idem = true) (l : List Nat) :
    isum A S I (dedupAdj l) = isum A S I l := by
  induction l using dedupAdj.induct with
  | case1 x l ih =>
    rw [dedupAdj, if_pos rfl, ih]
    simp only [isum, List.map_cons, ACAlg.sum]
    rw [← L.assoc, L.idem_ok hi]
  | case2 x y l hxy ih =>
    rw [dedupAdj, if_neg hxy]
    simp only [isum, List.map_cons, ACAlg.sum] at ih ⊢
    rw [ih]
  | case3 l h => cases l with
    | nil => rfl
    | cons x l => cases l with
      | nil => rfl
      | cons y l => exact absurd rfl (h x y l)

include L in
theorem isum_cancelAdj (I : Interp) (hp : A.parity = true) (l : List Nat) :
    isum A S I (cancelAdj l) = isum A S I l := by
  induction l using cancelAdj.induct with
  | case1 x l ih =>
    rw [cancelAdj, if_pos rfl, ih]
    simp only [isum, List.map_cons, ACAlg.sum]
    rw [← L.assoc, L.parity_ok hp, L.unit]
  | case2 x y l hxy ih =>
    rw [cancelAdj, if_neg hxy]
    simp only [isum, List.map_cons, ACAlg.sum] at ih ⊢
    rw [ih]
  | case3 l h => cases l with
    | nil => rfl
    | cons x l => cases l with
      | nil => rfl
      | cons y l => exact absurd rfl (h x y l)

include L in
/-- The complement law: an item `not x` and the item read from x make the
fold the zero. -/
theorem hasCmpl_ok (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) (hc : A.cmpl = true)
    {ts : List Nat} (hts : ∀ n ∈ ts, Def S s n) (h : hasCmpl S V ts = true) :
    ∃ z, A.zero = some z ∧ isum A S I ts = z := by
  obtain ⟨neg, z, hz, hneg, hnot⟩ := L.cmpl_ok hc
  refine ⟨z, hz, ?_⟩
  simp only [hasCmpl, List.any_eq_true] at h
  obtain ⟨n, hn, hp⟩ := h
  split at hp
  · next e he =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hop, hp⟩ := hp
    split at hp
    · next y hy =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, HashSet.contains_ofList, List.contains_iff_mem] at hp
      obtain ⟨hne, hm⟩ := hp
      -- n is `not y`; m := rd V y
      have hargs := hS.args he
      obtain ⟨t, ht, hts'⟩ := hts n hn
      have het : t = e.term := by simp [Store.term?, he] at ht; exact ht.symm
      subst het
      rcases e with ⟨⟨o', s', targs⟩, args⟩
      simp only [Term.op, Term.srt, Term.args] at hop hts' hargs hy
      subst hop hts'
      rw [hy] at hargs
      cases hargs with
      | cons hty hnil =>
      rename_i ty targs'
      cases hnil
      obtain ⟨tm, htm, hem⟩ := rd_ok hV hty
      have hgn : gv A S I n = neg (gv A S I (rd V y)) := by
        rw [gv_of ht, gv_of htm, ← hem I]
        exact hnot I ty
      have hm' : rd V y ∈ ts := hm
      have hn' : n ∈ ts.erase (rd V y) := (List.mem_erase_of_ne (Ne.symm hne)).mpr hn
      have p1 := List.perm_cons_erase hm'
      have p2 := List.perm_cons_erase hn'
      rw [isum_perm L I (p1.trans (p2.cons _)), isum_cons, isum_cons, hgn, ← L.assoc, hneg,
        L.zero_ok z hz]
    · simp at hp
  · simp at hp

include L in
theorem nf3_ok [DecidableEq α] (I : Interp) (acc : α) (ts : List Nat) :
    evalNF A S I (nf.nf3 A acc ts) = A.f acc (isum A S I ts) := by
  simp only [nf.nf3]
  have hkey : isum A S I (if A.idem then dedupAdj (ts.mergeSort fun x y => decide (x ≤ y))
      else if A.parity then cancelAdj (ts.mergeSort fun x y => decide (x ≤ y))
      else ts.mergeSort fun x y => decide (x ≤ y)) = isum A S I ts := by
    have hp := isum_perm L (S := S) I (List.mergeSort_perm ts fun x y => decide (x ≤ y))
    split
    · next hi => rw [isum_dedupAdj L I hi, hp]
    · split
      · next hp' => rw [isum_cancelAdj L I hp', hp]
      · exact hp
  generalize hk : (if A.idem then _ else _) = key at hkey ⊢
  split
  · next he =>
    simp only [List.isEmpty_iff] at he
    subst he
    rw [← hkey]
    simp [evalNF, isum, ACAlg.sum, L.comm _ A.u, L.unit]
  · simp only [evalNF, hkey]
    split
    · next hu => subst hu; rfl
    · rfl

include L in
/-- The normal form of items (defined, of sort s) stands for their fold. -/
theorem nf_ok [DecidableEq α] (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) (items : List Nat)
    (hd : ∀ n ∈ items, Def S s n) : evalNF A S I (nf A S V items) = isum A S I items := by
  obtain ⟨e1, d1⟩ := splitLit_ok L I items A.u [] hd
  simp only [isum, List.map_nil, ACAlg.sum, L.unit] at e1
  have e1' : A.f (splitLit A S A.u [] items).1 (isum A S I (splitLit A S A.u [] items).2) = isum A S I items := e1
  have hts : ∀ n ∈ (splitLit A S A.u [] items).2, Def S s n := by
    intro n hn; rcases d1 n hn with h | h
    · simp at h
    · exact hd n h
  rcases hsp : splitLit A S A.u [] items with ⟨acc, ts⟩
  rw [hsp] at e1' hts
  simp only at e1' hts
  simp only [nf, hsp]
  rw [← e1']
  split
  · next z hz =>
    split
    · next hacc => subst hacc; simp [evalNF, L.zero_ok _ hz]
    · simp only [nf.nf2]
      split
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨z', hz', hsum⟩ := hasCmpl_ok L hS hV I hc.1 hts hc.2
        rw [hz] at hz'; cases hz'
        simp [evalNF, hsum, ACAlg.f_zero L hz]
      · exact nf3_ok L I acc ts
  · exact nf3_ok L I acc ts

/-- The class ac(op) with a lawful algebra decides equalities only. -/
theorem acWith_sound [DecidableEq α] (L : A.Lawful o s) (x : ClassIn) (hS : StoreOk x.store)
    (hV : ViewOk x.store x.view)
    (hab : ∃ ea eb, x.store[x.a]? = some ea ∧ x.store[x.b]? = some eb ∧ ea.term.srt = eb.term.srt)
    (h : acWith A o s x = true) : EqN x.store x.a x.b := by
  obtain ⟨ea, eb, ha, hb, hsab⟩ := hab
  obtain ⟨ta', hta', hea⟩ := rd_ok hV (term?_of ha)
  obtain ⟨tb', htb', heb⟩ := rd_ok hV (term?_of hb)
  simp only [acWith] at h
  split at h
  · simp at h
  next ea' hea' =>
  split at h
  · next hop =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hop
    have hta'' : ta' = ea'.term := by simp [Store.term?, hea'] at hta'; exact hta'.symm
    subst hta''
    have hsa : ea'.term.srt = s := hop.2
    have hsb : tb'.srt = s := by rw [← heb.srt, ← hsab, hea.srt, hsa]
    split at h
    · next la lb hla hlb =>
      refine ⟨ea.term, eb.term, term?_of ha, term?_of hb, fun I => ?_⟩
      obtain ⟨fa, da⟩ := flat_ok L hS hV I _ _ _ [] la _ hta' hsa hla
      obtain ⟨fb, db⟩ := flat_ok L hS hV I _ _ _ [] lb _ htb' hsb hlb
      have hda : ∀ n ∈ la, Def x.store s n := fun n hn => by
        rcases da n hn with h | h; · simp at h
        · exact h
      have hdb : ∀ n ∈ lb, Def x.store s n := fun n hn => by
        rcases db n hn with h | h; · simp at h
        · exact h
      have hnf : nf A x.store x.view la = nf A x.store x.view lb := of_decide_eq_true h
      have := congrArg (evalNF A x.store I) hnf
      rw [nf_ok L hS hV I la hda, nf_ok L hS hV I lb hdb, fa, fb] at this
      simp only [isum, List.map_nil, ACAlg.sum, L.unit] at this
      rw [hea I, heb I]
      exact L.inj I _ _ hsa hsb this
    · simp at h
  · simp at h

end

/-! ## The eight algebras -/

section
variable {U : Type} [Inhabited U]

@[simp] theorem Arg.bool_mk (x : Bool) : Arg.bool (⟨.bool, x⟩ : Arg U) = x := by simp [Arg.bool, Arg.as]
@[simp] theorem Arg.bv_mk (w : Nat) (x : BitVec w) : Arg.bv w (⟨.bv w, x⟩ : Arg U) = x := by
  simp [Arg.bv, Arg.as]
end

def boolLit (t : Term) : Option Bool :=
  match t.op with
  | .true_ => some true
  | .false_ => some false
  | _ => none

def bvLit (w : Nat) (t : Term) : Option (BitVec w) :=
  match t.op with
  | .num v => some (BitVec.ofNat w v)
  | _ => none

def andAlg : ACAlg Bool :=
  { f := (· && ·), u := true, zero := some false, idem := true, parity := false, cmpl := true,
    lit := boolLit, proj := fun _ a => a.bool }
def orAlg : ACAlg Bool :=
  { f := (· || ·), u := false, zero := some true, idem := true, parity := false, cmpl := true,
    lit := boolLit, proj := fun _ a => a.bool }
def xorAlg : ACAlg Bool :=
  { f := Bool.xor, u := false, zero := none, idem := false, parity := true, cmpl := false,
    lit := boolLit, proj := fun _ a => a.bool }
def bvaddAlg (w : Nat) : ACAlg (BitVec w) :=
  { f := (· + ·), u := 0, zero := none, idem := false, parity := false, cmpl := false,
    lit := bvLit w, proj := fun _ a => a.bv w }
def bvmulAlg (w : Nat) : ACAlg (BitVec w) :=
  { f := (· * ·), u := 1, zero := some 0, idem := false, parity := false, cmpl := false,
    lit := bvLit w, proj := fun _ a => a.bv w }
def bvandAlg (w : Nat) : ACAlg (BitVec w) :=
  { f := (· &&& ·), u := BitVec.allOnes w, zero := some 0, idem := true, parity := false, cmpl := false,
    lit := bvLit w, proj := fun _ a => a.bv w }
def bvorAlg (w : Nat) : ACAlg (BitVec w) :=
  { f := (· ||| ·), u := 0, zero := some (BitVec.allOnes w), idem := true, parity := false, cmpl := false,
    lit := bvLit w, proj := fun _ a => a.bv w }
def bvxorAlg (w : Nat) : ACAlg (BitVec w) :=
  { f := (· ^^^ ·), u := 0, zero := none, idem := false, parity := true, cmpl := false,
    lit := bvLit w, proj := fun _ a => a.bv w }

theorem boolLit_ok (I : Interp) (t : Term) (c : Bool) (hs : t.srt = .bool) (h : boolLit t = some c) :
    Arg.bool (val I t) = c := by
  rcases t with ⟨o, s', ts⟩
  simp only [Term.srt] at hs; subst hs
  simp only [boolLit, Term.op] at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [val, denote_node, Term.srt, Sem.evalOp, Sem.boolOp]

theorem bvLit_ok (w : Nat) (I : Interp) (t : Term) (c : BitVec w) (hs : t.srt = .bv w) (h : bvLit w t = some c) :
    Arg.bv w (val I t) = c := by
  rcases t with ⟨o, s', ts⟩
  simp only [Term.srt] at hs; subst hs
  simp only [bvLit, Term.op] at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  simp [val, denote_node, Term.srt, Sem.evalOp, Sem.bvOp]

theorem bool_inj (I : Interp) (a b : Arg I.U) (ha : a.1 = .bool) (hb : b.1 = .bool)
    (h : Arg.bool a = Arg.bool b) : a = b := by
  rw [← sigma_as a ha, ← sigma_as b hb]
  exact congrArg _ h

theorem bv_inj (w : Nat) (I : Interp) (a b : Arg I.U) (ha : a.1 = .bv w) (hb : b.1 = .bv w)
    (h : Arg.bv w a = Arg.bv w b) : a = b := by
  rw [← sigma_as a ha, ← sigma_as b hb]
  exact congrArg _ h

theorem val_node (I : Interp) (o : Op) (s : Srt) (ts : List Term) :
    val I (.node o s ts) = ⟨s, Sem.evalOp I.atom I.fn o s (ts.map (val I))⟩ := by
  simp [val, denote_node, Term.srt]

theorem boolArgs_ok {o : Op} (ho : o = .and ∨ o = .or ∨ o = .xor) (ts : List Term)
    (h : opOk o .bool (ts.map Term.srt) = true) : ts ≠ [] ∧ ∀ t ∈ ts, t.srt = .bool := by
  refine ⟨by rintro rfl; rcases ho with rfl | rfl | rfl <;> simp [opOk] at h, fun t ht => ?_⟩
  rcases ho with rfl | rfl | rfl <;>
  · simp only [opOk, Srt.ok, Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.mem_map,
      beq_iff_eq] at h
    exact h.2.2 _ ⟨t, ht, rfl⟩

theorem bvArgs_ok {o : Op} (w : Nat)
    (ho : o = .bvadd ∨ o = .bvmul ∨ o = .bvand ∨ o = .bvor ∨ o = .bvxor) (ts : List Term)
    (h : opOk o (.bv w) (ts.map Term.srt) = true) : ts ≠ [] ∧ ∀ t ∈ ts, t.srt = .bv w := by
  refine ⟨by rintro rfl; rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [opOk] at h, fun t ht => ?_⟩
  rcases ho with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [opOk, allBv, Bool.and_eq_true, List.all_eq_true, List.mem_map, beq_iff_eq] at h
    exact h.2.2 _ ⟨t, ht, rfl⟩

theorem andAlg_lawful : andAlg.Lawful .and .bool where
  assoc := Bool.and_assoc
  comm := Bool.and_comm
  unit := Bool.true_and
  zero_ok := by intro z hz a; simp [andAlg] at hz; subst hz; rfl
  idem_ok := by intro _ a; simp [andAlg]
  parity_ok := by intro h; simp [andAlg] at h
  cmpl_ok := by
    intro _
    refine ⟨not, false, rfl, by intro a; simp [andAlg], fun I t => ?_⟩
    simp [andAlg, val_node, Sem.evalOp, Sem.boolOp]
  args_ok := boolArgs_ok (by simp)
  sem := by
    intro I ts hne
    simp only [andAlg, val_node, Sem.evalOp, Sem.boolOp, Arg.bool_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' Bool.and_assoc Bool.true_and Bool.and_true _ (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => boolLit_ok I t c hs h
  inj := bool_inj

theorem orAlg_lawful : orAlg.Lawful .or .bool where
  assoc := Bool.or_assoc
  comm := Bool.or_comm
  unit := Bool.false_or
  zero_ok := by intro z hz a; simp [orAlg] at hz; subst hz; rfl
  idem_ok := by intro _ a; simp [orAlg]
  parity_ok := by intro h; simp [orAlg] at h
  cmpl_ok := by
    intro _
    refine ⟨not, true, rfl, by intro a; simp [orAlg], fun I t => ?_⟩
    simp [orAlg, val_node, Sem.evalOp, Sem.boolOp]
  args_ok := boolArgs_ok (by simp)
  sem := by
    intro I ts hne
    simp only [orAlg, val_node, Sem.evalOp, Sem.boolOp, Arg.bool_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' Bool.or_assoc Bool.false_or Bool.or_false _ (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => boolLit_ok I t c hs h
  inj := bool_inj

theorem xorAlg_lawful : xorAlg.Lawful .xor .bool where
  assoc := Bool.xor_assoc
  comm := Bool.xor_comm
  unit := Bool.false_xor
  zero_ok := by intro z hz; simp [xorAlg] at hz
  idem_ok := by intro h; simp [xorAlg] at h
  parity_ok := by intro _ a; simp [xorAlg]
  cmpl_ok := by intro h; simp [xorAlg] at h
  args_ok := boolArgs_ok (by simp)
  sem := by
    intro I ts hne
    simp only [xorAlg, val_node, Sem.evalOp, Sem.boolOp, Arg.bool_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' Bool.xor_assoc Bool.false_xor Bool.xor_false _ (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => boolLit_ok I t c hs h
  inj := bool_inj

theorem bvaddAlg_lawful (w : Nat) : (bvaddAlg w).Lawful .bvadd (.bv w) where
  assoc := BitVec.add_assoc
  comm := BitVec.add_comm
  unit := BitVec.zero_add
  zero_ok := by intro z hz; simp [bvaddAlg] at hz
  idem_ok := by intro h; simp [bvaddAlg] at h
  parity_ok := by intro h; simp [bvaddAlg] at h
  cmpl_ok := by intro h; simp [bvaddAlg] at h
  args_ok := bvArgs_ok w (by simp)
  sem := by
    intro I ts hne
    simp only [bvaddAlg, val_node, Sem.evalOp, Sem.bvOp, Arg.bv_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' BitVec.add_assoc BitVec.zero_add BitVec.add_zero _ (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => bvLit_ok w I t c hs h
  inj := bv_inj w

theorem bvmulAlg_lawful (w : Nat) : (bvmulAlg w).Lawful .bvmul (.bv w) where
  assoc := BitVec.mul_assoc
  comm := BitVec.mul_comm
  unit := BitVec.one_mul
  zero_ok := by intro z hz a; simp [bvmulAlg] at hz; subst hz; exact BitVec.zero_mul
  idem_ok := by intro h; simp [bvmulAlg] at h
  parity_ok := by intro h; simp [bvmulAlg] at h
  cmpl_ok := by intro h; simp [bvmulAlg] at h
  args_ok := bvArgs_ok w (by simp)
  sem := by
    intro I ts hne
    simp only [bvmulAlg, val_node, Sem.evalOp, Sem.bvOp, Arg.bv_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' BitVec.mul_assoc BitVec.one_mul BitVec.mul_one _ (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => bvLit_ok w I t c hs h
  inj := bv_inj w

theorem bvandAlg_lawful (w : Nat) : (bvandAlg w).Lawful .bvand (.bv w) where
  assoc := BitVec.and_assoc
  comm := BitVec.and_comm
  unit := fun _ => BitVec.allOnes_and
  zero_ok := by intro z hz a; simp [bvandAlg] at hz; subst hz; exact BitVec.zero_and
  idem_ok := by intro _ a; exact BitVec.and_self
  parity_ok := by intro h; simp [bvandAlg] at h
  cmpl_ok := by intro h; simp [bvandAlg] at h
  args_ok := bvArgs_ok w (by simp)
  sem := by
    intro I ts hne
    simp only [bvandAlg, val_node, Sem.evalOp, Sem.bvOp, Arg.bv_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' BitVec.and_assoc (fun _ => BitVec.allOnes_and) (fun _ => BitVec.and_allOnes) _
      (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => bvLit_ok w I t c hs h
  inj := bv_inj w

theorem bvorAlg_lawful (w : Nat) : (bvorAlg w).Lawful .bvor (.bv w) where
  assoc := BitVec.or_assoc
  comm := BitVec.or_comm
  unit := fun _ => BitVec.zero_or
  zero_ok := by intro z hz a; simp [bvorAlg] at hz; subst hz; exact BitVec.allOnes_or
  idem_ok := by intro _ a; exact BitVec.or_self
  parity_ok := by intro h; simp [bvorAlg] at h
  cmpl_ok := by intro h; simp [bvorAlg] at h
  args_ok := bvArgs_ok w (by simp)
  sem := by
    intro I ts hne
    simp only [bvorAlg, val_node, Sem.evalOp, Sem.bvOp, Arg.bv_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' BitVec.or_assoc (fun _ => BitVec.zero_or) (fun _ => BitVec.or_zero) _
      (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => bvLit_ok w I t c hs h
  inj := bv_inj w

theorem bvxorAlg_lawful (w : Nat) : (bvxorAlg w).Lawful .bvxor (.bv w) where
  assoc := BitVec.xor_assoc
  comm := BitVec.xor_comm
  unit := fun _ => BitVec.zero_xor
  zero_ok := by intro z hz; simp [bvxorAlg] at hz
  idem_ok := by intro h; simp [bvxorAlg] at h
  parity_ok := by intro _ a; exact BitVec.xor_self
  cmpl_ok := by intro h; simp [bvxorAlg] at h
  args_ok := bvArgs_ok w (by simp)
  sem := by
    intro I ts hne
    simp only [bvxorAlg, val_node, Sem.evalOp, Sem.bvOp, Arg.bv_mk, ACAlg.sum_eq_foldr]
    rw [ACAlg.fold1_sum' BitVec.xor_assoc (fun _ => BitVec.zero_xor) (fun _ => BitVec.xor_zero) _
      (by simpa using hne)]
    simp only [List.map_map]; rfl
  lit_ok := fun I t c hs h => bvLit_ok w I t c hs h
  inj := bv_inj w

/-! ## The class procedure -/

/-- ac(op) (arena-check.py `check_ac`, without the witness `adv`, which
only narrows what the reference accepts): the operator's algebra at the
sort of the side a read through the view. -/
def acProc (o : Op) (x : ClassIn) : Bool :=
  match (x.store[rd x.view x.a]?).map (·.term.srt) with
  | some Srt.bool => match o with
    | .and => acWith andAlg .and .bool x
    | .or => acWith orAlg .or .bool x
    | .xor => acWith xorAlg .xor .bool x
    | _ => false
  | some (Srt.bv w) => match o with
    | .bvadd => acWith (bvaddAlg w) .bvadd (.bv w) x
    | .bvmul => acWith (bvmulAlg w) .bvmul (.bv w) x
    | .bvand => acWith (bvandAlg w) .bvand (.bv w) x
    | .bvor => acWith (bvorAlg w) .bvor (.bv w) x
    | .bvxor => acWith (bvxorAlg w) .bvxor (.bv w) x
    | _ => false
  | _ => false

/-- The class ac(op) is sound, for every operator. -/
theorem ac_sound (o : Op) : ClassSound (acProc o) := by
  intro x hS _ hV _ hab h
  simp only [acProc] at h
  split at h
  · split at h <;> first
      | exact acWith_sound andAlg_lawful x hS hV hab h
      | exact acWith_sound orAlg_lawful x hS hV hab h
      | exact acWith_sound xorAlg_lawful x hS hV hab h
      | simp at h
  · next w _ =>
    split at h <;> first
      | exact acWith_sound (bvaddAlg_lawful w) x hS hV hab h
      | exact acWith_sound (bvmulAlg_lawful w) x hS hV hab h
      | exact acWith_sound (bvandAlg_lawful w) x hS hV hab h
      | exact acWith_sound (bvorAlg_lawful w) x hS hV hab h
      | exact acWith_sound (bvxorAlg_lawful w) x hS hV hab h
      | simp at h
  · simp at h

end ArenaReplay.V
