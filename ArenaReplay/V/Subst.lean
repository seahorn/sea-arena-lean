-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class subst (docs/Proof.md, "The verified classes", subst):
substitution of a defining conjunct (arena-check.py `check_subst`, run on
the step's view).

a = and(a_1..a_n) and b = and(b_1..b_n) (read), of one arity; the advice
`adv` is `[k]`, the defining conjunct. a_k and b_k have one key (`skey`:
the read node, or the Boolean of a true / false literal). a_k gives the
hypothesis pair (`hypOf`): (p, q) for `= p q` or `iff p q`, (l, false) for
`not l`, else (a_k, true). Every other pair a_i, b_i is equal under the
hypothesis (`eqh`): one key, the hypothesis pair either way, or one
operator (with its parameters) and sort over pairwise eqh arguments.
`eqh` is memoized per node pair and bounded by fuel.

Soundness (`subst_sound`): under an interpretation I where a_k is false,
both sides are false (b_k has a_k's value); where a_k is true, the pair is
equal under I (`hyp_ok`), so every eqh pair is equal under I (`eqh_ok`) and
the sides are equal by congruence under I. So a = b under every I, a plain
equality.
-/
import ArenaReplay.V.Bool
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-- The key of a node read through the view: a `true` / `false` literal
is its Boolean, any other node its read id. -/
inductive SKey where
  | n (m : Nat)
  | b (v : Bool)
  deriving DecidableEq, Hashable

def skey (S : Store) (V : View) (x : Nat) : SKey :=
  match S[rd V x]? with
  | some e => match e.term.op with
    | .true_ => .b true
    | .false_ => .b false
    | _ => .n (rd V x)
  | none => .n (rd V x)

/-- The hypothesis pair of the defining conjunct d. -/
def hypOf (S : Store) (V : View) (d : Nat) : SKey × SKey :=
  match S[rd V d]? with
  | some e => match e.term.op, e.args.toList with
    | .eq, [p, q] => (skey S V p, skey S V q)
    | .iff, [p, q] => (skey S V p, skey S V q)
    | .not, [l] => (skey S V l, .b false)
    | _, _ => (skey S V d, .b true)
  | none => (skey S V d, .b true)

/-- The single hypothesis pair h, either way, as a test on two keys. -/
def hyp1 (h : SKey × SKey) (u v : SKey) : Bool := decide ((u, v) = h) || decide ((v, u) = h)

/-- A set of hypothesis pairs (batch subst), either way, as a test on two
keys: a lookup per order. -/
def hypSet (H : HashSet (SKey × SKey)) (u v : SKey) : Bool := H.contains (u, v) || H.contains (v, u)

mutual
/-- x and y are equal under the hypotheses hy (a test on two keys, `hyp1`
or `hypSet`): one key, a hypothesis pair, or one operator and sort over eqh
arguments. Memoized pairs. -/
def eqh (S : Store) (V : View) (hy : SKey → SKey → Bool) (fuel : Nat) (memo : PairSet) (x y : Nat) :
    Option PairSet :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if memo.contains (x, y) then some memo else
    if skey S V x = skey S V y ∨ hy (skey S V x) (skey S V y) = true then
      some memo
    else
    match S[rd V x]?, S[rd V y]? with
    | some ex, some ey =>
      if ex.term.op = ey.term.op ∧ ex.term.srt = ey.term.srt then
        match eqhList S V hy fuel memo ex.args.toList ey.args.toList with
        | some memo => some (memo.insert (x, y))
        | none => none
      else none
    | _, _ => none
  termination_by (fuel, 0)

def eqhList (S : Store) (V : View) (hy : SKey → SKey → Bool) (fuel : Nat) (memo : PairSet) (xs ys : List Nat) :
    Option PairSet :=
  match xs, ys with
  | [], [] => some memo
  | x :: xs, y :: ys =>
    match eqh S V hy fuel memo x y with
    | some memo => eqhList S V hy fuel memo xs ys
    | none => none
  | _, _ => none
  termination_by (fuel, xs.length + 1)
end

/-- The conjuncts pairwise: the defining one (index k) by its key, the
others by eqh. -/
def substConj (S : Store) (V : View) (hy : SKey → SKey → Bool) (fuel k : Nat) :
    Nat → PairSet → List Nat → List Nat → Option PairSet
  | _, memo, [], [] => some memo
  | i, memo, x :: xs, y :: ys =>
    if i = k then
      if skey S V x = skey S V y then substConj S V hy fuel k (i + 1) memo xs ys else none
    else
      match eqh S V hy fuel memo x y with
      | some memo => substConj S V hy fuel k (i + 1) memo xs ys
      | none => none
  | _, _, _, _ => none

/-- Batch subst, check 2 and the pairs of check 4: the conjunct pairs
(a_k, b_k) at the witness positions, in witness order; each k in range
and the k distinct. -/
def defPairs (xs ys : Array Nat) : List Int → HashSet Nat → Option (List (Nat × Nat))
  | [], _ => some []
  | k :: ks, seen =>
    if 0 ≤ k ∧ seen.contains k.toNat = false then
      match xs[k.toNat]?, ys[k.toNat]? with
      | some x, some y => (defPairs xs ys ks (seen.insert k.toNat)).map ((x, y) :: ·)
      | _, _ => none
    else none

/-- Batch subst, check 4: the definitions in witness order, each pair
(a_k, b_k) by eqh under the hypotheses of the definitions before it; then
b_k's hypothesis pair joins the set. One memo for all checks: it holds
successes only, and the set only grows. -/
def batchDefs (S : Store) (V : View) (fuel : Nat) :
    HashSet (SKey × SKey) → PairSet → List (Nat × Nat) → Option (HashSet (SKey × SKey) × PairSet)
  | H, memo, [] => some (H, memo)
  | H, memo, (x, y) :: ps =>
    match eqh S V (hypSet H) fuel memo x y with
    | some memo => batchDefs S V fuel (H.insert (hypOf S V y)) memo ps
    | none => none

/-- Batch subst (`adv` [k_1 .. k_m], m >= 2): a and b (read) are `and`
nodes of one arity, the hypotheses are read from b's conjuncts at the k_j
(`hypOf`), check 4 (`batchDefs`), then check 5: every conjunct pair by eqh
under all hypotheses (a pair of check 4 passes again through the memo or
its key test). -/
def batchProc (x : ClassIn) (ks : List Int) : Bool :=
  let S := x.store
  let V := x.view
  match S[rd V x.a]?, S[rd V x.b]? with
  | some ea, some eb =>
    if ea.term.op = .and ∧ eb.term.op = .and ∧ ea.args.size = eb.args.size then
      match defPairs ea.args eb.args ks {} with
      | some ps =>
        match batchDefs S V (S.size + 1) {} {} ps with
        | some (H, memo) => (eqhList S V (hypSet H) (S.size + 1) memo ea.args.toList eb.args.toList).isSome
        | none => false
      | none => false
    else false
  | _, _ => false

/-- The class subst with one defining conjunct a_k (`adv` [k]): a_k and
b_k have one key, the hypothesis pair is read from a_k. -/
def substOne (x : ClassIn) (k : Int) : Bool :=
  let S := x.store
  let V := x.view
  match S[rd V x.a]?, S[rd V x.b]? with
  | some ea, some eb =>
    if ea.term.op = .and ∧ eb.term.op = .and ∧ 0 ≤ k then
      match ea.args[k.toNat]?, eb.args[k.toNat]? with
      | some d, some d' =>
        decide (skey S V d = skey S V d') &&
          (substConj S V (hyp1 (hypOf S V d)) (S.size + 1) k.toNat 0 {} ea.args.toList eb.args.toList).isSome
      | _, _ => false
    else false
  | _, _ => false

/-- The class subst: one defining conjunct (`adv` [k]), or a batch (two or
more). -/
def substProc (x : ClassIn) : Bool :=
  match x.adv.toList with
  | [] => false
  | [k] => substOne x k
  | ks => batchProc x ks

/-! ## Soundness -/

/-- The meaning of a key under I. -/
def kmean (S : Store) (I : Interp) : SKey → Arg I.U
  | .n m => val I (tm S m)
  | .b v => ⟨.bool, v⟩

/-- x and y are equal under I. -/
def PairOk (S : Store) (I : Interp) (x y : Nat) : Prop := val I (tm S x) = val I (tm S y)

def MemoH (S : Store) (I : Interp) (memo : PairSet) : Prop :=
  ∀ p : Nat × Nat, memo.contains p = true → PairOk S I p.1 p.2

theorem MemoH.empty (S : Store) (I : Interp) : MemoH S I ({} : PairSet) := by
  intro p h; simp at h

section
variable {S : Store} {V : View}

theorem rd_val (hV : ViewOk S V) (I : Interp) (x : Nat) : val I (tm S (rd V x)) = val I (tm S x) := by
  unfold rd
  rw [HashMap.getD_eq_getD_getElem?]
  cases hv : V[x]? with
  | none => rfl
  | some h =>
    obtain ⟨ta, th, ha, hh, e⟩ := hV x h hv
    simp only [Option.getD_some]
    rw [tm_of ha, tm_of hh]
    exact (e I).symm

theorem node_srt_bool {e : Node} {s : Srt} {ts : List Term} (hwf : e.term.wf = true)
    (ht : e.term = .node .true_ s ts ∨ e.term = .node .false_ s ts) : s = .bool ∧ ts = [] := by
  rcases ht with ht | ht <;> rw [ht] at hwf <;> have hok := opOk_of_wf hwf <;>
    simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.map_eq_nil_iff] at hok <;>
    exact ⟨hok.2.1, hok.2.2⟩

theorem skey_ok (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) (x : Nat) :
    kmean S I (skey S V x) = val I (tm S x) := by
  rw [← rd_val hV I x]
  unfold skey
  split
  · next e he =>
    have hwf := wf_of hS he
    rw [tm_of (term?_of he)]
    rcases hte : e.term with ⟨o, s, ts⟩
    simp only [Term.op]
    split
    · obtain ⟨rfl, rfl⟩ := node_srt_bool hwf (.inl hte)
      simp [kmean, val_node, Sem.evalOp, Sem.boolOp]
    · obtain ⟨rfl, rfl⟩ := node_srt_bool hwf (.inr hte)
      simp [kmean, val_node, Sem.evalOp, Sem.boolOp]
    · simp only [kmean]; rw [tm_of (term?_of he), hte]
  · rfl

/-- Per-interpretation congruence of two stored nodes. -/
theorem cong_val (hS : StoreOk S) (I : Interp) {m n : Nat} {ex ey : Node} (hx : S[m]? = some ex)
    (hy : S[n]? = some ey) (hop : ex.term.op = ey.term.op) (hsrt : ex.term.srt = ey.term.srt)
    (hargs : All2 (PairOk S I) ex.args.toList ey.args.toList) : val I ex.term = val I ey.term := by
  have h1 := hS.args hx
  have h2 := hS.args hy
  have hl : ex.term.args.map (val I) = ey.term.args.map (val I) := by
    generalize ex.args.toList = xs at h1 hargs
    generalize ey.args.toList = ys at h2 hargs
    generalize ex.term.args = la at h1
    generalize ey.term.args = lb at h2
    induction hargs generalizing la lb with
    | nil => cases h1; cases h2; rfl
    | cons hab _ ih =>
      cases h1 with
      | cons ha t1 => cases h2 with
        | cons hb t2 =>
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, ih _ t1 _ t2⟩
          have := hab; unfold PairOk at this
          rw [tm_of ha, tm_of hb] at this; exact this
  rcases hta : ex.term with ⟨o, s, la⟩
  rcases htb : ey.term with ⟨o', s', lb⟩
  rw [hta, htb] at hop hsrt hl
  simp only [Term.op, Term.srt, Term.args] at hop hsrt hl
  subst hop; subst hsrt
  rw [val_node, val_node, hl]

def EqhClaim (S : Store) (V : View) (hy : SKey → SKey → Bool) (I : Interp) (fuel : Nat) : Prop :=
  ∀ (memo memo' : PairSet) (x y : Nat), MemoH S I memo → eqh S V hy fuel memo x y = some memo' →
    MemoH S I memo' ∧ PairOk S I x y

theorem eqhList_ok {hy : SKey → SKey → Bool} {I : Interp} {fuel : Nat} (ht : EqhClaim S V hy I fuel) :
    ∀ (xs ys : List Nat) (memo memo' : PairSet), MemoH S I memo →
      eqhList S V hy fuel memo xs ys = some memo' → MemoH S I memo' ∧ All2 (PairOk S I) xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys memo memo' hm hr
    match ys with
    | [] => simp only [eqhList, Option.some.injEq] at hr; subst hr; exact ⟨hm, .nil⟩
    | _ :: _ => simp [eqhList] at hr
  | cons x xs ih =>
    intro ys memo memo' hm hr
    match ys with
    | [] => simp [eqhList] at hr
    | y :: ys =>
      simp only [eqhList] at hr
      split at hr
      · next memo1 h1 =>
        obtain ⟨hm1, hxy⟩ := ht _ _ _ _ hm h1
        obtain ⟨hm2, hrest⟩ := ih ys _ _ hm1 hr
        exact ⟨hm2, .cons hxy hrest⟩
      · simp at hr

/-- The hypotheses hy hold under I: every pair of keys it accepts has one
meaning. -/
def HypOk (S : Store) (I : Interp) (hy : SKey → SKey → Bool) : Prop :=
  ∀ u v, hy u v = true → kmean S I u = kmean S I v

theorem hyp1_ok {S : Store} {I : Interp} {h : SKey × SKey} (hH : kmean S I h.1 = kmean S I h.2) :
    HypOk S I (hyp1 h) := by
  intro u v huv
  simp only [hyp1, Bool.or_eq_true, decide_eq_true_eq] at huv
  rcases huv with rfl | rfl
  · exact hH
  · exact hH.symm

theorem eqh_ok (hS : StoreOk S) (hV : ViewOk S V) {hy : SKey → SKey → Bool} {I : Interp}
    (hH : HypOk S I hy) : ∀ fuel, EqhClaim S V hy I fuel := by
  intro fuel
  induction fuel with
  | zero => intro memo memo' x y _ hr; unfold eqh at hr; simp at hr
  | succ fuel ih =>
    intro memo memo' x y hm hr
    have kx := skey_ok hS hV I x
    have ky := skey_ok hS hV I y
    unfold eqh at hr
    split at hr
    · next hc => simp only [Option.some.injEq] at hr; subst hr; exact ⟨hm, hm (x, y) hc⟩
    · split at hr
      · next hk =>
        simp only [Option.some.injEq] at hr; subst hr
        refine ⟨hm, ?_⟩
        unfold PairOk; rw [← kx, ← ky]
        rcases hk with hk | hk
        · rw [hk]
        · exact hH _ _ hk
      · split at hr
        · next ex ey hx hy =>
          split at hr
          · next hh =>
            split at hr
            · next memo1 h1 =>
              simp only [Option.some.injEq] at hr; subst hr
              obtain ⟨hm1, hargs⟩ := eqhList_ok ih _ _ _ _ hm h1
              have hxy : PairOk S I x y := by
                unfold PairOk
                rw [← rd_val hV I x, ← rd_val hV I y, tm_of (term?_of hx), tm_of (term?_of hy)]
                exact cong_val hS I hx hy hh.1 hh.2 hargs
              refine ⟨?_, hxy⟩
              intro p hp
              rw [HashSet.contains_insert] at hp
              simp only [Bool.or_eq_true, beq_iff_eq] at hp
              rcases hp with rfl | hp
              · exact hxy
              · exact hm1 p hp
            · simp at hr
          · simp at hr
        · simp at hr

theorem substConj_ok (hS : StoreOk S) (hV : ViewOk S V) {hy : SKey → SKey → Bool} {I : Interp}
    (hH : HypOk S I hy) (fuel k : Nat) :
    ∀ (xs ys : List Nat) (i : Nat) (memo memo' : PairSet), MemoH S I memo →
      substConj S V hy fuel k i memo xs ys = some memo' → All2 (PairOk S I) xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys i memo memo' _ hr
    match ys with
    | [] => exact .nil
    | _ :: _ => simp [substConj] at hr
  | cons x xs ih =>
    intro ys i memo memo' hm hr
    match ys with
    | [] => simp [substConj] at hr
    | y :: ys =>
      simp only [substConj] at hr
      split at hr
      · split at hr
        · next hk =>
          refine .cons ?_ (ih ys _ _ _ hm hr)
          unfold PairOk; rw [← skey_ok hS hV I x, ← skey_ok hS hV I y, hk]
        · simp at hr
      · split at hr
        · next memo1 h1 =>
          obtain ⟨hm1, hxy⟩ := eqh_ok hS hV hH fuel _ _ _ _ hm h1
          exact .cons hxy (ih ys _ _ _ hm1 hr)
        · simp at hr

/-- The value of a Boolean node is its Boolean. -/
theorem val_bool_of {I : Interp} {t : Term} (hs : t.srt = .bool) {v : Bool} (hv : Arg.bool (val I t) = v) :
    val I t = ⟨.bool, v⟩ := by
  rw [val_bool hs, hv]

/-- The hypothesis pair of a true defining conjunct holds. -/
theorem hyp_ok (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) {d : Nat}
    (hd : val I (tm S d) = ⟨.bool, true⟩) : kmean S I (hypOf S V d).1 = kmean S I (hypOf S V d).2 := by
  have hdr := rd_val hV I d
  unfold hypOf
  split
  · next e he =>
    have hwf := wf_of hS he
    have hargs := hS.args he
    have hte := tm_of (term?_of he)
    rw [hte, hd] at hdr
    rcases hte' : e.term with ⟨o, s, ts⟩
    rw [hte'] at hdr hwf hargs
    simp only [Term.args] at hargs
    have hok := opOk_of_wf hwf
    split
    · next p q ho ha =>
      rw [ha] at hargs
      simp only [Term.op] at ho; subst ho
      rcases hargs with _ | ⟨hp, _ | ⟨hq, h3⟩⟩
      cases h3
      show kmean S I (skey S V p) = kmean S I (skey S V q)
      rw [skey_ok hS hV I p, skey_ok hS hV I q, tm_of hp, tm_of hq]
      simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map] at hok
      obtain ⟨-, rfl, -⟩ := hok
      rw [val_node] at hdr
      have h2 := eq_of_heq (Sigma.mk.inj hdr).2
      exact (Arg.beq_iff _ _).mp h2
    · next p q ho ha =>
      rw [ha] at hargs
      simp only [Term.op] at ho; subst ho
      rcases hargs with _ | ⟨hp, _ | ⟨hq, h3⟩⟩
      cases h3
      show kmean S I (skey S V p) = kmean S I (skey S V q)
      rw [skey_ok hS hV I p, skey_ok hS hV I q, tm_of hp, tm_of hq]
      simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map, List.cons.injEq, and_true] at hok
      obtain ⟨-, rfl, hps, hqs⟩ := hok
      rw [val_node] at hdr
      have h2 := eq_of_heq (Sigma.mk.inj hdr).2
      simp only [List.map] at h2
      rw [evalOp_iff_eq I.atom I.fn (val I _) (val I _) hps hqs] at h2
      exact (Arg.beq_iff _ _).mp h2
    · next l ho ha =>
      rw [ha] at hargs
      simp only [Term.op] at ho; subst ho
      rcases hargs with _ | ⟨hl, h3⟩
      cases h3
      show kmean S I (skey S V l) = kmean S I (.b false)
      rw [skey_ok hS hV I l, tm_of hl]
      simp only [opOk, Bool.and_eq_true, beq_iff_eq, List.map, List.cons.injEq, and_true] at hok
      obtain ⟨-, rfl, hls⟩ := hok
      rw [val_node] at hdr
      have h2 := eq_of_heq (Sigma.mk.inj hdr).2
      have h3 : (!Arg.bool (val I _)) = true := h2
      exact val_bool_of hls (by simpa using h3)
    · exact (skey_ok hS hV I d).trans hd
  · exact (skey_ok hS hV I d).trans hd

/-- An `and` node is Boolean over Boolean arguments. -/
theorem and_node (hS : StoreOk S) {m : Nat} {e : Node} (he : S[m]? = some e) (hop : e.term.op = .and) :
    e.term.srt = .bool ∧ ∀ t ∈ e.term.args, t.srt = .bool := by
  have hwf := wf_of hS he
  rcases hte : e.term with ⟨o, s, ts⟩
  rw [hte] at hwf hop
  simp only [Term.op] at hop; subst hop
  have hok := opOk_of_wf hwf
  have hs : s = .bool := by simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.2.1.1
  subst hs
  exact ⟨rfl, (boolArgs_ok (.inl rfl) ts hok).2⟩

/-- The argument d of a stored node: its term is one of the node's argument terms. -/
theorem arg_term (hS : StoreOk S) {m : Nat} {e : Node} (he : S[m]? = some e) {d : Nat}
    (hd : d ∈ e.args.toList) : tm S d ∈ e.term.args := by
  obtain ⟨t, ht, hdt⟩ := (hS.args he).mem_left hd
  rw [tm_of hdt]; exact ht

/-- An `and` node with an argument false under I is false under I. -/
theorem and_false_of (hS : StoreOk S) (I : Interp) {m : Nat} {e : Node} (he : S[m]? = some e)
    (hop : e.term.op = .and) {d : Nat} (hd : d ∈ e.args.toList) (hf : Arg.bool (val I (tm S d)) = false) :
    val I e.term = ⟨.bool, false⟩ := by
  have hsrt := (and_node hS he hop).1
  have hmem := arg_term hS he hd
  rcases hte : e.term with ⟨o, s, ts⟩
  rw [hte] at hop hsrt hmem
  simp only [Term.op, Term.srt, Term.args] at hop hsrt hmem
  subst hop; subst hsrt
  rw [val_node]
  have : Sem.evalOp I.atom I.fn .and .bool (ts.map (val I)) = false :=
    fold1_and_false _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, hf⟩)
  rw [this]

/-- The class subst with one defining conjunct is sound. -/
theorem substOne_sound (x : ClassIn) (k : Int) (hS : StoreOk x.store) (hV : ViewOk x.store x.view)
    {ea0 eb0 : Node} (ha0 : x.store[x.a]? = some ea0) (hb0 : x.store[x.b]? = some eb0)
    (h : substOne x k = true) : EqN x.store x.a x.b := by
  unfold substOne at h
  dsimp only at h
  split at h
  · next ea eb hea heb =>
    split at h
    · next hc =>
      split at h
      · next d d' hd hd' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
        obtain ⟨hkey, memo', hconj⟩ := h
        refine ⟨ea0.term, eb0.term, term?_of ha0, term?_of hb0, fun I => ?_⟩
        rw [← tm_of (term?_of ha0), ← tm_of (term?_of hb0), ← rd_val hV I x.a, ← rd_val hV I x.b,
          tm_of (term?_of hea), tm_of (term?_of heb)]
        have hdd : PairOk x.store I d d' := by
          unfold PairOk; rw [← skey_ok hS hV I d, ← skey_ok hS hV I d', hkey]
        have hdm : d ∈ ea.args.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd)
        have hdm' : d' ∈ eb.args.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd')
        have ha := and_node hS hea hc.1
        have hb := and_node hS heb hc.2.1
        cases hv : Arg.bool (val I (tm x.store d))
        · rw [and_false_of hS I hea hc.1 hdm hv,
            and_false_of hS I heb hc.2.1 hdm' (by unfold PairOk at hdd; rw [← hdd]; exact hv)]
        · have hds := ha.2 _ (arg_term hS hea hdm)
          have hH := hyp_ok hS hV I (val_bool_of hds hv)
          have hall := substConj_ok hS hV (hyp1_ok hH) _ _ _ _ _ _ _ (MemoH.empty _ I) hconj
          exact cong_val hS I hea heb (by rw [hc.1, hc.2.1]) (by rw [ha.1, hb.1]) hall
      · simp at h
    · simp at h
  · simp at h

/-! ### Batch subst -/

/-- Every pair of the hypothesis set holds under I. -/
def HOk (S : Store) (I : Interp) (H : HashSet (SKey × SKey)) : Prop :=
  ∀ p : SKey × SKey, H.contains p = true → kmean S I p.1 = kmean S I p.2

theorem HOk.empty (S : Store) (I : Interp) : HOk S I ({} : HashSet (SKey × SKey)) := by
  intro p h; simp at h

theorem HOk.insert {I : Interp} {H : HashSet (SKey × SKey)} (hH : HOk S I H) {p : SKey × SKey}
    (hp : kmean S I p.1 = kmean S I p.2) : HOk S I (H.insert p) := by
  intro q hq
  rw [HashSet.contains_insert] at hq
  simp only [Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with rfl | hq
  · exact hp
  · exact hH q hq

theorem hypSet_ok {I : Interp} {H : HashSet (SKey × SKey)} (hH : HOk S I H) : HypOk S I (hypSet H) := by
  intro u v huv
  simp only [hypSet, Bool.or_eq_true] at huv
  rcases huv with h | h
  · exact hH _ h
  · exact (hH _ h).symm

theorem defPairs_mem {xs ys : Array Nat} :
    ∀ (ks : List Int) (seen : HashSet Nat) (ps : List (Nat × Nat)), defPairs xs ys ks seen = some ps →
      ∀ p ∈ ps, p.1 ∈ xs.toList ∧ p.2 ∈ ys.toList := by
  intro ks
  induction ks with
  | nil => intro seen ps h p hp; simp only [defPairs, Option.some.injEq] at h; subst h; simp at hp
  | cons k ks ih =>
    intro seen ps h p hp
    simp only [defPairs] at h
    split at h
    · split at h
      · next x y hx hy =>
        cases hr : defPairs xs ys ks (seen.insert k.toNat) with
        | none => rw [hr] at h; simp at h
        | some rest =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx),
              Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy)⟩
          · exact ih _ _ hr p hp
      · simp at h
    · simp at h

/-- Check 4 under I: either every hypothesis holds (the set and the memo
hold under I at the end), or some definition pair (x, y) has equal values
under I while y's hypothesis pair is false: the least false one in the
witness order, whose check used only true hypotheses. -/
theorem batchDefs_ok (hS : StoreOk S) (hV : ViewOk S V) (I : Interp) (fuel : Nat) :
    ∀ (ps : List (Nat × Nat)) (H : HashSet (SKey × SKey)) (memo : PairSet) (H' : HashSet (SKey × SKey))
      (memo' : PairSet), HOk S I H → MemoH S I memo → batchDefs S V fuel H memo ps = some (H', memo') →
      (HOk S I H' ∧ MemoH S I memo') ∨
      ∃ p ∈ ps, PairOk S I p.1 p.2 ∧ ¬ kmean S I (hypOf S V p.2).1 = kmean S I (hypOf S V p.2).2 := by
  intro ps
  induction ps with
  | nil =>
    intro H memo H' memo' hH hm h
    simp only [batchDefs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨hH, hm⟩
  | cons p ps ih =>
    intro H memo H' memo' hH hm h
    obtain ⟨x, y⟩ := p
    simp only [batchDefs] at h
    split at h
    · next memo1 h1 =>
      obtain ⟨hm1, hxy⟩ := eqh_ok hS hV (hypSet_ok hH) fuel _ _ _ _ hm h1
      by_cases hy : kmean S I (hypOf S V y).1 = kmean S I (hypOf S V y).2
      · rcases ih _ _ _ _ (hH.insert hy) hm1 h with hl | ⟨q, hq, hr⟩
        · exact .inl hl
        · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hr⟩
      · exact .inr ⟨(x, y), List.mem_cons_self .., hxy, hy⟩
    · simp at h

/-- Batch subst is sound: if every hypothesis holds under I, check 5 gives
every conjunct pair by congruence; otherwise the least false one gives a
false conjunct on both sides. -/
theorem batch_sound (x : ClassIn) (ks : List Int) (hS : StoreOk x.store) (hV : ViewOk x.store x.view)
    {ea0 eb0 : Node} (ha0 : x.store[x.a]? = some ea0) (hb0 : x.store[x.b]? = some eb0)
    (h : batchProc x ks = true) : EqN x.store x.a x.b := by
  unfold batchProc at h
  dsimp only at h
  split at h
  · next ea eb hea heb =>
    split at h
    · next hc =>
      split at h
      · next ps hps =>
        split at h
        · next H memo hd =>
          obtain ⟨memo', hall⟩ := Option.isSome_iff_exists.mp h
          refine ⟨ea0.term, eb0.term, term?_of ha0, term?_of hb0, fun I => ?_⟩
          rw [← tm_of (term?_of ha0), ← tm_of (term?_of hb0), ← rd_val hV I x.a, ← rd_val hV I x.b,
            tm_of (term?_of hea), tm_of (term?_of heb)]
          have ha := and_node hS hea hc.1
          have hb := and_node hS heb hc.2.1
          rcases batchDefs_ok hS hV I _ _ _ _ _ _ (HOk.empty _ I) (MemoH.empty _ I) hd with
            ⟨hH, hm⟩ | ⟨⟨u, v⟩, hp, huv, hf⟩
          · obtain ⟨-, hargs⟩ := eqhList_ok (eqh_ok hS hV (hypSet_ok hH) _) _ _ _ _ hm hall
            exact cong_val hS I hea heb (by rw [hc.1, hc.2.1]) (by rw [ha.1, hb.1]) hargs
          · obtain ⟨hum, hvm⟩ := defPairs_mem _ _ _ hps _ hp
            simp only at hum hvm huv hf
            have hvf : Arg.bool (val I (tm x.store v)) = false := by
              cases hv : Arg.bool (val I (tm x.store v))
              · rfl
              · exact absurd (hyp_ok hS hV I (val_bool_of (hb.2 _ (arg_term hS heb hvm)) hv)) hf
            rw [and_false_of hS I hea hc.1 hum (by unfold PairOk at huv; rw [huv]; exact hvf),
              and_false_of hS I heb hc.2.1 hvm hvf]
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- The class subst is sound. -/
theorem subst_sound : ClassSound substProc := by
  intro x hS _ hV _ hab h
  obtain ⟨ea0, eb0, ha0, hb0, _⟩ := hab
  unfold substProc at h
  split at h
  · simp at h
  · exact substOne_sound x _ hS hV ha0 hb0 h
  · exact batch_sound x _ hS hV ha0 hb0 h

end

end ArenaReplay.V
