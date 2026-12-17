-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The class array (docs/Proof.md, "The class array"): a decision procedure
for the read-over-write and write-over-write steps of the layer arrays,
as arena_arrays.py `check_array` checks them, on the terms read through
the step's view. The SAT fallback stays behind it (`Procs.vcheckWith`).

- a = select(M, j): M walked down through the stores whose index is
  decided distinct from j (`rowWalk`); at each array m of the walk b may
  be select(m, j) (`row.store-skip`), at a store(M', k, v) the value v when
  k = j is decided (`row.store-hit`) or ite(k = j, v, select(M', j)) for
  any k (`row.store`), at a const-array(v) the value v, at an ite(c, X, Y)
  of arrays ite(c, select(X, j), select(Y, j)) (`row.ite`).
- a = store(N, j, w), b = store(C, j, w): N's stores down to one at an
  index decided equal to j, and C the stores above it (same indices and
  values, in the same order) over the array below it (`wow.collapse`,
  `wow.squash`; `sqWalk`). The stores above need no decision against j:
  the arena decides them distinct, the proof does not use it.

The index decision (`idxDec`): one node as read, else linear forms
through the view (`linDecideV`, the decision of ack steps). Soundness
(`arrProc_sound`): Sem's select and store (`Sem.arrOp`) on the values of
the terms; arrays are functions, so two arrays equal at every index are
equal (function extensionality, no fresh index).
-/
import ArenaReplay.V.Ack
import ArenaReplay.V.Fallback
set_option autoImplicit false
namespace ArenaReplay.V
open Sem Std

/-! ## The procedure -/

/-- Node n read through the view: its operator, its sort and its
arguments as read. -/
def look (S : Store) (V : View) (n : Nat) : Option (Op × Srt × List Nat) :=
  S[rd V n]?.map fun e => (e.term.op, e.term.srt, kidsOf V false e)

/-- As `look`, with the node's own arguments too (the condition of an ite
read as a constant is compared by its own structure: `storeIte`). -/
def look2 (S : Store) (V : View) (n : Nat) : Option (Op × Srt × List Nat × List Nat) :=
  S[rd V n]?.map fun e => (e.term.op, e.term.srt, kidsOf V false e, e.args.toList)

/-- x and y are one node, or read as one node. -/
def sameV (V : View) (x y : Nat) : Bool := x == y || rd V x == rd V y

/-- The index decision: some true when k = j under every interpretation,
some false when k != j under every one. -/
def idxDec (S : Store) (V : View) (k j : Nat) : Option Bool :=
  if sameV V k j then some true else linDecideV S V k j

/-- b reads as select(m, j). -/
def selAt (S : Store) (V : View) (b m j : Nat) : Bool :=
  match look S V b with
  | some (.select, _, [m', j']) => sameV V m' m && sameV V j' j
  | _ => false

/-- The equations: `=` and, of the layer ptr-erasure, `ptr-eq` (an
equation of two bit-vectors). -/
def isEqOp : Op → Bool
  | .eq => true
  | .ptr .eq _ => true
  | _ => false

/-- Node n itself (not read through the view): its operator, its sort
and its arguments as read. -/
def lookSelf (S : Store) (V : View) (n : Nat) : Option (Op × Srt × List Nat) :=
  S[n]?.map fun e => (e.term.op, e.term.srt, kidsOf V false e)

/-- The equation k = j or j = k. -/
def eqShape (V : View) (k j : Nat) : Option (Op × Srt × List Nat) → Bool
  | some (o, _, [x, y]) => isEqOp o && ((sameV V x k && sameV V y j) || (sameV V x j && sameV V y k))
  | _ => false

/-- c is the equation k = j or j = k, as read or as its own structure (a
condition whose class has a constant reads as the constant). -/
def eqAt (S : Store) (V : View) (c k j : Nat) : Bool :=
  eqShape V k j (look S V c) || eqShape V k j (lookSelf S V c)

/-- b reads as ite(k = j, v, select(mm, j)) (`row.store`). -/
def storeIte (S : Store) (V : View) (b mm k v j : Nat) : Bool :=
  match look2 S V b with
  | some (.ite, _, [c, t, e], [c0, _, _]) =>
    (eqAt S V c k j || eqAt S V c0 k j) && sameV V t v && selAt S V e mm j
  | _ => false

/-- b reads as ite(c, select(x, j), select(y, j)) (`row.ite`). -/
def selIte (S : Store) (V : View) (b c x y j : Nat) : Bool :=
  match look S V b with
  | some (.ite, _, [c', t, e]) => sameV V c' c && selAt S V t x j && selAt S V e y j
  | _ => false

/-- b is the read of array m at index j, m reached from a's array
through stores at indices decided distinct from j. Fuel bounds the walk. -/
def rowWalk (S : Store) (V : View) (b j : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, m =>
    selAt S V b m j ||
    match look S V m with
    | some (.store, _, [mm, k, v]) =>
      storeIte S V b mm k v j ||
      match idxDec S V k j with
      | some true => sameV V b v
      | some false => rowWalk S V b j f mm
      | none => false
    | some (.constArray, _, [v]) => sameV V b v
    | some (.ite, _, [c, x, y]) => selIte S V b c x y j
    | _ => false

/-- m and c agree at every index but j: m's stores above a store at an
index decided equal to j are c's (same index and value, in order), and
that store's array is c's rest. A store matched with c's store of the same
index and value needs no decision of its index against j (the arena
writes the rule only when it is decided distinct; agreeing at every index
but j holds either way). -/
def sqWalk (S : Store) (V : View) (j : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, m, c =>
    match look S V m with
    | some (.store, _, [mm, k, u]) =>
      match idxDec S V k j with
      | some true => sameV V c mm
      | _ =>
        match look S V c with
        | some (.store, _, [c', k', u']) => sameV V k' k && sameV V u' u && sqWalk S V j f mm c'
        | _ => false
    | _ => false

/-- The class array: a = b by a read-over-write rule (a a select) or a
write-over-write rule (a and b stores). -/
def arrProc (x : ClassIn) : Bool :=
  match look x.store x.view x.a with
  | some (.select, _, [m, j]) => rowWalk x.store x.view x.b j (x.store.size + 1) m
  | some (.store, _, [n, j, w]) =>
    match look x.store x.view x.b with
    | some (.store, _, [c, j', w']) =>
      sameV x.view j' j && sameV x.view w' w && sqWalk x.store x.view j (x.store.size + 1) n c
    | _ => false
  | _ => false

/-! ## Soundness -/

/-- An array value as a function from indices to elements. -/
def arrFn {U : Type} [Inhabited U] (ii w : Nat) (a : Arg U) : BitVec ii → BitVec w := a.as (.array ii w)

/-- A node read: an argument node whose term equals t. -/
def KR (S : Store) (k : Nat) (t : Term) : Prop := ∃ t', S.term? k = some t' ∧ EqT t t'

theorem sameV_ok {S : Store} {V : View} (hV : ViewOk S V) {x y : Nat} {tx ty : Term} (hx : S.term? x = some tx)
    (hy : S.term? y = some ty) (h : sameV V x y = true) : EqT tx ty := by
  simp only [sameV, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rw [hx] at hy; cases hy; exact EqT.refl _
  · obtain ⟨t1, h1, e1⟩ := rd_ok hV hx
    obtain ⟨t2, h2, e2⟩ := rd_ok hV hy
    rw [h] at h1; rw [h1] at h2; cases h2
    exact e1.trans e2.symm

/-- What `look` reads: n's term equals the operator over terms of the
arguments read, and that term is well-sorted. -/
theorem look_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {n : Nat} {tn : Term}
    (hn : S.term? n = some tn) {o : Op} {s : Srt} {ks : List Nat} (h : look S V n = some (o, s, ks)) :
    ∃ ts, All2 (KR S) ks ts ∧ EqT tn (.node o s ts) ∧ (Term.node o s ts).wf = true := by
  obtain ⟨t1, h1, e1⟩ := rd_ok hV hn
  simp only [look, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, ho, hs, hk⟩ := h
  rw [term?_of he] at h1; cases h1
  have hk2 := kids_ok hS hV false he
  have hwf := (hS _ e he).1
  generalize e.term = t at ho hs hk2 hwf e1
  rcases t with ⟨o', s', ts⟩
  simp only [Term.op, Term.srt, Term.args] at ho hs hk2
  subst ho hs
  rw [hk] at hk2
  exact ⟨ts, hk2, e1, hwf⟩

theorem look2_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {n : Nat} {tn : Term}
    (hn : S.term? n = some tn) {o : Op} {s : Srt} {ks ks0 : List Nat} (h : look2 S V n = some (o, s, ks, ks0)) :
    ∃ ts, All2 (KR S) ks ts ∧ All2 (KR S) ks0 ts ∧ EqT tn (.node o s ts) ∧ (Term.node o s ts).wf = true := by
  obtain ⟨t1, h1, e1⟩ := rd_ok hV hn
  simp only [look2, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, ho, hs, hk, hk0⟩ := h
  rw [term?_of he] at h1; cases h1
  have hk2 := kids_ok hS hV false he
  have hk3 := kids_ok hS hV true he
  have hwf := (hS _ e he).1
  simp only [kidsOf, ↓reduceIte] at hk3
  generalize e.term = t at ho hs hk2 hk3 hwf e1
  rcases t with ⟨o', s', ts⟩
  simp only [Term.op, Term.srt, Term.args] at ho hs hk2 hk3
  subst ho hs
  rw [hk] at hk2
  rw [hk0] at hk3
  exact ⟨ts, hk2, hk3, e1, hwf⟩

theorem all2_one {R : Nat → Term → Prop} {a : Nat} {ts : List Term} (h : All2 R [a] ts) :
    ∃ ta, ts = [ta] ∧ R a ta := by
  cases h with | cons h1 h => cases h; exact ⟨_, rfl, h1⟩

theorem all2_two {R : Nat → Term → Prop} {a b : Nat} {ts : List Term} (h : All2 R [a, b] ts) :
    ∃ ta tb, ts = [ta, tb] ∧ R a ta ∧ R b tb := by
  cases h with | cons h1 h => cases h with | cons h2 h => cases h; exact ⟨_, _, rfl, h1, h2⟩

theorem all2_three {R : Nat → Term → Prop} {a b c : Nat} {ts : List Term} (h : All2 R [a, b, c] ts) :
    ∃ ta tb tc, ts = [ta, tb, tc] ∧ R a ta ∧ R b tb ∧ R c tc := by
  cases h with | cons h1 h => cases h with | cons h2 h => cases h with | cons h3 h =>
    cases h; exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem fnOf_mk {U : Type} [Inhabited U] (ii w : Nat) (f : BitVec ii → BitVec w) :
    arrFn ii w (⟨.array ii w, f⟩ : Arg U) = f := by
  simp [arrFn, Arg.as]

theorem bv_mk {U : Type} [Inhabited U] (w : Nat) (x : BitVec w) : Arg.bv w (⟨.bv w, x⟩ : Arg U) = x := by
  simp [Arg.bv, Arg.as]

/-- Two arrays of one sort equal at every index are equal. -/
theorem arr_val_eq {U : Type} [Inhabited U] {a b : Arg U} {ii w : Nat} (ha : a.1 = .array ii w) (hb : b.1 = .array ii w)
    (h : ∀ x, arrFn ii w a x = arrFn ii w b x) : a = b := by
  rw [← sigma_as a ha, ← sigma_as b hb]
  exact congrArg (Sigma.mk _) (funext h)

theorem beq_true_iff {U : Type} [Inhabited U] [DecidableEq U] (a b : Arg U) : a.beq b = true ↔ a = b := by
  rcases a with ⟨sa, va⟩
  rcases b with ⟨sb, vb⟩
  by_cases h : sa = sb
  · subst h
    have : DecidableEq (Srt.Val U sa) := inferInstance
    simp [Arg.beq]
  · simp only [Arg.beq, h, dite_false, Bool.false_eq_true, false_iff]
    intro e; exact h (congrArg Sigma.fst e)

/-- The value of a well-sorted select. -/
theorem tval_sel {s : Srt} {ta tj : Term} (hwf : (Term.node .select s [ta, tj]).wf = true) :
    ∃ ii w, s = .bv w ∧ ta.srt = .array ii w ∧ tj.srt = .bv ii ∧
      ∀ I : Interp, Arg.bv w (val I (.node .select s [ta, tj])) = arrFn ii w (val I ta) (Arg.bv ii (val I tj)) := by
  simp only [Term.wf, Bool.and_eq_true, List.map] at hwf
  have hok := hwf.1
  generalize hA : ta.srt = A at hok
  generalize hJ : tj.srt = J at hok
  cases s <;> cases A <;> cases J <;> simp [opOk] at hok
  next w i e v =>
    obtain ⟨-, rfl, rfl⟩ := hok
    exact ⟨v, e, rfl, rfl, rfl, fun I => val_select I hA⟩

/-- The value of a well-sorted store. -/
theorem tval_store {s : Srt} {tm tk tv : Term} (hwf : (Term.node .store s [tm, tk, tv]).wf = true) :
    ∃ ii w, s = .array ii w ∧ tm.srt = .array ii w ∧ tk.srt = .bv ii ∧ tv.srt = .bv w ∧
      ∀ (I : Interp) x, arrFn ii w (val I (.node .store s [tm, tk, tv])) x =
        if x = Arg.bv ii (val I tk) then Arg.bv w (val I tv) else arrFn ii w (val I tm) x := by
  simp only [Term.wf, Bool.and_eq_true, List.map] at hwf
  have hok := hwf.1
  cases s <;> simp [opOk] at hok
  next i e =>
    obtain ⟨-, h1, h2, h3⟩ := hok
    exact ⟨i, e, rfl, h1, h2, h3, fun I x => by simp only [arrFn, val_store I]⟩

/-- The value of a well-sorted const-array. -/
theorem tval_const {s : Srt} {tv : Term} (hwf : (Term.node .constArray s [tv]).wf = true) :
    ∃ ii w, s = .array ii w ∧ tv.srt = .bv w ∧
      ∀ (I : Interp) x, arrFn ii w (val I (.node .constArray s [tv])) x = Arg.bv w (val I tv) := by
  simp only [Term.wf, Bool.and_eq_true, List.map] at hwf
  have hok := hwf.1
  cases s <;> simp [opOk] at hok
  next i e =>
    exact ⟨i, e, rfl, hok.2, fun I x => by simp only [arrFn, val_constArray I]⟩

/-- The value of a well-sorted ite. -/
theorem tval_ite {s : Srt} {tc tx ty : Term} (hwf : (Term.node .ite s [tc, tx, ty]).wf = true) :
    tc.srt = .bool ∧ tx.srt = s ∧ ty.srt = s ∧
      ∀ I : Interp, val I (.node .ite s [tc, tx, ty]) = if Arg.bool (val I tc) then val I tx else val I ty := by
  simp only [Term.wf, Bool.and_eq_true, List.map] at hwf
  have hok := hwf.1
  simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hok
  refine ⟨h1, h2, h3, fun I => ?_⟩
  have e := val_ite I (tc := tc) (tp := tx) (tq := ty) (s := s)
  have hs : (val I (.node .ite s [tc, tx, ty])).1 = s := rfl
  rw [← sigma_as (val I (.node .ite s [tc, tx, ty])) hs, e]
  split
  · exact sigma_as _ h2
  · exact sigma_as _ h3

/-- The value of a well-sorted equation. -/
theorem tval_eq {s : Srt} {tx ty : Term} (hwf : (Term.node .eq s [tx, ty]).wf = true) :
    s = .bool ∧ ∀ I : Interp, (Arg.bool (val I (.node .eq s [tx, ty])) = true ↔ val I tx = val I ty) := by
  simp only [Term.wf, Bool.and_eq_true, List.map] at hwf
  have hok := hwf.1
  simp only [opOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨-, rfl, -⟩ := hok
  refine ⟨rfl, fun I => ?_⟩
  rw [val_node_eq]
  simp only [List.map, Sem.evalOp, boolOp, Arg.bool, Arg.as]
  exact beq_true_iff _ _

theorem srt_of_eqT {t u : Term} (e : EqT t u) {s : Srt} (h : t.srt = s) : u.srt = s := by
  rw [← e.srt]; exact h

/-- `selAt`: b's value is m's at j. -/
theorem selAt_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {b m j : Nat} {tb tm tj : Term}
    (hb : S.term? b = some tb) (hm : S.term? m = some tm) (hj : S.term? j = some tj) {ii w : Nat}
    (hsm : tm.srt = .array ii w) (h : selAt S V b m j = true) :
    tb.srt = .bv w ∧ ∀ I, Arg.bv w (val I tb) = arrFn ii w (val I tm) (Arg.bv ii (val I tj)) := by
  unfold selAt at h
  split at h
  next s m' j' hl =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ts, hk, he, hwf⟩ := look_ok hS hV hb hl
    obtain ⟨ta, tj', rfl, ⟨ua, hua, ea⟩, ⟨uj, huj, ej⟩⟩ := all2_two hk
    have e1 := ea.trans (sameV_ok hV hua hm h.1)
    have e2 := ej.trans (sameV_ok hV huj hj h.2)
    obtain ⟨ii', w', rfl, hsa, -, hv⟩ := tval_sel hwf
    rw [e1.srt, hsm] at hsa
    simp only [Srt.array.injEq] at hsa
    obtain ⟨rfl, rfl⟩ := hsa
    refine ⟨he.srt, fun I => ?_⟩
    rw [he I, hv I, e1 I, e2 I]
  · simp at h

/-- `idxDec`: its answer is whether k and j are equal. -/
theorem idxDec_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {k j : Nat} {tk tj : Term}
    (hk : S.term? k = some tk) (hj : S.term? j = some tj) {b : Bool} (h : idxDec S V k j = some b) :
    ∀ I, (val I tk = val I tj ↔ b = true) := by
  unfold idxDec at h
  split at h
  next hs =>
    cases h
    have e := sameV_ok hV hk hj hs
    exact fun I => by simp [e I]
  · obtain ⟨tx, ty, hx, hy, -, hv⟩ := linDecideV_sound hS hV h
    rw [hk] at hx; cases hx; rw [hj] at hy; cases hy; exact hv

theorem tval_ptrEq {ints : List Int} {s : Srt} {tx ty : Term}
    (hwf : (Term.node (.ptr .eq ints) s [tx, ty]).wf = true) :
    ∀ I : Interp, (Arg.bool (val I (.node (.ptr .eq ints) s [tx, ty])) = true ↔ val I tx = val I ty) := by
  simp only [Term.wf, Bool.and_eq_true, List.map] at hwf
  have hok := hwf.1
  simp only [opOk, ptrOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨-, ⟨rfl, -⟩, hm⟩ := hok
  generalize hX : tx.srt = X at hm
  generalize hY : ty.srt = Y at hm
  cases X <;> cases Y <;> simp at hm
  subst hm
  intro I
  rw [bv_val_eq hX hY, val_node_eq]
  have e : Sem.evalOp I.atom I.fn (.ptr .eq ints) .bool ([tx, ty].map (val I)) =
      decide (Arg.bv tx.srt.width (val I tx) = Arg.bv tx.srt.width (val I ty)) := rfl
  have hw : tx.srt.width = _ := congrArg Srt.width hX
  rw [e, hw]
  simp only [Arg.bool, Arg.as, Srt.width]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem tval_isEq {o : Op} {s : Srt} {tx ty : Term} (ho : isEqOp o = true) (hwf : (Term.node o s [tx, ty]).wf = true) :
    ∀ I : Interp, (Arg.bool (val I (.node o s [tx, ty])) = true ↔ val I tx = val I ty) := by
  unfold isEqOp at ho
  split at ho
  · exact (tval_eq hwf).2
  · exact tval_ptrEq hwf
  · simp at ho

/-- A reading of node n: n's term equals the operator over terms of the
arguments read, and that term is well-sorted. -/
def Reads (S : Store) (tn : Term) (r : Option (Op × Srt × List Nat)) : Prop :=
  ∀ o s ks, r = some (o, s, ks) → ∃ ts, All2 (KR S) ks ts ∧ EqT tn (.node o s ts) ∧ (Term.node o s ts).wf = true

theorem lookSelf_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {n : Nat} {tn : Term}
    (hn : S.term? n = some tn) : Reads S tn (lookSelf S V n) := by
  intro o s ks h
  simp only [lookSelf, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, ho, hs, hk⟩ := h
  rw [term?_of he] at hn; cases hn
  have hk2 := kids_ok hS hV false he
  have hwf := (hS _ e he).1
  generalize e.term = t at ho hs hk2 hwf
  rcases t with ⟨o', s', ts⟩
  simp only [Term.op, Term.srt, Term.args] at ho hs hk2
  subst ho hs
  rw [hk] at hk2
  exact ⟨ts, hk2, EqT.refl _, hwf⟩

theorem eqShape_ok {S : Store} {V : View} (hV : ViewOk S V) {k j : Nat} {tc tk tj : Term}
    {r : Option (Op × Srt × List Nat)} (hr : Reads S tc r)
    (hk : S.term? k = some tk) (hj : S.term? j = some tj) (h : eqShape V k j r = true) :
    ∀ I, (Arg.bool (val I tc) = true ↔ val I tk = val I tj) := by
  unfold eqShape at h
  split at h
  next o s x y =>
    obtain ⟨ts, hks, he, hwf⟩ := hr o s [x, y] rfl
    obtain ⟨tx, ty, rfl, ⟨ux, hux, ex⟩, ⟨uy, huy, ey⟩⟩ := all2_two hks
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨ho, h⟩ := h
    have hv := tval_isEq ho hwf
    intro I
    rw [he I, hv I]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ex I, sameV_ok hV hux hk h1 I, ey I, sameV_ok hV huy hj h2 I]
    · rw [ex I, sameV_ok hV hux hj h1 I, ey I, sameV_ok hV huy hk h2 I]; exact eq_comm
  · simp at h

/-- `eqAt`: c is true exactly when k = j. -/
theorem eqAt_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {c k j : Nat} {tc tk tj : Term}
    (hc : S.term? c = some tc) (hk : S.term? k = some tk) (hj : S.term? j = some tj) (h : eqAt S V c k j = true) :
    ∀ I, (Arg.bool (val I tc) = true ↔ val I tk = val I tj) := by
  simp only [eqAt, Bool.or_eq_true] at h
  rcases h with h | h
  · exact eqShape_ok hV (fun o s ks hl => look_ok hS hV hc hl) hk hj h
  · exact eqShape_ok hV (lookSelf_ok hS hV hc) hk hj h

/-- A store's value at an index. -/
theorem store_at {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {m mm k v : Nat} {tm : Term} {s : Srt}
    (hm : S.term? m = some tm) {ii w : Nat} (hsm : tm.srt = .array ii w)
    (hl : look S V m = some (.store, s, [mm, k, v])) :
    ∃ u1 u2 u3, S.term? mm = some u1 ∧ S.term? k = some u2 ∧ S.term? v = some u3 ∧
      u1.srt = .array ii w ∧ u2.srt = .bv ii ∧ u3.srt = .bv w ∧
      ∀ I x, arrFn ii w (val I tm) x = if x = Arg.bv ii (val I u2) then Arg.bv w (val I u3) else arrFn ii w (val I u1) x := by
  obtain ⟨ts, hks, he, hwf⟩ := look_ok hS hV hm hl
  obtain ⟨t1, t2, t3, rfl, ⟨u1, hu1, e1⟩, ⟨u2, hu2, e2⟩, ⟨u3, hu3, e3⟩⟩ := all2_three hks
  obtain ⟨ii', w', rfl, hs1, hs2, hs3, hv⟩ := tval_store hwf
  have hs := he.srt
  rw [hsm] at hs
  simp only [Term.srt, Srt.array.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨u1, u2, u3, hu1, hu2, hu3, srt_of_eqT e1 hs1, srt_of_eqT e2 hs2, srt_of_eqT e3 hs3, fun I x => ?_⟩
  rw [he I, hv I, e1 I, e2 I, e3 I]

/-- `rowWalk`: b's value is m's at j. -/
theorem rowWalk_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {b j : Nat} {tb tj : Term}
    (hb : S.term? b = some tb) (hj : S.term? j = some tj) {ii w : Nat} (hsj : tj.srt = .bv ii) :
    ∀ (f m : Nat) (tm : Term), S.term? m = some tm → tm.srt = .array ii w → rowWalk S V b j f m = true →
      ∀ I, Arg.bv w (val I tb) = arrFn ii w (val I tm) (Arg.bv ii (val I tj)) := by
  intro f
  induction f with
  | zero => intro m tm _ _ h; simp [rowWalk] at h
  | succ f ih =>
    intro m tm hm hsm h
    simp only [rowWalk, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (selAt_ok hS hV hb hm hj hsm h).2
    split at h
    next s mm k v hl =>
      obtain ⟨u1, u2, u3, hu1, hu2, hu3, hs1, hs2, hs3, hmv⟩ := store_at hS hV hm hsm hl
      have hkj : ∀ I, (val I u2 = val I tj ↔ Arg.bv ii (val I tj) = Arg.bv ii (val I u2)) := fun I => by
        rw [bv_val_eq hs2 hsj]; exact eq_comm
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · unfold storeIte at h
        split at h
        next s' c t e c0 x1 x2 hl' =>
          obtain ⟨ts', hks', hks0, he', hwf'⟩ := look2_ok hS hV hb hl'
          obtain ⟨tc, tt, te, rfl, ⟨uc, huc, ec⟩, ⟨ut, hut, et⟩, ⟨ue, hue, ee⟩⟩ := all2_three hks'
          obtain ⟨tc', y1, y2, h0, ⟨u0, hu0, e0⟩, -, -⟩ := all2_three hks0
          simp only [List.cons.injEq] at h0
          obtain ⟨rfl, -⟩ := h0
          obtain ⟨-, -, -, hiv⟩ := tval_ite hwf'
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨⟨hc, htv⟩, hsel⟩ := h
          have hcv : ∀ I, (Arg.bool (val I tc) = true ↔ val I u2 = val I tj) := by
            rcases hc with hc | hc
            · intro I; rw [ec I]; exact eqAt_ok hS hV huc hu2 hj hc I
            · intro I; rw [e0 I]; exact eqAt_ok hS hV hu0 hu2 hj hc I
          have htv' := sameV_ok hV hut hu3 htv
          have hsel' := (selAt_ok hS hV hue hu1 hj hs1 hsel).2
          intro I
          rw [hmv I, he' I, hiv I, et I, ee I, htv' I]
          by_cases hb' : Arg.bool (val I tc) = true
          · rw [if_pos hb', if_pos ((hkj I).mp ((hcv I).mp hb'))]
          · rw [if_neg hb', if_neg (fun h => hb' ((hcv I).mpr ((hkj I).mpr h))), hsel' I]
        · simp at h
      · split at h
        next htrue =>
          have hk := idxDec_ok hS hV hu2 hj htrue
          have hbv := sameV_ok hV hb hu3 h
          intro I
          rw [hmv I, if_pos ((hkj I).mp ((hk I).mpr rfl)), hbv I]
        next hfalse =>
          have hk := idxDec_ok hS hV hu2 hj hfalse
          have hw := ih mm u1 hu1 hs1 h
          intro I
          rw [hmv I, if_neg (fun e => by simpa using (hk I).mp ((hkj I).mpr e)), hw I]
        · simp at h
    next s v hl =>
      obtain ⟨ts, hks, he, hwf⟩ := look_ok hS hV hm hl
      obtain ⟨t1, rfl, ⟨u1, hu1, e1⟩⟩ := all2_one hks
      obtain ⟨ii', w', rfl, -, hv⟩ := tval_const hwf
      have hs := he.srt
      rw [hsm] at hs
      simp only [Term.srt, Srt.array.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hbv := sameV_ok hV hb hu1 h
      intro I
      rw [he I, hv I, e1 I, hbv I]
    next s c x y hl =>
      obtain ⟨ts, hks, he, hwf⟩ := look_ok hS hV hm hl
      obtain ⟨t1, t2, t3, rfl, ⟨u1, hu1, e1⟩, ⟨u2, hu2, e2⟩, ⟨u3, hu3, e3⟩⟩ := all2_three hks
      obtain ⟨-, hs2, hs3, hiv⟩ := tval_ite hwf
      have hs : s = .array ii w := by have := he.srt; rw [hsm] at this; exact this.symm
      subst hs
      unfold selIte at h
      split at h
      next s' c' t e hl' =>
        obtain ⟨ts', hks', he', hwf'⟩ := look_ok hS hV hb hl'
        obtain ⟨tc, tt, te, rfl, ⟨uc, huc, ec⟩, ⟨ut, hut, et⟩, ⟨ue, hue, ee⟩⟩ := all2_three hks'
        obtain ⟨-, -, -, hiv'⟩ := tval_ite hwf'
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hcc, ht⟩, hee⟩ := h
        have hc' := sameV_ok hV huc hu1 hcc
        have ht' := (selAt_ok hS hV hut hu2 hj (srt_of_eqT e2 hs2) ht).2
        have he2 := (selAt_ok hS hV hue hu3 hj (srt_of_eqT e3 hs3) hee).2
        intro I
        rw [he I, hiv I, he' I, hiv' I, ec I, hc' I, e1 I, et I, ee I, e2 I, e3 I]
        by_cases hb' : Arg.bool (val I u1) = true
        · rw [if_pos hb', if_pos hb', ht' I]
        · rw [if_neg hb', if_neg hb', he2 I]
      · simp at h
    · simp at h

/-- `sqWalk`: m and c agree at every index but j. -/
theorem sqWalk_ok {S : Store} {V : View} (hS : StoreOk S) (hV : ViewOk S V) {j : Nat} {tj : Term}
    (hj : S.term? j = some tj) {ii w : Nat} (hsj : tj.srt = .bv ii) :
    ∀ (f m c : Nat) (tm tc : Term), S.term? m = some tm → S.term? c = some tc → tm.srt = .array ii w →
      tc.srt = .array ii w → sqWalk S V j f m c = true →
      ∀ I x, x ≠ Arg.bv ii (val I tj) → arrFn ii w (val I tm) x = arrFn ii w (val I tc) x := by
  intro f
  induction f with
  | zero => intro m c tm tc _ _ _ _ h; simp [sqWalk] at h
  | succ f ih =>
    intro m c tm tc hm hc hsm hsc h
    simp only [sqWalk] at h
    split at h
    next s mm k u hl =>
      obtain ⟨u1, u2, u3, hu1, hu2, hu3, hs1, hs2, hs3, hmv⟩ := store_at hS hV hm hsm hl
      have hkj : ∀ I, (val I u2 = val I tj ↔ Arg.bv ii (val I u2) = Arg.bv ii (val I tj)) := fun I => by
        rw [bv_val_eq hs2 hsj]
      split at h
      next htrue =>
        have hk := idxDec_ok hS hV hu2 hj htrue
        have hcm := sameV_ok hV hc hu1 h
        intro I x hx
        rw [hmv I, if_neg (by rw [(hkj I).mp ((hk I).mpr rfl)]; exact hx), hcm I]
      next =>
        split at h
        next s' c' k' u' hl' =>
          obtain ⟨v1, v2, v3, hv1, hv2, hv3, hs1', -, -, hcv⟩ := store_at hS hV hc hsc hl'
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hkk, huu⟩, hr⟩ := h
          have ek := sameV_ok hV hv2 hu2 hkk
          have eu := sameV_ok hV hv3 hu3 huu
          have hw := ih mm c' u1 v1 hu1 hv1 hs1 hs1' hr
          intro I x hx
          rw [hmv I, hcv I, ek I, eu I]
          split
          · rfl
          · exact hw I x hx
        · simp at h
    · simp at h

theorem arrProc_sound : ClassSound arrProc := by
  intro x hS _ hV _ hab h
  obtain ⟨ea, eb, ha, hb, hsab⟩ := hab
  have hta := term?_of ha
  have htb := term?_of hb
  refine ⟨ea.term, eb.term, hta, htb, ?_⟩
  unfold arrProc at h
  split at h
  next s m j hl =>
    obtain ⟨ts, hks, he, hwf⟩ := look_ok hS hV hta hl
    obtain ⟨t1, t2, rfl, ⟨u1, hu1, e1⟩, ⟨u2, hu2, e2⟩⟩ := all2_two hks
    obtain ⟨ii, w, rfl, hs1, hs2, hv⟩ := tval_sel hwf
    have hsa : ea.term.srt = .bv w := he.srt
    have hsb : eb.term.srt = .bv w := hsab ▸ hsa
    have hw := rowWalk_ok hS hV htb hu2 (srt_of_eqT e2 hs2) _ _ _ hu1 (srt_of_eqT e1 hs1) h
    intro I
    rw [bv_val_eq hsa hsb, he I, hv I, e1 I, e2 I, hw I]
  next s n j w hl =>
    obtain ⟨ts, hks, he, hwf⟩ := look_ok hS hV hta hl
    obtain ⟨t1, t2, t3, rfl, -⟩ := all2_three hks
    obtain ⟨ii, w', rfl, -⟩ := tval_store hwf
    have hsa : ea.term.srt = .array ii w' := he.srt
    have hsb : eb.term.srt = .array ii w' := hsab ▸ hsa
    obtain ⟨u1, u2, u3, hu1, hu2, hu3, hs1, hs2, -, hav⟩ := store_at hS hV hta hsa hl
    split at h
    next s' c j' w'' hl' =>
      obtain ⟨v1, v2, v3, hv1, hv2, hv3, hs1', -, -, hbv⟩ := store_at hS hV htb hsb hl'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hjj, hww⟩, hsq⟩ := h
      have ej := sameV_ok hV hv2 hu2 hjj
      have ew := sameV_ok hV hv3 hu3 hww
      have hq := sqWalk_ok hS hV hu2 hs2 _ _ _ _ _ hu1 hv1 hs1 hs1' hsq
      intro I
      apply arr_val_eq hsa hsb
      intro y
      rw [hav I, hbv I, ej I, ew I]
      split
      · rfl
      · next hy => exact hq I y hy
    · simp at h
  · simp at h

end ArenaReplay.V
