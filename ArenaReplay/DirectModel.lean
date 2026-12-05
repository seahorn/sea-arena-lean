-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
Direct checking of arena logs, the abstract model (docs/Proof.md, "Direct
checking"): a checker that keeps only the current structure, the stated
facts and the forward edges, and checks every step locally. No union-find,
no congruence closure, no hash-consing; the definitions are well-founded
(a d step's arguments are defined earlier), the current structure may be
cyclic.

The signature is abstract: operators `Op` (with their parameters and
sort) interpreted over values `Val` by `opI`. A valuation `I : Nat → Val`
is consistent with the definitions D when every defined node's value is
its operator applied to its d arguments' values; the claim holds for every
consistent valuation (in the concrete checker: the terms' values under
every interpretation).

The state: the immutable definitions `D`, the current arguments `cur`, the
facts, the forward edges (a -> b after `e a b` and after the merge
`x a into b`, in log order) and the claim. The invariant, for a consistent
valuation I: (1) every defined node's value is its operator over its
current arguments' values, (2) every fact holds, (3) every forward edge
joins two equal values, (4) the claimed pairs are equal. Each step keeps
it by a short argument (`step_ok`, `run_sound`); the oracle (a class
decision procedure) is a parameter with its contract `OSound`.

Relative completeness (`arena_complete`): the arena as a transition
system over the same state (mk without hash-consing, replace when its rule
claims an equality, merge, kill, root slots patched by any subset); every
log a run of it writes is accepted, the checker's state tracking the
arena's line by line, when the oracle accepts what the arena's rules claim
(`OComplete`) and the arena's merges rely only on equalities already in the
log (forward edges), the contract.

Nothing depends on how the arena starts: duplicates in the input are
allowed; a step that relies on two duplicates being equal needs that
equality in the log first (an `e` fact or a merge). A merge compares the
current arguments as joined by forward edges, so its order (bottom-up or
top-down) is free. Kept apart from `V/` (no dependency): this file is the
argument, `V/Direct.lean` its concrete instance.
-/
set_option autoImplicit false
namespace ArenaReplay.DirectModel

variable {Op Val : Type}

/-- The checker's state. `edges`: the forward edges in log order (a, b)
after `e a b` and after the merge `x a into b`. -/
structure St (Op : Type) where
  D : Nat → Option (Op × List Nat)
  cur : Nat → List Nat
  facts : List (Nat × Nat)
  edges : List (Nat × Nat)
  claim : Option (List (Nat × Nat))

def St.init : St Op := ⟨fun _ => none, fun _ => [], [], [], none⟩

/-- I is consistent with the definitions D. -/
def Consistent (opI : Op → List Val → Val) (D : Nat → Option (Op × List Nat)) (I : Nat → Val) : Prop :=
  ∀ n o as, D n = some (o, as) → I n = opI o (as.map I)

/-- (1) the current structure denotes the node's value. -/
def CurOk (opI : Op → List Val → Val) (st : St Op) (I : Nat → Val) : Prop :=
  ∀ n o as, st.D n = some (o, as) → I n = opI o ((st.cur n).map I)

/-- The invariant: (1) the current structure, (2) the facts, (3) the
forward edges, (4) the claim (once q is checked). -/
structure Inv (opI : Op → List Val → Val) (st : St Op) (I : Nat → Val) : Prop where
  cur : CurOk opI st I
  facts : ∀ p ∈ st.facts, I p.1 = I p.2
  edges : ∀ p ∈ st.edges, I p.1 = I p.2
  claim : ∀ ps, st.claim = some ps → ∀ p ∈ ps, I p.1 = I p.2

/-- An oracle (a class decision procedure) decides a = b on a state. -/
abbrev Oracle (Op : Type) := St Op → Nat → Nat → Bool

/-- The oracle's contract: it accepts only equalities that hold under
every consistent valuation satisfying the invariant (it may read the
definitions, the current structure, the facts and the forwards). -/
def OSound (opI : Op → List Val → Val) (orc : Oracle Op) : Prop :=
  ∀ st a b I, Consistent opI st.D I → Inv opI st I → orc st a b = true → I a = I b

/-- The nodes x forwards to: the closure of {x} under the forward edges
taken in log order (an edge a -> b adds b when a is already reached). -/
def reach (es : List (Nat × Nat)) (x : Nat) : List Nat :=
  es.foldl (fun s e => if e.1 ∈ s then e.2 :: s else s) [x]

/-- x and y are equal by the forward edges: they forward to a common
node. -/
def joined (es : List (Nat × Nat)) (x y : Nat) : Bool := (reach es x).any (· ∈ reach es y)

/-- Two argument lists are pairwise joined. -/
def allJoined (es : List (Nat × Nat)) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => joined es x y && allJoined es xs ys
  | _, _ => false

/-- Replaces every use of a by b. -/
def repl (a b : Nat) (x : Nat) : Nat := if x = a then b else x

/-- The patch: the users `us` replace their current uses of a by b. Any
subset of the users is sound. -/
def patch (st : St Op) (a b : Nat) (us : List Nat) : St Op :=
  { st with cur := fun u => if u ∈ us then (st.cur u).map (repl a b) else st.cur u }

def upd {α : Type} (f : Nat → α) (n : Nat) (v : α) : Nat → α := fun m => if m = n then v else f m

/-- A step of the log; `e` and the merge carry the users they patch (the
arena log leaves them implicit: all current users). -/
inductive Step (Op : Type) where
  | d (n : Nat) (o : Op) (args : List Nat)
  | e (a b : Nat) (us : List Nat)
  | merge (n v : Nat) (us : List Nat)
  | kill (n : Nat)
  | q (ps : List (Nat × Nat))

variable [DecidableEq Op]

/-- The merge's local check: one head (operator with parameters and
sort) and current arguments pairwise equal by the forward edges. -/
def mergeOk (st : St Op) (n v : Nat) : Bool :=
  match st.D n, st.D v with
  | some (o, _), some (o', _) => decide (o = o') && allJoined st.edges (st.cur n) (st.cur v)
  | _, _ => false

/-- The new state of each step (the checks are in `ok`). -/
def next (st : St Op) : Step Op → St Op
  | .d n o args => { st with D := upd st.D n (some (o, args)), cur := upd st.cur n args }
  | .e a b us => patch { st with facts := (a, b) :: st.facts, edges := st.edges ++ [(a, b)] } a b us
  | .merge n v us => patch { st with edges := st.edges ++ [(n, v)] } n v us
  | .kill _ => st
  | .q ps => { st with claim := some ps }

/-- The local check of each step. -/
def ok (orc : Oracle Op) (st : St Op) : Step Op → Bool
  | .d n _ args => (st.D n).isNone && args.all (fun x => (st.D x).isSome)
  | .e a b _ => orc st a b
  | .merge n v _ => mergeOk st n v
  | .kill _ => true
  | .q ps => ps.all fun p => p.2 ∈ reach st.edges p.1

def step (orc : Oracle Op) (st : St Op) (s : Step Op) : Option (St Op) :=
  if ok orc st s then some (next st s) else none

def run (orc : Oracle Op) (st : St Op) : List (Step Op) → Option (St Op)
  | [] => some st
  | s :: l => match step orc st s with
    | some st' => run orc st' l
    | none => none

/-! ## Soundness -/

def Sub (D D' : Nat → Option (Op × List Nat)) : Prop := ∀ n x, D n = some x → D' n = some x

omit [DecidableEq Op] in
theorem Sub.refl (D : Nat → Option (Op × List Nat)) : Sub D D := fun _ _ h => h
omit [DecidableEq Op] in
theorem Sub.trans {D D' D'' : Nat → Option (Op × List Nat)} (h : Sub D D') (h' : Sub D' D'') : Sub D D'' :=
  fun n x hn => h' n x (h n x hn)

omit [DecidableEq Op] in
theorem Consistent.mono {opI : Op → List Val → Val} {D D' : Nat → Option (Op × List Nat)} {I : Nat → Val}
    (h : Sub D D') (hc : Consistent opI D' I) : Consistent opI D I :=
  fun n o as hn => hc n o as (h n _ hn)

theorem reach_fold {I : Nat → Val} {x : Nat} :
    ∀ (es : List (Nat × Nat)) (s : List Nat), (∀ p ∈ es, I p.1 = I p.2) → (∀ z ∈ s, I z = I x) →
      ∀ z ∈ es.foldl (fun s e => if e.1 ∈ s then e.2 :: s else s) s, I z = I x
  | [], s, _, hs => by simpa using hs
  | e :: es, s, he, hs => by
    simp only [List.foldl_cons]
    apply reach_fold es _ (fun p hp => he p (by simp [hp]))
    split
    · next hin =>
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · rw [← he e (by simp)]; exact hs _ hin
      · exact hs z hz
    · exact hs

/-- Every node x forwards to has x's value. -/
theorem reach_eq {I : Nat → Val} {es : List (Nat × Nat)} (he : ∀ p ∈ es, I p.1 = I p.2) {x z : Nat}
    (hz : z ∈ reach es x) : I z = I x :=
  reach_fold es [x] he (by simp) z hz

theorem allJoined_eq {I : Nat → Val} {es : List (Nat × Nat)} (he : ∀ p ∈ es, I p.1 = I p.2) :
    ∀ xs ys, allJoined es xs ys = true → xs.map I = ys.map I
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [allJoined, joined, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨z, hzx, hzy⟩, h2⟩ := h
    simp only [List.map_cons, allJoined_eq he xs ys h2, List.cons.injEq, and_true]
    rw [← reach_eq he hzx, reach_eq he hzy]
  | [], _ :: _, h | _ :: _, [], h => by simp [allJoined] at h

omit [DecidableEq Op] in
/-- The patch keeps (1) when a and b are equal. -/
theorem patch_cur {opI : Op → List Val → Val} {st : St Op} {I : Nat → Val} {a b : Nat} (us : List Nat)
    (hc : CurOk opI st I) (hab : I a = I b) : CurOk opI (patch st a b us) I := by
  intro n o as hn
  rw [hc n o as hn]
  simp only [patch]
  split
  · congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp, repl]
    split
    · next h => rw [h, hab]
    · rfl
  · rfl

theorem next_sub {st : St Op} {s : Step Op} {orc : Oracle Op} (h : ok orc st s = true) : Sub st.D (next st s).D := by
  cases s with
  | d n o args =>
    simp only [ok, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    replace h := h.1
    intro m x hm
    simp only [next, upd]
    split
    · next he => subst he; rw [h] at hm; cases hm
    · exact hm
  | e => exact Sub.refl _
  | merge => exact Sub.refl _
  | kill => exact Sub.refl _
  | q => exact Sub.refl _

theorem edges_push {I : Nat → Val} {es : List (Nat × Nat)} (he : ∀ p ∈ es, I p.1 = I p.2) {a b : Nat}
    (hab : I a = I b) : ∀ p ∈ es ++ [(a, b)], I p.1 = I p.2 := by
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact he p hp
  · exact hab

/-- One step keeps the invariant. -/
theorem step_ok {opI : Op → List Val → Val} {orc : Oracle Op} (horc : OSound opI orc)
    {st : St Op} {s : Step Op} {I : Nat → Val} (h : ok orc st s = true)
    (hcons : Consistent opI (next st s).D I) (hi : Inv opI st I) : Inv opI (next st s) I := by
  have hc0 : Consistent opI st.D I := hcons.mono (next_sub h)
  cases s with
  | d n o args =>
    refine ⟨?_, hi.facts, hi.edges, hi.claim⟩
    intro m o' as hm
    by_cases he : m = n
    · subst he
      have := hcons m o' as hm
      simp only [next, upd, ite_true] at hm ⊢
      obtain ⟨rfl, rfl⟩ := hm
      exact this
    · simp only [next, upd, he, ite_false] at hm ⊢
      exact hi.cur m o' as hm
  | e a b us =>
    have hab : I a = I b := horc st a b I hc0 hi h
    refine ⟨patch_cur us hi.cur hab, ?_, edges_push hi.edges hab, hi.claim⟩
    intro p hp
    simp only [next, patch, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hab
    · exact hi.facts p hp
  | merge n v us =>
    simp only [ok, mergeOk] at h
    split at h
    · next o _ o' _ hn hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hs⟩ := h
      have hnv : I n = I v := by
        rw [hi.cur n o _ hn, hi.cur v o _ hv, allJoined_eq hi.edges _ _ hs]
      exact ⟨patch_cur us hi.cur hnv, hi.facts, edges_push hi.edges hnv, hi.claim⟩
    · simp at h
  | kill _ => exact hi
  | q ps =>
    refine ⟨hi.cur, hi.facts, hi.edges, ?_⟩
    intro ps' hps p hp
    simp only [next, Option.some.injEq] at hps
    subst hps
    simp only [ok, List.all_eq_true, decide_eq_true_eq] at h
    exact (reach_eq hi.edges (h p hp)).symm

theorem run_sub {orc : Oracle Op} :
    ∀ {st fin : St Op} {l : List (Step Op)}, run orc st l = some fin → Sub st.D fin.D
  | st, fin, [], h => by simp only [run, Option.some.injEq] at h; subst h; exact Sub.refl _
  | st, fin, s :: l, h => by
    simp only [run, step] at h
    split at h
    · next st' hs =>
      split at hs
      · next hok => simp only [Option.some.injEq] at hs; subst hs; exact (next_sub hok).trans (run_sub h)
      · simp at hs
    · simp at h

theorem run_ok {opI : Op → List Val → Val} {orc : Oracle Op} (horc : OSound opI orc) {I : Nat → Val} :
    ∀ {st fin : St Op} {l : List (Step Op)}, run orc st l = some fin → Consistent opI fin.D I →
      Inv opI st I → Inv opI fin I
  | st, fin, [], h, _, hi => by simp only [run, Option.some.injEq] at h; subst h; exact hi
  | st, fin, s :: l, h, hc, hi => by
    simp only [run, step] at h
    split at h
    · next st' hs =>
      split at hs
      · next hok =>
        simp only [Option.some.injEq] at hs; subst hs
        exact run_ok horc h hc (step_ok horc hok (hc.mono (run_sub h)) hi)
      · simp at hs
    · simp at h

omit [DecidableEq Op] in
theorem Inv.init {opI : Op → List Val → Val} (I : Nat → Val) : Inv opI (St.init : St Op) I :=
  ⟨fun _ _ _ h => by simp [St.init] at h, fun _ h => by simp [St.init] at h,
   fun _ h => by simp [St.init] at h, fun _ h => by simp [St.init] at h⟩

/-- Soundness: a log accepted from the empty state proves each claimed
pair (input root, output root) equal under every valuation consistent
with the definitions. -/
theorem run_sound {opI : Op → List Val → Val} {orc : Oracle Op} (horc : OSound opI orc)
    (l : List (Step Op)) (fin : St Op) (h : run orc St.init l = some fin) (ps : List (Nat × Nat))
    (hq : fin.claim = some ps) (I : Nat → Val) (hc : Consistent opI fin.D I) :
    ∀ p ∈ ps, I p.1 = I p.2 :=
  (run_ok horc h hc (Inv.init I)).claim ps hq

/-- The value of n's current tree, read to depth k (none: deeper). -/
def curVal (opI : Op → List Val → Val) (st : St Op) : Nat → Nat → Option Val
  | 0, _ => none
  | k + 1, n => match st.D n with
    | some (o, _) => ((st.cur n).mapM (curVal opI st k)).map (opI o)
    | none => none

omit [DecidableEq Op] in
/-- An output root's current tree has the root's value (the binding of
the output file through the current structure). -/
theorem curVal_eq {opI : Op → List Val → Val} {st : St Op} {I : Nat → Val} (hc : CurOk opI st I) :
    ∀ k n v, curVal opI st k n = some v → I n = v
  | 0, _, _, h => by simp [curVal] at h
  | k + 1, n, v, h => by
    simp only [curVal] at h
    split at h
    · next o _ hn =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨vs, hvs, rfl⟩ := h
      rw [hc n o _ hn]
      congr 1
      have : ∀ (l : List Nat) (vs : List Val), l.mapM (curVal opI st k) = some vs → l.map I = vs := by
        intro l
        induction l with
        | nil => intro vs h; simp at h; simp [h]
        | cons x l ih =>
          intro vs h
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨v1, h1, vs', h2, rfl⟩ := h
          simp [curVal_eq hc k x v1 h1, ih vs' h2]
      exact this _ _ hvs
    · simp at h

/-! ## Relative completeness

The arena as a transition system over the checker's state, extended by
its root slots. Its moves:

- `mk`: a fresh node over arguments defined earlier; no hash-consing (duplicates of
  existing nodes are allowed);
- `replace a b`: when the arena's rule claims a = b; it patches any
  subset of the uses of a and any subset of the root slots holding a;
- `merge n v`: when n and v have one head and their current arguments
  are equal by forward edges already in the log (the contract: an
  equality a step relies on is performed in the log before use; a
  duplicate is used as equal to another node only after a merge or an
  `e` step joins them);
- `kill n`;
- `roots rs`: the input roots (no line);
- `query`: the claim, the input roots against the slots.

Each move but `roots` writes one line. The theorem: from the empty state,
every log a run of the arena writes is accepted by `run`, and the
checker's state after each line is the arena's (without its slots). The
oracle assumption is explicit (`OComplete`): the oracle accepts every
equality the arena's rule claims, on the state the arena is in. -/

structure ASt (Op : Type) where
  st : St Op
  roots : List Nat
  slots : List Nat

/-- Patches the root slots flagged in `fs` that hold a to b. -/
def patchSlots : List Nat → Nat → Nat → List Bool → List Nat
  | x :: sl, a, b, f :: fs => (if f && x == a then b else x) :: patchSlots sl a b fs
  | sl, _, _, [] => sl
  | [], _, _, _ :: _ => []

/-- The arena's moves, each with the line it writes (none for `roots`).
`rule A a b`: the arena's rule claims a = b on state A. -/
inductive AMove (rule : ASt Op → Nat → Nat → Prop) : ASt Op → Option (Step Op) → ASt Op → Prop
  | mk (A : ASt Op) (n : Nat) (o : Op) (args : List Nat) (h : A.st.D n = none)
      (ha : ∀ x ∈ args, (A.st.D x).isSome) :
      AMove rule A (some (.d n o args)) { A with st := next A.st (.d n o args) }
  | replace (A : ASt Op) (a b : Nat) (us : List Nat) (ss : List Bool) (h : rule A a b) :
      AMove rule A (some (.e a b us))
        { A with st := next A.st (.e a b us), slots := patchSlots A.slots a b ss }
  | merge (A : ASt Op) (n v : Nat) (us : List Nat) (ss : List Bool) (h : mergeOk A.st n v = true) :
      AMove rule A (some (.merge n v us))
        { A with st := next A.st (.merge n v us), slots := patchSlots A.slots n v ss }
  | kill (A : ASt Op) (n : Nat) : AMove rule A (some (.kill n)) A
  | roots (A : ASt Op) (rs : List Nat) : AMove rule A none { A with roots := rs, slots := rs }
  | query (A : ASt Op) :
      AMove rule A (some (.q (A.roots.zip A.slots))) { A with st := next A.st (.q (A.roots.zip A.slots)) }

/-- A run of the arena and the log it writes. -/
inductive ARun (rule : ASt Op → Nat → Nat → Prop) : ASt Op → List (Step Op) → ASt Op → Prop
  | nil (A : ASt Op) : ARun rule A [] A
  | line {A B C : ASt Op} {s : Step Op} {l : List (Step Op)} :
      AMove rule A (some s) B → ARun rule B l C → ARun rule A (s :: l) C
  | silent {A B C : ASt Op} {l : List (Step Op)} : AMove rule A none B → ARun rule B l C → ARun rule A l C

/-- The oracle is complete for the arena's rule steps: it accepts every
equality the rule claims, read on the arena's own state. -/
def OComplete (rule : ASt Op → Nat → Nat → Prop) (orc : Oracle Op) : Prop :=
  ∀ A a b, rule A a b → orc A.st a b = true

/-- Reached nodes stay reached when edges are added at the end. -/
theorem reach_fold_mono (es : List (Nat × Nat)) :
    ∀ (s t : List Nat), (∀ z ∈ s, z ∈ t) →
      ∀ z ∈ es.foldl (fun s e => if e.1 ∈ s then e.2 :: s else s) s,
        z ∈ es.foldl (fun s e => if e.1 ∈ s then e.2 :: s else s) t := by
  induction es with
  | nil => intro s t h; simpa using h
  | cons e es ih =>
    intro s t h
    simp only [List.foldl_cons]
    apply ih
    intro z hz
    by_cases hs : e.1 ∈ s
    · have ht : e.1 ∈ t := h _ hs
      simp only [hs, ht, ite_true, List.mem_cons] at hz ⊢
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (h z hz)
    · simp only [hs, ite_false] at hz
      split
      · exact List.mem_cons_of_mem _ (h z hz)
      · exact h z hz

theorem reach_append {es : List (Nat × Nat)} {x a b : Nat} {z : Nat} (hz : z ∈ reach es x) :
    z ∈ reach (es ++ [(a, b)]) x := by
  simp only [reach, List.foldl_append, List.foldl_cons, List.foldl_nil] at hz ⊢
  split
  · exact List.mem_cons_of_mem _ hz
  · exact hz

theorem reach_edge {es : List (Nat × Nat)} {x a b : Nat} (ha : a ∈ reach es x) :
    b ∈ reach (es ++ [(a, b)]) x := by
  simp only [reach, List.foldl_append, List.foldl_cons, List.foldl_nil] at ha ⊢
  simp [ha]

theorem self_reach (es : List (Nat × Nat)) (x : Nat) : x ∈ reach es x :=
  reach_fold_mono es [x] [x] (fun _ h => h) x (by
    -- x is in the initial set and sets only grow
    have : ∀ (es : List (Nat × Nat)) (s : List Nat), x ∈ s → x ∈ es.foldl (fun s e => if e.1 ∈ s then e.2 :: s else s) s := by
      intro es
      induction es with
      | nil => intro s h; exact h
      | cons e es ih =>
        intro s h
        apply ih
        simp only []
        split
        · exact List.mem_cons_of_mem _ h
        · exact h
    exact this es [x] (by simp))

/-- The slots invariant: each slot holds a node its input root forwards
to. -/
def SlotsOk (A : ASt Op) : Prop :=
  A.roots.length = A.slots.length ∧ ∀ p ∈ A.roots.zip A.slots, p.2 ∈ reach A.st.edges p.1

theorem patchSlots_length : ∀ (sl : List Nat) (a b : Nat) (ss : List Bool),
    (patchSlots sl a b ss).length = sl.length
  | _ :: sl, a, b, _ :: ss => by simp [patchSlots, patchSlots_length sl a b ss]
  | [], _, _, [] | _ :: _, _, _, [] => rfl
  | [], _, _, _ :: _ => rfl

theorem zip_patch {es : List (Nat × Nat)} {a b : Nat} :
    ∀ (rs sl : List Nat) (ss : List Bool), (∀ q ∈ rs.zip sl, q.2 ∈ reach es q.1) →
      ∀ q ∈ rs.zip (patchSlots sl a b ss), q.2 ∈ reach (es ++ [(a, b)]) q.1
  | r :: rs, x :: sl, f :: ss, h => by
    intro q hq
    simp only [patchSlots, List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · have hx := h (r, x) (by simp)
      simp only
      split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [hc.2] at hx; exact reach_edge hx
      · exact reach_append hx
    · exact zip_patch rs sl ss (fun q hq => h q (by simp [hq])) q hq
  | rs, sl, [], h => by
    intro q hq
    simp only [patchSlots] at hq
    exact reach_append (h q hq)
  | [], _ :: _, _ :: _, _ => by simp
  | [], [], _ :: _, _ => by simp
  | _ :: _, [], _ :: _, _ => by simp [patchSlots]

omit [DecidableEq Op] in
theorem slots_edge {A : ASt Op} (h : SlotsOk A) (a b : Nat) (ss : List Bool) (es : List (Nat × Nat))
    (hes : es = A.st.edges ++ [(a, b)]) :
    A.roots.length = (patchSlots A.slots a b ss).length ∧
      ∀ p ∈ A.roots.zip (patchSlots A.slots a b ss), p.2 ∈ reach es p.1 := by
  subst hes
  exact ⟨by rw [patchSlots_length]; exact h.1, zip_patch _ _ _ h.2⟩

theorem zip_self_reach (es : List (Nat × Nat)) : ∀ (rs : List Nat), ∀ p ∈ rs.zip rs, p.2 ∈ reach es p.1
  | [] => by simp
  | r :: rs => by
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact self_reach es r
    · exact zip_self_reach es rs p hp

/-- The checker accepts each line of an arena run, and its state after
the line is the arena's. -/
theorem arena_accepted {rule : ASt Op → Nat → Nat → Prop} {orc : Oracle Op} (hc : OComplete rule orc)
    {A C : ASt Op} {l : List (Step Op)} (h : ARun rule A l C) :
    SlotsOk A → run orc A.st l = some C.st ∧ SlotsOk C := by
  induction h with
  | nil A => exact fun hs => ⟨rfl, hs⟩
  | @line A B C s l hm hr ih =>
    intro hs
    cases hm with
    | mk n o args h ha =>
      have hok : ok orc A.st (.d n o args) = true := by
        simp only [ok, h, Option.isNone_none, Bool.true_and, List.all_eq_true]
        exact ha
      simp only [run, step, hok, ite_true]
      exact ih hs
    | replace a b us ss h =>
      simp only [run, step, ok, hc A a b h, ite_true]
      exact ih (slots_edge hs a b ss _ (by simp [next, patch]))
    | merge n v us ss h =>
      simp only [run, step, ok, h, ite_true]
      exact ih (slots_edge hs n v ss _ (by simp [next, patch]))
    | kill n =>
      simp only [run, step, ok, ite_true]
      exact ih hs
    | query =>
      have hq : ok orc A.st (.q (A.roots.zip A.slots)) = true := by
        simp only [ok, List.all_eq_true, decide_eq_true_eq]
        exact hs.2
      simp only [run, step, hq, ite_true]
      exact ih hs
  | @silent A B C l hm hr ih =>
    intro hs
    cases hm with
    | roots rs => exact ih ⟨rfl, zip_self_reach _ rs⟩

/-- Relative completeness: every log a run of the arena writes from the
empty state is accepted, with the arena's final state (without slots). -/
theorem arena_complete {rule : ASt Op → Nat → Nat → Prop} {orc : Oracle Op} (hc : OComplete rule orc)
    {C : ASt Op} {l : List (Step Op)} (h : ARun rule ⟨St.init, [], []⟩ l C) : run orc St.init l = some C.st :=
  (arena_accepted hc h ⟨rfl, by simp⟩).1

end ArenaReplay.DirectModel
