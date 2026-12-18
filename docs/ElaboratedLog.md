# Elaborated logs

The elaborator (`sea-arena-elab`, milestone M1) turns an arena log
(docs/Format.md, section 2) into an elaborated log
that a checker can check without a union-find, a congruence closure or a
current structure. This is the LRAT move: the arena's log is
DRUP-like (the checker re-derives every equality by congruence closure and
every patch from the facts), the elaborated log states them. The certified
checker (M2, `sea-arena-vcheck`, docs/Proof.md) checks elaborated logs;
`sea-arena-echeck` is its shape without proofs.

The elaborator is not trusted: whatever it writes is checked. It replays
the log with M0's checks (so it rejects exactly what M0 rejects, with the
same kind and line) and a proof-producing union-find, then trims the
result to what the q claim needs.

The elaborator takes the claim's term files (docs/Format.md, section
1): `sea-arena-elab --input IN.terms --output OUT.terms LOG -o OUT`.
They fix the sort of every foreign node and atom the log leaves unknown
(`?`), as docs/Format.md, "Sorts fixed by the term files", says
(`St.fixSort`: a tree of the files has the files' sort; another foreign
node the one result sort its symbol has in the files; otherwise
`d.sort`). A log that refers to its input file by hash needs them. Without
term files the elaborator refuses a log with a node of sort `?`
(`elab.unsupported`): an elaborated log has no unknown sort.

## Format

The elaborated log is specified in docs/Format.md, section 3: its
lines, steps, sorts, classes, views and the claim. This section gives
the reasons for its choices.

### The output roots

The elaborator writes the input roots of the log's q (d nodes of the
input). `out[i]` is the output root as a term: its d / v structure is
the arena's current structure of the output root, so the binding
compares the output file with d / v structure, not with a current
structure.

### The input roots by reference

Why ids: the file's lines are the log's first d steps, so the file's
root is a node of the checker's store, defined by exactly the file's
line (a d step cannot redefine an id), and its term is the file's tree
by construction. Naming it is the whole binding: one comparison of ids
per root, no tree interning of the input on the trusted path, and M2's
proof is the loading of the file. Trees would also accept another node
of the log with the same tree, which is sound but gives the elaborator
nothing (it writes the log's q roots, which are the file's roots in all
389 corpus logs) and puts the input's trees on the trusted path. This is
the rule of the format (docs/Format.md, "The input by reference": q.in
is the file's root ids, in order, not compared by tree), not a deviation
of this checker; trees are compared for an inline input
(tests/elab/bad-bind-byref-copy).

sea-arena-echeck interns the trees as the replay does (`Terms.addTrees`,
the M0 reader's `TKey`: operator code, name, sort, numeral value mod
2^w, extract bounds, argument tree ids); a log node whose tree is not one
of the files' is no file root.

### Sorts

A d step with sort `?` is `d.sort` in an elaborated log, and every
equality relates two nodes of one sort. So a fact can never relate
`255 : bv8` to `255 : bv16`, and no step can lift such a fact through an
operator whose head does not name its sort.

### The input

A log that refers to its input term file elaborates to a log that
refers to the same file. The claim is about the file the checker reads:
the hash binds the log to the file it was written for (a wrong file is
rejected early), it is not what makes a checked claim true.

Why by reference: on the development corpus, trimming keeps every input
node (the input roots are the whole input file), and their d steps are
about a third of the bytes of the elaborated logs; the binding reads the
input file anyway, and in the term format it is much smaller.

### Classes

Congruence is not a class of the elaborated log (it is c and t steps),
and there is no unchecked label. The elaborator refuses
(`elab.unsupported`) a log whose step has no class (`--allow-unchecked`)
or an `ac` class of another operator.

### Termination

A class reads terms through its step's view (below). Reading must be
well-founded: reading a node m opens `read` of m's arguments, and the
nodes opened from a step's sides must not lead back to a node being read
(a view entry `x -> bvand(x, x)` would make x's term infinite). The
checker rejects such a view with `el.cycle` when the reading meets a node
that it is still reading (sea-arena-echeck reads terms for eval only; the
other classes, once checked, read the same way). The certified checker can state the same rule
as a measure: the reading carries fuel, the number of defined nodes, and
fails when it runs out; an acyclic reading over N nodes has paths of fewer
than N edges, so fuel rejects no acyclic reading. The fuel reading keeps
the same memo across steps (a memoized node is not read again) and reads
only the chosen branch of an ite; without these two the fuel version would
reject logs that sea-arena-echeck accepts. The rule as coded: no node that
is not yet memoized is met again while it is being read. The view's soundness
argument (the term read through a view equals the node's term) holds for
well-founded reading only. eval's values are memoized across steps; a
memoized node is not read again, which is sound because its value was
read well-founded under a proved view. sea-arena-vcheck (M5) passes an
eval step that its evaluator rejects (a cycle, atoms, foreign nodes) to
the fallback, whose formula needs no well-founded reading: its third try
reads the nodes' own arguments and states the view's entries as
equalities (docs/Proof.md, "The fallback").

### What disappeared

- The union-find and the congruence closure: every equality a step uses is
  a cited fact; congruences are c steps, transitivity is t steps.
- Patches: a node whose arguments the arena patched is re-defined by a v
  step whose arguments are its current arguments; the v step states the
  equality, by the facts that justified the patches.
- Merges (`x n into v`): the merge's equality is an explanation in the
  union-find (usually a congruence), and it appears where a patch or the
  claim uses it: as a c step, or inside a t chain.
- Kills: no liveness. A fact is about terms; whether the arena still holds
  a node does not matter to the claim.
- `x`, `bind`, and the step ids of the input's facts (renumbered).

## Explanations

The elaborator's union-find keeps a proof forest (Nieuwenhuis and Oliveras,
"Proof-producing congruence closure", RTA 2005): each union of a and b
links the node a to the node b (not their roots) with its reason, after
rerooting the tree of the smaller class at a. A reason is an e fact or the
congruence of two nodes (the pair the signature table found). The path
between two nodes of one class is unique and never changes afterwards, so
`explain(a, b)` (the facts on the path through the lowest common
ancestor) is valid at any later time and cites only facts stated before
both nodes were joined. A congruence edge becomes a c step whose argument
facts are explanations of the argument pairs, emitted first (an explicit
stack: congruences nest as deep as terms). Explanations are memoized per
pair; a path of one edge is cited directly; a longer one is a t step.

## Class steps

An e step of a class (ac, lin, slice, bool, subst, cmp, eval) and an f step of
lin are not expanded: the certified checker will run each class as a
verified decision procedure. What a class reads
in the arena log is the closed union-find and the current structure. In the
elaborated log it reads terms through the step's view.

The view and the reading through it are specified in docs/Format.md,
"Views" (reading must be well-founded, above, "Termination"). The view
stands for both the union-find (leaves of one class read as one node,
class constants read as literals) and the current structure (a patched
node reads as its version). Soundness is local and class-independent: the
term read through the view equals the term of the node, because each entry
is a proved equality. A class's soundness theorem is over terms read
through an arbitrary proved view.

The elaborator builds a step's view from what the class can read
(Elab.lean, `walk*`): ac(op) flattens op nodes and reads the other nodes as
items, lin reads through bvadd, bvsub, bvneg, bvnot and bvmul by constants (and
the cone `zero_low` reads for a refuted equation), slice through concat,
extract and the extensions (and a Boolean side that is an equation, as a
structure over its two sides), bool through the interpreted Boolean operators
within depth 6 (and an order whose two arguments are one class or have one
constant, as a structure over its arguments, read as leaves) plus the ite
trees `ite_push` walks, subst a and b, the
defining conjunct (marked first, so that b_k, a leaf of its class, reads
as its handle), the sides of its hypothesis, and the conjunct pairs as
eqh walks them (a pair of one class or the hypothesis pair: two leaves;
a pair of one head: both read as structures, their arguments walked),
cmp not / and / or and the comparisons as structures, a comparison's
numeral as a literal, its other argument as the class reads it (an
extract as a structure, a bvadd of a node and one numeral as a structure,
the base a leaf), eval the d structure. Then:

- a node whose class has a constant reads as the class's literal node
  (except an ac(op) node of op, which is flattened, and the equation sides
  of a lin step);
- a node whose structure the class reads reads as its current structure: a
  v step if the arena patched one of its arguments (eval reads the d
  structure, so its nodes stay); a bool order whose two arguments are two
  nodes of one class reads as a v step over its first argument twice, so
  that both read as one node even when one of them is also read as a
  structure;
- a node the class only compares reads as the handle of the first such
  node of its class in the walk, so that leaves equal by the log are one
  node; a literal comes first. A literal compared by subst reads as
  itself even when a node of its class, such as `and(false, c)` after
  `and(false, c) = false`, is compared before it and also read as a
  structure: its key stays the class's constant.

Only entries whose handle is not the node itself are listed. The view is
the minimal explicit form that leaves the class decision procedures
unchanged: the classes of sea-mlir's Python reference checker run on it
unchanged, with `find` replaced by `read` and the constants by literals
(`scripts/check-view.py`, for developers with a sea-mlir checkout; it
runs on every corpus log). The view's cost is small, because most nodes a class reads are their own
handles.

What a class sees in the view and the reference does not: the reference
`bool` class (`ite_push`'s `is_eq`) looks an equation node up in the
signature table; the view has no table, so the elaborator would have to
list the equation node as the handle of the leaf. No corpus step needs it.

## Trimming

After the replay, the elaborator marks the steps q needs, backwards from
q: the cited facts of a needed step, the steps defining the nodes it names
(its sides, view nodes and handles, roots), and the d / v steps of the
arguments of a needed node. Every reference points backwards, so one
backward sweep marks everything. Unmarked steps are dropped, and fact ids
are assigned after trimming.

## Sizes

On the development corpus an elaborated log is somewhat larger than the
arena log it comes from when it defines its input, and the by-reference
form saves the input's d steps. Trimming keeps almost everything: the
DAG-aware rewriter commits only steps whose results it keeps, so the log
is close to its own core already; what goes are rewrites of nodes that a
later rewrite made unreachable. The v steps (one per patched node a
class or the output reads) replace the x steps and the derived patches;
the t and c steps replace the closure.
