# The untrusted tools: replay, elaborator, checker of elaborated logs

`sea-arena-replay` (milestone M0) is a compiled Lean replay of the arena
rewriter's log. It reproduces the verdicts of the Python reference
checker, sea-mlir's `arena-check.py`, on the parts it checks.
`sea-arena-elab` (M1) writes an elaborated log that a checker can check
without a union-find (docs/ElaboratedLog.md), and `sea-arena-echeck`
checks elaborated logs in the shape of the certified checker. None of
the three is part of the trusted base of `sea-arena-vcheck`; they are
references for differential testing and the producer of its input.

The log format, the checker's state and its steps are specified in
docs/Format.md, section 2.

The Python reference checker, `arena-check.py`, is part of sea-mlir's
arena rewriter (github.com/seahorn/sea-mlir); sea-mlir 0.12.0 installs
it as `sea-arena-check`. This document names its functions where
a Lean tool follows one; the differential tests against it are for
developers with a sea-mlir checkout (this document, "Tests against the Python reference").

## sea-arena-replay

```sh
sea-arena-replay [--allow-unchecked LABEL]... [--parse-only] [--input IN.terms --output OUT.terms] LOG
```

Options: `--allow-unchecked LABEL` (as in arena-check.py: an e step whose
label has no class is trusted and counted), `--parse-only` (read the log,
check nothing; to time the reader), `--input IN.terms --output OUT.terms`
(the claim's term files: read and checked as arena-check.py's terms
binding does, `terms.format` and the d checks of their lines; their trees
fix the sort of the log's foreign nodes and atoms of sort `?`, `d.sort`
when they cannot; a log that refers to its input file by hash gets the
file's nodes as its first d steps, `log.input-hash` when the hash differs
or the file is missing). The roots are not bound to the files.

Output, `key: value` lines:

```
steps: d=<n> e=<n> x=<n> merges=<n> patches=<n> f=<n>
rule.<class>: <n>          e (and fact.lin f) steps per class, as arena-check.py
unchecked.m0: <class>=<n>  steps of classes M0 counts but does not check
unchecked: <n> [label=<n>] steps trusted by --allow-unchecked
programs: ... unchecked=<n> steps with a rule id (programs are not replayed)
premises: none | ...
qroots: in=<ids> out=<ids>  the class of each q root, as its minimum node id
classes: <n> digest=<hex>  the final partition: FNV-1a 64 over (id, min id of its class)
claim: ...
verdict: partial | rejected
error: [<kind>] line <n> <step>: <what differed>   (rejected; kinds as arena-check.py)
time.read / time.check: <s>   mem.peak-kb: <KB>
```

The verdict is never `ok`: the replay does not bind the log to the input
and output queries and does not check every class. Exit status 0
partial, 1 rejected, 2 usage error.

### What it checks

Checked, as arena-check.py with `--no-programs`:

- d: fresh id, known operator and arity, live arguments, sorts fit the
  operator, numerals mod 2^w; congruence on the d
  structure.
- e: live sides, fresh fact id, hints are earlier facts, equal known sorts,
  the rule class (resolved as arena-check.py does), union, cycle check,
  patch.
- x: kill of an unused node (`x.used`), merge into a live node of the same
  class (`x.merge`), patch, unlink.
- f: fresh fact id, hints, live arguments of one bit-vector width, the class
  (`lin`, else `f.rule-unknown`).
- q: shapes, live output roots, each input root in its output root's class,
  premises listed; nothing after q; a log without q.
- Classes `cong` and `eval`.

Recognised and counted, not checked (`unchecked.m0`): the classes `ac`,
`lin`, `slice`, `bool` of e steps and `lin` of f steps. Not done: rule
program replay.

### Agreement with arena-check.py

`scripts/py-ref.py` imports arena-check.py and replays a log without the
binding. At `--scope m0` it replaces the ac / lin / slice / bool checks by
counters, so it checks exactly what the replay checks; at `--scope full`
it runs every class. Both print the same agreement keys as the Lean
replay: the verdict, the error kind and line, the step counts, the
per-class counts, the q roots' classes and a digest of the final
partition of all nodes (the partition is canonical, so the digest does
not depend on the union order). `scripts/run-tests.py` compares them on
the unit logs, `just sweep` on a corpus, and `just faults` checks that
planted faults are rejected by both with the same kind and line.

### Data structures

As in the arena rewriter, ids are indices:

- Node columns, indexed by node id: operator (`ByteArray`), sort, two
  parameter words, argument begin and arity in the edge pool, the line of
  the d step, the line of the kill. Leaves and names are interned: atom
  text, foreign operator names and numeral values (`Nat`, mod 2^w, so wide
  numerals work) get small ids, so a signature is a fixed number of words
  plus the argument classes.
- The edge pool, one slot per argument of a d step: the d argument
  (immutable), the current argument, the user, and the next and previous
  slot in the current argument's use list (intrusive, doubly linked). A
  patch (after `e a b`, or `x n into v`) walks a's list, retargets each slot
  to b and splices the list into b's in O(1); a kill unlinks the node's
  slots.
- The union-find (`UF`): parent, size, the class constant and known sort,
  and per class a circular singly linked use list of the nodes with an
  argument in the class. Union by size; the smaller class's use list is
  walked and spliced into the larger's in O(1). `find` is a read (no
  compression), paths are at most log2 n long; the endpoints of a union
  are compressed.
- The congruence signature table (`Sig`): open addressing with linear
  probing over node ids and stored 32-bit hashes, backward-shift deletion.
  A key is not stored: the signature (operator, parameters, the sort of
  atoms and numerals, the classes of the d arguments) is recomputed from
  the node, which is valid because an entry is erased before any of its
  argument classes changes (the use lists name exactly those entries).
- The cycle check of an e step (does b reach a through the current
  structure) is a depth-first walk with an explicit stack and an epoch
  mark per node (no clearing).
- `eval` uses an explicit stack and a memo that persists across steps, as
  arena-check.py does.

No recursion is deeper than a constant: loops are tail-recursive
functions or `while` loops over explicit stacks. A reader yields `Step`s
through a fold (`JsonLog.fold`); the checker sees only `Step`. The
term-format reader (`Terms.read`) yields the d steps of a term file the
same way.

### Limits and known deviations

- Node and fact ids index arrays; an id more than 2 * (ids so far) + 4M
  beyond the defined ones is rejected with `limit.id` (Python would accept
  it). Widths of 2^31 or more give `limit.width`.
- A sort string with leading zeros (`bv08`) is `log.format`, as in
  arena-check.py.
- A quoted name of a term file that is not UTF-8 is `limit.name` (Lean
  strings are UTF-8; arena-check.py reads any bytes). The writer escapes
  only bytes outside ASCII, which come from such names.
- Lines are split at `\n` only (Python's text mode also splits at `\r`).
- Error messages follow arena-check.py's wording but are not byte-equal;
  the kind and the line are.
- The signature of a foreign node includes its sort and `other` is a
  known sort, as in arena-check.py. Unlike it, a node of sort `?` has no
  width (`f.sort`; arena-check.py reads its class's sort): only in a log
  without term files, since the terms binding leaves no `?`.
  tests/logs/py-skip.txt lists the unit logs on which the reference
  differs.

## sea-arena-elab

`sea-arena-elab --input IN.terms --output OUT.terms LOG -o OUT` replays
the log with the replay's checks (it rejects what the replay rejects, same
kind and line; the term files fix the sorts of the log's `?` nodes) and a
proof-producing union-find, and writes the elaborated log, trimmed to
what q needs (`--no-trim`: all of it). The format and its design are in
docs/ElaboratedLog.md. In short: congruences are `c` steps, transitivity
chains `t` steps, a node whose arguments the arena patched is re-defined
by a `v` step (a definition and its equality to the original node in one
line), a class step carries a `view` (node, handle, fact triples) through
which the class reads its terms by node identity, and `q` cites one fact
per root, with the output roots as terms. Fact ids are implicit (one per
e / c / t / f / v step).

The output: the input's step counts and bytes, `elab.all` (untrimmed) and
`elab.kept` step counts by kind, `elab.views` (class steps, view
entries), `elab.bytes`, times, peak memory; `error: [elab.unsupported]`
(exit 3) for a log the replay accepts but the format cannot express: a
node of sort `?` (a log without its term files), a step without a class
(`--allow-unchecked`), an `ac` class of an operator that is not AC. A log that refers to its
input term file elaborates to one that refers to it too
(docs/Format.md, section 3, "The input").

## sea-arena-echeck

`sea-arena-echeck --input IN.terms --output OUT.terms OUT` checks an
elaborated log in the shape of the certified checker: an id -> term map
(d and v steps, and the input file's lines when the log refers to it), a
fact table, local checks (known sorts and the d sort rules, one sort per
equality, c heads and argument facts, t chains, v as d plus c, view
entries, q's facts, the closed list of classes), the eval class over the
view with well-founded reading, no union-find, no congruence closure, no
current structure. ac, lin, slice and bool steps are counted
(`unchecked:`, and the `claim:` line names them). It binds q to the term
files: q's input roots are the input file's roots and its output roots
the output file's, in order and as trees (by reference: the input roots
are the file's root nodes, by id, as the format says);
docs/Format.md, "The claim and the binding". The files are required (`--unbound
OUT`: the steps alone, `claim: none`, verdict `unbound`, exit code 3, so
a run without a claim is not taken for a bound one; `partial` exits 0, a
rejection 1, a usage error or unreadable file 2). Verdict `partial`;
rejections `el.node`, `el.fact`, `el.cite`, `el.refl`, `el.cong`,
`el.trans`, `el.view`, `el.sort`, `el.class`, `el.cycle`, `e.eval`,
`q.shape`, `q.bind-in`, `q.bind-out`, `log.input-hash`, `terms.format`
(an `app` with no argument: a constant is an atom), plus the replay's
d-step kinds.

`scripts/check-view.py` runs arena-check.py's classes on the views of an
elaborated log, with `find` replaced by the view and class constants by
literals: the check that the view is the information the classes need.

## Layout

| file | content |
|---|---|
| `ArenaReplay/Json.lean` | JSON scanner over a byte buffer: known keys into fixed slots, integer arrays unboxed |
| `ArenaReplay/JsonLog.lean` | the JSON-lines reader: field checks of `read_json_log`, a fold of steps |
| `ArenaReplay/Step.lean` | `Step`, `Rej`: the format-independent interface of readers |
| `ArenaReplay/Ops.lean` | operator and sort codes, arities, shapes |
| `ArenaReplay/Eval.lean` | the arithmetic of the `eval` class |
| `ArenaReplay/State.lean` | node columns, edge pool, union-find, signature table, patches, cycle walk |
| `ArenaReplay/Check.lean` | the d / e / x / f / q steps, `cong`, `eval`, the q claim, the partition digest; the sort fixing of the terms binding (`fixSort`) |
| `ArenaReplay/Terms.lean`, `Trees.lean` | the term-format reader (arena-check.py `read_terms`), loading of the term files, the files' trees |
| `ArenaReplay/Sha256.lean` | SHA-256 of the input file (`input-hash`) |
| `ArenaReplay/Version.lean` | the release and format versions (`--version`) |
| `Main.lean` | the `sea-arena-replay` command |
| `ArenaReplay/Elab.lean` | the elaborator: explanations from the proof forest, versions, class views, trimming |
| `ArenaReplay/ElabWrite.lean` | the writer of elaborated logs (ids after trimming) |
| `ArenaReplay/ECheck.lean` | the checker of elaborated logs: term map, local checks, eval over a view |
| `ElabMain.lean`, `ECheckMain.lean` | the `sea-arena-elab` and `sea-arena-echeck` commands |
| `ArenaReplay/Sem/*.lean`, docs/Semantics.md | the term language, its meaning, the claim, the conversion of a term file (trusted definitions) |
| `ArenaReplay/V/*.lean`, `VCheckMain.lean`, docs/Proof.md | the certified checker: `V.check`, its theorem `V.check_sound`, the classes, the fallback; `sea-arena-vcheck` |
| `ArenaReplay/V/Solve.lean`, `SolveMain.lean`, docs/Backend.md | the certified back end `sea-arena-solve` |
| `scripts/vcheck-sweep.py`, `scripts/axioms.lean` | corpus runs of sea-arena-vcheck against sea-arena-echeck; the axioms check |
| `scripts/check-view.py` | arena-check.py's classes run on the views of an elaborated log |
| `scripts/elab-sweep.py`, `elab-report.py` | corpus elaboration and its summary |
| `scripts/mutate-elab.py` | planted faults in elaborated logs |
| `scripts/run-tests.py`, `run-elab-tests.py`, `run-solve-tests.py`, `run-array-tests.py` | the unit tests: tests/logs, tests/elab, tests/solve, tests/arrays |
| `scripts/py-ref.py` | the Python checker without binding, at M0 scope or full, with the same agreement keys |
| `scripts/sweep.py`, `compare.py` | corpus runs (Lean, Python) and their comparison |
| `scripts/mutate.py` | planted faults: wrong merge, use after kill, wrong eval fold, wrong q root, cycle |
| `scripts/gen-eval.py`, `eval-elab.py`, `mk-fb-tests.py` | generators of test logs |
| `scripts/fb-measure.py` | the fallback's cost on a corpus (a measurement, outside the theorems) |
| `scripts/spdx.py` | the SPDX header check (`just spdx`) |

## Lean performance notes

- A wide state structure updated inside a hot loop: each
  `{ s with f := ... }` rebuilds the constructor: the cell is reused, but
  all fields are moved and the exclusivity check runs per update. Hot
  loops take the arrays they update out of the state
  (`let a := s.a; let s := { s with a := #[] }`) and run as
  tail-recursive functions over locals; the union-find and the signature
  table are their own structures.
- `{ s with f := g s.f }` is in place (no copy), so the take-out idiom is
  needed only for speed, not to avoid copies.
- Loops written with `while` / `for` in a monad (`Except`, `Id` with early
  return) allocate per iteration; byte-level loops (line end, key match,
  digit runs, integer arrays) are pure tail-recursive functions instead,
  which compile to C loops.
- `Array.contains` on the argument classes of an `and` with thousands of
  arguments is quadratic; the replay sorts instead.
- `Array UInt32` stores 8 bytes per cell (boxed scalars); a column type
  over `ByteArray` with 4-byte accessors would halve the replay's memory.
  Not done. `UInt64` in an `Array` is boxed (an allocation per cell);
  parameters use two `UInt32` columns.
- An `if` that updates a mutable variable inside the union loop
  (`if s.proofs then links := links.push ..`) made the compiler pass the
  loop state through a closure that kept the union-find and the
  signature table shared: every union copied them, an order of magnitude
  slower. An unconditional push fixed it. The same happens for a
  structure whose fields are projected while it is alive
  (`{ p with f := p.f.push x }` on a nested structure): destructure it
  first.

## Tests against the Python reference

`just test` needs only the Lean toolchain, Python 3 and `just`. For
developers with a sea-mlir checkout, the tests can also compare every
unit log with sea-mlir's Python reference checker, `arena-check.py`,
which comes with the arena rewriter. sea-mlir 0.12.0 installs it as
`sea-arena-check`; the tests load the source file,
`utils/arena-check.py`. Set `ARENA_CHECK` to that file, or `SEA_MLIR` to the checkout:

```sh
SEA_MLIR=path/to/sea-mlir just test
python3 scripts/run-tests.py --py path/to/arena-check.py   # one script
```

Without either variable the tests print a `skip:` line for the
differential and run the rest; CI runs them so.

## Corpus runs

The `sweep`, `faults`, `elab-sweep`, `elab-faults` and `vcheck-sweep`
recipes run the tools over a directory of logs named by `ARENA_CORPUS`
(`ARENA_JOBS` parallel jobs, default 2; output under `ARENA_OUT`,
default `build/sweep`). A corpus is a directory of `NAME.log` files, each
with `NAME.in.terms` and `NAME.out.terms` next to it, as sea-mlir's arena
rewriter writes them, one rewrite per query; a log may refer to its input
file by hash (docs/Format.md, "The input by reference"). The `corpus/`
directory is ignored by git, for a local corpus. The recipes that compare
against the Python reference are for developers with a sea-mlir checkout;
they stop with a message when neither `ARENA_CHECK` nor `SEA_MLIR` is set.

## Milestones

The documents name development milestones M0 to M5: M0 the replay, M1
the elaborator, M2 the certified checker, M3 its verified classes, M4
the binding of the claim to the term files, M5 the fallback.
