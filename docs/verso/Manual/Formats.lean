-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual.Fixture

open Verso.Genre Manual
open SeaArena.Manual

#doc (Manual) "The formats" =>
%%%
tag := "formats"
%%%

Three formats carry a rewrite from the rewriter to the checker: the term
format for the queries, the certificate log that the rewriter writes, and
the elaborated log that the checker reads. Each has format version 1,
the bit-vector core, or version 2, which lists _layers_ on top of it
(`arrays`, `ptr-erasure`; the chapter on arrays and pointers). The
examples of this chapter are version 1, as produced by sea-mlir's arena
rewriter. This chapter
shows what a reader needs to follow the examples. The precise
specification of all three, every line, step, sort and check that the
tools accept, is [`docs/Format.md`](https://github.com/seahorn/sea-arena-lean/blob/main/docs/Format.md)
in the repository.

# The term format

A term file is plain text, one node per line, after a header line,
`sea-terms 1`, or `sea-terms 2` followed by its layers
(`sea-terms 2 bv ptr-erasure arrays`):

```fixture "walk/q.in.terms"
sea-terms 1
0 atom bv8 "x"
1 num bv8 5
2 = bool 0 1
3 atom bv8 "y"
4 bvadd bv8 0 3
5 num bv8 7
6 = bool 4 5
7 and bool 2 6
assert 7
```

A node line is `<id> <op> <sort> <parameters> <arguments>`:

* `<id>` is a natural number, defined once. Ids need not be dense or
  increasing, but a line names as arguments only ids defined above it. So
  a file is a DAG: a node used twice is written once.
* `<sort>` is always written: `bool`, `bv<w>` for a bit-vector of width
  `w`, `other`, or, with the layer `arrays`, `array<bvI,bvE>`.
* The parameters depend on the operator: the value of a `num`, the bounds
  of an `extract`, the name of an `atom`.
* `assert <id>` makes a Boolean node a root. A file means the conjunction
  of its roots.

The operators are SMT-LIB's, with SMT-LIB 2.7's meaning: division by zero
is total, shifts by the width or more give zero or the sign fill.

:::table +header
*
  * kind
  * operators
*
  * Boolean
  * `true` `false` `not` `and` `or` `xor` `=>` `iff` `ite` `=` `distinct`
*
  * arithmetic
  * `num` `bvneg` `bvadd` `bvsub` `bvmul` `bvudiv` `bvurem` `bvsdiv` `bvsrem` `bvsmod`
*
  * bitwise
  * `bvnot` `bvand` `bvor` `bvxor` `bvshl` `bvlshr` `bvashr`
*
  * structure
  * `concat` `extract` `zero_extend` `sign_extend`
*
  * comparison
  * `bvult` `bvule` `bvugt` `bvuge` `bvslt` `bvsle` `bvsgt` `bvsge`
*
  * foreign
  * `atom` (a variable) and `app` (an uninterpreted function)
*
  * arrays (layer `arrays`)
  * `select` `store` `const-array`
*
  * pointers (layer `ptr-erasure`)
  * `ptr-index` `ptr-index-nusw` `ptr-index-nuw` `offset` `ptr-diff` `ptr-eq` `overlap` `addr` `ptr-to-int` `ptr-from-int` `ptr-to-bits` `ptr-from-bits`, written as `app` nodes
:::

`and`, `or`, `xor`, `bvadd`, `bvmul`, `bvand`, `bvor` and `bvxor` take one
or more arguments. An extension has no parameter: its sort is the target
width.

Everything the format does not interpret is foreign. An `atom` is a
variable, identified by its name and sort. An `app` applies an
uninterpreted function. Without the layer `arrays`, arrays appear as
`app "select"` and `app "store"` over atoms of sort `other`, and a
checker may use only congruence on them. That is sound for arrays, since
what holds for every function holds for SMT-LIB's arrays too; it only
loses the rewrites that need the array axioms. With the layer, arrays
are interpreted: the sort `array<bvI,bvE>` is the functions from `bvI` to
`bvE`. With the layer `ptr-erasure`, an `app` of a pointer operator's
name means the operator's bit-vector erasure.

Two files are _equivalent_ when they have the same truth value under
every interpretation: every value of every atom, every function for every
`app` symbol, and every set for the sort `other`. That is the claim of a
certificate.

# The certificate log

The arena writes the log while it rewrites, one JSON object per line. The
first line is a header; the steps follow.

:::table +header
*
  * step
  * fields
  * meaning
*
  * {stepKind}`d`
  * `id op sort args`, and `val`, `text`, `hi`, `lo` as the operator needs
  * define node `id`
*
  * {stepKind}`e`
  * `id a b class rule`, and `adv`, `hints`
  * fact `id`: node `a` equals node `b`; every use of `a` now uses `b`
*
  * {stepKind}`x`
  * `id`, or `id into`
  * remove node `id`; with `into`, merge it into an equal live node
*
  * {stepKind}`f`
  * `id atom args ints class rule`, and `hints`
  * fact `id`: an atom over bit-vectors, `ne`, `diff` or `range`
*
  * {stepKind}`w`
  * `a b`, and `e var` or `defs` (a list of `[e, var]`)
  * drop definitions: `b` is `a` with each definition `e` (`var = t`) replaced by `true` at positive positions; each `var` becomes hidden
*
  * {stepKind}`ack`
  * `a b body arrays reads lemmas` (layer `arrays`)
  * Ackermann's reduction of the arrays: `b` is the body, with every read replaced by its cell, and the lemmas
*
  * {stepKind}`q`
  * `in out`
  * the claim: each input root equals its output root, up to the hidden atoms
:::

Fields that matter to a checker:

* `class` is how to check an {stepKind}`e` or {stepKind}`f` step: `cong`, `eval`, `ac(op)`,
  `lin`, `slice`, `bool`, `subst`, `cmp`, with the layer `arrays` also
  `array`, and with the layer `ptr-erasure` `ptr(c)`, checked as class
  `c`. The next chapter has one section for each, and the chapter on
  arrays and pointers covers `array` and `ptr(c)`.
* `rule` and `rid` name the rewriter's rule. They are labels; no checker
  trusts them.
* `adv` is advice for the class: for `subst`, the index of the defining
  conjunct.
* `hints` cite earlier facts that the class may use.

An {stepKind}`f` step states a fact that is not an equality. Here the rewriter
compares {term}`x + 4` with {term}`x + 8` under an `ite`:

```fixture "facts/q.terms"
sea-terms 1
; ite(c, x + 4, y) = x + 8
0 atom bool "c"
1 atom bv8 "x"
2 num bv8 4
3 bvadd bv8 1 2
4 atom bv8 "y"
5 ite bv8 0 3 4
6 num bv8 8
7 bvadd bv8 1 6
8 = bool 5 7
assert 8
```

It logs that their difference is `252` (that is, `-4` at 8 bits), then
that they differ, citing the first fact, then pushes the equation into the
`ite`, citing the second:

```fixture "facts/q.log" +excerpt
{"t":"f","id":0,"atom":"diff","args":[3,7],"ints":["252"],"rule":"cmp.cancel","rid":64,"class":"lin","bind":[3,7],"adv":[],"hints":[]}
{"t":"f","id":1,"atom":"ne","args":[3,7],"ints":[],"rule":"ne.diff","rid":65,"class":"lin","bind":[3,7],"adv":[],"hints":[0]}
{"t":"e","id":2,"a":8,"b":11,"rule":"cmp.ite-push","rid":63,"class":"bool","bind":[8],"adv":[],"hints":[1]}
```

The output is {term}`ite(c, false, x + 8 = y)`.

After `e a b` the arena moves every use of `a` to `b` and logs nothing for
it: the move follows from the fact. `sea-arena-vcheck --arena` makes the
moves itself, keeping each node's current arguments, and checks every
line against that current structure. Its rule for the log is that an
equality is logged before a step relies on it; a merge is accepted when
the two nodes have one operator and the same current arguments, up to
the replacements and merges logged so far. A log that relies on
equalities it never states, such as two identical subterms used as one
without a merge, is outside that rule (exit status 5); a checker of such
a log keeps a union-find over the facts and closes it under congruence,
as the elaborator does.

A log can also refer to its input file instead of defining it again: the
header then names the file and its SHA-256 hash, and the checker reads the
file's lines as the log's first {stepKind}`d` steps. On large queries this saves
most of the log.

# The elaborated log

The elaborated log states what the checker of the arena log had to work
out. Its header is `{"t":"arena-elab","version":1}`, or version 2 with
the layers of its arena log.

:::table +header
*
  * step
  * fields
  * checks
  * states
*
  * {stepKind}`d`
  * as in the log
  * fresh id, defined arguments, the sort rules of the operator
  * node `id`
*
  * {stepKind}`v`
  * `id of args by`
  * `id` has the operator, sort and parameters of `of`, with arguments `args`; `by[j]` proves argument `j` equal
  * node `id`, and the fact {term}`of = id`
*
  * {stepKind}`c`
  * `a b args`
  * `a` and `b` have one operator and sort; `args[j]` proves argument `j` equal
  * the fact {term}`a = b`
*
  * {stepKind}`t`
  * `a b chain`
  * the cited facts lead from `a` to `b`
  * the fact {term}`a = b`
*
  * {stepKind}`e`
  * `a b class rule`, and `adv`, `hints`, `view`
  * the class decides {term}`a = b`, reading terms through the view
  * the fact {term}`a = b`
*
  * {stepKind}`f`
  * `atom args ints class rule`, and `hints`, `view`
  * the class `lin` decides the atom
  * the atom
*
  * {stepKind}`w`
  * `a b`, and `e var` or `defs`
  * as in the arena log, on the {stepKind}`d` and {stepKind}`v` structure
  * a weak fact from `a` to `b`, hiding the defined atoms
*
  * {stepKind}`ack`
  * `a b body arrays reads lemmas`
  * as in the arena log (the chapter on arrays)
  * a weak fact from `a` to `b`, hiding the arrays and the cells
*
  * {stepKind}`q`
  * `in out by`
  * `by[i]` proves `in[i] = out[i]`, or a weak fact from `in[i]` to `out[i]`; the roots are the files' roots
  * the claim
:::

Facts have no explicit ids: each {stepKind}`v`, {stepKind}`c`, {stepKind}`t`, {stepKind}`e` and {stepKind}`f` step states
the next fact, `0`, `1`, `2` and so on. A citation is a fact id, or `-1`
for the trivial fact that a node equals itself. Every step cites only
earlier facts and names only earlier nodes, so one pass checks the log.

Compared with the arena log:

* congruence is no longer a class. Each congruence is a {stepKind}`c` step, and each
  chain of equalities a {stepKind}`t` step;
* a node whose arguments the arena replaced gets a {stepKind}`v` step, a new node
  with the current arguments and a proof that it equals the old one;
* {stepKind}`x` steps are gone. A fact is about terms; whether the arena still holds
  a node does not matter to the claim;
* a class step carries a `view`: triples `node, handle, fact`, each saying
  "read `node` as `handle`, which equals it by `fact`".

Here is a congruence. The query is {term}`y + x * 1 = y + x`, and the arena
rewrites {term}`x * 1` to `x`. The elaborator then proves {term}`y + x * 1` (node 4)
equal to {term}`y + x` (node 5) by congruence: same operator, the first
arguments are one node (`-1`), the second ones are equal by fact 0.

```fixture "classes/cong.elab" +excerpt
{"t":"d","id":3,"op":"bvmul","sort":"bv8","args":[1,2]}
{"t":"d","id":4,"op":"bvadd","sort":"bv8","args":[0,3]}
{"t":"d","id":5,"op":"bvadd","sort":"bv8","args":[0,1]}
…
{"t":"e","a":3,"b":1,"class":"ac(bvmul)","rule":"bv.ac.mul","rid":59,"adv":[0]}
…
{"t":"c","a":4,"b":5,"args":[-1,0]}
```

The view is what makes the classes simple. A class step in the arena log
reads the union-find and the current arguments; in the elaborated log it
reads only its view. {term}`read(n)` is the handle of `n` if the view lists `n`,
and `n` otherwise. The class starts at {term}`read(a)` and {term}`read(b)` and reads
the arguments of a node it opens the same way. Since each view entry is a
proved equality, the term a class reads equals the node's term, whatever
view the elaborator chose. Each class is proved sound for every proved
view.

The elaborator also trims: it keeps only the steps that {stepKind}`q` needs. A
rewrite of a node that a later rewrite made unreachable is dropped.
