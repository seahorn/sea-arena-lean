-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual.Fixture

open Verso.Genre Manual
open SeaArena.Manual

#doc (Manual) "A rewrite, end to end" =>
%%%
tag := "walk"
%%%

This chapter follows one tiny query through the pipeline: the rewriter,
and the checker, which reads the rewriter's log line by line. Then it
forges the rewriter's answer and shows the checker reject it. The last
section shows the elaborator, the general path for logs that do not
state every equality they rely on. Every file and every command
output below was produced by the tools; the manual's build reruns the
tools of this repository and checks that their outputs still match (see
"Building this manual" in the reference chapter).

The rewriter is sea-mlir's arena rewriter, run through sea-mlir's
`sea-terms` driver, which sea-mlir 0.12.0 ships. The runs below were
made with a development build from before that release. They are real
transcripts, and the term files and logs it wrote are checked in under
[`docs/verso/examples`](https://github.com/seahorn/sea-arena-lean/tree/main/docs/verso/examples), so
every later step can be rerun from them with the tools of this
repository alone.

The outputs leave out the lines `time.*` and `mem.*`, which report
timings and memory and change from run to run, and the `tool.version:`
line of `sea-terms`, which names the build of the rewriter, and the
`cadical:` line, which says where the SAT solver was found.

# The query

Take two 8-bit variables `x` and `y` and the query

```
x = 5  ∧  x + y = 7
```

In the term format, each line defines one node: its id, its operator, its
sort and its arguments. `assert` names a root, a Boolean node that the
query asserts.

```fixture "walk/q.terms"
sea-terms 1
; and(x = 5, x + y = 7) over 8-bit vectors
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

The rewriter should notice that {term}`x = 5` defines `x`, put `5` in place of
`x` in the other conjunct, and solve {term}`5 + y = 7` to {term}`y = 2`.

# The rewrite

sea-mlir's `sea-terms` driver runs the arena rewriter on a term file
(a development build of sea-mlir; the files it wrote are in
[`docs/verso/examples/walk`](https://github.com/seahorn/sea-arena-lean/tree/main/docs/verso/examples/walk)).
`--rewrite=dag` picks the DAG-aware rule set, `--rewrite-root-elim` turns on
the substitution of defined variables, and `--arena-log=q` names the
certificate files.

```fixture "walk/q-sea-terms.out"
$ sea-terms q.terms --rewrite=dag --rewrite-root-elim --arena-log=q
input: q.terms format=terms roots=1
rewrite: policy=dag fired=0 nodes-before=8 nodes-after=7
rewrite.root-elim: rounds=1 fired=1 const=1 lit=0 const-term=0 atom=0 term=0 skip-occurs=0 skip-gain=0 skip-size=0 skip-eliminated=0 made=3 gain=0 phases=1 size-fired=2 nodes-size=8
arena-log: q steps=25
```

It writes three files: the input as the arena imported it
(`q.in.terms`, here the same nodes as `q.terms`), the output
(`q.out.terms`) and the log (`q.log`). The output is the expected one:

```fixture "walk/q.out.terms"
sea-terms 1
0 atom bv8 "x"
1 num bv8 5
2 = bool 0 1
3 atom bv8 "y"
12 num bv8 2
13 = bool 3 12
10 and bool 2 13
assert 10
```

The ids are the arena's own. Nodes `0` to `3` are shared with the input;
`12`, `13` and `10` are new. Sharing ids lets the log name the input's
nodes without defining them twice.

# The certificate log

The log has one JSON object per line. {stepKind}`d` defines a node, {stepKind}`e` states an
equality of two nodes, {stepKind}`x` removes a node from the arena, and {stepKind}`q`, the last
line, states the claim.

```fixture "walk/q.log"
{"t":"arena","version":1,"rules":"fnv1a64:053b2434f887041b"}
{"t":"d","id":0,"op":"atom","sort":"bv8","text":"x","args":[]}
{"t":"d","id":1,"op":"num","sort":"bv8","val":"5","args":[]}
{"t":"d","id":2,"op":"=","sort":"bool","args":[0,1]}
{"t":"d","id":3,"op":"atom","sort":"bv8","text":"y","args":[]}
{"t":"d","id":4,"op":"bvadd","sort":"bv8","args":[0,3]}
{"t":"d","id":5,"op":"num","sort":"bv8","val":"7","args":[]}
{"t":"d","id":6,"op":"=","sort":"bool","args":[4,5]}
{"t":"d","id":7,"op":"and","sort":"bool","args":[2,6]}
{"t":"d","id":8,"op":"bvadd","sort":"bv8","args":[1,3]}
{"t":"d","id":9,"op":"=","sort":"bool","args":[8,5]}
{"t":"d","id":10,"op":"and","sort":"bool","args":[2,9]}
{"t":"e","id":0,"a":7,"b":10,"rule":"root-elim.const","class":"subst","bind":[],"adv":[0],"hints":[]}
{"t":"x","id":7}
{"t":"x","id":6}
{"t":"x","id":4}
{"t":"d","id":11,"op":"bvadd","sort":"bv8","args":[3,1]}
{"t":"e","id":1,"a":8,"b":11,"rule":"add.normalize","rid":47,"class":"ac(bvadd)","bind":[8],"adv":[1],"hints":[]}
{"t":"x","id":8}
{"t":"d","id":12,"op":"num","sort":"bv8","val":"2","args":[]}
{"t":"d","id":13,"op":"=","sort":"bool","args":[3,12]}
{"t":"e","id":2,"a":9,"b":13,"rule":"bv.eq.linear","rid":33,"class":"lin","bind":[9],"adv":[],"hints":[]}
{"t":"x","id":9}
{"t":"x","id":5}
{"t":"x","id":11}
{"t":"q","in":[7],"out":[10]}
```

Each line records one thing the arena did. Here are the lines again,
each next to the arena's action and to what the checker does with it.

The arena imports the query, one node per line of the input file; node 7
is the root.

```fixture "walk/q.log" +excerpt
{"t":"d","id":7,"op":"and","sort":"bool","args":[2,6]}
```

A node's definition never changes. What changes is its _current_
arguments, which start as the defined ones.

The substitution rule fires on the root. It builds the nodes it needs,
{term}`5 + y` (node 8), {term}`5 + y = 7` (node 9) and {term}`and(x = 5, 5 + y = 7)`
(node 10), then claims that the root equals node 10:

```fixture "walk/q.log" +excerpt
{"t":"d","id":10,"op":"and","sort":"bool","args":[2,9]}
{"t":"e","id":0,"a":7,"b":10,"rule":"root-elim.const","class":"subst","bind":[],"adv":[0],"hints":[]}
```

The checker decides fact 0 by its class, `subst`: the conjunct at index
`0` (`adv`), {term}`x = 5`, defines `x`, and putting `5` for `x` in the other
conjunct gives node 10. The arena then moves every use of node 7 to
node 10. Node 7 has no users, only the root slot, so nothing moves; the
checker records a forward edge from 7 to 10.

Nodes 7, 6 and 4 lose their users, each once the one before it is gone,
and the arena removes them; the checker checks that each has no live
user.

```fixture "walk/q.log" +excerpt
{"t":"x","id":7}
{"t":"x","id":6}
{"t":"x","id":4}
```

The sum is normalized: {term}`5 + y` becomes {term}`y + 5` (node 11), by the class
`ac(bvadd)`, and node 8 is removed.

```fixture "walk/q.log" +excerpt
{"t":"d","id":11,"op":"bvadd","sort":"bv8","args":[3,1]}
{"t":"e","id":1,"a":8,"b":11,"rule":"add.normalize","rid":47,"class":"ac(bvadd)","bind":[8],"adv":[1],"hints":[]}
{"t":"x","id":8}
```

Node 9 used node 8. The arena moves that use to node 11, so node 9 now
stands for {term}`y + 5 = 7`. The log does not repeat the move; the checker
makes it itself, patching node 9's current arguments to `11, 5`, which
fact 1 justifies.

The linear rule builds {term}`2` (node 12) and {term}`y = 2` (node 13) and solves the
equation:

```fixture "walk/q.log" +excerpt
{"t":"d","id":12,"op":"num","sort":"bv8","val":"2","args":[]}
{"t":"d","id":13,"op":"=","sort":"bool","args":[3,12]}
{"t":"e","id":2,"a":9,"b":13,"rule":"bv.eq.linear","rid":33,"class":"lin","bind":[9],"adv":[],"hints":[]}
```

The `lin` class reads node 9 as it is now, {term}`y + 5 = 7`, and checks that
it equals {term}`y = 2` (node 13). Node 10 used node 9; that use moves to node
13, so node 10 now stands for {term}`and(x = 5, y = 2)`. Nodes 9, 5 and 11
are removed.

Last, the claim:

```fixture "walk/q.log" +excerpt
{"t":"q","in":[7],"out":[10]}
```

The input root 7 reaches the output root 10 through the forward edge of
fact 0. The output file's root is compared with the current structure of
node 10, {term}`and(x = 5, y = 2)`.

The checker keeps only the definitions, the current arguments, the facts
and the forward edges. Its invariant: each node's definition and its
current arguments give the same value. A patch keeps it because a fact
justifies the moved use; a class step reads the current arguments and so
sees the term the arena saw. The `rule` field is the rewriter's name for
the rule; the checker neither trusts nor needs it, and the `class` field
says how to check the step.

This log has no merge. When the arena finds two nodes with one operator
and the same current arguments, it merges one into the other with
`x n into v`. The checker accepts the merge when the two lists of current
arguments are the same nodes, or nodes joined by forward edges.

# Checking

`sea-arena-vcheck --arena` checks the log against the two term files:

```fixture "walk/arena.out"
$ sea-arena-vcheck --arena q.log --input q.in.terms --output q.out.terms
steps: d=14 e=3 x=7
classes: ac(bvadd)=1 lin=1 subst=1
unchecked:
direct: versions=2
binding: 1 roots; input q.in.terms, output q.out.terms
claim: q.in.terms is equivalent to q.out.terms (V.checkD_sound_vcheckWith: direct path, every step checked, no hypothesis)
verdict: checked
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

The exit status is `0`. The `claim` line says what the verdict means: the
input file is equivalent to the output file. A theorem with no hypothesis
guarantees it for every log the checker accepts (the certification
chapter states it), so `checked` needs no further trust in the classes.
`direct: versions=2` counts the patches, of nodes 9 and 10. The
`fallback` line counts the calls to the SAT solver; the class procedures
decided every step, so there were none.

# When the rewriter is wrong

Now forge the rewriter's answer: claim {term}`y = 3` instead of {term}`y = 2`, in the
log and in the output file. The two changed lines:

```fixture "walk/bad.log" +excerpt
{"t":"d","id":12,"op":"num","sort":"bv8","val":"3","args":[]}
```

```fixture "walk/bad.out.terms" +excerpt
12 num bv8 3
```

The checker rejects it, with exit status `1`:

```fixture "walk/bad-arena.out"
$ sea-arena-vcheck --arena bad.log --input q.in.terms --output bad.out.terms
error: [e.class] line 22: e 2: class lin and the fallback reject the step
verdict: rejected
fallback: sat-calls=3 unsat=0 limit-hit=0 max-conflicts=0 time=0.026 by-class: ac=0 lin=3 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

Line 22 is fact 2, the `lin` step. The `lin` procedure rejects it. Then
the fallback encodes the step as a bit-vector formula and asks a SAT
solver three times, with three encodings, to refute it. None of the
calls refutes it (`unsat=0`), so the step is rejected. The step is indeed
false: at {term}`y = 2`, {term}`5 + y = 7` holds and {term}`y = 3` does not.

A rewriter could also be honest in its log and wrong in its output file.
The binding catches that: here the honest log is checked against the
forged output file.

```fixture "walk/bad-bind-arena.out"
$ sea-arena-vcheck --arena q.log --input q.in.terms --output bad.out.terms
error: [q.bind-out] line 26 q: the output roots' current structure is not the output file's roots (as trees, in order)
verdict: rejected
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

`sea-arena-vcheck` prints `verdict: checked` when a theorem guarantees this
claim with no hypothesis. The theorem is about the same Lean function
that the executable runs; there is no separate model of the checker.

# The general path: elaboration

The direct check works because the arena logs every equality it relies
on before it relies on it: each fact is an {stepKind}`e` step, each moved use
follows from one, and two nodes are used as equal only after a merge. No
hash-consing is needed: the input may hold duplicate nodes, and merging
them later (a strash) is a sequence of logged merges. A producer that
relies on equalities it does not log, for example two identical
subterms used as one without a merge, writes logs the direct check
cannot follow. `sea-arena-vcheck --arena` then stops with exit status
`5`, `outside-fast-path`, and the general path takes over.

The general path is what the reference checker of sea-mlir does: it keeps
a union-find over the facts and closes it under congruence, so that it
re-derives every equality that follows from the logged ones.
`sea-arena-elab` replays the log that way and writes down every equality
the check needs, as an _elaborated log_; `sea-arena-vcheck` then checks
that log step by step.

```fixture "walk/elab.out"
$ sea-arena-elab --input q.in.terms --output q.out.terms q.log -o q.elab
input: steps d=14 e=3 x=7 merges=0 f=0 bytes=1337
elab.all: d=14 v=2 e=3 c=0 t=1 f=0 q=1
elab.kept: d=14 v=2 e=3 c=0 t=1 f=0 q=1
elab.views: steps=3 entries=1
elab.bytes: 1257
verdict: elaborated
```

```fixture "walk/q.elab"
{"t":"arena-elab","version":1}
{"t":"d","id":0,"op":"atom","sort":"bv8","text":"x","args":[]}
{"t":"d","id":1,"op":"num","sort":"bv8","val":"5","args":[]}
{"t":"d","id":2,"op":"=","sort":"bool","args":[0,1]}
{"t":"d","id":3,"op":"atom","sort":"bv8","text":"y","args":[]}
{"t":"d","id":4,"op":"bvadd","sort":"bv8","args":[0,3]}
{"t":"d","id":5,"op":"num","sort":"bv8","val":"7","args":[]}
{"t":"d","id":6,"op":"=","sort":"bool","args":[4,5]}
{"t":"d","id":7,"op":"and","sort":"bool","args":[2,6]}
{"t":"d","id":8,"op":"bvadd","sort":"bv8","args":[1,3]}
{"t":"d","id":9,"op":"=","sort":"bool","args":[8,5]}
{"t":"d","id":10,"op":"and","sort":"bool","args":[2,9]}
{"t":"e","a":7,"b":10,"class":"subst","rule":"root-elim.const","adv":[0]}
{"t":"d","id":11,"op":"bvadd","sort":"bv8","args":[3,1]}
{"t":"e","a":8,"b":11,"class":"ac(bvadd)","rule":"add.normalize","rid":47,"adv":[1]}
{"t":"d","id":12,"op":"num","sort":"bv8","val":"2","args":[]}
{"t":"d","id":13,"op":"=","sort":"bool","args":[3,12]}
{"t":"v","id":14,"of":9,"args":[11,5],"by":[1,-1]}
{"t":"e","a":9,"b":13,"class":"lin","rule":"bv.eq.linear","rid":33,"view":[9,14,2]}
{"t":"v","id":15,"of":10,"args":[2,13],"by":[-1,3]}
{"t":"t","a":7,"b":15,"chain":[0,4]}
{"t":"q","in":[7],"out":[15],"by":[5]}
```

The {stepKind}`x` lines are gone, and three kinds of steps are new. They write
out what the direct check keeps in its state:

* {stepKind}`v` defines a _version_ of a node: node 14 is node 9 with the arguments
  `11` and `5`, that is {term}`y + 5 = 7`, the patched node 9. `by` proves the
  arguments equal, argument by argument: fact 1 for the first, `-1` (the
  same node) for the second. The step states the fact _9 = 14_.
* `view` lists the nodes a class step reads differently: the `lin` step
  reads node 9 as node 14, by fact 2. So `lin` sees {term}`y + 5 = 7`, the term
  the arena saw.
* {stepKind}`t` chains facts: node 7 equals node 10 (fact 0), which equals node 15
  (fact 4), so node 7 equals node 15.

Fact ids are implicit: each {stepKind}`e`, {stepKind}`c`, {stepKind}`t`, {stepKind}`f` and {stepKind}`v` step states the
next one. Here they are:

```
fact 0  e  7 = 10   subst:      and(x=5, x+y=7) = and(x=5, 5+y=7)
fact 1  e  8 = 11   ac(bvadd):  5+y = y+5
fact 2  v  9 = 14   by fact 1:  (5+y = 7) = (y+5 = 7)
fact 3  e  9 = 13   lin:        (y+5 = 7) = (y = 2), reading 9 as 14
fact 4  v  10 = 15  by fact 3:  and(x=5, 5+y=7) = and(x=5, y=2)
fact 5  t  7 = 15   by facts 0 and 4
```

{stepKind}`q` names the output root by its term, node 15, and cites fact 5. Node 15
has the tree of the output file's root, and the checker compares the two.

```fixture "walk/vcheck.out"
$ sea-arena-vcheck --input q.in.terms --output q.out.terms q.elab
steps: d=14 e=3 t=1 v=2
classes: ac(bvadd)=1 lin=1 subst=1
unchecked:
binding: 1 roots; input q.in.terms, output q.out.terms
claim: q.in.terms is equivalent to q.out.terms (V.check_sound_vcheckWith: every step checked, no hypothesis)
verdict: checked
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

The forged log fails on this path too. The elaborator accepts it, since
it replays the log's structure and does not decide classes:

```fixture "walk/bad-elab.out"
$ sea-arena-elab --input q.in.terms --output bad.out.terms bad.log -o bad.elab
input: steps d=14 e=3 x=7 merges=0 f=0 bytes=1337
elab.all: d=14 v=2 e=3 c=0 t=1 f=0 q=1
elab.kept: d=14 v=2 e=3 c=0 t=1 f=0 q=1
elab.views: steps=3 entries=1
elab.bytes: 1257
verdict: elaborated
```

and `sea-arena-vcheck` rejects the elaborated `lin` step; without the
fallback, the class alone rejects it:

```fixture "walk/bad-vcheck.out"
$ sea-arena-vcheck --input q.in.terms --output bad.out.terms bad.elab
error: [e.class] line 19: e 3: class lin and the fallback reject the step
verdict: rejected
fallback: sat-calls=3 unsat=0 limit-hit=0 max-conflicts=0 time=0.023 by-class: ac=0 lin=3 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

```fixture "walk/bad-vcheck-nofb.out"
$ sea-arena-vcheck --no-fallback --input q.in.terms --output bad.out.terms bad.elab
error: [e.class] line 19: e 3: class lin rejects the step
verdict: rejected
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```

The binding of an elaborated log catches the forged output file as well:

```fixture "walk/bad-bind.out"
$ sea-arena-vcheck --input q.in.terms --output bad.out.terms q.elab
error: [q.bind-out] line 22 q: the output roots are not the output file's roots (as trees, in order)
verdict: rejected
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 array=0 fact=0
```
