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

This chapter follows one tiny query through the whole pipeline: the
rewriter, the elaborator and the checker. Then it forges the rewriter's
answer and shows the checker reject it. Every file and every command
output below was produced by the tools; the manual's build reruns the
tools of this repository and checks that their outputs still match (see
"Building this manual" in the reference chapter).

The rewriter is sea-mlir's arena rewriter, run through sea-mlir's
`sea-terms` driver. It is not released yet: it will be in a later
sea-mlir release. Its runs below are real transcripts, and the term
files and logs it wrote are checked in under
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

Read it in three parts.

* Lines 2 to 9 define the input, nodes `0` to `7`.
* The rewrite proper is three {stepKind}`e` steps, each with the nodes it needs
  defined just before it:
  * fact 0: {term}`and(x = 5, x + y = 7)` (node 7) equals {term}`and(x = 5, 5 + y = 7)`
    (node 10), by the class `subst`, with the defining conjunct at index
    `0` (`adv`);
  * fact 1: {term}`5 + y` (node 8) equals {term}`y + 5` (node 11), by `ac(bvadd)`;
  * fact 2: {term}`5 + y = 7` (node 9) equals {term}`y = 2` (node 13), by `lin`.
* {stepKind}`q` claims that the input root `7` and the output root `10` are equal.

The `rule` field is the rewriter's name for the rule. The checker does not
trust it and does not need it; the `class` field says how to check the
step.

Fact 2 is subtle. When it is logged, node 9 is {term}`5 + y = 7`, but the arena
has already replaced node 8 by node 11 inside it, because of fact 1. The
log does not say so. A checker of this log must work it out: it keeps a
union-find over the facts, closes it under congruence, and re-derives each
replacement. This is the DRUP side of the analogy.

# Elaboration

`sea-arena-elab` replays the log and writes down everything the checker
would otherwise work out:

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

The {stepKind}`x` lines are gone, and three kinds of steps are new:

* {stepKind}`v` defines a _version_ of a node: node 14 is node 9 with the arguments
  `11` and `5`, that is {term}`y + 5 = 7`. `by` proves the arguments equal,
  argument by argument: fact 1 for the first, `-1` (the same node) for the
  second. The step states the fact _9 = 14_.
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

# Checking

`sea-arena-vcheck` checks the elaborated log against the two term files:

```fixture "walk/vcheck.out"
$ sea-arena-vcheck --input q.in.terms --output q.out.terms q.elab
steps: d=14 e=3 t=1 v=2
classes: ac(bvadd)=1 lin=1 subst=1
unchecked:
binding: 1 roots; input q.in.terms, output q.out.terms
claim: q.in.terms is equivalent to q.out.terms (V.check_sound_vcheckWith: every step checked, no hypothesis)
verdict: checked
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 fact=0
```

The exit status is `0`. The `claim` line says what the verdict means: the
input file is equivalent to the output file. A theorem with no hypothesis
guarantees it for every log the checker accepts (the certification
chapter states it), so `checked` needs no further trust in the classes.
The `fallback` line counts the calls to the SAT solver; the class
procedures decided every step, so there were none.

# When the rewriter is wrong

Now forge the rewriter's answer: claim {term}`y = 3` instead of {term}`y = 2`, in the
log and in the output file. The two changed lines:

```fixture "walk/bad.log" +excerpt
{"t":"d","id":12,"op":"num","sort":"bv8","val":"3","args":[]}
```

```fixture "walk/bad.out.terms" +excerpt
12 num bv8 3
```

The elaborator accepts the forged log. It replays the log's structure but
does not decide `lin` steps; that is the checker's job, and the elaborator
is not trusted anyway.

```fixture "walk/bad-elab.out"
$ sea-arena-elab --input q.in.terms --output bad.out.terms bad.log -o bad.elab
input: steps d=14 e=3 x=7 merges=0 f=0 bytes=1337
elab.all: d=14 v=2 e=3 c=0 t=1 f=0 q=1
elab.kept: d=14 v=2 e=3 c=0 t=1 f=0 q=1
elab.views: steps=3 entries=1
elab.bytes: 1257
verdict: elaborated
```

The checker rejects it, with exit status `1`:

```fixture "walk/bad-vcheck.out"
$ sea-arena-vcheck --input q.in.terms --output bad.out.terms bad.elab
error: [e.class] line 19: e 3: class lin and the fallback reject the step
verdict: rejected
fallback: sat-calls=3 unsat=0 limit-hit=0 max-conflicts=0 time=0.023 by-class: ac=0 lin=3 slice=0 bool=0 subst=0 cmp=0 eval=0 fact=0
```

Line 19 of `bad.elab` is the `lin` step. The `lin` procedure rejects it.
Then the fallback encodes the step as a bit-vector formula and asks a SAT
solver three times, with three encodings, to refute it. None of the calls
refutes it (`unsat=0`), so the step is rejected. The step is indeed false:
at {term}`y = 2`, {term}`5 + y = 7` holds and {term}`y = 3` does not. Without the fallback,
the answer comes from the class alone:

```fixture "walk/bad-vcheck-nofb.out"
$ sea-arena-vcheck --no-fallback --input q.in.terms --output bad.out.terms bad.elab
error: [e.class] line 19: e 3: class lin rejects the step
verdict: rejected
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 fact=0
```

A rewriter could also be honest in its log and wrong in its output file.
The binding catches that: here the honest elaborated log is checked
against the forged output file.

```fixture "walk/bad-bind.out"
$ sea-arena-vcheck --input q.in.terms --output bad.out.terms q.elab
error: [q.bind-out] line 22 q: the output roots are not the output file's roots (as trees, in order)
verdict: rejected
fallback: sat-calls=0 unsat=0 limit-hit=0 max-conflicts=0 time=0.000 by-class: ac=0 lin=0 slice=0 bool=0 subst=0 cmp=0 eval=0 fact=0
```
