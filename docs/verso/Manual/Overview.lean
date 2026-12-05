-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual.Fixture

open Verso.Genre Manual
open SeaArena.Manual

#doc (Manual) "Why certify a rewriter" =>
%%%
tag := "overview"
%%%

# Rewriting is easy to get wrong

Bit-vector rewrite rules look obvious and are full of corner cases. Three
rules that are false at 8 bits:

* {term}`x + 1 > x` is not always true: for {term}`x = 255` the sum wraps to `0`.
* {term}`x / x` is not always `1`: SMT-LIB defines {term}`x / 0` as all ones, so
  {term}`0 / 0 = 255`.
* {term}`(x << 1) >> 1` is not `x`: the top bit is lost.

Each rule is right on almost every input, so tests rarely hit the input
that breaks it. A rewriter has hundreds of such rules, each with side
conditions on widths, signs and overflow.

A DAG-aware rewriter adds a second risk. It rewrites a shared term once,
in place, and every term that contains it changes too. That is what makes
it fast on large queries, where the same subterm occurs thousands of
times. It also means that a rewrite done in one context is visible in all
the others, and a bug in the bookkeeping is as dangerous as a wrong rule.

When a rewriter is wrong, the solver answers a different question. A query
that is unsatisfiable may come back satisfiable, or the other way round.
In verification a model is usually a bug, so the second case hides one.

# Certificates make the rewriter untrusted

The arena rewriter writes a log while it works. Each line is a small step
that a checker can verify without knowing the rewriter: _define node 8 as
{term}`5 + y`_, _node 7 equals node 10, by the class `subst`_, _node 7 is no
longer used_. The rewriter's own rule names are labels for humans; the
checker ignores them and checks each equality by its _certificate class_,
a decision procedure for one kind of step.

If the checker accepts the log, the output query is equivalent to the
input query. This holds whatever the rewriter's code does: the claim rests
on the checker alone. A wrong rule produces a step that the checker
rejects.

# The same idea for SAT: DRUP and LRAT

SAT solvers solved the same problem years ago. A solver that answers
_unsatisfiable_ can write a proof: the clauses it learned, in order. In
the DRUP format, the checker must rediscover why each clause follows, by
unit propagation over all the clauses so far. That search makes a DRUP
checker slow and complicated. LRAT adds hints to each clause: the clauses
that propagation uses, in order. An LRAT checker only follows the hints.
It is small enough to verify formally, and Lean's standard library ships
one with a soundness proof.

The arena's log is closer to LRAT than it looks. The arena logs every
equality it relies on, before it relies on it: each rule's claim is a
fact with its class, and each merge of two equal nodes is a line of its
own, as is each node it removes. What it does not write, moving the users of a replaced node to
its replacement, follows from the fact just logged. A checker can
therefore keep only the current structure, the definitions with each
node's current arguments, and check every line locally:

* a fact, by its class, on the current structure;
* the moves of users, by the fact that justifies them;
* a merge, by one operator and the same current arguments, up to the
  replacements logged so far;
* the claim, by following the logged replacements from each input root
  to its output root.

`sea-arena-vcheck --arena` is that checker. It needs no union-find, no
congruence closure and no search, and its soundness is a theorem in
Lean. Its invariant is that each node's definition and its current
arguments give the same value. No hash-consing is needed: an input with
duplicate nodes is fine, and merging them later is a sequence of logged
merges.

A producer that relies on equalities it never logs, for example two
identical subterms used as one without a merge, needs more: its log is
like DRUP, and a checker must rebuild a union-find with congruence
closure to re-derive what was left out. That is the general path.
`sea-arena-elab`, not trusted, does the re-derivation and writes an
_elaborated log_ in which every congruence, every chain of equalities and
every moved argument is a step of its own; `sea-arena-vcheck` checks it.
`sea-arena-vcheck --arena` points to this path (exit status 5) when a
log is outside what it checks directly.

# What a checked certificate says

The rewriter's input and output are _term files_: a node per line, and a
list of asserted roots. A certificate claims that the two files have the
same truth value under every interpretation of their variables. This is
equivalence, not only equisatisfiability: the output has exactly the
models of the input, so a model of the output is a model of the input.

`sea-arena-vcheck` prints `verdict: checked` when a theorem guarantees this
claim with no hypothesis. The theorem is about the same Lean function
that the executable runs; there is no separate model of the checker.

# The pipeline

![The pipeline. The arena rewriter (sea-mlir, untrusted) turns q.terms into q.in.terms, q.out.terms and the certificate log q.log. sea-arena-vcheck --arena (verified) checks q.log line by line and concludes q.in.terms equals q.out.terms, verdict checked. The general path, for a log that relies on an equality it does not state (exit 5): sea-arena-elab (untrusted) makes q.elab from the log, and sea-arena-vcheck (verified) checks it. sea-arena-solve (verified) reads q.out.terms and answers sat, with the model checked against the semantics, or unsat, with the LRAT proof checked.](pipeline.svg)

The two halves compose. If the rewrite is checked and the output is
unsatisfiable, the input is unsatisfiable (a theorem, `unsat_of_claim`,
in the chapter on the back end).

A Lean tactic, `sea_bv_decide`, would join the halves inside a proof: it
would turn a bit-vector goal into a term file, run the arena and the back
end, and close the goal by one theorem. The tactic is planned and does not
exist yet; the tools in this manual are command-line programs.
