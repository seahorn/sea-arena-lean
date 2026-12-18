-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual.Overview
import Manual.Walk
import Manual.Formats
import Manual.Certification
import Manual.Solve
import Manual.Layers
import Manual.Reference

open Verso.Genre Manual

#doc (Manual) "sea-arena-lean: certified checking of SMT rewrites" =>
%%%
shortTitle := "sea-arena-lean"
%%%

![The sea-arena-lean logo: a seahorse in an arena](logo.svg)

Before a bit-vector query reaches an SMT solver, a rewriter usually
simplifies it. It folds constants, normalizes sums, substitutes defined
variables and pushes equations into `ite`s. One wrong rule changes the
answer, and the solver has no way to notice.

sea-arena-lean takes the rewriter out of the trusted base. The rewriter
writes a certificate while it works. sea-arena-lean checks the certificate
with a checker whose soundness is a theorem in Lean, and reports whether
the rewritten query is equivalent to the original one, up to the atoms the
rewrite hides. A wrong rule then yields a rejected certificate, not a
wrong answer.

The rewriter is the arena rewriter of
[sea-mlir](https://github.com/seahorn/sea-mlir), a DAG-aware term rewriter
for bit-vector queries, written in C++ and not trusted; it will be in a
later sea-mlir release. sea-mlir's simplifier, the term rewriter of its
verifier, writes the same certificates for queries with pointers and
arrays. sea-arena-lean has three tools for the certificates and one for
the queries themselves:

* `sea-arena-vcheck`, the verified checker, reads the rewriter's log and
  checks each line against the current structure (`--arena`), deciding
  each fact with a procedure that has a soundness theorem, and falling
  back to a SAT solver, whose answer it checks, for anything else;
* `sea-arena-elab`, an untrusted elaborator, is the general path for logs
  that rely on equalities they do not state: it re-derives them by
  congruence closure and writes an _elaborated log_, which
  `sea-arena-vcheck` checks;
* `sea-arena-solve`, a certified back end, decides a query with Lean's
  verified bit-blaster and LRAT checker, and checks satisfying assignments
  against the semantics.

Together they certify that a query is unsatisfiable when its rewrite is:
the rewrite is checked, the rewritten query is decided, and a theorem
composes the two.

The manual starts with the reasons for all this, then follows one small
rewrite through every tool. The middle chapters describe the file formats
and what exactly is proved. Then come the back end, the layers of arrays
and pointers with the certified chain from a query with arrays to an
answer, and the command-line reference.

{include 1 Manual.Overview}

{include 1 Manual.Walk}

{include 1 Manual.Formats}

{include 1 Manual.Certification}

{include 1 Manual.Solve}

{include 1 Manual.Layers}

{include 1 Manual.Reference}
