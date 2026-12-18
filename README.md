<p align="center">
  <img src="docs/assets/banner.svg" alt="sea-arena-lean: certified checking of term rewriting for SMT" width="640">
</p>

<p align="center">
  <b>A certified term rewriter for SMT: untrusted rewriting, verified checking.</b><br>
  Every rewrite step carries a certificate that a Lean-proved checker decides
</p>

<p align="center">
  <a href="https://seahorn.github.io/sea-arena-lean/"><img src="https://img.shields.io/badge/docs-seahorn.github.io%2Fsea--arena--lean-blue" alt="Documentation"></a>
  <a href="https://github.com/seahorn/sea-arena-lean/releases/latest"><img src="https://img.shields.io/github/v/release/seahorn/sea-arena-lean" alt="Latest release"></a>
  <a href="https://github.com/seahorn/sea-arena-lean/actions/workflows/ci.yml"><img src="https://github.com/seahorn/sea-arena-lean/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0%20WITH%20LLVM--exception-green" alt="License: Apache-2.0 WITH LLVM-exception"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-lightgrey" alt="Lean v4.35.0"></a>
</p>

---

SAT solvers have certified proofs (DRAT, LRAT). SMT preprocessing and
term rewriting usually do not: the simplifier is trusted. Here it is
not. The rewriters of [sea-mlir](https://github.com/seahorn/sea-mlir)
log each step with a certificate, and sea-arena-lean checks the log with
a checker written and proved in Lean 4. A wrong rewrite gives a rejected
log, not a wrong answer.

In short:

- `sea-arena-vcheck` accepts a log only when the rewritten query and the
  original agree under every interpretation, up to the atoms the rewrite
  hides (the claims below). Its theorem is about the Lean function the
  executable runs and has no hypothesis.
- `sea-arena-solve` decides the rewritten query and checks its own
  answer: `unsat` by an LRAT proof that Lean's verified checker accepts,
  `sat` by evaluating every node under the model (`uninterpreted-sat`
  when the model relies on foreign functions or values, such as
  `select` and `store` without the array axioms).
- Together they certify that the original query is unsatisfiable when
  the rewritten one is: a lemma (`V.unsat_of_claimUpTo2`) composes the two results, with the
  rewriters, the elaborator and the SAT solver outside the trusted base.
  The tools are separate programs, so the composition is applied by
  hand.

## 🌊 What a certified rewrite looks like

`and(x = 5, x + y = 7)` over 8-bit vectors becomes `and(x = 5, y = 2)`:

```
fact 0  and(x = 5, x + y = 7) ≡ and(x = 5, 5 + y = 7)  by subst    x = 5 is the conjunct at index 0
fact 1  5 + y ≡ y + 5                                  by ac(bvadd) same multiset of summands
fact 2  (y + 5 = 7) ≡ (y = 2)                          by lin       7 - 5 = 2 (mod 2^8)
claim   and(x = 5, x + y = 7) ≡ and(x = 5, y = 2)      by facts 0, 1, 2
```

A forged `y = 3` fails fact 2: `lin` rejects it, and so does the SAT
fallback. The real files are JSON lines (`docs/Format.md`) and the
manual shows them in full.

## 🐚 How the tools fit

```mermaid
flowchart TD
  q(["q.terms"]) --> rw["rewriter (sea-mlir)"]
  rw --> log(["q.log: the certificate"])
  rw --> files(["q.in.terms, q.out.terms"])
  log --> vd["sea-arena-vcheck --arena<br/>direct path"]
  files --> vd
  log --> el["sea-arena-elab<br/>elaborator"]
  vd -. "exit 5 or layers" .-> el
  files --> el
  el --> elab(["q.elab"])
  elab --> vg["sea-arena-vcheck<br/>general path"]
  files --> vg
  vd --> ok["verdict: checked<br/>the claim and its theorem"]
  vg --> ok
  classDef untrusted fill:#ffffff,stroke:#6b7480,stroke-width:2px,stroke-dasharray:6 4,color:#16191e
  classDef verified fill:#12597a,stroke:#0a2f45,color:#ffffff
  classDef file fill:#f1f3f5,stroke:#8b919b,color:#16191e
  classDef result fill:#fff4e0,stroke:#d9731a,color:#16191e
  class rw,el untrusted
  class vd,vg verified
  class q,files,log,elab file
  class ok result
```

Dashed boxes are untrusted, filled boxes are verified. The rewriter
writes the input and output queries as term files and a log of its
steps. `sea-arena-vcheck --arena` (the direct path) checks the log line
by line against the current structure: each equality by a decision
procedure of its class (`ac`, `lin`, `slice`, `bool`, `subst`, `cmp`,
`eval`), with a SAT fallback whose LRAT proof is checked, and no
congruence closure. It needs the log to state every equality before
relying on it, as the arena rewriter's logs do. Other logs, and logs with
the layers `arrays` or `ptr-erasure`, take the general path: the
untrusted elaborator re-derives the missing equalities by congruence
closure and writes an elaborated log, which `sea-arena-vcheck` checks.

## 🦀 Arrays and pointers: the certified chain

```mermaid
flowchart TD
  rw["sea-mlir simplifier<br/>arrays, Ackermann"] --> f(["q.in.terms, q.log,<br/>q.out.terms<br/>layers: bv, ptr-erasure,<br/>arrays"])
  f --> el["sea-arena-elab"]
  el --> vg["sea-arena-vcheck<br/>classes, array included;<br/>pointers by definition;<br/>ack check"]
  f -- "q.in.terms, q.out.terms" --> vg
  vg --> c["∃Y. out ⇔ ∃X. in<br/>V.check_sound_vcheckWith"]
  f -- "q.out.terms<br/>(no arrays left)" --> s["sea-arena-solve<br/>bit-blast (Std);<br/>pointers by definition"]
  s -- CNF --> cad["CaDiCaL"]
  cad -- "LRAT proof or model" --> chk["LRAT check (Std)<br/>or model check"]
  chk --> u["q.out.terms unsat<br/>V.solve_unsat_sound"]
  c --> fin["q.in.terms unsat<br/>V.unsat_of_claimUpTo2"]
  u --> fin
  classDef untrusted fill:#ffffff,stroke:#6b7480,stroke-width:2px,stroke-dasharray:6 4,color:#16191e
  classDef verified fill:#12597a,stroke:#0a2f45,color:#ffffff
  classDef file fill:#f1f3f5,stroke:#8b919b,color:#16191e
  classDef result fill:#fff4e0,stroke:#d9731a,color:#16191e
  class rw,el,cad untrusted
  class vg,s,chk verified
  class f file
  class c,u,fin result
```

sea-mlir's simplifier (the term rewriter of its verifier) writes the
same log format, with two layers on top of bit-vectors. Under
`ptr-erasure` a pointer operation means its bit-vector erasure: a pointer
index is a sum, a pointer compare is an equality. The classes `lin`,
`bool` and `slice` and the SAT fallback read the pointer operators by
these definitions, so no pointer rule needs a proof of its own. Under
`arrays` the semantics has `select`, `store` and constant arrays, and
the class `array` decides read-over-write and write-over-write steps.
The last step of such a log is often Ackermann's reduction (`ack`): each
read of a base array becomes a fresh cell value, with a lemma
`i = j → v_i = v_j` for each pair of reads whose indices are not decided
distinct. `sea-arena-vcheck` checks that step (`V.ack_sound`). The
output then has no arrays, and `sea-arena-solve` decides it.

What a checked log claims depends on its steps:

| the log has | claim | theorem |
|---|---|---|
| only equalities | `Claim`: input ⇔ output under every interpretation | `V.check_sound_claim`, `V.checkD_sound_claim` |
| drops (`w`: a definition replaced by `true`) | `ClaimUpTo X`: output ⇔ ∃X. input, X the dropped atoms | `V.check_sound_upTo`, `V.checkD_sound` |
| an Ackermann step (`ack`) | `ClaimUpTo2 X Y`: ∃Y. output ⇔ ∃X. input, X also the arrays, Y the cell values | `V.check_sound` |

Each claim holds in both directions, so the input and the output are
equisatisfiable, and with nothing hidden they have the same models.
`sea-arena-vcheck` prints the hidden atoms (`hidden:`, `hidden-out:`)
and the claim. An unsatisfiable output gives an unsatisfiable input
(`V.unsat_of_claim`, `V.unsat_of_claimUpTo`, `V.unsat_of_claimUpTo2`).
A satisfiable output gives a satisfiable input by the claim, but no
model of the input is built.

## 🐢 Why the result is certified

<p align="center">
  <img src="docs/assets/trust.svg" alt="Trusted: the semantics of the term format (terms, operators, arrays, the pointer operators by their erasure), the claims Claim, ClaimUpTo and ClaimUpTo2, the reader of term files and ofFile, Lean's kernel and three axioms, Lean's compiler and runtime, the executables' plumbing, the composition of the two runs by hand (that the file sea-arena-solve decided is the checked output file). Proved in Lean: V.checkD and V.check, the classes, the checks of drops and of the Ackermann step, the SAT fallback, the binding to the term files, sea-arena-solve's encoding, LRAT check and model check. Not trusted: sea-mlir's rewriters, the elaborator, the log readers, CaDiCaL and its proof parser, the LRAT trimmer and the CNF simplification search. Tested, not proved: that the pointer meaning is sea-mlir's pointer erasure. Not covered: that q.in.terms is the query you meant to ask." width="760">
</p>

The theorems quantify over every log and every SAT oracle, so whatever
the rewriter, the elaborator or CaDiCaL produce, an accepted log proves
its claim. What is left to trust is the statement (what a term file
means and what the claims say), the reader that turns a term file into
terms, the executables' plumbing (reading files, printing the verdict and
the hidden atoms), the composition of the two runs by hand (that the
file sea-arena-solve decided is the checked output file), and Lean
itself. `just axioms` fails unless the main theorems use
only `propext`, `Classical.choice` and `Quot.sound`. The executables run
the compiled code the theorems are about, so the Lean compiler and
runtime are trusted, as for `bv_decide`. `docs/Proof.md` has the
details.

## 🐠 Quick start

Install [elan](https://github.com/leanprover/elan); it fetches the
toolchain in `lean-toolchain`, the only dependency.

```sh
lake build
B=.lake/build/bin; D=docs/verso/examples/walk
$B/sea-arena-vcheck --arena $D/q.log --input $D/q.in.terms --output $D/q.out.terms   # verdict: checked
A=docs/verso/examples/arrays   # an Ackermann step: elaborate, check, decide the output
$B/sea-arena-elab --input $A/q.in.terms --output $A/q.out.terms $A/q.log -o /tmp/q.elab
$B/sea-arena-vcheck --input $A/q.in.terms --output $A/q.out.terms /tmp/q.elab   # verdict: checked
$B/sea-arena-solve $A/q.out.terms                                               # verdict: unsat
just test
```

Linux x86-64 binaries are assets of each
[GitHub release](https://github.com/seahorn/sea-arena-lean/releases):
`sea-arena-lean-<version>-linux-x86_64.tar.gz` holds the five tools and
CaDiCaL and needs only glibc (`docs/Release.md`).

The SAT solver is CaDiCaL, found through `SEA_ARENA_CADICAL`, then next
to the executable, then in the Lean toolchain, then on `PATH`.

| tool | role |
|---|---|
| `sea-arena-vcheck` | certified checker of the arena log (`--arena`) or of an elaborated log: verified procedures per rule class, a SAT fallback behind each |
| `sea-arena-solve` | certified decision procedure for one term file (bit-vectors, pointers; no arrays) |
| `sea-arena-elab` | untrusted elaborator from an arena log to an elaborated log (the general path) |
| `sea-arena-echeck`, `sea-arena-replay` | untrusted differential references |

The arena logs, term files and elaborated logs are format version 1 or
version 2 with layers (`docs/Format.md`). The `sea-vc` of the sea-mlir
0.11.1 release writes arena logs of the layer bv (`--solver=arena
--arena-log=P`); sea-mlir's simplifier logs (`--rewrite-log`, with the
layers ptr-erasure and arrays) are not in a release yet. The logs in
`tests/` and `docs/verso/examples/` are checked in, so every check here
runs without sea-mlir; CI also checks the logs of the latest sea-mlir
release (`tests/sea-mlir`, `docs/Release.md`).

## Documentation

The [manual](https://seahorn.github.io/sea-arena-lean/) (source in
`docs/verso`) has a worked example, the formats, arrays and pointers,
the theorems and the reference. Also `docs/`: `Format.md`, `Proof.md`,
`Semantics.md`, `ElaboratedLog.md`, `Backend.md`, `Replay.md`, and
`Release.md` (the binary release and the tests against sea-mlir).

## Authors and license

Arie Gurfinkel (University of Waterloo) leads the project and designed
it. It was developed with the AI coding agent **Claude** (Claude Code, by
Anthropic), which wrote much of the code, tests, documentation and Lean
proofs under his direction; see [`AUTHORS`](AUTHORS). This work is
supported by Anthropic through the Claude Team plan for scientists.
Anthropic does not endorse this project; Claude is a trademark of
Anthropic.

Apache License v2.0 with LLVM Exceptions (SPDX
`Apache-2.0 WITH LLVM-exception`): [`LICENSE`](LICENSE). Each source file
carries an SPDX header; `REUSE.toml` covers the rest.
