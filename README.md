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
term rewriting usually do not: the simplifier is trusted. Here the
[sea-mlir](https://github.com/seahorn/sea-mlir) arena rewriter, which is
DAG-aware and untrusted, logs each step with a certificate, and
`sea-arena-vcheck --arena`, written and proved in Lean 4, checks every
line of the log against the current structure, with no congruence
closure. Its theorem `V.checkD_sound`: when it accepts, the input and
output queries are equivalent under every interpretation (up to the atoms
a drop step projects away, when the log has one). It needs the
log to state every equality before relying on it, as the rewriter's
logs do; other logs go through the elaborator, the general path
(`V.check_sound`).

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

## 🐠 Quick start

Install [elan](https://github.com/leanprover/elan); it fetches the
toolchain in `lean-toolchain`, the only dependency.

```sh
lake build
B=.lake/build/bin; D=docs/verso/examples/walk
$B/sea-arena-vcheck --arena $D/q.log --input $D/q.in.terms --output $D/q.out.terms   # verdict: checked
just test
```

The SAT solver is CaDiCaL, found through `SEA_ARENA_CADICAL`, then next
to the executable, then in the Lean toolchain, then on `PATH`.

| tool | role |
|---|---|
| `sea-arena-vcheck` | certified checker of the arena log (`--arena`) or of an elaborated log: verified procedures per rule class, a SAT fallback behind each |
| `sea-arena-solve` | certified decision procedure for one term file |
| `sea-arena-elab` | untrusted elaborator from an arena log to an elaborated log (the general path) |
| `sea-arena-echeck`, `sea-arena-replay` | untrusted differential references |

## 🐢 Trust

`just axioms` fails unless the main theorems use only `propext`,
`Classical.choice` and `Quot.sound`. The executables run the compiled
code the theorems are about, so the Lean compiler and runtime are
trusted, as for `bv_decide`; so are the term language's semantics
(`ArenaReplay/Sem`), the term-file reader and the glue. Not trusted: the
rewriter, the elaborator, the SAT solver. `docs/Proof.md` has the details.

## Documentation

The [manual](https://seahorn.github.io/sea-arena-lean/) (source in
`docs/verso`) has a worked example, the formats and the reference. Also
`docs/`: `Format.md`, `Proof.md`, `Semantics.md`, `ElaboratedLog.md`,
`Backend.md`, `Replay.md`.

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
