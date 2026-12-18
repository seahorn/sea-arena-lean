# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# sea-arena-lean: checkers of the arena rewriter's certificate logs.

# The reference checker, for developers with a sea-mlir checkout (it comes
# with sea-mlir's arena rewriter, not yet in a sea-mlir release): $ARENA_CHECK,
# else $SEA_MLIR/utils/arena-check.py; empty when neither is set (the recipes
# that need it stop with a message; `just test` skips the differential).
checker := env_var_or_default("ARENA_CHECK", if env_var_or_default("SEA_MLIR", "") != "" { env_var("SEA_MLIR") + "/utils/arena-check.py" } else { "" })
need_checker := 'test -n "' + checker + '" || { echo "set ARENA_CHECK (the path of sea-mlir utils/arena-check.py) or SEA_MLIR (a sea-mlir checkout)" >&2; exit 2; }'
corpus := env_var_or_default("ARENA_CORPUS", "")
out := env_var_or_default("ARENA_OUT", "build/sweep")
jobs := env_var_or_default("ARENA_JOBS", "2")
exe := ".lake/build/bin/sea-arena-replay"

# List the recipes.
default:
    @just --list

# Stop unless lake is on PATH: every recipe that builds or runs the executables depends on this, so none runs stale binaries.
require-lake:
    @command -v lake > /dev/null || { echo "lake not found; add ~/.elan/bin to PATH" >&2; exit 127; }

# Build the library and the executables.
build: require-lake
    lake build

# The axioms of the certified checker's theorems: only (a subset of) propext, Classical.choice, Quot.sound.
axioms: require-lake build
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(lake env lean scripts/axioms.lean)
    echo "$out"
    if echo "$out" | grep -v -E "depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$|does not depend on any axioms$"; then echo "axioms: unexpected"; exit 1; fi

# Check the SPDX header of every code, script and test file (REUSE.toml covers the rest).
spdx:
    python3 scripts/spdx.py --check

# Add or repair missing or wrong SPDX headers.
spdx-fix:
    python3 scripts/spdx.py --fix

# Unit logs (tests/logs) against expected.txt, the elaborator and checker tests, the back end's tests, the direct path's tests (tests/direct), the layer arrays (tests/arrays), the logs of a sea-mlir release (tests/sea-mlir); the differential against arena-check.py when ARENA_CHECK or SEA_MLIR is set.
test: require-lake build axioms
    python3 scripts/run-tests.py
    python3 scripts/run-elab-tests.py
    python3 scripts/run-solve-tests.py
    python3 scripts/run-direct-tests.py
    python3 scripts/sea-mlir-compat.py --fixtures
    python3 scripts/run-array-tests.py

# Time the replay against the Python checker (M0 scope, then full classes + binding) on one log.
bench log: build
    @{{need_checker}}
    @echo "== lean"; /usr/bin/time -f "wall %e s  rss %M KB" {{exe}} "{{log}}" | grep -E "^(verdict|time|mem)"
    @echo "== lean, parse only"; {{exe}} --parse-only "{{log}}" | grep -E "^time"
    @echo "== python, M0 scope"; /usr/bin/time -f "wall %e s  rss %M KB" python3 -I scripts/py-ref.py --checker "{{checker}}" --scope m0 "{{log}}" | grep -E "^(verdict|time)"
    @b="{{log}}"; b="${b%.log}"; if [ -f "$b.in.smt2" ]; then echo "== python, --no-programs with binding"; /usr/bin/time -f "wall %e s  rss %M KB" python3 -I "{{checker}}" "{{log}}" --input "$b.in.smt2" --output "$b.out.smt2" --rules "$b.rules.json" --no-programs | grep -E "^verdict"; fi

# Replay every log of the corpus with Lean and Python (M0 scope) and compare.
sweep: build
    @{{need_checker}}
    test -n "{{corpus}}" || (echo "set ARENA_CORPUS"; exit 2)
    python3 scripts/sweep.py lean "{{corpus}}" "{{out}}/lean" -j {{jobs}}
    python3 scripts/sweep.py py-m0 "{{corpus}}" "{{out}}/py-m0" -j {{jobs}} --checker "{{checker}}"
    python3 scripts/compare.py "{{out}}/lean" "{{out}}/py-m0"

# Planted faults: mutants of corpus logs must be rejected by Lean and Python alike.
faults: build
    @{{need_checker}}
    test -n "{{corpus}}" || (echo "set ARENA_CORPUS"; exit 2)
    rm -rf "{{out}}/mut" && python3 scripts/mutate.py make "{{corpus}}" "{{out}}/mut" --per 4
    python3 scripts/sweep.py lean "{{out}}/mut" "{{out}}/mut-lean" -j {{jobs}}
    python3 scripts/sweep.py py-m0 "{{out}}/mut" "{{out}}/mut-py-m0" -j {{jobs}} --checker "{{checker}}"
    python3 scripts/sweep.py py-full "{{out}}/mut" "{{out}}/mut-py-full" -j {{jobs}} --checker "{{checker}}"
    python3 scripts/mutate.py check "{{out}}/mut" "{{out}}/mut-lean" "{{out}}/mut-py-m0" "{{out}}/mut-py-full"

# Elaborate one log (with its term files when they are next to it), check the result and run the reference classes on its views.
elab log: build
    b="{{log}}"; b="${b%.log}"; t=""; [ -f "$b.in.terms" ] && t="--input $b.in.terms --output $b.out.terms"; .lake/build/bin/sea-arena-elab $t "{{log}}" -o "{{log}}.elab" && .lake/build/bin/sea-arena-echeck ${t:---unbound} "{{log}}.elab" && r=""; head -1 "{{log}}.elab" | grep -q '"input"' && r="--input $b.in.terms"; if [ -n "{{checker}}" ]; then python3 scripts/check-view.py --checker "{{checker}}" $r "{{log}}.elab"; else echo "skip: the reference classes on the views (set ARENA_CHECK or SEA_MLIR)"; fi

# Elaborate every log of the corpus, check each, validate the views; summary against the M0 sweep (run `just sweep` first for the M0 times).
elab-sweep: build
    @{{need_checker}}
    test -n "{{corpus}}" || (echo "set ARENA_CORPUS"; exit 2)
    python3 scripts/elab-sweep.py "{{corpus}}" "{{out}}/elab" -j {{jobs}} --view --checker "{{checker}}"
    python3 scripts/elab-report.py "{{out}}/elab" --m0 "{{out}}/lean"

# Planted faults in elaborated corpus logs (2 per kind per log, on the 20 smallest-but-nontrivial logs; the corpus has the term files of every log): all must be rejected by both checkers, sea-arena-echeck and sea-arena-vcheck.
elab-faults: build
    test -n "{{corpus}}" || (echo "set ARENA_CORPUS"; exit 2)
    rm -rf "{{out}}/elab-mut" && mkdir -p "{{out}}/elab-mut"
    for f in $(ls -S "{{corpus}}"/*.log | head -120 | tail -20); do b=$(basename "$f" .log); t="--input ${f%.log}.in.terms --output ${f%.log}.out.terms"; .lake/build/bin/sea-arena-elab $t "$f" -o "{{out}}/elab-mut/$b.src" > /dev/null && python3 scripts/mutate-elab.py make "{{out}}/elab-mut/$b.src" "{{out}}/elab-mut" --per 2 $t > /dev/null; done
    rm -f "{{out}}"/elab-mut/*.src
    python3 scripts/mutate-elab.py check "{{out}}/elab-mut"
    python3 scripts/mutate-elab.py check "{{out}}/elab-mut" --exe .lake/build/bin/sea-arena-vcheck

# The certified checker (sea-arena-vcheck) on every log of a corpus against sea-arena-echeck (elaborated logs kept in OUT/vcheck).
vcheck-sweep: build
    test -n "{{corpus}}" || (echo "set ARENA_CORPUS"; exit 2)
    python3 scripts/vcheck-sweep.py "{{corpus}}" "{{out}}/vcheck" -j {{jobs}}

# Build the manual (docs/verso; needs the Verso pin, see docs/verso/README.md).
docs: require-lake
    python3 docs/verso/build.py

# Check the manual's examples against the tools and its pins.
docs-check: require-lake
    python3 docs/verso/check.py

# The direct path (sea-arena-vcheck --arena) against the elaborated path (elab + vcheck) on every log of a corpus: verdicts, times, memory (OUT/direct).
direct-sweep: build
    test -n "{{corpus}}" || (echo "set ARENA_CORPUS"; exit 2)
    python3 scripts/direct-sweep.py "{{corpus}}" "{{out}}/direct" -j {{jobs}}
