#!/bin/sh
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# release-smoke: run an extracted binary tarball as a user would, with no
# Lean toolchain (docs/Release.md, "Verifying a release").
#
#   sh scripts/release-smoke.sh ROOT SRC VERSION
#
# ROOT: the extracted sea-arena-lean-<version>-linux-x86_64 directory.
# SRC: a source tree of the same tag (only its example inputs are read:
# docs/verso/examples/walk and tests/solve). VERSION: the expected version.
# POSIX sh and coreutils only, so it runs in a clean ubuntu:24.04
# container. Every check prints `ok <name>` or `FAIL <name>: <why>`; the
# exit status is 1 if one failed.
set -u
[ $# -eq 3 ] || { echo "usage: release-smoke.sh ROOT SRC VERSION" >&2; exit 2; }
ROOT=$(cd "$1" && pwd) || exit 2
SRC=$(cd "$2" && pwd) || exit 2
VERSION=$3
B=$ROOT/bin
W=$SRC/docs/verso/examples/walk
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fails=0
ok() { echo "ok $1"; }
fail() { echo "FAIL $1: $2"; fails=$((fails + 1)); }

# The environment of a user without Lean: no elan home, a system PATH.
HOME=$T/home
mkdir -p "$HOME"
PATH=/usr/local/bin:/usr/bin:/bin
unset ELAN_HOME SEA_ARENA_CADICAL ARENA_CADICAL LD_LIBRARY_PATH
export HOME PATH
if command -v lean > /dev/null 2>&1 || command -v cadical > /dev/null 2>&1; then
  fail no-toolchain "lean or cadical is on PATH ($PATH)"
else
  ok no-toolchain
fi

# The extracted files are those of the manifest.
if (cd "$ROOT" && sha256sum -c --quiet SHA256SUMS); then ok sha256sums; else fail sha256sums "sha256sum -c SHA256SUMS"; fi

# Every ELF file finds its shared libraries.
for f in "$B"/* "$ROOT"/lib/*; do
  if ldd "$f" 2>&1 | grep -q "not found"; then
    fail "ldd $(basename "$f")" "$(ldd "$f" 2>&1 | grep "not found" | tr '\n' ' ')"
  else
    ok "ldd $(basename "$f")"
  fi
done

for t in sea-arena-replay sea-arena-elab sea-arena-echeck sea-arena-vcheck sea-arena-solve; do
  v=$("$B/$t" --version 2> "$T/err")
  first=$(echo "$v" | head -1)
  if [ "$first" = "$t $VERSION (sea-arena-lean)" ] && echo "$v" | grep -q "^layers: "; then
    ok "$t --version"
  else
    fail "$t --version" "got '$first' $(cat "$T/err")"
  fi
done

# run NAME EXIT VERDICT [GREP] -- CMD...: CMD exits EXIT, prints `verdict:
# VERDICT` and, when GREP is not empty, a line matching GREP.
run() {
  name=$1 want=$2 verdict=$3 extra=$4
  shift 5
  (cd "$T" && "$@") > "$T/out" 2>&1
  code=$?
  if [ "$code" -ne "$want" ]; then
    fail "$name" "exit $code, expected $want: $(tail -3 "$T/out" | tr '\n' ' ')"
  elif ! grep -q "^verdict: $verdict\$" "$T/out"; then
    fail "$name" "no 'verdict: $verdict': $(tail -3 "$T/out" | tr '\n' ' ')"
  elif [ -n "$extra" ] && ! grep -q "$extra" "$T/out"; then
    fail "$name" "no line '$extra': $(tail -3 "$T/out" | tr '\n' ' ')"
  else
    ok "$name"
  fi
}

# The direct path, a forged certificate, the general path with the SAT
# fallback forced (CaDiCaL inside vcheck), and sea-arena-solve: sat and
# unsat (exit 10, 20), each by the CaDiCaL next to the executables.
run vcheck-direct 0 checked "" -- \
  "$B/sea-arena-vcheck" --arena "$W/q.log" --input "$W/q.in.terms" --output "$W/q.out.terms"
run vcheck-forged 1 rejected "" -- \
  "$B/sea-arena-vcheck" --arena "$W/bad.log" --input "$W/q.in.terms" --output "$W/bad.out.terms"
if "$B/sea-arena-elab" --input "$W/q.in.terms" --output "$W/q.out.terms" "$W/q.log" -o "$T/q.elab" > "$T/elab.out" 2>&1; then
  ok elab
else
  fail elab "$(tail -3 "$T/elab.out" | tr '\n' ' ')"
fi
run vcheck-fallback 0 checked "^fallback: sat-calls=[1-9]" -- \
  "$B/sea-arena-vcheck" --fast-off all --input "$W/q.in.terms" --output "$W/q.out.terms" "$T/q.elab"
run solve-sat 10 sat "^cadical: exe-dir\$" -- "$B/sea-arena-solve" "$W/q.out.terms"
run solve-unsat 20 unsat "^cadical: exe-dir\$" -- "$B/sea-arena-solve" "$SRC/tests/solve/unsat-freedef.terms"

if [ "$fails" -ne 0 ]; then
  echo "release-smoke: $fails failed"
  exit 1
fi
echo "release-smoke: all passed"
