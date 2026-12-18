# sea-arena-lean binaries

Checkers of the certificate logs of sea-mlir's term rewriters, compiled
from the Lean sources of the tag named in `MANIFEST.json`. The source,
the manual and the theorems are at
https://github.com/seahorn/sea-arena-lean.

## Contents

- `bin/`: `sea-arena-vcheck`, `sea-arena-solve`, `sea-arena-elab`,
  `sea-arena-echeck`, `sea-arena-replay`, and `cadical`, the SAT solver
  shipped with the Lean toolchain. The tools run the `cadical` next to
  them unless `SEA_ARENA_CADICAL` names another one.
- `lib/`: the toolchain's C++ runtime libraries, which `cadical` loads
  (`$ORIGIN/../lib`). The tools themselves need only glibc.
- `MANIFEST.json`: the version, the commit, the Lean toolchain, the
  `--version` text of each tool (the formats and layers it reads), the
  theorems of `just axioms` with the axioms each uses, the glibc version
  the files need, the shared libraries each file loads, and the sha256
  of every file. `SHA256SUMS` lists the same hashes for `sha256sum -c`.
- `LICENSE`, `NOTICE`, `licenses/`: the license of sea-arena-lean
  (Apache-2.0 WITH LLVM-exception), CaDiCaL's (MIT), Lean's and the
  third-party licenses of the Lean toolchain (LLVM's C++ libraries,
  GMP's LGPL-3), the GPL-3, the GCC Runtime Library Exception
  (libatomic) and libuv's (MIT, with BSD-2-Clause and ISC parts).
  NOTICE says which part is under which license.

## Requirements

Linux on x86-64 with the glibc version of `glibc_required` in
`MANIFEST.json` or newer (Ubuntu 24.04 has it). Nothing else: no Lean
toolchain, no Python.

## Use

```sh
export PATH="$PWD/bin:$PATH"
sea-arena-vcheck --version
sea-arena-vcheck --arena q.log --input q.in.terms --output q.out.terms
sea-arena-solve q.out.terms
```

`sha256sum -c SHA256SUMS` checks the extracted files. The release notes
on GitHub and `docs/Release.md` of the source say how to verify the
tarball itself.
