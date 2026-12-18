# Releasing

A release is a tag `v<version>` whose version is the one in
`lakefile.toml`. Pushing the tag starts `.github/workflows/release.yml`,
which builds, tests, packages and publishes the Linux binaries. Nothing is
built by hand.

## Cutting a release

1. Set `version` in `lakefile.toml` (the tools print it with `--version`).
2. In `CHANGELOG.md`, rename `## Unreleased` to `## <version>` and start
   a new `## Unreleased` above it. The release notes are this section.
3. Merge to `main`, then tag the merge commit and push the tag:

   ```sh
   git tag -a v<version> -m "sea-arena-lean <version>"
   git push public v<version>
   ```

The workflow then:

- checks that the tag is `v` followed by the version of `lakefile.toml`
  and of every tool's `--version`;
- builds the tag from a clean tree on `ubuntu-24.04` with the toolchain
  of `lean-toolchain` (elan), and runs `just spdx`, `just axioms` and
  `just test`;
- packages the tarball (`scripts/package-release.py`) and runs it in a
  clean `ubuntu:24.04` container (`scripts/release-smoke.sh`);
- attests the tarball's build provenance
  (`actions/attest-build-provenance`);
- creates the GitHub release of the tag, if it does not exist, and
  uploads the tarball and its `.sha256` file (an existing asset of the
  same name is replaced);
- downloads the published assets, checks the `.sha256` file and the
  attestation, extracts the tarball outside the checkout and runs it
  again in a clean `ubuntu:24.04` container, with no Lean toolchain.

A version with a `-` (`0.3.0-rc1`) is published as a prerelease.

A trial run builds a branch without publishing anything; the tarball is
tested from the workflow's artifact:

```sh
gh workflow run release.yml --repo seahorn/sea-arena-lean --ref <branch> -f tag=v<version>
```

The tag must match the branch's `lakefile.toml`, but it need not exist.
`-f publish=true` builds the existing tag and publishes it, to redo a
failed tag run.

## What the tarball holds

`sea-arena-lean-<version>-linux-x86_64.tar.gz`, one directory of the same
name:

| path | what |
|---|---|
| `bin/sea-arena-vcheck`, `sea-arena-solve`, `sea-arena-elab`, `sea-arena-echeck`, `sea-arena-replay` | the executables `lake build` writes, unchanged |
| `bin/cadical` | CaDiCaL from the toolchain's `bin/`, unchanged. The tools look for it first in `SEA_ARENA_CADICAL`, then next to themselves (`ArenaReplay/Cadical.lean`) |
| `lib/` | the toolchain's `libc++`, `libc++abi`, `libunwind` and `libatomic`, which `cadical` loads through its RUNPATH `$ORIGIN/../lib` |
| `LICENSE`, `NOTICE`, `licenses/` | the license of sea-arena-lean; CaDiCaL's MIT license (its section of the toolchain's `LICENSES`); Lean's license and the toolchain's third-party licenses (the Lean runtime, GMP and the C++ libraries) |
| `README.md` | how to run the tools (`packaging/README.md`) |
| `MANIFEST.json` | the version, tag, commit, Lean toolchain, the `--version` text of each tool (the formats and layers it reads), the theorems of `scripts/axioms.lean` with the axioms each uses, the glibc version required, the shared libraries each file loads, and the sha256 of every file |
| `SHA256SUMS` | the same hashes, for `sha256sum -c` |

The executables load only glibc's libraries (`libc`, `libm`, `libdl`,
`libpthread`, `librt`). The toolchain links them against glibc 2.27, so
they run on Linux x86-64 with glibc 2.27 or newer: Ubuntu 18.04 and
later, and other distributions of that age. `glibc_required` in the
manifest is the highest `GLIBC_` symbol version any file of the tarball
needs. The release is built and tested on Ubuntu 24.04 only.

## Verifying a release

```sh
v=<version>
gh release download v$v --repo seahorn/sea-arena-lean --pattern "sea-arena-lean-$v-linux-x86_64.tar.gz*"
sha256sum -c sea-arena-lean-$v-linux-x86_64.tar.gz.sha256
gh attestation verify sea-arena-lean-$v-linux-x86_64.tar.gz --repo seahorn/sea-arena-lean
tar -xzf sea-arena-lean-$v-linux-x86_64.tar.gz
cd sea-arena-lean-$v-linux-x86_64 && sha256sum -c SHA256SUMS
```

The attestation says that the tarball was built by `release.yml` of this
repository, from the commit of the tag. `MANIFEST.json` names the commit.

To rebuild from the tag, check it out, build with the pinned toolchain
and compare:

```sh
git checkout v$v
lake build
just axioms > axioms.txt
python3 scripts/package-release.py --axioms axioms.txt --out dist --tag v$v
```

The tarball's file order, permissions and times are fixed (times are the
commit's), so packaging the same files gives the same tarball. Whether a
rebuild gives the same executables bit for bit has not been checked;
compare the files' hashes in `MANIFEST.json`, not only the tarball's.

## What trusting the binaries means

The theorems are about the Lean functions that the executables run (the
README's "Why the result is certified" and `docs/Proof.md`). The
binaries are those functions compiled by the Lean compiler. Using them
trusts what the source build trusts, the Lean compiler and runtime, and
in addition the build that made them: the GitHub-hosted runner, the
toolchain elan downloaded, and the workflow. The attestation and the
manifest name the commit and the toolchain, so the build can be redone
and compared. CaDiCaL stays untrusted: its answers are checked (a
refutation by the LRAT checker, a model by evaluation).

## Testing against sea-mlir

`.github/workflows/sea-mlir.yml` runs on pushes to `main`, on pull
requests and nightly. It builds the tools of the commit, downloads the
latest sea-mlir release (`sea-mlir-<version>-linux-x86_64.tar.gz`; by
hand, `-f sea-mlir-tag=v<version>` for another one), checks its `.sha256`
file, installs the runtime packages sea-mlir's `docs/Release.md` lists
(`libgmpxx4ldbl`, `libmpfr6`), and runs `scripts/sea-mlir-compat.py`:
the release's `sea-vc` writes a certificate log for each program of
`tests/sea-mlir/programs` in each mode it supports, and the new tools
check it (`tests/sea-mlir/README.md`):

- `sea-arena-vcheck --arena`, also with `--no-fallback`, must say
  `checked` for the logs of `--solver=arena --arena-log` (no step needs
  the SAT fallback);
- `sea-arena-elab`, then `sea-arena-vcheck`, must say `checked` for
  every log;
- `sea-arena-solve` on the output term file must give the program's
  answer, which `sea-vc` must give too.

A mode whose options the release's `sea-vc --help-hidden` does not list
is skipped with a printed notice; a run that checks no log fails. With
sea-mlir 0.11.1 the mode `arena` runs (8 logs) and the modes
`rewrite-log` and `rewrite-log-arrays` are skipped. `just test` checks the
logs that 0.11.1 wrote, committed in `tests/sea-mlir/logs`.

To run the job's script locally:

```sh
gh release download --repo seahorn/sea-mlir --pattern 'sea-mlir-[0-9]*-linux-x86_64.*' --dir sm
(cd sm && sha256sum -c *.sha256 && mkdir root && tar -C root --strip-components=1 -xzf *.tar.gz)
python3 scripts/sea-mlir-compat.py --sea-mlir sm/root --out build/compat
```
