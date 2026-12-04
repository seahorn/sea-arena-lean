#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Build the sea-arena-lean manual: check the pins and the examples, build, render.

Usage (from any directory):
  python3 docs/verso/build.py              build with the pinned Verso (fetched once)
  python3 docs/verso/build.py --local DIR  build against a built Verso checkout DIR
  python3 docs/verso/build.py --remote     drop a local override, back to the pinned Verso

Steps:
  1. the toolchain of this package is the repository's, and lake-manifest.json
     pins the reviewed Verso revision;
  2. `lake build` at the repository root: the executables the examples run;
  3. examples/run.py --check: every example output equals a fresh run;
  4. `lake build manual`: elaborates every chapter (the fixtures, the Lean
     blocks and the declarations rendered from the library); a warning from
     the manual's own files fails the build;
  5. `lake exe manual --output _out`: the site, `_out/html-single`.

--local DIR writes .lake/package-overrides.json (not committed), which makes
Lake use DIR and the dependencies in DIR/.lake/packages instead of the git
revisions of lake-manifest.json: no network access and no second build of
Verso. DIR must be at the pinned revision, with its dependencies at the
manifest's revisions. The override stays until --remote.
"""
import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

doc = Path(__file__).resolve().parent
root = doc.parents[1]
VERSO_REV = '304b8561790c50222551c937ce02928df0d5b445'  # tag v4.35.0
OVERRIDES = doc / '.lake' / 'package-overrides.json'

# Warnings in the manual's own sources fail the build. The library's
# linter warnings, replayed by Lake, do not concern the manual.
OWN = re.compile(r'^warning: (Manual|Main)[./]')


def fail(msg):
    sys.exit(f'build.py: {msg}')


def git_head(path):
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=path, text=True).strip()


def check_pins():
    if (doc / 'lean-toolchain').read_text() != (root / 'lean-toolchain').read_text():
        fail('docs/verso/lean-toolchain differs from the toolchain of sea-arena-lean')
    manifest = json.loads((doc / 'lake-manifest.json').read_text())
    verso = [p for p in manifest['packages'] if p['name'] == 'verso']
    if len(verso) != 1 or verso[0].get('rev') != VERSO_REV:
        fail('lake-manifest.json does not pin the reviewed Verso revision')
    return manifest


def write_local(manifest, verso_dir):
    verso_dir = verso_dir.resolve()
    if git_head(verso_dir) != VERSO_REV:
        fail(f'{verso_dir} is not at the pinned Verso revision {VERSO_REV}')
    if (verso_dir / 'lean-toolchain').read_text() != (doc / 'lean-toolchain').read_text():
        fail(f'{verso_dir} has another Lean toolchain')
    entries = [{'type': 'path', 'scope': '', 'name': 'verso', 'manifestFile': 'lake-manifest.json',
                'inherited': False, 'dir': str(verso_dir), 'copy': False,
                'configFile': 'lakefile.lean'}]
    for p in manifest['packages']:
        if not p.get('inherited'):
            continue
        path = verso_dir / '.lake' / 'packages' / p['name']
        if not path.exists() or git_head(path) != p['rev']:
            fail(f'{path} is missing or not at revision {p["rev"]}')
        entries.append({'type': 'path', 'scope': '', 'name': p['name'],
                        'manifestFile': 'lake-manifest.json', 'inherited': True,
                        'dir': str(path), 'copy': False, 'configFile': p['configFile']})
    OVERRIDES.parent.mkdir(exist_ok=True)
    OVERRIDES.write_text(json.dumps({'version': '1.3.0', 'packages': entries}, indent=1) + '\n')
    print(f'verso: local checkout {verso_dir} (override in {OVERRIDES.relative_to(root)})')


def run(cmd, cwd, what):
    r = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode != 0:
        print(r.stdout)
        fail(f'{what} failed')
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    g = ap.add_mutually_exclusive_group()
    g.add_argument('--local', type=Path, metavar='DIR', help='a built Verso checkout')
    g.add_argument('--remote', action='store_true', help='drop the local override')
    a = ap.parse_args()
    if shutil.which('lake') is None:
        fail('lake not found; add ~/.elan/bin to PATH')
    manifest = check_pins()
    if a.local:
        write_local(manifest, a.local)
    elif a.remote:
        OVERRIDES.unlink(missing_ok=True)
    if OVERRIDES.exists() and not a.local:
        print(f'verso: local override in {OVERRIDES.relative_to(root)} (--remote drops it)')
    run(['lake', 'build'], root, 'lake build at the repository root')
    print(run([sys.executable, str(doc / 'examples' / 'run.py'), '--check'], root,
              'the examples check').strip())
    out = run(['lake', 'build', 'manual'], doc, 'lake build manual')
    own = [l for l in out.splitlines() if OWN.match(l)]
    if own:
        print('\n'.join(own))
        fail(f'{len(own)} warning(s) in the manual')
    print('build: ok')
    site = doc / '_out'
    if site.exists():
        shutil.rmtree(site)
    run(['lake', 'exe', 'manual', '--output', '_out'], doc, 'rendering')
    print(f'manual: {(site / "html-single" / "index.html").relative_to(root)}')


if __name__ == '__main__':
    main()
