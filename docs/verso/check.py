#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Check the rendered manual. Run after build.py.

  1. every link to a fragment of the page has a target;
  2. the declarations the manual shows are rendered from the library;
  3. the checks are live: a fixture block that differs from its file, and an
     expected Lean output that differs from Lean's, each fail to elaborate;
  4. theme.css is linked, and every --verso-* property it sets occurs in
     Verso's own CSS, so that a Verso upgrade that renames one fails here
     instead of silently dropping the styling.
"""
import re
import shutil
import subprocess
from html.parser import HTMLParser
from pathlib import Path

doc = Path(__file__).resolve().parent
site = doc / '_out/html-single'

RENDERED = [
    'ArenaReplay.V.check_sound_vcheckWith', 'ArenaReplay.V.ClassSound', 'ArenaReplay.Sem.Claim',
    'ArenaReplay.V.EqT.cong', 'ArenaReplay.V.SmtLib.bvOp_div', 'ArenaReplay.V.ac_sound',
    'ArenaReplay.V.lin_sound', 'ArenaReplay.V.linF_sound', 'ArenaReplay.V.slice_sound',
    'ArenaReplay.V.bool_sound', 'ArenaReplay.V.subst_sound', 'ArenaReplay.V.fallback_sound',
    'ArenaReplay.V.fallback_complete', 'ArenaReplay.V.solve_unsat_sound',
    'ArenaReplay.V.solve_sat_sound', 'ArenaReplay.V.unsat_of_claim',
    'ArenaReplay.V.checkD_sound_vcheckWith', 'ArenaReplay.V.cmp_sound', 'ArenaReplay.V.ack_sound',
    'ArenaReplay.V.unsat_of_claimUpTo2',
]

# Two documents that must not elaborate. They live under .lake so that the
# fixture block finds the examples (it looks for the nearest lakefile.lean).
BAD_FIXTURE = '''import VersoManual
import Manual.Fixture
open Verso.Genre Manual
open SeaArena.Manual
#doc (Manual) "Intentional mismatch" =>
```fixture "walk/vcheck.out"
verdict: checked
```
'''

BAD_OUTPUT = '''import VersoManual
import ArenaReplay
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
#doc (Manual) "Intentional mismatch" =>
```lean (name := ax)
#print axioms ArenaReplay.V.check_sound_vcheckWith
```
```leanOutput ax
'ArenaReplay.V.check_sound_vcheckWith' depends on axioms: [propext]
```
'''


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.links = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids.add(attrs['id'])
        if tag == 'a' and attrs.get('href'):
            self.links.append(attrs['href'])


def fail(msg):
    raise SystemExit(f'check.py: {msg}')


def must_fail(name, text, needle):
    tmp = doc / '.lake' / 'check-tmp'
    tmp.mkdir(parents=True, exist_ok=True)
    try:
        path = tmp / f'{name}.lean'
        path.write_text(text)
        r = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=doc,
                           capture_output=True, text=True)
        if r.returncode == 0 or needle not in r.stdout:
            fail(f'{name} was accepted:\n{r.stdout}{r.stderr}')
    finally:
        shutil.rmtree(tmp)


def check_theme(text):
    if '<link rel="stylesheet" href="theme.css"' not in text:
        fail('theme.css is not linked from index.html')
    if not (site / 'theme.css').exists() or not (site / 'logo.svg').exists():
        fail('theme.css or logo.svg is not in the site')
    for img in re.findall(r'<img[^>]*\ssrc="([^"]+)"', text):
        if '://' not in img and not (site / img).exists():
            fail(f'image {img} is not in the site')
    ours = set(re.findall(r'(--verso-[\w-]+)\s*:', (doc / 'theme.css').read_text()))
    verso = [p.read_text() for p in site.rglob('*.css') if p.name != 'theme.css']
    verso += re.findall(r'<style>(.*?)</style>', text, re.S)
    known = set(re.findall(r'--verso-[\w-]+', '\n'.join(verso)))
    unknown = sorted(ours - known)
    if unknown:
        fail('theme.css sets properties that Verso does not use: ' + ', '.join(unknown))
    return len(ours)


def main():
    if shutil.which('lake') is None:
        fail('lake not found; add ~/.elan/bin to PATH')
    index = site / 'index.html'
    if not index.exists():
        fail('no rendered site; run build.py first')
    text = index.read_text()
    page = Page()
    page.feed(text)
    for href in page.links:
        if href.startswith('#') and href[1:] and href[1:] not in page.ids:
            fail(f'missing fragment: {href}')
    for name in RENDERED:
        if f'const-{name}"' not in text:
            fail(f'not rendered from the library: {name}')
    themed = check_theme(text)
    must_fail('BadFixture', BAD_FIXTURE, 'differs from examples/walk/vcheck.out')
    must_fail('BadOutput', BAD_OUTPUT, "Didn't match")
    print(f'check: links ok, {len(RENDERED)} declarations rendered, wrong fixture and wrong '
          f'expected output rejected, {themed} theme properties known to Verso')


if __name__ == '__main__':
    main()
