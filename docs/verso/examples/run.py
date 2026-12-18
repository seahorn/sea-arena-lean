#!/usr/bin/env python3
"""Make, or check, the examples the manual shows.

Usage (from any directory):
  python3 docs/verso/examples/run.py [--check] [--bin DIR] [--sea-terms PATH]

Each example directory holds a hand-written query (`<name>.terms`), the
arena's certificate log and term files for it, and the outputs of the
tools on them. `arrays/` holds a hand-written log of the Ackermann step
and its term files instead (no rewriter run). The manual's `fixture` blocks must equal these files, so
every term file, log and command output in the manual is one that the
tools wrote.

  --sea-terms PATH  also rerun sea-mlir's `sea-terms` driver, the rewriter
                    (a sea-mlir build; not needed otherwise): it rewrites
                    each query and writes the log and the two term files.
                    Without it, the committed logs are the inputs.
  --bin DIR         the sea-arena-lean executables (default: .lake/build/bin
                    of the repository).
  --check           run every Lean tool again into a temporary directory and
                    compare with the committed files; nothing is written.
                    Exit 1 on a difference.

An output file starts with the command line (`$ tool args`), then what the
tool printed on stdout and stderr. Lines `time.*` and `mem.*` (timings and
peak memory, different on every run) and the `tool.version:` line of
`sea-terms` (the rewriter's build) and the `cadical:` line (which CaDiCaL
was found: it depends on the machine) are dropped; the manual says so. The
`time=` field of the `fallback:` line is kept, and --check ignores its
value. The exit status of each command is checked against the expected
one below.
"""
import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[2]

# The rewriter's runs: (directory, query name, sea-terms flags).
REWRITES = [
    ('walk', 'q', ['--rewrite=dag', '--rewrite-root-elim']),
    ('contra', 'q', ['--rewrite=dag', '--rewrite-root-elim']),
    ('facts', 'q', ['--rewrite=dag']),
    ('classes', 'eval', ['--rewrite=dag']),
    ('classes', 'slice', ['--rewrite=dag']),
    ('classes', 'bool', ['--rewrite=dag']),
    ('classes', 'cong', ['--rewrite=dag']),
]

# A forged certificate: the walk-through's log and output file with the
# rewriter's answer y = 2 changed to y = 3.
FORGERIES = [
    ('walk/q.log', 'walk/bad.log',
     '"id":12,"op":"num","sort":"bv8","val":"2"', '"id":12,"op":"num","sort":"bv8","val":"3"'),
    ('walk/q.out.terms', 'walk/bad.out.terms', '\n12 num bv8 2\n', '\n12 num bv8 3\n'),
    # The Ackermann example's reduction without its lemma: the elaborated
    # log (the committed q.elab, which sea-arena-elab writes below) and the
    # output file with the lemma left out.
    ('arrays/q.elab', 'arrays/bad.elab', '"b":17,', '"b":14,'),
    ('arrays/bad.elab', 'arrays/bad.elab', '"lemmas":[16]', '"lemmas":[]'),
    ('arrays/bad.elab', 'arrays/bad.elab', '"out":[17]', '"out":[14]'),
    ('arrays/q.out.terms', 'arrays/bad.out.terms',
     '\n15 not bool 7\n16 or bool 15 12\n17 and bool 14 16\nassert 17\n', '\nassert 14\n'),
]


# The Lean tools' runs: (directory, output file, tool, arguments, expected
# exit status). An output file None keeps no output (the elaborated log is
# the product).
RUNS = [
    ('walk', 'arena.out', 'sea-arena-vcheck',
     ['--arena', 'q.log', '--input', 'q.in.terms', '--output', 'q.out.terms'], 0),
    ('walk', 'bad-arena.out', 'sea-arena-vcheck',
     ['--arena', 'bad.log', '--input', 'q.in.terms', '--output', 'bad.out.terms'], 1),
    ('walk', 'bad-bind-arena.out', 'sea-arena-vcheck',
     ['--arena', 'q.log', '--input', 'q.in.terms', '--output', 'bad.out.terms'], 1),
    ('walk', 'elab.out', 'sea-arena-elab',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.log', '-o', 'q.elab'], 0),
    ('walk', 'vcheck.out', 'sea-arena-vcheck',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.elab'], 0),
    ('walk', 'vcheck-fallback.out', 'sea-arena-vcheck',
     ['--fast-off', 'all', '--input', 'q.in.terms', '--output', 'q.out.terms', 'q.elab'], 0),
    ('walk', 'bad-elab.out', 'sea-arena-elab',
     ['--input', 'q.in.terms', '--output', 'bad.out.terms', 'bad.log', '-o', 'bad.elab'], 0),
    ('walk', 'bad-vcheck.out', 'sea-arena-vcheck',
     ['--input', 'q.in.terms', '--output', 'bad.out.terms', 'bad.elab'], 1),
    ('walk', 'bad-vcheck-nofb.out', 'sea-arena-vcheck',
     ['--no-fallback', '--input', 'q.in.terms', '--output', 'bad.out.terms', 'bad.elab'], 1),
    ('walk', 'bad-bind.out', 'sea-arena-vcheck',
     ['--input', 'q.in.terms', '--output', 'bad.out.terms', 'q.elab'], 1),
    ('walk', 'solve-sat.out', 'sea-arena-solve', ['q.out.terms'], 10),
    ('facts', 'elab.out', 'sea-arena-elab',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.log', '-o', 'q.elab'], 0),
    ('facts', 'vcheck.out', 'sea-arena-vcheck',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.elab'], 0),
    ('contra', 'elab.out', 'sea-arena-elab',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.log', '-o', 'q.elab'], 0),
    ('contra', 'vcheck.out', 'sea-arena-vcheck',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.elab'], 0),
    ('contra', 'solve-in.out', 'sea-arena-solve', ['q.in.terms'], 20),
    ('contra', 'solve-out.out', 'sea-arena-solve', ['q.out.terms'], 20),
    # Arrays: a hand-written log of the Ackermann step (layer arrays).
    ('arrays', 'arena.out', 'sea-arena-vcheck',
     ['--arena', 'q.log', '--input', 'q.in.terms', '--output', 'q.out.terms'], 1),
    ('arrays', 'elab.out', 'sea-arena-elab',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.log', '-o', 'q.elab'], 0),
    ('arrays', 'vcheck.out', 'sea-arena-vcheck',
     ['--input', 'q.in.terms', '--output', 'q.out.terms', 'q.elab'], 0),
    ('arrays', 'solve-out.out', 'sea-arena-solve', ['q.out.terms'], 20),
    ('arrays', 'solve-in.out', 'sea-arena-solve', ['q.in.terms'], 2),
    ('arrays', 'bad-vcheck.out', 'sea-arena-vcheck',
     ['--input', 'q.in.terms', '--output', 'bad.out.terms', 'bad.elab'], 1),
    ('arrays', 'solve-bad.out', 'sea-arena-solve', ['bad.out.terms'], 10),
    # Foreign functions: sat with them uninterpreted.
    ('foreign', 'solve-row.out', 'sea-arena-solve', ['row.terms'], 11),
] + [
    run for c in ['eval', 'slice', 'bool', 'cong'] for run in [
        ('classes', f'{c}-elab.out', 'sea-arena-elab',
         ['--input', f'{c}.in.terms', '--output', f'{c}.out.terms', f'{c}.log', '-o', f'{c}.elab'], 0),
        ('classes', f'{c}-vcheck.out', 'sea-arena-vcheck',
         ['--input', f'{c}.in.terms', '--output', f'{c}.out.terms', f'{c}.elab'], 0),
    ]
] + [
    # Usage messages: each tool without arguments.
    ('usage', f'{t}.out', t, [], 2)
    for t in ['sea-arena-elab', 'sea-arena-vcheck', 'sea-arena-solve', 'sea-arena-echeck',
              'sea-arena-replay']
]

DROP = re.compile(r'^(time\.|mem\.|tool\.version:|cadical:)')


def run_tool(exe, args, cwd):
    r = subprocess.run([str(exe)] + args, cwd=cwd, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    return r.returncode, r.stdout


def transcript(name, args, output):
    lines = [l for l in output.splitlines() if not DROP.match(l)]
    return '\n'.join([f'$ {" ".join([name] + args)}'] + lines) + '\n'


def rewrite(work, sea_terms):
    for d, q, flags in REWRITES:
        cwd = work / d
        args = [f'{q}.terms'] + flags + [f'--arena-log={q}']
        code, out = run_tool(sea_terms, args, cwd)
        if code != 0:
            sys.exit(f'run.py: sea-terms failed in {d}:\n{out}')
        (cwd / f'{q}.rules.json').unlink(missing_ok=True)
        (cwd / f'{q}-sea-terms.out').write_text(transcript('sea-terms', args, out))


def forge(work):
    for src, dst, old, new in FORGERIES:
        text = (work / src).read_text()
        if text.count(old) != 1:
            sys.exit(f'run.py: {src}: the text to change is not there once')
        (work / dst).write_text(text.replace(old, new))


def lean_runs(work, bindir):
    for d, out, tool, args, want in RUNS:
        cwd = work / d
        cwd.mkdir(exist_ok=True)
        code, text = run_tool(bindir / tool, args, cwd)
        if code != want:
            sys.exit(f'run.py: {d}: {tool} {" ".join(args)}: exit {code}, expected {want}\n{text}')
        (cwd / out).write_text(transcript(tool, args, text))


def norm(path):
    return re.sub(r'time=[0-9.]+', 'time=_', path.read_text())


def compare(work):
    bad = []
    for f in sorted(work.rglob('*')):
        if f.is_dir() or f.suffix == '.py':
            continue
        rel = f.relative_to(work)
        mine = here / rel
        if not mine.exists():
            bad.append(f'{rel}: not committed')
        elif norm(f) != norm(mine):
            bad.append(f'{rel}: differs')
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--bin', type=Path, default=root / '.lake/build/bin')
    ap.add_argument('--sea-terms', type=Path)
    a = ap.parse_args()
    for t in {r[2] for r in RUNS}:
        if not (a.bin / t).exists():
            sys.exit(f'run.py: {a.bin / t} is missing; run `lake build` at the repository root')
    if a.check:
        with tempfile.TemporaryDirectory(prefix='sea-arena-examples-') as tmp:
            work = Path(tmp) / 'examples'
            shutil.copytree(here, work, ignore=shutil.ignore_patterns('*.py', '__pycache__'))
            if a.sea_terms:
                rewrite(work, a.sea_terms)
            forge(work)
            lean_runs(work, a.bin)
            bad = compare(work)
        if bad:
            sys.exit('run.py: the examples differ from a fresh run:\n  ' + '\n  '.join(bad))
        print(f'examples: ok ({len(RUNS)} runs, outputs equal to the committed ones)')
    else:
        if a.sea_terms:
            rewrite(here, a.sea_terms)
        forge(here)
        lean_runs(here, a.bin)
        print(f'examples: written ({len(RUNS)} runs)')


if __name__ == '__main__':
    main()
