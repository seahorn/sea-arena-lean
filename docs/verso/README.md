# The sea-arena-lean manual

A [Verso](https://github.com/leanprover/verso) manual for sea-arena-lean,
published at https://seahorn.github.io/sea-arena-lean/ by
`.github/workflows/pages.yml`. It covers why a rewriter's certificates matter, one rewrite followed through every
tool, the three formats, what is proved and trusted, the certified back
end, arrays and pointers with the certified chain, and the command-line
reference.

The manual is a Lake package of its own. It requires sea-arena-lean by the
relative path `../..`, so `lake build` at the repository root neither
builds nor fetches anything for it.

## Build

From the repository root:

```sh
python3 docs/verso/build.py
python3 docs/verso/check.py
```

`build.py` checks the pins, builds the executables (`lake build` at the
root), checks the examples against fresh runs of the tools
(`examples/run.py --check`), runs `lake build manual` and then
`lake exe manual --output _out` in this directory. The site is
`docs/verso/_out/html-single/index.html`. It is not committed
(`.gitignore`); rebuild it from the sources.

The first build fetches Verso and its dependencies into
`docs/verso/.lake/packages` (network access needed once) and compiles
them, which takes a few minutes. Later builds take well under a minute.

`check.py` checks the rendered site: every fragment link has a target, the
declarations the manual shows are rendered from the library, a fixture
block that differs from its file and a wrong expected Lean output each
fail to elaborate, and every `--verso-*` property that `theme.css` sets
occurs in Verso's own CSS.

## Local Verso checkout

To build without network access, point the package at a Verso checkout
that is already built at the pinned revision:

```sh
python3 docs/verso/build.py --local ../verso    # path relative to the current directory
python3 docs/verso/build.py --remote            # back to the pinned git revision
```

`--local DIR` checks that `DIR` is at the pinned revision and that its
dependencies in `DIR/.lake/packages` are at the revisions of
`lake-manifest.json`, then writes `docs/verso/.lake/package-overrides.json`.
Lake reads that file and uses the local packages in place of the git
ones; `lakefile.lean` and `lake-manifest.json` do not change. The override
stays in place for later builds, including plain `lake build`, until
`--remote` removes it.

## Versions

Lean 4.35.0, as sea-arena-lean (`lean-toolchain` here must equal the one
at the root). Verso is required by git at revision
`304b8561790c50222551c937ce02928df0d5b445` (tag `v4.35.0`);
`lake-manifest.json` pins it and its dependencies. Do not run
`lake update` here unless you mean to move them. To move to another Lean
release, change the toolchain, the revision in `lakefile.lean`, the
manifest and `VERSO_REV` in `build.py` together.

## Read

Serve the site over HTTP; some hover data is fetched on demand, so opening
`index.html` as a local file is not enough.

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs/verso/_out/html-single
```

Then open `http://localhost:8000`.

## Examples

`examples/` holds the queries, logs, term files and command outputs that
the manual shows. A chapter shows them in `fixture` code blocks
(`Manual/Fixture.lean`): the block's text must equal the file, or with
`+excerpt` be runs of its lines, and the build fails otherwise.

`examples/run.py` makes the files:

```sh
python3 docs/verso/examples/run.py                            # rerun the Lean tools, write the outputs
python3 docs/verso/examples/run.py --check                    # compare with a fresh run; writes nothing
python3 docs/verso/examples/run.py --sea-terms PATH/sea-terms # also rerun the rewriter
```

The hand-written queries are the files `<name>.terms`. In `arrays/` the
log of the Ackermann step and its two term files are written by hand in
the form sea-mlir writes them; the tools run on them as on the others.
The rewriter's
logs and term files, and the transcripts `*-sea-terms.out`, come from
sea-mlir's `sea-terms` driver, a development build from before sea-mlir
0.12.0, the first release that ships it. They are committed, so the Lean
tools can be rerun without a sea-mlir build, and `--check` without
`--sea-terms` (as in CI and `build.py`) needs only the Lean tools. The
outputs drop the `time.*` and `mem.*` lines, which change from run to run,
and the `tool.version:` line of `sea-terms`;
`--check` also ignores the value of the `time=` field of the `fallback:`
line.

When a tool's output changes, run `examples/run.py`, then update the
fixture blocks that the build reports.

## What is checked by Lean

- A box with a declaration is rendered by Verso from the compiled library
  (`{docstring Name}`). A renamed or removed declaration fails the build.
- A `lean` block is elaborated against the library: the `example`s that
  state a definition (`Claim`, `ClassSound`) and the theorem `bool_sound`.
- A `leanOutput` block (the axioms of the checker's theorem) is compared
  with what Lean prints.
- A `fixture` block is compared with its file under `examples/`.
- Plain code blocks (the query in mathematical notation, the fact table
  of the walk-through) and the pictures (`docs/assets/pipeline.svg`,
  `chain.svg`, `trust.svg`) are written by hand.

## Maintain

- `Manual.lean` is the title page and the order of the chapters;
  `Manual/*.lean` are the chapters, written by hand.
- `Main.lean` copies `../assets/logo.svg`, the pictures and `theme.css`
  into the site; the logo is the header image and the favicon.
- `theme.css` sets only Verso's `--verso-*` properties, the color of
  links and the size of the title-page logo.
