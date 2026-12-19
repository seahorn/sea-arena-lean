# The formats

Format versions 1 and 2: the term files and arena logs as produced by
sea-mlir's rewriters, the elaborated log as written by `sea-arena-elab`.
Version 2 adds layers to version 1 ("Versions and layers"). The tools
reject any other version; `<tool> --version` prints the release, these
versions and the layers.

This document specifies the three inputs that the tools of this
repository accept: the term format `sea-terms 1` / `sea-terms 2`, the
arena certificate log and the elaborated log, each of version 1 or 2. It is the reference for
what the tools accept; where a tool does less than a format allows, the
section "Limits of these tools" says so.

The producer of the term files and of the arena logs is the arena
rewriter of [sea-mlir](https://github.com/seahorn/sea-mlir). sea-mlir 0.12.0
ships it with the driver `sea-terms` and `sea-vc --rewrite-log`
(`sea-vc --arena-log` is in 0.11.1 already). The term files and logs in this repository (`tests/`,
`docs/verso/examples/`) are checked in, so the tools here can be run
without sea-mlir. The elaborated log is written by `sea-arena-elab`, in this
repository.

| input | header | read by |
|---|---|---|
| term file | `sea-terms 1`, `sea-terms 2 bv <layers>` | `sea-arena-elab`, `sea-arena-echeck`, `sea-arena-vcheck`, `sea-arena-solve`, `sea-arena-replay` |
| arena log | `{"t":"arena","version":1,...}`, `{"t":"arena","version":2,"layers":[...],...}` | `sea-arena-elab`, `sea-arena-replay`, `sea-arena-vcheck --arena` (layer `bv` only) |
| elaborated log | `{"t":"arena-elab","version":1,...}`, version 2 with `layers` | `sea-arena-vcheck`, `sea-arena-echeck` |

The tools reject any other version. A rejection names a kind, a short
stable tag such as `terms.format` or `d.sort`. The kinds below are those
of `sea-arena-elab`, `sea-arena-replay` and `sea-arena-echeck`;
`sea-arena-vcheck` checks the same rules and names a few of them
differently ("Kinds of the certified checker").

The manual's chapter "The formats" introduces the three formats with
examples; this document is the precise statement.

### Versions and layers

Format version 2 (the sea-mlir arena rewriter's, as its checker
`utils/arena-check.py` reads it) adds layers to
the bit-vector core: a term file's header is `sea-terms 2` followed by
its layers, an arena or elaborated log's header has
`"version":2,"layers":[...]`, a list of distinct strings with `bv`.
Version 1 is version 2 with the layer `bv` alone; a version 1 header
with layers is `log.format` (a term file's, `terms.format`), another
version `log.version` (`terms.format`). These tools read the layers
`bv`, `ptr-erasure` and `arrays`; another layer is `log.layer`
(`terms.layer`). A term file's layers are among its log's
(`terms.layer`); it may list fewer, and its claim is read with the layers
it lists, not with its log's. The direct path (`sea-arena-vcheck --arena`)
reads the layer `bv` alone. `sea-arena-solve` reads a term file with
the layers `ptr-erasure` and `arrays`, but refuses one that uses arrays
(an array operator, or a node with an argument of array sort:
`terms.layer`).

The layer `arrays` adds the sort `array<bvI,bvE>` (I, E > 0) and the
operators `select : array<I,E> x bvI -> bvE`, `store : array<I,E> x bvI
x bvE -> array<I,E>` and `const-array : bvE -> array<I,E>` with their
SMT-LIB meaning (an array is a function from bvI to bvE,
`Sem/Denote.lean`), and the class `array` of e steps. Without the
layer, the sort is `d.sort` (`terms.format` in a term file), the
operators `d.arity` (`d.op` in an elaborated log) and the class
`e.rule-unknown` (`el.class`). M0 counts the class `array` and does not
check it; `sea-arena-vcheck` decides it with its procedure (docs/Proof.md,
"The class array"), else with the fallback, read-over-write instances
and extensionality included (docs/Proof.md, "Arrays").

The layer `ptr-erasure` gives the pointer operators of sea-mlir, foreign
operators in the files (`app` in a term file, `opaque` in a log), the
meaning of their bit-vector erasure (arena-check.py `PTR_DEFS`;
`Sem/Denote.lean`, `ptrOp`):

| operator | arguments | value |
|---|---|---|
| `ptr-index`, `ptr-index-nusw`, `ptr-index-nuw` | p, x1, s1, ..., xk, sk, c, K | p + x1*s1 + ... + xk*sk + (c + K) mod 2^w |
| `offset` | x1, s1, ..., xk, sk, c, K (k >= 1) | x1*s1 + ... + xk*sk + (c + K) mod 2^w |
| `ptr-diff` | p, q | p - q |
| `ptr-eq` | p, q | p = q |
| `overlap` | p, n, q, m (n, m >= 1) | p = q when n = m = 1; true when n or m >= 2^w; else (q - p) <u n or (p - q) <u m |
| `addr`, `ptr-to-int`, `ptr-from-int`, `ptr-to-bits`, `ptr-from-bits` | p | p |

The pointers p, q, the indices xi and the results of sort bv are of one
width w; the strides si, c, K, n and m are atoms of sort `other` named
by integers (decimal, or `0x` and lowercase hexadecimal; a sign after
the `0x`), read mod 2^w where added. The -nusw / -nuw promises and the
provenance are not part of the value. The layer reserves the names of
the table: a node of one of them that does not fit it (another sort
pattern or number of arguments, an argument of sort `other` that is not
an integer atom, a width n or m below 1) is `d.sort`, in a log and in a
term file. `ptr-segment` is not in the table and stays a foreign
operator. A term file with an `app` of one of these names or
`ptr-segment` lists the layer in its header (`sea-terms 2 bv ptr-erasure
...`; `terms.layer` otherwise), and its pointer operators have the
meaning of the table; sea-mlir's writers list the log's layers in its
term files. The class `ptr(c)` of e steps names a class c (not
`cong`) that decides the step with the pointer operators read
by their definitions; M0 counts it as class c, the elaborated log writes
c, and `sea-arena-vcheck` runs c's procedure, then the fallback, which
encodes each pointer operator by its definition (`V/BVEnc.lean`,
`ptrBvDef`, `ptrBoolDef`). Without the layer the class is
`e.rule-unknown`.

## 1. The term format, `sea-terms 1` (and `sea-terms 2`)

A term file holds one query: a DAG of nodes and the list of its asserted
roots. A certificate claims that two term files, the input and the
output of a rewrite, are equivalent.

### Example

```
sea-terms 1
; ite(c, x + 4, y) = x + 8
0 atom bool "c"
1 atom bv8 "x"
2 num bv8 4
3 bvadd bv8 1 2
4 atom bv8 "y"
5 ite bv8 0 3 4
6 num bv8 8
7 bvadd bv8 1 6
8 = bool 5 7
assert 8
```

### Lexical structure

- A file is ASCII text: a byte of 128 or more is `terms.format`. Lines
  end with a line feed; the last line need not.
- A line is a sequence of tokens separated by blanks (spaces or tabs).
  After a token comes a blank or the end of the line, so a quoted name
  never touches a word or another quoted name (`"a"b` is not a line of
  the format). Leading and trailing blanks are ignored. Any other
  control character, a carriage return included, is `terms.format`.
- A token is a word or a quoted name. A word is a run of printable
  characters (0x21-0x7e) other than the double quote. A quoted name is
  `"`, then characters, then `"`: a printable character (0x20-0x7e) other
  than `"` and `\` stands for itself, `\"` for `"`, `\\` for `\`, and
  `\xHH` (two lower-case hex digits) for the byte HH. A name is a byte
  string.
- A word that starts with `;` begins a comment that runs to the end of
  the line. Empty lines and comment lines are ignored.
- A natural number is written in decimal without leading zeros (`0` is a
  number).

### Lines

The first line that is not empty or a comment is the header, exactly the
two words `sea-terms 1`, or `sea-terms 2` followed by the file's layers,
`bv` among them ("Versions and layers"). A file without it is
`terms.format`; so is an empty file.

Every other line is a node line or an assert line:

```
<id> <op> <sort> <parameters> <arguments>
assert <id>
```

- `<id>` is a natural number. Each id is defined by one node line. A
  node line names as arguments only ids defined by earlier lines. Ids
  need not be dense or increasing.
- `<op>` is a word of the operator tables below.
- `<sort>` is the node's sort, always written: `bool`, `other` or
  `bv<w>` (below). Anything else, the unknown sort `?` of the log
  included, is `terms.format`.
- The parameters are those of the operator: a quoted name for `atom` and
  `app`, a natural number for `num`, two natural numbers `hi lo` for
  `extract`, none for every other operator.
- The arguments are natural numbers, to the end of the line. Their
  number is within the operator's arity.
- `assert <id>` names a node of sort `bool`, defined by an earlier line,
  as an asserted root (`terms.format` otherwise). The roots are ordered;
  a file may have any number of them, and a root may repeat.

A node line has the checks of the arena log's `d` step (section 2): a
fresh id, a known operator, the arity, defined arguments and the sort
rules of the operator.
There is no `let`, no declaration, no quantifier and no other command.
A variable is its `atom` line: two atom lines with one name and one sort
are the same variable.

### Sorts

| sort | values |
|---|---|
| `bool` | true and false |
| `bv<w>`, w >= 1, decimal without leading zeros | the naturals below 2^w |
| `other` | an uninterpreted set U (nonempty) |

`other` stands for every sort that is not Bool or a bit-vector sort:
arrays and whatever else the producer does not interpret. It is one
sort, not one per foreign sort ("The foreign layer").

### Operators and their meaning

Every operator has the meaning SMT-LIB 2.7 gives it in the theories of
Booleans and fixed-size bit-vectors, with the arities below. Bit-vector
division is total as SMT-LIB defines it. Every argument and the result
have the sorts in the table; any other sort is `d.sort`.

n-ary operators take their arguments in order: `and`, `or`, `bvand`,
`bvor`, `bvxor`, `bvadd` and `bvmul` with one argument are that argument
and with more are the left fold of the binary operator. `xor` is the
parity of its arguments. `concat` with more than two arguments is the
left fold, the first argument most significant.

Boolean (s is any sort):

| op | parameters | arguments | result | meaning |
|---|---|---|---|---|
| `true`, `false` | | none | bool | the constants |
| `not` | | bool | bool | negation |
| `and`, `or`, `xor` | | bool, 1 or more | bool | conjunction, disjunction, parity |
| `=>` | | bool, bool | bool | implication |
| `iff` | | bool, bool | bool | equality of Booleans |
| `ite` | | bool, s, s | s | if-then-else |
| `=` | | s, s | bool | equality |
| `distinct` | | s, s | bool | not equal |

Bit-vectors (all arguments and the result of width w unless stated):

| op | parameters | arguments | result | meaning |
|---|---|---|---|---|
| `num` | value v, 0 <= v < 2^w | none | bv<w> | the numeral v |
| `bvnot`, `bvneg` | | 1 | bv<w> | complement, negation mod 2^w |
| `bvadd`, `bvmul` | | 1 or more | bv<w> | sum, product mod 2^w |
| `bvand`, `bvor`, `bvxor` | | 1 or more | bv<w> | bitwise |
| `bvsub` | | 2 | bv<w> | difference mod 2^w |
| `bvudiv` | | 2 | bv<w> | unsigned quotient; x / 0 = 2^w - 1 |
| `bvurem` | | 2 | bv<w> | unsigned remainder; x rem 0 = x |
| `bvsdiv`, `bvsrem`, `bvsmod` | | 2 | bv<w> | SMT-LIB's definitions through bvudiv / bvurem and the signs |
| `bvshl`, `bvlshr` | | 2 | bv<w> | shift by the second argument read unsigned; by w or more: 0 |
| `bvashr` | | 2 | bv<w> | arithmetic shift; by w or more: every bit the sign |
| `concat` | | 1 or more, any widths | bv<sum of widths> | the first argument most significant |
| `extract` | hi lo, lo <= hi < w | 1 of width w | bv<hi - lo + 1> | bits hi down to lo |
| `zero_extend`, `sign_extend` | | 1 of width w | bv<t>, t >= w | the argument extended to the width of the node's sort |
| `bvult` `bvule` `bvugt` `bvuge` | | 2 | bool | unsigned comparisons |
| `bvslt` `bvsle` `bvsgt` `bvsge` | | 2 | bool | signed comparisons (two's complement) |

The extensions have no parameter: the sort of the node is the target
width (SMT-LIB's k is t - w).

A numeral has one spelling in a term file: its value below 2^w (a value
of 2^w or more is `terms.format`). The arena log writes a numeral's
value as the producer had it, and its value there is v mod 2^w
(section 2).

`iff` and `=` on Booleans mean the same, and so do `distinct` and
`not (= ...)`. They stay separate operators: a file with `iff` is not the
same term as one with `=`.

### The foreign layer

Two operators carry what the producer does not interpret:

| op | parameters | arguments | result | meaning |
|---|---|---|---|---|
| `atom` | name | none | any sort | the variable (name, sort) |
| `app` | name | 1 or more, any sorts | any sort | the function `name` applied |

- An `atom` is a free symbol. Its identity is its name and its sort. A
  constant of any sort is an `atom`: an `app` with no argument is
  `terms.format`, since the symbol of that name and sort is the atom.
- An `app` applies an uninterpreted function. A function symbol is the
  triple (name, argument sorts, result sort); the result sort is the
  node's sort. Two `app`s of one name and one list of argument sorts and
  two result sorts apply two functions.
- `select`, `store`, the constant array (`app other "const-array" d v`,
  d an atom of sort `other` naming the domain) and every operator that
  is not in the tables above are `app`s.

The format gives them no meaning beyond this. A checker may use only
congruence on them: equal function symbols applied to equal arguments
are equal. A claim that holds for every interpretation of the atoms, the
functions and the set U holds in particular for arrays read and written
as SMT-LIB defines them, so an uninterpreted layer is sound for a query
with arrays: it loses only completeness (a rewrite that needs the array
axioms cannot be checked).

One sort `other` for all foreign sorts is sound for the same reason, on
one condition of the producer: each typed function of the original
query maps to its own function symbol (name, argument sorts, result
sort), or the typed functions that share a symbol have disjoint domains.
The same holds for atoms: two constants of one name and two foreign
sorts are one atom of the format. The checkers cannot see the original
query and do not check this; a certificate is about the term files.

### Semantics

An interpretation I gives:

- a nonempty set U for `other`;
- a value of each sort for each (name, sort) of an atom;
- for each function symbol (name, argument sorts, result sort r), a
  total function from the argument sorts' values to r's values.

A node line denotes, under I, the operator's meaning applied to the
values of its arguments (the tables), or I's value for an atom and I's
function for an `app`. A file denotes the conjunction of its asserted
roots, true when it has none.

Two files are equivalent when they denote the same truth value under
every interpretation. That is the claim of a certificate.

Terms are equal when they are the same tree: the same operator, sort,
parameters and arguments, recursively. Ids and sharing do not matter.

The Lean statement of this section is `ArenaReplay/Sem`
(docs/Semantics.md).

## 2. The arena log, version 1 (and 2)

The arena rewriter writes the log while it rewrites. It is DRUP-like:
it states facts, and a checker re-derives what follows from them by
congruence closure. `sea-arena-elab` reads it and writes an elaborated
log (section 3); `sea-arena-replay` replays it directly.

### Lines

- JSON lines: every line that is not blank (only spaces, tabs, carriage
  returns) is one JSON object (`log.format` otherwise). Values follow
  JSON's grammar; numbers with a fraction or an exponent are read and
  never accepted where a field needs an integer. Keys a step does not use
  are read and ignored; a key given twice counts with its last value.
- The first object is the header: `"t":"arena"` and `"version":1`
  (`log.format` otherwise, and for a log with no line). The header may
  carry `"rules"` (a string; the tools here do not replay rule programs
  and do not read it) and the pair `"input"`, `"input-hash"`: both absent
  (or `null`) or both strings ("The input by reference").
- Every later object is a step, chosen by its `"t"`: `d`, `e`, `x`, `f`,
  `w` or `q`; another `"t"` is `log.format`. A field of the wrong JSON type,
  or a missing required field, is `log.format`.
- Node ids and fact ids are natural numbers, in separate counters. `e`
  and `f` steps share the fact ids.

### Steps

| step | required fields | optional fields |
|---|---|---|
| `d` | `id op sort args`; `text` (atom), `val` (num), `hi lo` (extract) | `opaque` |
| `e` | `id a b rule hints` | `class rid bind adv assume oblige` |
| `x` | `id` | `into` |
| `f` | `id atom args ints rule hints class` (must be `lin`) | `rid bind adv assume oblige` |
| `w` | `a b` and either `e var` or `defs` | `rule` |
| `ack` | `a b body arrays reads lemmas` (layer `arrays`) | `rule` |
| `q` | `in out` | `assume oblige` |

`args`, `hints`, `in`, `out` and `bind` are lists of natural numbers;
`adv` is a list of integers. Exceptions: `class`, `opaque` and the
header's `rules` of another type count as absent. An optional field given
as `null` is `log.format`, except the header's `input`/`input-hash`.

`d`: defines node `id`.

- `op` is an operator word of section 1, or, with `"opaque":true`, the
  name of a foreign function: the node is the format's `app` of that
  name. There is no `app` word in the log; the other words are those of
  section 1. A foreign node without arguments passes the arena log's
  checks, but it is not a term of the format: `sea-arena-vcheck` rejects
  it in an elaborated log (`d.sort`).
- `sort` is `bool`, `other`, `bv<w>` (w a natural without leading zeros,
  w > 0; `log.format` for another spelling) or `?`, the unknown sort.
  Only an atom and a foreign node may have `?` (`d.sort`).
- `text` is an atom's name; `val` a numeral's value, a JSON integer or a
  string holding a decimal with an optional sign (surrounding blanks and
  a `+` are allowed), and the numeral's
  value is `val` mod 2^w (`-1` and `255` of bv8 are one value); `hi` and
  `lo` an extract's bounds.
- Checks: `id` not defined before (`d.redefined`); a known operator and
  an arity within its bounds (`d.arity`); the arguments defined and not
  killed (`d.dead-arg`); the sort rules of section 1, where an argument
  of sort `?` passes (`d.sort`).
- With term files, the sort of an atom or a foreign node is fixed by the
  files before the checks ("Sorts fixed by the term files").

`e`: the fact `id`, a = b.

- Checks: a and b defined and not killed (`e.dead`); `id` not an earlier
  fact and every hint an earlier fact (`e.fact`); a and b of one sort
  where both are known (`e.sort`); the rule class holds ("Rule
  classes"); b does not reach a through the current structure (`e.cycle`:
  the patch would make a cycle; a and b one node is `e.cycle` too).
- Effect: a and b are joined in the union-find, and every current use of
  a (an argument slot of a live node) becomes a use of b: the patch.
- `rule` is the rewriter's rule label, untrusted. `rid` and `bind` refer
  to the rewriter's rule programs; the tools here read them (their JSON
  types are checked) and do not replay the programs. `adv` is advice for
  the class (for `subst`, `[k]`, the index of the defining conjunct; for
  `ac(op)`, a witness the class may ignore).

`x`: removes node `id` from the arena.

- `x n`: n defined and not killed (`x.dead`) and without current users
  (`x.used`). n is killed.
- `x n into v`: a merge. n and v defined and not killed (`x.dead`),
  n != v and n and v in one class of the union-find (`x.merge`). n's
  current uses move to v, then n is killed.
- A killed node stays in its class. After `x n`, a `d` argument, an `e`
  side, an `f` argument or a `q.out` root that names n is rejected; a
  `q.in` root may name it.

`f`: the fact `id`, an atom over bit-vectors.

| `atom` | `args` | `ints` | meaning, w the arguments' width |
|---|---|---|---|
| `ne` | a, b | none | a != b |
| `diff` | a, b | c | a - b = c mod 2^w |
| `range` | a | lo, hi | lo <= a <= hi, a read unsigned |

- `ints` are JSON integers or strings holding decimals (surrounding
  blanks and a `+` are allowed). Another atom, or
  another number of nodes or integers, is `log.format`.
- Checks: `id` new and the hints earlier facts (`f.fact`); the arguments
  defined and not killed (`f.dead`); bit-vectors of one known width
  (`f.sort`); the `class` field is `lin` (the rule label is not read for `f` steps)
  (`f.rule-unknown` otherwise).
- An `f` fact is not an equality: it joins nothing. A class may read the
  `f` facts its hints cite.

`w`: drop-def. It states no equality and has no fact id. Its
definitions are `e` and `var` (one definition) or `defs`, a nonempty list
of pairs `[e, var]`; a step has exactly one of the two forms
(`log.format` otherwise). b is the root a with every occurrence of every
definition e replaced by a `true` node; each e is `= p q` or `iff p q`
with p or q its atom node `var`, and t the other side. The output then
holds b where the input held a, and the claim becomes "the output is
equivalent to the input with the dropped atoms projected away" (the
model extension sets each `var` to the value of its t).

- Final phase only: after the first `w` step the log holds only `d`, `w`
  and `x` steps, then `q`; an `e` or `f` step after it is `w.phase`.
- Occurrence is by atom symbol: an atom node of the same name and sort
  as `var`, whichever node it is.
- Checks, in this order: a, b, e and `var` defined and not killed, and b
  is a with every occurrence of the definitions replaced by `true`: a
  parallel walk of the current structures where a pair (u, v) holds when
  u is a definition and v is `true`, or u and v have one head (operator
  with parameters, `iff` as `=`) and sort and their arguments hold
  pairwise (`w.shape`); no earlier `w` step leaves the class of a
  (`w.shape`: one weak edge out of a class); each `var` is an atom, its e
  is `=` or `iff` and `var` is one of its arguments (`w.def`); the
  definitions are distinct nodes and their atoms distinct symbols
  (`w.def`); no dropped symbol occurs in any t, nor in the cone of a
  outside the definitions (`w.occurs`); every path from a to a definition is positive
  (`w.polarity`): the arguments of `and` and `or`, the consequent of
  `=>` and the branches of `ite` keep the polarity, the argument of `not`
  and the antecedent of `=>` flip it, and every other position (an `ite`
  condition, an argument of `=`, `iff`, `xor`, `distinct` or of another
  operator) makes it mixed; a has no current users (`w.used`).
- Effect: a weak edge class(a) -> class(b) labelled with the symbol of
  `var`; no union, no patch.

`ack`: the Ackermann reduction of base arrays (layer `arrays`; sea-mlir
docs/design/ArrayAckermann.md). It states no equality and has no fact
id. `arrays` lists array atom nodes M; `reads` lists triples `[S, V, J]`:
S a node `select(M, i)` of a listed array, V an atom of the cell sort, J
a node of the index sort; `lemmas` lists Boolean nodes. body is a with
every listed read S replaced by its V (J is i with the reads below it
replaced), and b is `and(body, lemmas...)`, or body itself without
lemmas. Reads with one V are one cell. The output then holds b where the
input held a: the arrays are hidden on the input side, the cell values on
the output side.

- Final phase only, as `w` (`w.phase`); without the layer `arrays` the
  step is `ack.layer`.
- Checks: every array an array atom, listed once; every read a `select`
  of a listed array, V an atom of the cell sort, J of the index sort, a
  read listed once, a cell of one array (`ack.def`); two reads of one cell
  have J decided equal (`ack.pair`); body is a with the reads replaced: a
  parallel walk that fails on an array atom outside a listed read or a
  cell value on the input side (`ack.shape`, `ack.occurs`); b is
  `and(body, lemmas)` (`ack.shape`); every lemma is `not(E) or F` or
  `E => F`, E `= p q` or `ptr-eq p q` with p, q the J of two distinct
  cells of one array (the same node or decided equal), F `= V_c V_d`
  (`ack.lemma`); every other pair of cells of one array has J decided
  distinct (`ack.pair`); a has no users (`ack.used`).
- Index decisions: by linear forms (`lin`, pointer index operators read
  by their definitions): equal when J_c - J_d is 0, distinct when its
  constant has a one in the low t bits, t the least trailing-zero count of
  its coefficients.
- Effect: a weak edge a -> b hiding the arrays on the input side and the
  cell values on the output side.

`q`: the claim; the last step.

- Checks: `in` and `out` of one length, every input root defined
  (`q.shape`); every output root not killed (`q.dead`); `in[i]` and
  `out[i]` in one class (`q.class`). A step after `q` is `log.order`; so
  is a log without `q`.
- With `w` steps, `in[i]` and `out[i]` are in one class, or the walk from
  the class of `in[i]` along weak edges reaches the class of `out[i]`
  without meeting a class twice (`q.class` otherwise); the labels on the
  walk are root i's hidden atoms X_i. Then (`q.hidden` otherwise): the
  X_i are pairwise disjoint; no symbol of X_i occurs in the `d` structure
  of another root's `in[j]`; no hidden symbol occurs in the current
  structure of an output root or in the `d` structure of a node of a
  premise that `q` lists. The claim of such a log: under every
  interpretation the input implies the output, and every interpretation
  that satisfies the output agrees, outside the hidden atoms, with one
  that satisfies the input (output <=> exists hidden . input). The tools
  print the hidden atoms as `hidden: name:sort ...`.
- With `ack` steps, the cell values Y_i of root i's walk are hidden on
  the output side: the Y_i are pairwise disjoint, no symbol of Y_i occurs
  in another root's output, and none occurs in an input root
  (`q.hidden`). The claim: under every interpretation, the output holds
  for some cell values iff the input holds for some arrays (exists
  hidden-out . output <=> exists hidden . input). The tools print the
  cell values as `hidden-out: name:sort ...`.
- The claim of the log: the input term file is equivalent to the output
  term file (section 1, "Semantics"), where the input file's roots are,
  in order and as trees, the `d` structure of the roots `in`, and the
  output file's roots are, in order and as trees, the current structure
  of the roots `out` (the structure after the patches).

`assume` and `oblige` are lists of `[name, node, ...]`: the premises of
a rule program. `sea-arena-replay` collects them and requires `q` to list
every premise a step used (`q.premise`). The classes decide plain
equalities and read no premise; the elaborated log has none.

### The checker's state

A checker of the arena log keeps the nodes (each `d` step's operator,
sort, parameters and arguments, immutable), the killed nodes, a
union-find over node ids closed under congruence, the current structure
(each live node's current arguments and users) and the stated facts.

Congruence: two nodes are congruent when they have one signature,
(operator, parameters, classes of the arguments). The parameter of a
numeral is its (value mod 2^w, sort); of an atom its (name, sort); of a
foreign node its (name, sort), so the result sort is part of the
function symbol; of an extract its bounds; of an extension its sort. `iff` has
the signature of `=`. Structurally equal `d` nodes fall into one class;
a log need not hash-cons.

The patches are not in the log: after `e a b` the checker moves every
current use of a to b itself, and after `x n into v` every current use
of n to v. Every current argument is then equal to the argument its `d`
step named, by the facts, so the current structure of an output root is
a term equal to that root.

### Rule classes

The class of an `e` step is its `class` field when that is a nonempty
string, else the first dot-separated component of `rule`. It is one of
`cong`, `eval`, `ac(op)`, `lin`, `slice`, `bool`, `subst`, `cmp` (a lower-case
name with an optional parenthesized parameter). Another class is
`e.rule-unknown`, unless the step's rule label is given to
`--allow-unchecked`: then the step is trusted and counted, and the
verdict is `partial`. `sea-arena-replay` accepts any parenthesized
parameter here and counts the step; `sea-arena-elab` refuses an `ac` of
another operator (`elab.unsupported`).

Each class decides that a = b holds under every interpretation; none
reads the rule label. A class step must be valid. Which valid steps a
checker proves depends on it: sea-arena-vcheck runs the procedures of
docs/Proof.md and then a SAT fallback within its conflict limit.

- `cong`: a and b are already in one class.
- `eval`: both sides have one constant value: a node's value is its
  class's constant, or its operator applied to its arguments' values
  (section 1), an `ite` taking the branch its constant condition picks.
- `ac(op)`, op one of `and`, `or`, `xor`, `bvadd`, `bvmul`, `bvand`,
  `bvor`, `bvxor`: both sides flattened through op, numerals folded, and
  compared under op's laws (unit, zero, idempotence, cancellation of
  pairs, x with not x).
- `lin`: linear forms mod 2^w through `bvadd`, `bvsub`, `bvneg`, `bvnot`
  (read as -x - 1) and `bvmul` by a numeral; for an equation, its value
  or an equation with the same form.
- `slice`: segment lists through `concat`, `extract` and the extensions;
  for Boolean sides, each `true`, `false` or an equation with a constant
  side, read bit by bit as literals on the bits of the other side
  (docs/Proof.md, slice).
- `bool`: Boolean reasoning over the atoms of both sides, with the push
  of an equation into an `ite`.
- `subst`: and(a_1..a_n) = and(b_1..b_n) by substitution of the defining
  conjunct a_k, k given by `adv`. With `adv` [k_1 .. k_m], m >= 2 (batch
  subst; the list order is the witness order), the hypotheses are read
  from b's conjuncts b_kj; each a_kj equals b_kj under the hypotheses
  before it in witness order, every conjunct under all of them.
- `cmp`: not / and / or of comparisons (an order, `=` or `distinct`) of
  numerals with views of one base term t (t, t plus a numeral, an
  extract of either), decided over every value of t.

docs/Proof.md, "The verified classes", states each procedure as the
certified checker runs it on an elaborated log. `sea-arena-replay`
checks `cong` and `eval` and counts the other classes; `sea-arena-elab`
turns `cong` into `c` and `t` steps and passes the other classes on
(section 3).

### Sorts fixed by the term files

With the claim's term files, a checker reads both files before the log
and, for each `d` step of an atom or a foreign node:

- if the node, with its arguments, is a tree of the files, its sort is
  the files' sort of that tree: `?` becomes that sort and another sort is
  `d.sort`; a tree that the files give two sorts leaves `?` unfixed;
- otherwise, for a foreign node, its sort is the result sort of its
  function symbol in the files when the files have exactly one for its
  name and argument sorts (`?` becomes it; a sort that is not among the
  files' is `d.sort`);
- a `?` that neither fixes is `d.sort`.

Every node of the log then has a known sort.

### The input by reference

The log can refer to the input file instead of defining the input again.
The header then names the file and its hash:

```
{"t":"arena","version":1,"rules":"fnv1a64:...","input":"ex.in.terms","input-hash":"sha256:0c6a..."}
```

The log has no `d` step of the input. The checker reads the file given
as `--input`, checks that its SHA-256, written `sha256:` and 64
lower-case hex digits, is `input-hash` (`log.input-hash` otherwise, and
when `--input` is missing), and takes its node lines as the log's first
`d` steps. The name in the header is for the reader of the log; the
hash is what binds.

The input roots are then bound by ids: `q.in[i]` must be the file's i-th
root id (`q.bind-in` otherwise, even when another node has the same
tree). For an input defined inline in the log, trees are compared.

### The direct path

`sea-arena-vcheck --arena` checks an arena log without congruence
closure (docs/Proof.md, "Direct checking"). It accepts a log of this
section when, in addition, every equality a step relies on is in the log
before the step:

- a merge `x n into v`: n and v have one head (operator, parameters,
  `iff` as `=`, sort) and their current arguments are pairwise the same
  node or joined by forward edges (`fast.merge` otherwise). The forward
  edges are a -> b for each `e a b` and each merge `x a into b` so far;
  two nodes are joined when some node is reached from both. A merge
  that needs an inner merge first (two duplicates below it) comes after
  that merge;
- a `cong` step: the same condition for a and b (`fast.cong`);
- `q`: each output root is its input root or reached from it through
  forward edges and the weak edges of `w` steps (a weak edge leaves a
  node the forward edges reach; `fast.q` otherwise);
- an `ack` step: `log.layer` (the elaborated path checks it);
- a `w` step: checked by the certified checker's walk over the current
  structure (section 3, "Drops"): the kinds are `w.def`,
  `w.occurs` and `w.walk` (where the arena checkers distinguish
  `w.shape`, `w.occurs` and `w.polarity`); a second `w` step out of a
  node or the nodes forward edges join it is `w.shape`, a used a
  `w.used`, an `e` or `f` step after a `w` step `w.phase`; at `q` the
  checks of the hidden atoms (`q.hidden`), with the output roots read
  through the current structure;
- a class step: its class or the fallback decides it on the current
  structure, nodes compared by identity. With the fallback a rejection
  is `e.class` (exit code 1); with `--no-fallback` it is `fast.class`
  (exit code 5).

The `e.cycle` rule of the `e` step is checked only with `--cycle-check`:
the direct path's soundness does not use it (a cycle below an output root
fails the binding).

How a log starts is free: the input may have duplicate nodes. Before a
step relies on two of them being equal, the log merges them (a
strash is a sequence of merges). The `fast.*` kinds are exit code 5 of
sea-arena-vcheck, "outside the fast path": the elaborated path
(sea-arena-elab, then sea-arena-vcheck) decides such a log. Logs
written by the arena rewriter satisfy these rules (bottom-up merges with
identical current arguments, a hash-consed import).

## 3. The elaborated log, version 1 (and 2)

The elaborated log states what a checker of the arena log works out: every
equality by congruence, every chain of equalities and every patch. It is
checked in one pass without a union-find, a congruence closure or a
current structure. `sea-arena-elab` writes it (docs/ElaboratedLog.md);
`sea-arena-vcheck` and `sea-arena-echeck` check it.

### Lines

JSON lines, read as the arena log's (section 2, "Lines"). The header is
`"t":"arena-elab"` and `"version":1`, with the pair `"input"`,
`"input-hash"` when the log refers to its input term file ("The input").
Keys a step does not use are ignored.

Nodes and facts have separate ids. Node ids of the input stay; the
a version's id need only be fresh; `sea-arena-elab` gives versions ids above
the largest input id.
Fact ids are implicit: every step of kind `v`, `c`, `t`, `e` or `f`
states the next fact, 0, 1, 2, ... in log order. A citation is a fact
id, or -1 for the trivial equality of a node with itself. Every step
cites only earlier facts and names only earlier nodes.

### Steps

| step | fields | check | states |
|---|---|---|---|
| `d` | `id op sort args`, `text val hi lo opaque` as in the arena log | as an arena `d` step: fresh id, known operator and arity, defined arguments, a known sort that fits ("Sorts") | node `id` |
| `v` | `id of args by` | `id` is a fresh node with the head of node `of` and the arguments `args`; it is d-checked like a `d` step; `by[j]` proves `args(of)[j] = args[j]` | node `id`; fact `of = id` |
| `c` | `a b args` | a and b have one head (`iff` as `=`) and arity; `args[j]` proves `args(a)[j] = args(b)[j]` | fact `a = b` |
| `t` | `a b chain` | a and b have one sort; the chain walks from a to b: each cited fact `x = y` (either way) continues at the node reached so far | fact `a = b` |
| `e` | `a b class`, optional `rule rid adv hints view` | a and b have one sort; the class is one of "Classes"; each view entry is proved; the class decides a = b over the view | fact `a = b` |
| `f` | `atom args ints class`, optional `rule hints view` | the class is `lin`; the atom and its nodes and integers as in the arena log; the arguments are bit-vectors of one width; the class decides the atom over the view | the atom |
| `w` | `a b e var`, or `a b defs` with `defs` a list of `[e, var]`; optional `rule` | below ("Drops") | a weak fact a -> b hiding the atoms |
| `ack` | `a b body arrays reads lemmas` | as the arena `ack` step (section 2) on the `d` / `v` structure | a weak fact a -> b hiding the arrays (input side) and the cell values (output side) |
| `q` | `in out by` | `in[i]` and `out[i]` have one sort; `by[i]` proves `in[i] = out[i]`, or is a weak fact from `in[i]` to `out[i]`; the binding ("The binding"); with weak facts the checks of "Drops" | the claim |

The head of a node is its operator, its sort and its parameters: an
atom's name, a numeral's value mod 2^w, an extract's bounds, a foreign
operator's name. A `v` step copies the head of `of`, so a version can
only be a re-definition with other arguments.

`val` is a decimal (a JSON string or number, as in the arena log); the
numeral is its value mod 2^w. `rule` is a label and is not read. A hint
of an `e` or `f` step cites any earlier fact, an equality or an `f`
atom; the `bool` class reads the `f` atoms its hints cite. An `f` atom
is not an equality: it cannot be cited by `c`, `t`, `v`, `q` or a view
entry.

A `t` step may cite weak facts in its chain: a weak fact x -> y continues
only from x (equalities either way); the step then states the weak fact
a -> b hiding the atoms of the weak facts it cites. A weak fact is cited
only by `t` and `q` (elsewhere it is no equality: `el.fact` or
`el.cite`).

### Drops

A `w` step of the elaborated log relates two nodes by their `d` / `v`
structure: b is a with the definitions e_j replaced by a `true` node at
positive positions, where each e_j is `= p q` or `iff p q` with p or q
the atom node `var_j`. The walk compares a and b in parallel: a pair (u,
v) holds when u is one of the e_j at a positive position and v is
`true`; when u and v are one node without a dropped symbol; or when they
have one operator and sort, the operator is `and`, `or` (arguments keep
the polarity), `not` (flips it), `=>` (the antecedent flips, the
consequent keeps) or a Boolean `ite` (one condition node without a
dropped symbol; the branches keep), and the arguments hold pairwise. So
b has no dropped symbol and a has none outside the e_j. The dropped
symbols are pairwise distinct (`w.def`) and occur in no term t_j
(`w.occurs`). The log's root drop-def is the case and(.., e, ..) ->
and(.., true, ..); the elaborator writes the `w` step over the versions
of the arena log's a and b (their current structure), and the q chains
through them.

At `q`, with X_i the atoms hidden by root i's fact: the X_i are pairwise
disjoint, no atom of X_i occurs in another root's input root, and no
hidden atom occurs in an output root (`q.hidden`). The claim is then
the one of a log with drops (section 2, `q`). The elaborated log has no
premises.

An `ack` fact is a weak fact with hidden atoms on both sides; at `q` the
output-side atoms of each root are disjoint from the other roots' and
occur in no other output root and no input root (`q.hidden`), and the
claim is exists hidden-out . output <=> exists hidden . input.
`sea-arena-vcheck` checks an `ack` step with the kinds `ack.def`,
`ack.shape` (the walk: an array outside a listed read, a cell value on
the input side, or body not a with the reads replaced), `ack.lemma` and
`ack.pair`; the index decision is lin's (section 2, `ack`).

`sea-arena-vcheck` does not check the final phase (`w.phase`), that a
has no users (`w.used`, `ack.used`) or that one weak edge leaves a class: the arena
checkers (`sea-arena-replay`, `sea-arena-elab`) check them, and the
proof of the claim does not need them.

Rejections: `el.node` (a node that is not defined), `el.fact` (a
citation that is not an earlier fact, or an `f` atom where an equality
is needed), `el.cite` (a fact that does not prove the pair it is cited
for), `el.refl` (-1 cited for two different nodes), `el.cong` (a `c` or
`v` step whose heads, arity or argument facts do not fit), `el.trans` (a
chain that is empty or does not lead from a to b), `el.view`, `el.sort`,
`el.class`, `el.cycle`, the classes' kinds (`e.eval`, ...), `e.class` (sea-arena-vcheck), `q.shape`,
`q.bind-in`, `q.bind-out`, `q.hidden`, `w.def`, `w.occurs`, `w.walk`, `log.format`, `log.order`, `log.input-hash`,
`terms.format`, `ack.def`, `ack.shape`, `ack.lemma`, `ack.pair`, and the kinds of the `d` checks.

### Sorts

Every node of an elaborated log has a known sort: `bool`, `bv<w>` or
`other`. A `d` step with sort `?` is `d.sort`, whatever its operator.
The `d` checks are the sort rules of section 1. A `v` step is d-checked
the same way, with the sort of its `of`.

Every equality relates two nodes of one sort: the sides of `e` and `t`
steps, `c` steps (the sort is in the head) and `v` steps (the version has
the sort of `of`), view entries (node and handle) and `q`'s roots;
otherwise `el.sort`. The `eval` class compares the pairs (sort, value) of
its sides. So no fact relates `255 : bv8` to `255 : bv16`.

### Classes

The class of an `e` step is one of `ac(op)` (op one of `and`, `or`,
`xor`, `bvadd`, `bvmul`, `bvand`, `bvor`, `bvxor`), `lin`, `slice`,
`bool`, `subst`, `cmp`, `eval`; of an `f` step, `lin`. Anything else is
`el.class`: congruence is not a class here (it is `c` and `t` steps), and
there is no unchecked label.

### Views

A class reads its terms through its step's `view`, a flat list of
triples `node, handle, fact`, where the fact proves `node = handle`;
node and handle have one sort, and a node is at most once in a view
(`el.view`). `read(n)` is the handle of n if n is in the view, else n.
The class starts at `read(a)` and `read(b)`; the arguments of a node m it
opens are `read` of the `d` (or `v`) arguments of m; it compares nodes by
identity of `read`; a node's constant is its own literal (`num`, `true`,
`false`) after `read`.

Reading must be well-founded: the nodes opened from a step's sides must
not lead back to a node being read (a view entry `x -> bvand(x, x)` would
make x's term infinite); such a view is `el.cycle`. Since each view entry
is a proved equality, the term a class reads equals the node's term.

### The claim and the binding

The claim of a checked log: the input term file is equivalent to the
output term file. The checker needs both files (`--input IN.terms
--output OUT.terms`); without them there is no claim (`--unbound` checks
the steps alone and says so). After `q`:

- the output file's roots are, in number and in order, the trees of
  `out[i]` (operator, sort, parameters, arguments, recursively through
  `d` and `v` arguments; ids and sharing do not matter); otherwise
  `q.bind-out`;
- the input file's roots are, in the same way, the trees of `in[i]`
  (`q.bind-in`). With the input by reference, `in[i]` must be the file's
  i-th root node itself (its id).

The term of a node is its `d` or `v` structure, so `in[i]` and `out[i]`
may each be a `d` node or a `v` node; the binding compares the term, not
how it is defined.

### The input

A log that refers to its input term file has `input` and `input-hash` in
its header, as the arena log ("The input by reference"), and no `d` step
of the file's nodes. The checker checks the hash (`log.input-hash`),
reads the file (`terms.format`) and takes its node lines as the first
`d` steps, with the checks of a `d` step. A log that defines its input
keeps the `d` steps.

## Kinds of the certified checker

`sea-arena-vcheck` and `sea-arena-solve` check the `d` steps of an
elaborated log (vcheck) and the node lines of the term files with the
sort rules of `ArenaReplay/Sem` (`opOk`, docs/Semantics.md), which are
the rules of section 1. In the `d` and `v` steps of an elaborated log
they name a redefined id `d.id`, an argument that is not defined before
`d.arg` and an unknown operator `d.op`, where the other tools say
`d.redefined`, `d.dead-arg` and `d.arity`. In a term file they report
these three as `terms.format`. A wrong arity or sort is `d.sort` in
both. A `w` step whose parallel walk fails (b is not a with the
definitions replaced by `true` at positive positions, or a dropped atom
occurs outside them) is `w.walk`; the arena checkers name the cases
`w.shape`, `w.occurs` and `w.polarity`. A class step (`e` or `f`) that the class procedure and the
fallback both reject is `e.class`.
With `--arena` (the arena log itself) the kinds are those of section 2
for the steps' format, the d checks of M0 (`d.redefined`, `d.arity`, `d.op`,
`d.dead-arg`, `d.sort`, the sorts fixed by the term files) with the sort
rules of `Sem` behind them, `q.bind-in` / `q.bind-out` for the binding,
`e.class` for a class step the class and the fallback reject (`fast.class`
with `--no-fallback`), `e.cycle` only with `--cycle-check`, and
`fast.merge`, `fast.cong`, `fast.q` for a step outside
the direct path's rules ("The direct path").

## Limits of these tools

Where the tools accept less than the formats allow, they stop with a
`limit.*` kind. The kind says that the input is outside what the tool
represents, not that the log is wrong; `sea-arena-vcheck` (with or
without `--arena`) prints it with `verdict: rejected` and exit code 1:

- `limit.width`: a sort `bv<w>` or an extract bound of 2^31 - 1 or more.
  `sea-arena-replay`, `sea-arena-echeck`, `sea-arena-elab`,
  `sea-arena-vcheck` and `sea-arena-solve` refuse a sort of that width
  when they read the file, before any computation (an extract bound is
  checked when the step is checked);
- `limit.id`: a node or fact id far beyond the ids defined so far (more
  than twice their number plus 2^22);
- `limit.name`: a quoted name in a term file that is not UTF-8.

`sea-arena-replay` does not bind the roots of `q` to the term files; it
reads the files for the sorts they fix and for the input by reference.
None of the tools replays the rewriter's rule programs (`rules`, `rid`,
`bind`).

- `sea-arena-echeck` counts `w` steps without checking them and does not
  run the checks of "Drops" at `q` (verdict `partial`).
- `sea-arena-echeck` counts `ack` steps without checking them (verdict
  `partial`), and does not read array sorts in term files: a bound
  arrays log is `d.sort` at `q` (`--unbound` reads it).
- `sea-arena-replay` and `sea-arena-elab` decide the index pairs of an
  `ack` step by the classes and the linear difference (`lin`), the
  pointer operators of bit-vector value read by their definitions as in
  `sea-arena-vcheck`; they do not erase pointer operators below other
  nodes (arena-check.py does): with the layer ptr-erasure a pair they
  leave undecided is counted as `unchecked.m0: ack.pair` instead of
  rejected (`sea-arena-vcheck` decides it or rejects the log).
- The elaborator's `elab.kept` line does not count `w` steps.
- `sea-arena-echeck` checks only `eval`; it counts ac/lin/slice/bool/subst/cmp
  `e` steps and `f` steps without checking them (verdict `partial`).
- `sea-arena-elab` does not bind `q` to the term files either.
- `sea-arena-echeck` accepts a foreign `d` step without arguments in an
  elaborated log (`sea-arena-vcheck`: `d.sort`).
