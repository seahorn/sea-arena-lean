# Logs of a sea-mlir release

`programs/` holds small sea programs. The header of each names its
answer (`// expect: sat|unsat`) and the `sea-vc` flags of each mode that
writes a certificate log (`scripts/sea-mlir-compat.py`):

| mode | sea-vc options | log |
|---|---|---|
| `arena` | `--solver=arena --arena-log=P` | version 1, layer bv; on the direct path |
| `rewrite-log` | `--simplify --rewrite-log=P` | version 1, or 2 with the layer ptr-erasure |
| `rewrite-log-arrays` | `--simplify --simplify-arrays --simplify-ackermann --rewrite-log-arrays --rewrite-log=P` | version 2 with the layer arrays |

`// expect-solve:` names the verdict of `sea-arena-solve` on the output
when it differs from the answer, for all modes or per mode
(`rewrite-log=uninterpreted-sat`: the output of mem-sat in that mode
keeps `select` of a memory, a foreign app).

`logs/` holds the logs and term files that the `sea-vc` of the sea-mlir
0.12.0 binary release wrote for them (`<program>.<mode>.log`,
`.in.terms`, `.out.terms`): 18 logs, all three modes. The options are
hidden (`sea-vc --help-hidden`). In the mode `arena`, memory programs
are lowered to bit-vectors before the rewrite, so those logs have no
pointer or array operators; the modes `rewrite-log` and
`rewrite-log-arrays` keep them (layers ptr-erasure and arrays) and are
checked through `sea-arena-elab`. Releases before 0.12.0 write the mode
`arena` only.

`just test` checks the committed logs (`sea-mlir-compat.py --fixtures`)
and fails when a program that names one of the three modes has no log
here. The workflow `sea-mlir.yml` writes them again with the latest
sea-mlir release and checks them with the tools of the commit; a release
whose `sea-vc` cannot write one of these modes fails it. To rewrite
`logs/` from a release:

```sh
python3 scripts/sea-mlir-compat.py --sea-mlir <extracted sea-mlir tarball> --out build/compat
cp build/compat/*.log build/compat/*.in.terms build/compat/*.out.terms tests/sea-mlir/logs/
```
