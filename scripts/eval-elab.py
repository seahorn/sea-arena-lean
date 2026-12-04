#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""An elaborated log of eval steps from an arena log of eval steps
(tests/logs/ok-eval-ops.log: every operator, values from arena-check.py's
eval_op): its d steps, each e step as an eval step, q over the e steps'
sides (no term files: check with --unbound). --wrong changes the value of
the literal side of the first bvshl step (the result must be rejected).

  eval-elab.py LOG OUT [--wrong]
"""

import json
import sys


def main():
    src, out = sys.argv[1], sys.argv[2]
    wrong = "--wrong" in sys.argv[3:]
    lines = [json.loads(l) for l in open(src)][1:]
    if wrong:
        shl = next(o["id"] for o in lines if o["t"] == "d" and o["op"] == "bvshl")
        e = next(o for o in lines if o["t"] == "e" and o["a"] == shl)
        b = next(o for o in lines if o["t"] == "d" and o["id"] == e["b"])
        w = int(b["sort"][2:])
        b["val"] = str((int(b["val"]) + 1) % 2 ** w)
    ins, outs, by = [], [], []
    with open(out, "w") as f:
        f.write('{"t":"arena-elab","version":1}\n')
        for o in lines:
            if o["t"] == "d":
                f.write(json.dumps(o, separators=(",", ":")) + "\n")
            elif o["t"] == "e":
                f.write(json.dumps({"t": "e", "a": o["a"], "b": o["b"], "class": "eval", "rule": o["rule"]},
                                   separators=(",", ":")) + "\n")
                ins.append(o["a"]); outs.append(o["b"]); by.append(len(by))
        f.write(json.dumps({"t": "q", "in": ins, "out": outs, "by": by}, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
