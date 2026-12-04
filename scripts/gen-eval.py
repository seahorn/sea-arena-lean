#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Write a log of eval steps over every operator the eval class folds, with
the expected values computed by arena-check.py's eval_op (the oracle).

  gen-eval.py --checker arena-check.py OUT.log [--seed N] [--n PER_OP]

Widths 1-9, 16, 63, 64, 65 and 128; numerals of both signs and edge values
(0, 1, all ones, the sign bit). Every step must be accepted.
"""

import argparse
import importlib.util
import json
import random

BV2 = ["bvsub", "bvudiv", "bvsdiv", "bvurem", "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr"]
NARY = ["bvadd", "bvmul", "bvand", "bvor", "bvxor"]
CMP = ["bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"]
WIDTHS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 63, 64, 65, 128]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", required=True)
    ap.add_argument("out")
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--n", type=int, default=6)
    a = ap.parse_args()
    spec = importlib.util.spec_from_file_location("ac", a.checker)
    ac = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ac)
    rnd = random.Random(a.seed)
    lines = [{"t": "arena", "version": 1}]
    nid = [0]
    fid = [0]

    def d(op, sort, args=(), **kw):
        o = {"t": "d", "id": nid[0], "op": op, "sort": sort, "args": list(args)}
        o.update(kw)
        lines.append(o)
        nid[0] += 1
        return o["id"]

    def num(w, v):
        return d("num", "bv%d" % w, val=str(v))

    def val(w):
        m = (1 << w) - 1
        return rnd.choice([0, 1, m, 1 << (w - 1), rnd.randint(0, m), -rnd.randint(1, m + 1),
                           rnd.randint(0, m) + (1 << w)])

    def claim(n, v, sort):
        if sort == "bool":
            b = d("true" if v else "false", "bool")
        else:
            b = num(int(sort[2:]), v)
        lines.append({"t": "e", "id": fid[0], "a": n, "b": b, "rule": "eval.gen", "hints": []})
        fid[0] += 1

    m = lambda w: (1 << w) - 1  # noqa: E731
    for w in WIDTHS:
        for _ in range(a.n):
            xs = [val(w) for _ in range(3)]
            ids = [num(w, x) for x in xs]
            vs = [x & m(w) for x in xs]
            for op in BV2:
                n = d(op, "bv%d" % w, ids[:2])
                claim(n, ac.eval_op(op, w, vs[:2], [w, w]), "bv%d" % w)
            for op in NARY:
                n = d(op, "bv%d" % w, ids)
                claim(n, ac.eval_op(op, w, vs, [w] * 3), "bv%d" % w)
            for op in ("bvnot", "bvneg"):
                n = d(op, "bv%d" % w, ids[:1])
                claim(n, ac.eval_op(op, w, vs[:1], [w]), "bv%d" % w)
            for op in CMP:
                n = d(op, "bool", ids[:2])
                claim(n, ac.eval_op(op, None, vs[:2], [w, w]), "bool")
            for op in ("=", "distinct"):
                n = d(op, "bool", [ids[0], ids[rnd.choice([0, 1])]])
                lv = [vs[0], vs[[0, 1][lines[-1]["args"][1] == ids[1]]]]
                claim(n, ac.eval_op(op, None, lv, [w, w]), "bool")
            hi = rnd.randint(0, w - 1)
            lo = rnd.randint(0, hi)
            n = d("extract", "bv%d" % (hi - lo + 1), ids[:1], hi=hi, lo=lo)
            claim(n, ac.eval_op("extract", hi - lo + 1, vs[:1], [w], (hi, lo)), "bv%d" % (hi - lo + 1))
            k = rnd.randint(0, 5)
            for op in ("zero_extend", "sign_extend"):
                n = d(op, "bv%d" % (w + k), ids[:1])
                claim(n, ac.eval_op(op, w + k, vs[:1], [w], w + k), "bv%d" % (w + k))
            n = d("concat", "bv%d" % (2 * w), ids[:2])
            claim(n, ac.eval_op("concat", 2 * w, vs[:2], [w, w]), "bv%d" % (2 * w))
            c = d("bvult", "bool", ids[:2])
            n = d("ite", "bv%d" % w, [c, ids[1], ids[2]])
            claim(n, vs[1] if ac.eval_op("bvult", None, vs[:2], [w, w]) else vs[2], "bv%d" % w)
    ps = [d(rnd.choice(["true", "false"]), "bool") for _ in range(4)]
    bv = [lines[p + 1]["op"] == "true" for p in range(len(lines) - 5, len(lines) - 1)]
    for op, ar in (("not", 1), ("and", 3), ("or", 3), ("xor", 3), ("=>", 2), ("iff", 2)):
        n = d(op, "bool", ps[:ar])
        claim(n, ac.eval_op(op, None, bv[:ar], []), "bool")
    t = d("true", "bool")
    lines.append({"t": "q", "in": [t], "out": [t]})
    with open(a.out, "w") as f:
        for o in lines:
            f.write(json.dumps(o, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
