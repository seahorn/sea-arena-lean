# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The fallback's operator tests (tests/elab/fb-ops.elab, rej-fb-<op>.elab).

  mk-fb-tests.py OUT_DIR

fb-ops: true identities over every operator group of the encoding that
the class procedures reject (each step is rejected by --no-fallback,
checked by --survey); rej-fb-<op>: a false variant, one per log.
"""
import json, sys

class Log:
    def __init__(s):
        s.lines = [json.dumps({"t": "arena-elab", "version": 1}, separators=(",", ":"))]
        s.ids = {}
        s.n = 0
    def node(s, t, sort):
        # t: ("atom", name) | ("num", v) | (op, [args]) ; sort string
        key = (repr(t), sort)
        if key in s.ids:
            return s.ids[key]
        if t[0] == "atom":
            d = {"t": "d", "id": s.n, "op": "atom", "sort": sort, "text": t[1], "args": []}
        elif t[0] == "num":
            d = {"t": "d", "id": s.n, "op": "num", "sort": sort, "val": str(t[1]), "args": []}
        elif t[0] == "app":
            args = [s.node(a, so) for a, so in t[2]]
            d = {"t": "d", "id": s.n, "op": t[1], "opaque": True, "sort": sort, "args": args}
        else:
            args = [s.node(a, so) for a, so in t[1]]
            d = {"t": "d", "id": s.n, "op": t[0], "sort": sort, "args": args}
            if len(t) == 4:
                d["hi"], d["lo"] = t[2], t[3]
        s.lines.append(json.dumps(d, separators=(",", ":")))
        s.ids[key] = s.n
        s.n += 1
        return s.ids[key]
    def e(s, a, b, sort, cls, rule, hints=None):
        ia, ib = s.node(a, sort), s.node(b, sort)
        d = {"t": "e", "a": ia, "b": ib, "class": cls, "rule": rule}
        if hints:
            d["hints"] = hints
        s.lines.append(json.dumps(d, separators=(",", ":")))
    def raw(s, d):
        s.lines.append(json.dumps(d, separators=(",", ":")))
    def write(s, path):
        s.lines.append(json.dumps({"t": "q", "in": [], "out": [], "by": []}, separators=(",", ":")))
        open(path, "w").write("\n".join(s.lines) + "\n")

B = "bv8"
x = (("atom", "x"), B)
y = (("atom", "y"), B)
def num(v, w=B): return (("num", v), w)
def op(o, *args, sort=B): return ((o, list(args)), sort)
def ext(a, hi, lo): return (("extract", [a], hi, lo), "bv%d" % (hi - lo + 1))
TRUE = (("true", []), "bool")
p = (("atom", "p"), "bool")

# (lhs, rhs, sort, true?) identities that the class procedures do not decide
IDS = [
    ("shl", op("bvshl", x, num(1)), op("bvadd", x, x), B, True),
    ("lshr", op("bvlshr", op("bvshl", x, num(4)), num(4)), op("bvand", x, num(15)), B, True),
    ("ashr", op("bvashr", x, num(7)), op("bvneg", op("bvlshr", x, num(7))), B, True),
    ("udiv", op("bvudiv", x, num(0)), num(255), B, True),
    ("urem", op("bvurem", x, num(1)), num(0), B, True),
    ("sdiv", op("bvsdiv", x, num(255)), op("bvneg", x), B, True),
    ("srem", op("bvsrem", x, num(255)), num(0), B, True),
    ("smod", op("bvsmod", x, num(1)), num(0), B, True),
    ("smod-neg", op("bvsmod", num(251), num(3)), num(1), B, True),
    ("sext", ext(op("sign_extend", x, sort="bv16"), 7, 0), x, B, True),
    ("zext", op("bvult", op("zero_extend", x, sort="bv16"), num(256, "bv16"), sort="bool"), TRUE, "bool", True),
    ("slt", op("bvslt", x, y, sort="bool"), op("bvsgt", y, x, sort="bool"), "bool", True),
    ("sle", op("bvsle", x, x, sort="bool"), TRUE, "bool", True),
    ("ule-ite", op("ite", op("bvule", x, y, sort="bool"), y, x), op("ite", op("bvult", y, x, sort="bool"), x, y), B, True),
    ("concat", op("concat", ext(x, 7, 4), ext(y, 7, 4)), op("bvor", op("bvand", x, num(240)), op("bvlshr", op("bvand", y, num(240)), num(4))), B, True),
    ("eq-comm", op("=", op("bvadd", x, y), op("bvadd", y, x), sort="bool"), TRUE, "bool", True),
    ("distinct", op("distinct", x, op("bvadd", x, num(1)), sort="bool"), TRUE, "bool", True),
]
# false variants (one per log)
BAD = [
    ("shl", op("bvshl", x, num(1)), op("bvadd", x, num(1)), B),
    ("sdiv", op("bvsdiv", x, num(255)), x, B),
    ("smod", op("bvsmod", num(251), num(3)), num(2), B),
    ("sext", op("sign_extend", x, sort="bv16"), op("zero_extend", x, sort="bv16"), "bv16"),
    ("slt", op("bvslt", x, y, sort="bool"), op("bvult", x, y, sort="bool"), "bool"),
    ("udiv", op("bvudiv", x, num(0)), num(0), B),
]

if __name__ == "__main__":
    out = sys.argv[1]
    L = Log()
    for name, a, b, s, _ in IDS:
        L.e(a[0], b[0], s, "bool" if s == "bool" else "lin", "fb." + name)
    L.write(out + "/fb-ops.elab")
    for name, a, b, s in BAD:
        L = Log()
        L.e(a[0], b[0], s, "bool" if s == "bool" else "lin", "fb." + name)
        L.write(out + "/rej-fb-%s.elab" % name)
