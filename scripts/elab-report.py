#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Summary of an elaboration sweep (scripts/elab-sweep.py).

  elab-report.py OUT_DIR [--m0 M0_SWEEP_DIR]

Per log it reads <name>.elab-out, .echeck-out, .view-out (and the M0
replay's <name>.out from --m0) and prints: verdict agreement, elaboration
time, elaborated size vs the original, kept fraction of the untrimmed
elaborated steps, the elaborated checker's time vs M0's, and the views.
"""

import argparse
import os
import re
import statistics


def kv(path):
    d = {}
    if not os.path.exists(path):
        return d
    for l in open(path):
        k, _, v = l.rstrip("\n").partition(": ")
        d.setdefault(k, v)
    return d


def fields(s):
    return {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", s or "")}


def pct(xs, p):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(p * len(xs)))] if xs else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--m0")
    a = ap.parse_args()
    names = sorted(f[:-9] for f in os.listdir(a.out) if f.endswith(".elab-out"))
    rows = []
    bad = []
    unbound = []
    views = {}
    for n in names:
        e = kv(os.path.join(a.out, n + ".elab-out"))
        c = kv(os.path.join(a.out, n + ".echeck-out"))
        v = kv(os.path.join(a.out, n + ".view-out"))
        m = kv(os.path.join(a.m0, n + ".out")) if a.m0 else {}
        if e.get("verdict") != "elaborated":
            bad.append("%s: elab %s %s" % (n, e.get("verdict"), e.get("error", "")))
            continue
        if c.get("verdict") == "unbound" or (c.get("verdict") == "partial" and c.get("binding", "none").startswith("none")):
            # no claim: not an accepted bound log (elab-sweep.py checks
            # with --unbound when a log has no term files)
            unbound.append(n)
        elif c.get("verdict") != "partial" or "binding" not in c:
            bad.append("%s: echeck %s %s" % (n, c.get("verdict"), c.get("error", "")))
        if a.m0 and m.get("verdict") != "partial":
            bad.append("%s: m0 %s, elaborated partial" % (n, m.get("verdict")))
        if v:
            if v.get("view") != "ok":
                bad.append("%s: view %s" % (n, v.get("view")))
            for k, val in v.items():
                if k.startswith("view."):
                    f = fields(val)
                    t = views.setdefault(k[5:], [0, 0])
                    t[0] += f.get("ok", 0)
                    t[1] += f.get("fail", 0)
        inp = fields(e.get("input"))
        allk = fields(e.get("elab.all"))
        kept = fields(e.get("elab.kept"))
        rows.append(dict(
            name=n, bin=inp["bytes"], bout=int(e["elab.bytes"]),
            sin=sum(inp[k] for k in ("d", "e", "x", "f")) + 1,
            sall=sum(allk[k] for k in ("d", "e", "c", "t", "f", "q")),
            skept=sum(kept[k] for k in ("d", "e", "c", "t", "f", "q")),
            kept=kept, allk=allk,
            telab=float(e["time.elab"]) + float(e["time.read"]) + float(e["time.trim"]) + float(e["time.write"]),
            tchk=float(c.get("time.check", 0)) + float(c.get("time.read", 0)),
            wall_e=float(e.get("time.wall", 0)), wall_c=float(c.get("time.wall", 0)),
            rss_e=int(e.get("mem.rss-kb", 0)), rss_c=int(c.get("mem.rss-kb", 0)),
            tm0=float(m.get("time.check", 0)) + float(m.get("time.read", 0)) if m else None,
            views=fields(e.get("elab.views"))))
    accepted = len(rows) - len(unbound) - len([b for b in bad if ": echeck " in b])  # rejected or without a binding line
    print("logs: %d  elaborated: %d  accepted (bound): %d  unbound (no claim): %d  problems: %d" % (
        len(names), len(rows), accepted, len(unbound), len(bad)))
    for u in unbound[:20]:
        print("unbound: " + u)
    for b in bad[:20]:
        print("problem: " + b)
    if not rows:
        return 1
    tot = lambda k: sum(r[k] for r in rows)
    print("bytes: in %.1f MB, elaborated %.1f MB, ratio %.2f (per log median %.2f, p90 %.2f, max %.2f)" % (
        tot("bin") / 1e6, tot("bout") / 1e6, tot("bout") / tot("bin"),
        statistics.median(r["bout"] / r["bin"] for r in rows),
        pct([r["bout"] / r["bin"] for r in rows], 0.9), max(r["bout"] / r["bin"] for r in rows)))
    print("steps: in %d, elaborated untrimmed %d, kept %d (kept/untrimmed %.3f; per log min %.3f median %.3f)" % (
        tot("sin"), tot("sall"), tot("skept"), tot("skept") / tot("sall"),
        min(r["skept"] / r["sall"] for r in rows), statistics.median(r["skept"] / r["sall"] for r in rows)))
    ks = {}
    ka = {}
    for r in rows:
        for k, v in r["kept"].items():
            ks[k] = ks.get(k, 0) + v
        for k, v in r["allk"].items():
            ka[k] = ka.get(k, 0) + v
    print("kept by kind: " + " ".join("%s=%d/%d" % (k, ks.get(k, 0), ka.get(k, 0)) for k in sorted(ka)))
    vs = {}
    for r in rows:
        for k, v in r["views"].items():
            vs[k] = vs.get(k, 0) + v
    print("views: " + " ".join("%s=%d" % kv_ for kv_ in sorted(vs.items())))
    big = max(rows, key=lambda r: r["bin"])
    print("time: elab total %.1f s (largest log %s: %.2f s, %d MB); echeck total %.1f s (largest %.2f s, %d MB)" % (
        tot("telab"), big["name"], big["telab"], big["rss_e"] // 1024, tot("tchk"), big["tchk"], big["rss_c"] // 1024))
    if a.m0:
        print("time: M0 replay total %.1f s (largest %.2f s); echeck/M0 %.2f" % (
            sum(r["tm0"] or 0 for r in rows), big["tm0"] or 0, tot("tchk") / max(1e-9, sum(r["tm0"] or 0 for r in rows))))
    print("largest: in %.1f MB -> %.1f MB, steps kept %d of %d" % (big["bin"] / 1e6, big["bout"] / 1e6, big["skept"], big["sall"]))
    for k in sorted(views):
        print("view.%s: ok=%d fail=%d" % (k, views[k][0], views[k][1]))
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
