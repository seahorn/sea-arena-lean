#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-mlir Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""package-release: the Linux binary tarball of a release (docs/Release.md).

    scripts/package-release.py --axioms AXIOMS.txt --out DIR [--tag vX.Y.Z]

Run after `lake build` and `just axioms` (whose output is AXIOMS.txt) in a
checkout of the release commit, with the pinned toolchain's `lean` on PATH.
Writes DIR/sea-arena-lean-<version>-linux-x86_64.tar.gz and its .sha256
file. The tarball holds:

- bin/: the five executables and the toolchain's CaDiCaL (the tools look
  for `cadical` next to themselves before the toolchain and PATH,
  ArenaReplay/Cadical.lean);
- lib/: the shared libraries of the toolchain that CaDiCaL loads (its
  RUNPATH is $ORIGIN/../lib); the executables need only glibc;
- LICENSE, NOTICE, README.md, licenses/ (CaDiCaL's license, Lean's
  license, the toolchain's third-party licenses, and from
  packaging/licenses the GPL-3 that GMP's LGPL-3 incorporates, libuv's
  license, and the GCC Runtime Library Exception of libatomic);
- SHA256SUMS (sha256sum -c format) and MANIFEST.json: version, commit,
  toolchain, the --version text of every tool, the theorems of
  scripts/axioms.lean with their axioms, the glibc the files need, the
  shared libraries each file loads and the sha256 of every file.

Stops with an error, naming the cause, when the tag and the version
differ, when an executable or the CaDiCaL license is missing, when the
axioms output has a theorem outside the standard axioms, or when a file
loads a shared library that is neither glibc's nor shipped in lib/.
"""

import argparse
import gzip
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TOOLS = ["sea-arena-replay", "sea-arena-elab", "sea-arena-echeck",
         "sea-arena-vcheck", "sea-arena-solve"]
PLATFORM = "linux-x86_64"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# The libraries of glibc (and the kernel's vDSO): the system provides them.
GLIBC_LIBS = re.compile(
    r"^(linux-vdso\.so\.1|ld-linux-x86-64\.so\.2|lib(c|m|dl|pthread|rt|util|resolv)\.so\.\d+)$")


def die(msg):
    print("package-release: " + msg, file=sys.stderr)
    sys.exit(1)


def run(cmd, **kw):
    return subprocess.run(cmd, check=True, capture_output=True, text=True, **kw).stdout


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def lake_version():
    m = re.search(r'^version = "([^"]+)"$', open(os.path.join(ROOT, "lakefile.toml")).read(), re.M)
    if not m:
        die("no version in lakefile.toml")
    return m.group(1)


def toolchain_dir():
    """The prefix of the `lean` on PATH (bin/, lib/, LICENSES)."""
    return run(["lean", "--print-prefix"]).strip()


def parse_axioms(path):
    """[(theorem, [axiom])] of the output of `just axioms` (its other
    lines, lake's, are skipped); every theorem must depend on the standard
    axioms only, and there must be one line per `#print axioms` of
    scripts/axioms.lean."""
    out = []
    for line in open(path):
        line = line.strip()
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line)
        if m:
            ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
            out.append((m.group(1), ax))
            continue
        m = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m:
            out.append((m.group(1), []))
            continue
        if line.startswith("'"):
            die("unexpected line in %s: %s" % (path, line))
    if not out:
        die("no theorem in %s" % path)
    bad = [(t, a) for t, a in out if not set(a) <= STANDARD_AXIOMS]
    if bad:
        die("theorems with non-standard axioms: %s" % bad)
    want = len(re.findall(r"^#print axioms ", open(os.path.join(HERE, "axioms.lean")).read(), re.M))
    if want != len(out):
        die("%s lists %d theorems, scripts/axioms.lean %d" % (path, len(out), want))
    return out


def needed(path):
    """The DT_NEEDED entries and the RUNPATH of an ELF file."""
    d = run(["readelf", "-d", path])
    need = re.findall(r"\(NEEDED\)\s+Shared library: \[([^\]]+)\]", d)
    rp = re.findall(r"\((?:RUNPATH|RPATH)\)\s+Library r(?:un)?path: \[([^\]]+)\]", d)
    return need, (rp[0] if rp else None)


def glibc_needed(path):
    """The highest GLIBC_x.y symbol version an ELF file requires."""
    best = (0, 0)
    for m in re.finditer(r"GLIBC_(\d+)\.(\d+)", run(["readelf", "-V", "-W", path])):
        best = max(best, (int(m.group(1)), int(m.group(2))))
    return best


def cadical_license(licenses):
    """The CaDiCaL section of the toolchain's LICENSES file."""
    text = open(licenses).read()
    rule = "=" * 78
    m = re.search(r"^%s\nCaDiCaL is under the [^\n]*\n%s\n(.*?)(?=^%s\n|\Z)" % (rule, rule, rule),
                  text, re.M | re.S)
    if not m:
        die("no CaDiCaL section in %s" % licenses)
    return m.group(0).rstrip() + "\n"


NOTICE = """sea-arena-lean {version}
Copyright 2026 The sea-mlir Authors (see AUTHORS in the source).
Licensed under the Apache License v2.0 with LLVM Exceptions (LICENSE).

The executables in bin/sea-arena-* are compiled by the Lean {lean}
toolchain and contain its runtime and standard library (licenses/Lean-LICENSE;
licenses/Lean-THIRD-PARTY is the LICENSES file of the toolchain). The
toolchain links two libraries into them statically:

- GMP {gmp} (https://gmplib.org/download/gmp/gmp-{gmp}.tar.xz), under the
  GNU LGPL v3 (in licenses/Lean-THIRD-PARTY), which incorporates the GNU
  GPL v3 (licenses/GPL-3). To link the executables with another GMP,
  replace the toolchain's lib/libgmp.a and rebuild them from the tag
  below (docs/Release.md of the source).
- libuv {libuv} (https://github.com/libuv/libuv/tree/v{libuv}): MIT, with
  BSD-2-Clause and ISC parts (licenses/libuv).

bin/cadical is CaDiCaL {cadical}, the binary shipped with the Lean
toolchain, unchanged. It is under the MIT License (licenses/CaDiCaL).
It loads the libraries in lib/, copied unchanged from the toolchain:
{libs}
The source of this release is the tag {tag} of
https://github.com/seahorn/sea-arena-lean.
"""

# The libraries of lib/ and the license of each: LLVM's (in the
# toolchain's LICENSES) or GCC's (GPL-3 with the GCC Runtime Library
# Exception, licenses/GPL-3 and licenses/GCC-RLE).
LIB_LICENSES = {
    "libc++.so.1": "LLVM's libc++, Apache-2.0 WITH LLVM-exception (licenses/Lean-THIRD-PARTY)",
    "libc++abi.so.1": "LLVM's libc++abi, Apache-2.0 WITH LLVM-exception (licenses/Lean-THIRD-PARTY)",
    "libunwind.so.1": "LLVM's libunwind, Apache-2.0 WITH LLVM-exception (licenses/Lean-THIRD-PARTY)",
    "libatomic.so.1": "GCC's libatomic, GPL-3 with the GCC Runtime Library Exception 3.1 "
                      "(licenses/GPL-3, licenses/GCC-RLE)",
}


def version_string(archive, what):
    """The one string x.y.z in a static library (its version)."""
    vs = sorted(set(re.findall(r"^\d+\.\d+\.\d+$", run(["strings", archive]), re.M)))
    if len(vs) != 1:
        die("cannot tell the version of %s from %s: %s" % (what, archive, vs or "none"))
    return vs[0]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--axioms", required=True, help="the output of `just axioms`")
    ap.add_argument("--out", required=True, help="directory of the tarball and its .sha256")
    ap.add_argument("--tag", help="the release tag; must be v<version>")
    ap.add_argument("--bin", default=os.path.join(ROOT, ".lake", "build", "bin"))
    a = ap.parse_args()

    version = lake_version()
    tag = a.tag or "v" + version
    if tag != "v" + version:
        die("tag %s does not match lakefile.toml's version %s" % (tag, version))
    commit = run(["git", "-C", ROOT, "rev-parse", "HEAD"]).strip()
    dirty = run(["git", "-C", ROOT, "status", "--porcelain", "--untracked-files=no"]).strip()
    if dirty:
        die("the checkout has changes:\n" + dirty)
    lean_pin = open(os.path.join(ROOT, "lean-toolchain")).read().strip()
    tc = toolchain_dir()
    lean_version = run(["lean", "--version"]).strip()
    if "version %s," % lean_pin.split(":v")[-1] not in lean_version:
        die("lean on PATH is %r, lean-toolchain pins %s" % (lean_version, lean_pin))
    theorems = parse_axioms(a.axioms)

    name = "sea-arena-lean-%s-%s" % (version, PLATFORM)
    stage = tempfile.mkdtemp(prefix="package-release.")
    top = os.path.join(stage, name)
    os.makedirs(os.path.join(top, "bin"))
    os.makedirs(os.path.join(top, "lib"))
    os.makedirs(os.path.join(top, "licenses"))

    tools = {}
    for t in TOOLS:
        src = os.path.join(a.bin, t)
        if not os.path.isfile(src):
            die("missing executable %s (run lake build)" % src)
        dst = os.path.join(top, "bin", t)
        shutil.copy2(src, dst)
        txt = run([dst, "--version"])
        first = txt.splitlines()[0] if txt else ""
        if first.split()[:2] != [t, version]:
            die("%s --version says %r, expected %s %s" % (t, first, t, version))
        tools[t] = txt
    cad_src = os.path.join(tc, "bin", "cadical")
    if not os.path.isfile(cad_src):
        die("the toolchain has no CaDiCaL at %s" % cad_src)
    shutil.copy2(cad_src, os.path.join(top, "bin", "cadical"))
    cad_version = run([cad_src, "--version"]).strip()

    # Shared libraries: glibc's from the system, the rest from the
    # toolchain's lib/ into ours (found through each file's RUNPATH).
    libs = {}
    queue = [os.path.join(top, "bin", f) for f in sorted(os.listdir(os.path.join(top, "bin")))]
    seen = set()
    while queue:
        f = queue.pop(0)
        need, runpath = needed(f)
        rel = os.path.relpath(f, top)
        libs[rel] = need
        for n in need:
            if GLIBC_LIBS.match(n) or n in seen:
                continue
            if runpath != "$ORIGIN/../lib":
                die("%s loads %s, which is not glibc's, and has no RUNPATH $ORIGIN/../lib" % (rel, n))
            src = os.path.join(tc, "lib", n)
            if not os.path.exists(src):
                die("%s loads %s, which the toolchain's lib/ does not have" % (rel, n))
            if n not in LIB_LICENSES:
                die("%s loads %s, whose license packaging/ does not name (LIB_LICENSES)" % (rel, n))
            dst = os.path.join(top, "lib", n)
            shutil.copyfile(os.path.realpath(src), dst)
            os.chmod(dst, 0o755)
            seen.add(n)
            queue.append(dst)
    glibc = max(glibc_needed(os.path.join(top, r)) for r in libs)

    # Licenses, notice, readme.
    shutil.copyfile(os.path.join(ROOT, "LICENSE"), os.path.join(top, "LICENSE"))
    shutil.copyfile(os.path.join(tc, "LICENSE"), os.path.join(top, "licenses", "Lean-LICENSE"))
    shutil.copyfile(os.path.join(tc, "LICENSES"), os.path.join(top, "licenses", "Lean-THIRD-PARTY"))
    with open(os.path.join(top, "licenses", "CaDiCaL"), "w") as fh:
        fh.write(cadical_license(os.path.join(tc, "LICENSES")))
    gmp = version_string(os.path.join(tc, "lib", "libgmp.a"), "GMP")
    libuv = version_string(os.path.join(tc, "lib", "libuv.a"), "libuv")
    lic = os.path.join(ROOT, "packaging", "licenses")
    if not open(os.path.join(lic, "libuv")).readline().startswith("libuv %s " % libuv):
        die("packaging/licenses/libuv is not the license of the toolchain's libuv %s" % libuv)
    shutil.copyfile(os.path.join(lic, "libuv"), os.path.join(top, "licenses", "libuv"))
    shutil.copyfile(os.path.join(lic, "GPL-3"), os.path.join(top, "licenses", "GPL-3"))
    if "libatomic.so.1" in seen:
        shutil.copyfile(os.path.join(lic, "GCC-RLE"), os.path.join(top, "licenses", "GCC-RLE"))
    with open(os.path.join(top, "NOTICE"), "w") as fh:
        fh.write(NOTICE.format(version=version, lean=lean_pin.split(":")[-1],
                               cadical=cad_version, tag=tag, gmp=gmp, libuv=libuv,
                               libs="".join("- lib/%s: %s\n" % (n, LIB_LICENSES[n])
                                            for n in sorted(seen))))
    shutil.copyfile(os.path.join(ROOT, "packaging", "README.md"), os.path.join(top, "README.md"))

    files = {}
    for d, _, fs in os.walk(top):
        for f in fs:
            p = os.path.join(d, f)
            files[os.path.relpath(p, top)] = sha256(p)
    files = dict(sorted(files.items()))
    with open(os.path.join(top, "SHA256SUMS"), "w") as fh:
        for r, h in files.items():
            fh.write("%s  %s\n" % (h, r))
    manifest = {
        "name": "sea-arena-lean",
        "version": version,
        "tag": tag,
        "commit": commit,
        "platform": PLATFORM,
        "lean_toolchain": lean_pin,
        "lean_version": lean_version,
        "glibc_required": "%d.%d" % glibc,
        "built_on": os_release(),
        "tools": tools,
        "static_libraries": {"gmp": gmp, "libuv": libuv},
        "cadical": {"version": cad_version, "path": "bin/cadical",
                    "source": "the Lean toolchain's bin/cadical, unchanged",
                    "license": "licenses/CaDiCaL"},
        "theorems": [{"name": t, "axioms": ax} for t, ax in theorems],
        "shared_libraries": libs,
        "files": files,
    }
    with open(os.path.join(top, "MANIFEST.json"), "w") as fh:
        json.dump(manifest, fh, indent=2)
        fh.write("\n")

    # A reproducible archive: sorted names, the commit's time, no owner.
    mtime = int(run(["git", "-C", ROOT, "log", "-1", "--format=%ct"]).strip())
    os.makedirs(a.out, exist_ok=True)
    tgz = os.path.join(a.out, name + ".tar.gz")
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.PAX_FORMAT) as tar:
        def add(p):
            info = tar.gettarinfo(os.path.join(stage, p), arcname=p)
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = mtime
            info.mode = 0o755 if (info.isdir() or info.mode & 0o111) else 0o644
            if info.isfile():
                with open(os.path.join(stage, p), "rb") as f:
                    tar.addfile(info, f)
            else:
                tar.addfile(info)
        for d, ds, fs in os.walk(top):
            ds.sort()
            add(os.path.relpath(d, stage))
            for f in sorted(fs):
                add(os.path.relpath(os.path.join(d, f), stage))
    with open(tgz, "wb") as fh:
        with gzip.GzipFile(filename="", mode="wb", fileobj=fh, mtime=mtime) as gz:
            gz.write(raw.getvalue())
    with open(tgz + ".sha256", "w") as fh:
        fh.write("%s  %s\n" % (sha256(tgz), os.path.basename(tgz)))
    shutil.rmtree(stage)
    print("wrote %s (%d files, glibc %d.%d)" % (tgz, len(files) + 2, *glibc))
    print("wrote %s.sha256" % tgz)
    return 0


def os_release():
    try:
        d = dict(l.rstrip("\n").split("=", 1) for l in open("/etc/os-release") if "=" in l)
        return "%s %s" % (d.get("ID", "?"), d.get("VERSION_ID", "?").strip('"'))
    except OSError:
        return "unknown"


if __name__ == "__main__":
    sys.exit(main())
