# -*- coding: utf-8 -*-
"""Measure how expensive the Lean kernel's `decide` is on the author's checker.

Diagnostic harness, same posture as scripts/harness-output-sample.lean and
docs/gupb-cert-cost-model.md. It does NOT touch the artifact: it generates a scratch package that
just IMPORTS NoThreeInLineCert, instantiates the checker on witnesses produced by the Python
certificate mirror, and times `lake env lean`.

The question this answers is factual: at which n does kernel-side verification of a full witness
become expensive, given the checker's own complexity is O(m^2 log m) with m = 2n points? Solvers
can find candidates; this is what decides whether the witness can be *accepted*.

Usage (must use the solver venv, pysat is not in the global interpreter):
  .venv-solver\\Scripts\\python.exe scripts\\n3il_decide_probe.py n1 n2 ... [--skip-sat]
  (witnesses are produced by scripts/n3il_sat.py + scripts/n3il_cert.py unless --skip-sat)
"""
from __future__ import annotations

import argparse
import io
import os
import shutil
import subprocess
import sys
import time

ROOT = r"C:\Users\Lenovo\Desktop\one_project"
ARTIFACT = os.path.join(ROOT, "lean_project", "n3il_pkg")
LAKE = r"C:\Users\Lenovo\.elan\bin\lake.exe"

PROBE = r"""import NoThreeInLineCert

def points : List NoThreeInLineCert.Point := [{x := 0, y := 1}]

def trees : List NoThreeInLineCert.SlopeTree := [.empty]

theorem probe_check : NoThreeInLineCert.checkNoThreeInLine 0 points trees = true := by
  decide

theorem probe_two : 2 * 3 = 6 := by decide
"""


def build_package(work: str, body: str) -> None:
    """Copy the artifact to a scratch dir and add a probe module there.

    The artifact directory itself is never written to: everything happens on a copy, so the
    delivered file stays byte-for-byte intact and there is no risk of polluting its lakefile.
    """
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(ARTIFACT, os.path.join(work, "n3il_pkg"),
                    ignore=shutil.ignore_patterns(".lake", ".git", "*.olean", "*.ilean"))
    pkg = os.path.join(work, "n3il_pkg")
    io.open(os.path.join(pkg, "lean-toolchain"), "wb").write(b"leanprover/lean4:v4.36.0\n")
    io.open(os.path.join(pkg, "lakefile.toml"), "wb").write((
        'name = "n3il_pkg"\nversion = "0.1.0"\n'
        'defaultTargets = ["NoThreeInLineCert", "Probe"]\n\n'
        '[[lean_lib]]\nname = "NoThreeInLineCert"\nglobs = ["NoThreeInLineCert"]\n\n'
        '[[lean_lib]]\nname = "Probe"\nglobs = ["Probe"]\n').encode("utf-8"))
    io.open(os.path.join(pkg, "Probe.lean"), "wb").write(body.encode("utf-8"))


def run(work: str):
    env = dict(os.environ)
    for k in ("HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY"):
        env.pop(k, None)
    t0 = time.time()
    p = subprocess.run([LAKE, "build"], cwd=os.path.join(work, "n3il_pkg"), capture_output=True,
                       text=True, encoding="utf-8", errors="replace", env=env, timeout=3600)
    return time.time() - t0, p.returncode, (p.stdout + p.stderr)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("ns", nargs="*", type=int)
    ap.add_argument("--skip-sat", action="store_true")
    ap.add_argument("--work", default=os.path.join(ROOT, "scripts", "_probe"))
    a = ap.parse_args()

    ns = a.ns or [4, 6, 8, 10]
    sys.path.insert(0, os.path.join(ROOT, "scripts"))

    print("n   points   tree nodes   lake build (s)   status")
    worst = 0.0
    for n in ns:
        m = 2 * n
        if not a.skip_sat:
            from n3il_sat import solve
            from n3il_cert import certificate, lean_list_point, lean_trees
            pts, _ = solve(n, m)
            if pts is None:
                print("%-3d SAT returned no witness" % n)
                continue
            ordered, trees, nodes = certificate(pts, n)
            body = ("import NoThreeInLineCert\n\n"
                    "def points : List NoThreeInLineCert.Point := %s\n"
                    "def trees : List NoThreeInLineCert.SlopeTree := %s\n"
                    "theorem probe_check : NoThreeInLineCert.checkNoThreeInLine %d points trees = true := by\n"
                    "  decide\n" % (lean_list_point(ordered), lean_trees(trees), n))
        else:
            body = (PROBE.replace("def points : List NoThreeInLineCert.Point := [{x := 0, y := 1}]", "")
                    .replace("def trees : List NoThreeInLineCert.SlopeTree := [.empty]", ""))
            nodes = 0

        build_package(a.work, body)
        secs, code, out = run(a.work)
        bad = [l.strip() for l in out.splitlines() if l.strip().startswith("error")]
        tag = "error x%d" % len(bad) if code else "ok"
        if bad:
            tag += " | " + bad[0][:90]
        print("%-3d %-8d %-12d %-15.2f %s" % (n, m, nodes, secs, tag), flush=True)
        worst = max(worst, secs)
    print("slowest: %.2f s" % worst)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
