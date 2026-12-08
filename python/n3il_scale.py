# -*- coding: utf-8 -*-
"""Scaling / ground-truth validation for the SAT harness.

Reproduces a published fact as a tooling check: the live primary source (Flammenkamp's page,
verified 2026-12-08) lists 2n-point solutions for every n up to 78 EXCEPT n = 75 and n = 77.
So for n below 75 my harness must find a solution, and each one must pass the independent checker
in n3il_check.py. Failure to reproduce known ground truth means MY tool is wrong, not the math.

Reports clause counts and timings so we know what n is affordable before anyone plans a search.
"""
import sys
import time

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\scripts")

from n3il_check import check          # noqa: E402  independent verifier
from n3il_sat import build, collinear_triples  # noqa: E402
from pysat.solvers import Solver      # noqa: E402

LIMIT = float(sys.argv[1]) if len(sys.argv) > 1 else 25.0
NS = [int(a) for a in sys.argv[2:]] or list(range(11, 31))

print("n  triples   clauses    solve(s)  status      checker")
bad = 0
for n in NS:
    t0 = time.time()
    tri = len(collinear_triples(n))
    cnf, var = build(n, 2 * n)
    tbuild = time.time() - t0
    inv = {v: c for c, v in var.items()}
    t1 = time.time()
    with Solver(name="cadical153", bootstrap_with=cnf) as s:
        ok = s.solve()
        model = set(s.get_model() or [])
    tsolve = time.time() - t1
    if ok:
        pts = [inv[l] for l in sorted(model) if l in inv]
        verdict, why = check(pts, n)
        tag = "SAT" if verdict else "**CHECKER REJECTED**"
        if not verdict:
            bad += 1
        print("%-3d %-9d %-10d %-8.2f %-11s %s  (%.0fs build)"
              % (n, tri, len(cnf.clauses), tsolve, tag, why[:34], tbuild), flush=True)
    else:
        print("%-3d %-9d %-10d %-8.2f %-11s  (build %.0fs)"
              % (n, tri, len(cnf.clauses), tsolve, "UNSAT(!)", tbuild), flush=True)
        bad += 1
    if tbuild > LIMIT:
        print("  stopping: build cost exceeded %.0fs at n=%d" % (LIMIT, n))
        break
print("failures:", bad)
