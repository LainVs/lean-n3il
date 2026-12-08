# -*- coding: utf-8 -*-
"""The researcher's rot4 spec for n = 2h, implemented literally.

Source of the specification: docs/gemini-n3il-r4.md (第一步). Nothing here is my design; every
constraint below is a transcription, and the transcription is checked against the independent
pure-integer verifier before any result leaves this machine.

Variables   x[r][c] for 0 <= r,c < h, each = one 4-point rot4 orbit
            {(r,c), (n-1-c, r), (n-1-r, n-1-c), (c, n-1-r)}
Rows/cols   for each i < h:  sum_j x[i][j] + sum_j x[j][i] == 2
Collinear   for each maximal non-horizontal, non-vertical line L with >= 3 grid points,
            restricted to primitive directions dx >= 1, dy >= 1, gcd = 1 (the dx>0,dy<0 family is
            the rot4 image of this one, and the selected set is rot4-invariant, so one
            representative per rot4 class suffices):
                sum over orbits of |orbit(L) cap L| * x <= 2
            skipped when the total weight is already <= 2.
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction


def orbit_of(r, c, n):
    return [(r, c), (n - 1 - c, r), (n - 1 - r, n - 1 - c), (c, n - 1 - r)]


def canonical(p, n, h):
    """The unique member of p's orbit lying in [0,h) x [0,h)."""
    for q in orbit_of(p[0], p[1], n):
        if q[0] < h and q[1] < h:
            return q
    raise AssertionError("no canonical member for %r" % (p,))


def primitive_directions(n):
    """(dx, dy) with dx,dy >= 1, gcd = 1, and 2*max(dx,dy) < n (else no 3 grid points fit)."""
    lim = (n - 1) // 2
    out = []
    for dx in range(1, lim + 1):
        for dy in range(1, lim + 1):
            if math.gcd(dx, dy) == 1:
                out.append((dx, dy))
    return out


def lines_with_at_least_three(n, dx, dy):
    """All maximal grid lines in direction (dx,dy) holding >= 3 points, as point lists."""
    groups = {}
    for y in range(n):
        for x in range(n):
            groups.setdefault(dy * x - dx * y, []).append((x, y))
    return [g for g in groups.values() if len(g) >= 3]


def collinear_constraints(n, report=None):
    """Yield (weights_dict) per constrained line. weights: orbit -> intersection count."""
    h = n // 2
    total_lines = 0
    skipped = 0
    maxw = 0
    for (dx, dy) in primitive_directions(n):
        for pts in lines_with_at_least_three(n, dx, dy):
            total_lines += 1
            w = {}
            for p in pts:
                q = canonical(p, n, h)
                w[q] = w.get(q, 0) + 1
            s = sum(w.values())
            if s <= 2:
                skipped += 1
                continue
            maxw = max(maxw, max(w.values()))
            yield w
    if report is not None:
        report.update(lines=total_lines, skipped=skipped, max_orbit_weight=maxw)


def build_cpsat(n, verbose=True):
    from ortools.sat.python import cp_model
    h = n // 2
    rep = {}
    m = cp_model.CpModel()
    x = {(r, c): m.NewBoolVar("x_%d_%d" % (r, c)) for r in range(h) for c in range(h)}
    for i in range(h):
        m.Add(sum(x[(i, j)] for j in range(h)) + sum(x[(j, i)] for j in range(h)) == 2)
    nc = 0
    for w in collinear_constraints(n, rep):
        m.Add(sum(c * x[o] for o, c in w.items()) <= 2)
        nc += 1
    if verbose:
        print("  n=%d h=%d vars=%d  lines seen=%d skipped=%d constrained=%d max_orbit_weight=%d"
              % (n, h, len(x), rep.get("lines", 0), rep.get("skipped", 0), nc,
                 rep.get("max_orbit_weight", 0)), flush=True)
    return m, x, h, n


def solve_cpsat(n, limit=600.0, seed=0, workers=18, linearization_level=None):
    """linearization_level=0 is experiment A (the author's instruction): disable the LP
    relaxation, because x_ij == 2/n is a trivial LP-feasible point for every line constraint,
    so the default relaxation yields no pruning bound while still paying presolve/propagation."""
    from ortools.sat.python import cp_model
    m, x, h, nn = build_cpsat(n)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = limit
    s.parameters.num_search_workers = workers
    s.parameters.random_seed = seed
    if linearization_level is not None:
        s.parameters.linearization_level = linearization_level
    st = s.Solve(m)
    name = s.StatusName(st)
    if name in ("OPTIMAL", "FEASIBLE"):
        pts = []
        for (r, c), v in x.items():
            if s.Value(v):
                pts.extend(orbit_of(r, c, nn))
        return sorted(pts), name, s.WallTime()
    return None, name, s.WallTime()


def emit(pts, n, path=None):
    obj = {"n": n, "points": [[int(a), int(b)] for a, b in sorted(pts)]}
    txt = json.dumps(obj, ensure_ascii=False)
    if path:
        import io
        io.open(path, "w", encoding="utf-8", newline="\n").write(txt)
    return txt


if __name__ == "__main__":
    sys.path.insert(0, ".")
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    limit = float(sys.argv[2]) if len(sys.argv) > 2 else 600.0
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0

    from n3il_check import check
    pts, status, secs = solve_cpsat(n, limit=limit, seed=seed)
    print("n=%d status=%s wall=%.1fs" % (n, status, secs), flush=True)
    if pts:
        ok, why = check(pts, n)
        print("  points=%d (expected 2n=%d) independent checker: %s :: %s"
              % (len(pts), 2 * n, ok, why))
        out = emit(pts, n, "n3il_witness_n%d_seed%d.json" % (n, seed))
        print("  JSON written (%d bytes)" % len(out))
        if not ok:
            print("  ** REFUSING TO PUBLISH: independent verifier rejected this **")
