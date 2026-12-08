# -*- coding: utf-8 -*-
"""Independent checker for no-three-in-line configurations (logistics, not a proof).

Deliberately written with plain integer arithmetic and NO dependency on the SAT stack or on
sympy, so that it shares no failure mode with the solver that produces candidates. This is the
"re-verified by a second program sharing no code" discipline that arXiv:2609.25133 uses, and the
same posture the Lean kernel will eventually take over.

Definitions mirror the mathematical statement, not any particular encoding:
  * a configuration is a list of integer pairs
  * three points are collinear iff the cross product (q-p) x (r-p) vanishes exactly
  * in-grid means 0 <= x, y < n
"""
from __future__ import annotations


def collinear(p, q, r) -> bool:
    """Exact integer test: cross product of (q-p) and (r-p) is zero."""
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]) == 0


def check(pts, n):
    """Return (ok, reason). pts is a list of (x, y) integer pairs on an n x n grid."""
    if len(pts) != len(set(map(tuple, pts))):
        return False, "duplicate points"
    for x, y in pts:
        if not isinstance(x, int) or not isinstance(y, int):
            return False, "non-integer coordinate"
        if not (0 <= x < n and 0 <= y < n):
            return False, "out of grid: (%r,%r) for n=%d" % (x, y, n)
    m = len(pts)
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                if collinear(pts[i], pts[j], pts[k]):
                    return False, "collinear triple %d,%d,%d: %r" % (
                        i, j, k, (pts[i], pts[j], pts[k]))
    return True, "no three collinear; %d points on %dx%d" % (m, n, n)


def max_brute(n, limit=None):
    """Plain DFS maximum-size search. Ground truth for small n only (exponential)."""
    cells = [(x, y) for y in range(n) for x in range(n)]
    best = []

    def dfs(start, cur):
        if len(cur) > len(best):
            best[:] = cur[:]
        if limit is not None and len(best) >= limit:
            return True
        for i in range(start, len(cells)):
            p = cells[i]
            if all(not collinear(a, b, p)
                   for ai, a in enumerate(cur) for b in cur[ai + 1:]):
                cur.append(p)
                if dfs(i + 1, cur):
                    cur.pop()
                    return True
                cur.pop()
        return False

    dfs(0, [])
    return len(best), best


if __name__ == "__main__":
    # self-test: known 2n-point solutions are documented for small n
    print("sanity: n=4 should admit 8 points; n=3 only 6 is impossible?")
    for n in (3, 4, 5):
        k, cfg = max_brute(n, limit=2 * n)
        ok, why = check(cfg, n)
        print("  n=%d  brute found %d points (2n=%d) checker=%s :: %s"
              % (n, k, 2 * n, ok, why[:60]))
