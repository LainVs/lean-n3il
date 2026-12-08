# -*- coding: utf-8 -*-
"""Baseline SAT encoding for the no-three-in-line problem (tooling / logistics).

Purpose: produce candidate configurations fast, and be cross-checked by scripts/n3il_check.py,
which shares no code path with it. Neither tool decides what to target; they only answer
"does this encoding agree with the independent checker".

Encoding (the standard one):
  boolean x[i][j]  = "a point sits at grid cell (i, j)"
  exactly 2 points per row          -> cardinality
  exactly 2 points per column       -> cardinality
  total count == k                  -> cardinality
  for every collinear triple of cells: not(all three chosen)

The "2n + 1 points is always UNSAT" direction is a free correctness sentinel: pigeonhole on the
n columns forces three points into one column, hence a vertical triple.
"""
from __future__ import annotations

import itertools

from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver


def collinear_triples(n):
    """All triples of distinct grid cells that are exactly collinear."""
    cells = [(x, y) for y in range(n) for x in range(n)]
    out = []
    for a, b, c in itertools.combinations(cells, 3):
        if (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]) == 0:
            out.append((a, b, c))
    return out


def build(n, k, per_row=2, per_col=2, enc=EncType.seqcounter):
    """CNF for 'place k points on n x n, at most per_row per row and per_col per column'.

    PITFALL (found the hard way, it silently made every n>=4 case UNSAT):
    CardEnc allocates its auxiliary variables starting at top_id + 1 *per call*. If `top_id` is
    not threaded through, those auxiliaries REUSE the ids of the grid variables and the whole
    formula becomes garbage - the solver then reports UNSAT for configurations that provably
    exist. So every call below feeds the previous `top_id` forward and adopts the returned one.
    """
    var = {}
    v = 1
    for y in range(n):
        for x in range(n):
            var[(x, y)] = v
            v += 1

    cnf = CNF()
    top = n * n  # next free auxiliary id

    def add(card_cnf):
        nonlocal top
        for c in card_cnf.clauses:
            cnf.append(c)
        # CNFPlus exposes `nv` (highest variable used), not `top_id` - introspected, not guessed.
        top = card_cnf.nv

    for y in range(n):
        row = [var[(x, y)] for x in range(n)]
        add(CardEnc.atmost(lits=row, bound=per_row, top_id=top, encoding=enc))
    for x in range(n):
        col = [var[(x, y)] for y in range(n)]
        add(CardEnc.atmost(lits=col, bound=per_col, top_id=top, encoding=enc))
    allv = list(var.values())
    add(CardEnc.equals(lits=allv, bound=k, top_id=top, encoding=enc))

    for a, b, c in collinear_triples(n):
        cnf.append([-var[a], -var[b], -var[c]])
    return cnf, var


def solve(n, k, name="cadical153", per_row=2, per_col=2):
    cnf, var = build(n, k, per_row, per_col)
    with Solver(name=name, bootstrap_with=cnf) as s:
        ok = s.solve()
        model = set(s.get_model() or [])
    if not ok:
        return None, len(cnf.clauses)
    inv = {v: c for c, v in var.items()}
    pts = [inv[l] for l in sorted(model) if l in inv]
    return pts, len(cnf.clauses)


if __name__ == "__main__":
    import sys
    import time

    sys.path.insert(0, ".")
    from n3il_check import check  # noqa: E402  (independent verifier)

    print("n   k    sat?   checker agrees   clauses   secs")
    for n in range(3, 11):
        for k, expect in ((2 * n, True), (2 * n + 1, False)):
            t0 = time.time()
            pts, ncl = solve(n, k)
            got = pts is not None
            agree = "n/a" if not got else check(pts, n)[0]
            flag = "OK " if got == expect else "**MISMATCH**"
            print("%-3d %-5d %-6s %-17s %-9d %.2f  %s"
                  % (n, k, got, agree, ncl, time.time() - t0, flag), flush=True)
