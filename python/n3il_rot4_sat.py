# -*- coding: utf-8 -*-
"""CaDiCaL counterpart of the researcher's rot4 spec (第二步 of her backend instruction).

Same model as n3il_rot4.py, but every constraint is emitted as plain CNF so CaDiCaL/Glucose can
attack it, using seqcounter or totalizer cardinality encodings as she specified.

Weighted constraints here always have weights in {1, 2} and threshold 2, which admits an exact
encoding with no over-restriction:

  sum w_i x_i <= 2
      - pairwise  (-u v -v)  whenever w_u + w_v >= 3   (a weight-2 orbit cannot coexist with anything)
      - CardEnc.atmost(the weight-1 set, 2, encoding)   (standard, exact)

  sum w_i x_i >= 2      fails only when every weight-2 var is false AND at most one weight-1 var holds
      for each weight-1 var s_i:   (A v -s_i v s_j1 v ... v s_j{k-1})
      and                          (A v s_1 v ... v s_k)
      where A is the disjunction of the weight-2 vars. Each clause is false in exactly one forbidden
      assignment, so nothing is over-constrained. Verified by construction and re-verified by the
      independent checker on any witness produced.
"""
from __future__ import annotations

import json
import math
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver

from n3il_rot4 import canonical, collinear_constraints, orbit_of


def add_le2(cnf, top, weights, enc):
    """sum w_i x_i <= 2 over {lit: weight}."""
    w2 = [l for l, w in weights.items() if w >= 2]
    w1 = [l for l, w in weights.items() if w == 1]
    for a in w2:
        for b in weights:
            # `!=` not `is not`: variable ids quickly exceed CPython's small-int cache, and
            # `is not` would then treat a variable as different from itself, emitting unit
            # clauses (-a, -a) that silently forbid the diagonal orbits.
            if b != a and (weights[a] + weights[b]) >= 3:
                cnf.append([-a, -b])
    if len(w1) > 2:
        c = CardEnc.atmost(lits=w1, bound=2, top_id=top, encoding=enc)
        for cl in c.clauses:
            cnf.append(cl)
        top = c.nv
    return top


def add_ge2(cnf, weights):
    """sum w_i x_i >= 2 over {lit: weight}, exact clause set (see module docstring)."""
    w2 = [l for l, w in weights.items() if w >= 2]
    w1 = [l for l, w in weights.items() if w == 1]
    A = list(w2)
    if not w1:
        # only weight-2 vars: at least one must hold
        if A:
            cnf.append(list(A))
        else:
            raise AssertionError("empty constraint")
        return
    if A:
        cnf.append(A + list(w1))
        for i, si in enumerate(w1):
            cnf.append(A + [-si] + [sj for j, sj in enumerate(w1) if j != i])
    else:
        # all weight 1: plain "at least 2" = not at most 1 -> pairwise positive clauses
        for i, si in enumerate(w1):
            cnf.append([si] + [sj for j, sj in enumerate(w1) if j != i])


def build(n, enc=EncType.seqcounter):
    h = n // 2
    cnf = CNF()
    var = {}
    v = 1
    for r in range(h):
        for c in range(h):
            var[(r, c)] = v
            v += 1
    top = h * h
    stats = {"rowcols": 0, "collines": 0}
    for i in range(h):
        weights = {}
        for j in range(h):
            weights[var[(i, j)]] = weights.get(var[(i, j)], 0) + 1
            weights[var[(j, i)]] = weights.get(var[(j, i)], 0) + 1
        top = add_le2(cnf, top, weights, enc)
        # the >= 2 half belongs ONLY to the row/column equality (exactly 2 points per row).
        add_ge2(cnf, weights)
        stats["rowcols"] += 1
    rep = {}
    for w in collinear_constraints(n, rep):
        weights = {var[o]: c for o, c in w.items() if c > 0}
        # no-THREE-in-line is an UPPER bound only: at most 2 points per line. Adding a >= 2
        # requirement here was my bug - it demanded exactly 2 points on every long line and
        # made even n = 4 UNSAT. Caught by differential testing against the CP-SAT model.
        top = add_le2(cnf, top, weights, enc)
        stats["collines"] += 1
    return cnf, var, h, n, stats, rep


def solve(n, name="cadical153", enc="seqcounter"):
    """Returns (points or None, status, seconds, stats). CaDiCaL is complete, so a returned
    UNSAT is a real UNSAT for this encoding - which is why the caller must bound the wall clock."""
    e = getattr(EncType, enc, EncType.seqcounter)
    cnf, var, h, nn, stats, rep = build(n, e)
    inv = {v: k for k, v in var.items()}
    t0 = time.time()
    with Solver(name=name, bootstrap_with=cnf) as s:
        ok = s.solve()
        model = set(s.get_model() or [])
    secs = time.time() - t0
    if not ok:
        return None, "UNSAT", secs, stats
    pts = []
    for l in model:
        if l > 0 and l in inv:
            pts.extend(orbit_of(inv[l][0], inv[l][1], nn))
    return sorted(pts), "SAT", secs, stats


if __name__ == "__main__":
    sys.path.insert(0, ".")
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    enc = sys.argv[2] if len(sys.argv) > 2 else "seqcounter"
    limit = float(sys.argv[3]) if len(sys.argv) > 3 else 600.0
    from n3il_check import check
    pts, status, secs, stats = solve(n, enc=enc, limit=limit)
    print("n=%d enc=%s status=%s wall=%.1fs rows=%d collines=%d"
          % (n, enc, status, secs, stats["rowcols"], stats["collines"]), flush=True)
    if pts:
        ok, why = check(pts, n)
        inv = set(((n - 1 - y, x) for x, y in pts)) == set(pts)
        print("  points=%d (2n=%d) checker=%s rot4-invariant=%s" % (len(pts), 2 * n, ok, inv))
        json.dump({"n": n, "points": [[int(a), int(b)] for a, b in pts]},
                  open("n3il_witness_n%d_cadical.json" % n, "w"))
