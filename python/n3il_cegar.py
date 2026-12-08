# -*- coding: utf-8 -*-
"""Experiment B: lazy-clause CEGAR over CaDiCaL, per the researcher's 实验 B.

Her instruction:
  * initial model: the h row/column "= 2" equalities, plus SHORT-step lines only
    (max(|dx|, |dy|) <= 4);
  * loop: solve -> hash integer slopes over the model's points to find every line with k_L >= 3
    -> append forbid clauses only for those lines -> re-solve incrementally until clean;
  * clause shape: three distinct orbits on the line give (-o1 v -o2 v -o3); an orbit contributing
    weight 2 together with any further orbit gives (-o1 v -o2).

Faithful strengthening, reported not hidden: for a violating line I add the forbid clause for EVERY
minimal subset of its orbits whose weights sum to >= 3, not just the one just observed. That is the
standard "at most 2 points on L" encoding, it adds nothing beyond her constraint, and it is what
stops CEGAR from re-discovering the same line round after round.

Row/column equalities are delegated to n3il_rot4_sat.add_le2 / add_ge2, which were already
differential-tested against the CP-SAT model - reimplementing them here is where I previously
introduced an over-constraint, so I reuse the validated code instead.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time

from pysat.formula import CNF
from pysat.solvers import Solver

from n3il_rot4 import orbit_of
from n3il_rot4_sat import add_ge2, add_le2


def var_table(h):
    var, v = {}, 1
    for r in range(h):
        for c in range(h):
            var[(r, c)] = v
            v += 1
    return var


def canon(p, n, h):
    """The unique member of p's rot4 orbit that lies in [0,h) x [0,h)."""
    for q in orbit_of(p[0], p[1], n):
        if q[0] < h and q[1] < h:
            return q
    raise AssertionError("no canonical member for %r" % (p,))


def line_key(p, q):
    dx, dy = q[0] - p[0], q[1] - p[1]
    g = math.gcd(dx, dy) or 1
    dx, dy = dx // g, dy // g
    if dx < 0 or (dx == 0 and dy < 0):
        dx, dy = -dx, -dy
    return (dx, dy, dy * p[0] - dx * p[1])


def orbit_weights(lp, n, h):
    w = {}
    for p in lp:
        o = canon(p, n, h)
        w[o] = w.get(o, 0) + 1
    return w


def forbid_clauses(w, var):
    """All minimal clauses enforcing 'at most 2 points of this line are selected'."""
    out = []
    items = list(w)
    for a, b in itertools.combinations(items, 2):
        if w[a] + w[b] >= 3:
            out.append([-var[a], -var[b]])
    covered = {(frozenset(c[:2])) for c in out}
    for trip in itertools.combinations(items, 3):
        if sum(w[t] for t in trip) >= 3:
            pair = frozenset(trip[:2])
            if pair in covered:
                continue          # already blocked by a stronger binary clause
            out.append([-var[t] for t in trip])
    return out


def preload_short(n, var, cnf, bound=4):
    """Static clauses for lines whose primitive step satisfies max(|dx|,|dy|) <= bound."""
    h = n // 2
    groups = {}
    for dx in range(0, bound + 1):
        for dy in range(-bound, bound + 1):
            if dx == 0 and dy == 0:
                continue
            if math.gcd(dx, dy) != 1:
                continue
            for y in range(n):
                for x in range(n):
                    groups.setdefault((dx, dy, dy * x - dx * y), set()).update(((x, y),))
    ncl = 0
    for pts in groups.values():
        if len(pts) < 3:
            continue
        for cl in forbid_clauses(orbit_weights(sorted(pts), n, h), var):
            cnf.append(cl)
            ncl += 1
    return ncl


def violating_lines(pts):
    groups = {}
    for a, b in itertools.combinations(pts, 2):
        groups.setdefault(line_key(a, b), set()).update((a, b))
    return [sorted(g) for g in groups.values() if len(g) >= 3]


def run(n, cap=300.0, name="cadical153", short_bound=4):
    h = n // 2
    var = var_table(h)
    inv = {v: k for k, v in var.items()}
    cnf = CNF()
    top = max(var.values())
    for i in range(h):
        w = {}
        for j in range(h):
            w[var[(i, j)]] = w.get(var[(i, j)], 0) + 1
            w[var[(j, i)]] = w.get(var[(j, i)], 0) + 1
        top = add_le2(cnf, top, w, 1)
        add_ge2(cnf, w)
    nshort = preload_short(n, var, cnf, short_bound)
    t0 = time.time()
    rounds = 0
    nadded = 0
    with Solver(name=name, bootstrap_with=cnf) as s:
        while True:
            if time.time() - t0 > cap:
                return None, "cap", rounds, time.time() - t0, nshort, nadded
            if not s.solve():
                return None, "UNSAT", rounds, time.time() - t0, nshort, nadded
            model = set(s.get_model() or [])
            sel = [inv[l] for l in sorted(model) if l > 0 and l in inv]
            pts = []
            for o in sel:
                pts.extend(orbit_of(o[0], o[1], n))
            viol = violating_lines(pts)
            if not viol:
                return sorted(pts), "SAT", rounds, time.time() - t0, nshort, nadded
            rounds += 1
            for lp in viol:
                for cl in forbid_clauses(orbit_weights(lp, n, h), var):
                    s.add_clause(cl)
                    nadded += 1


if __name__ == "__main__":
    sys.path.insert(0, ".")
    from n3il_check import check
    for n in (int(a) for a in sys.argv[1:]) or (36, 40):
        pts, status, rounds, secs, nshort, nadded = run(n, cap=300.0)
        ok = bool(pts) and check(pts, n)[0]
        inv4 = bool(pts) and set(((n - 1 - y, x) for x, y in pts)) == set(pts)
        print("  n=%-3d short-preloaded=%-6d %-8s rounds=%-3d %7.1fs pts=%-4d checker=%s rot4=%s clauses-added=%d"
              % (n, nshort, status, rounds, secs, len(pts) if pts else 0, ok, inv4, nadded), flush=True)
        if pts and ok:
            json.dump({"n": n, "points": [[int(a), int(b)] for a, b in pts]},
                      open("n3il_witness_n%d_cegar.json" % n, "w"))
