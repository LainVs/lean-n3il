# -*- coding: utf-8 -*-
"""Experiment C, prototype: rot4 local search with her two degree-preserving moves.

Spec is hers (docs/gemini-n3il-r4.md follow-up, 第三步). Transcribed literally:

  Structure. An orbit (r, c) is read as a directed edge between vertices r and c of [0, h).
  The row/column requirement "for each i: sum_j x[i][j] + sum_j x[j][i] = 2" is exactly
  "every vertex has total degree 2, a loop (v,v) counting twice". So a feasible state is a
  2-regular graph on h vertices, and the two moves are the classical ones on such a graph:

  Move 1, 1-orbit flip: take an occupied non-diagonal orbit (r,c), r != c. If (c,r) is free,
          replace (r,c) by (c,r). Both orbits occupy rows {r, c, n-1-c, n-1-r}, so every
          vertex degree is unchanged. 4 points move.

  Move 2, 2-orbit switch: take two occupied orbits (a,b) and (c,d); re-pair the four endpoints
          as {a,c},{b,d} or {a,d},{b,c} (each non-diagonal edge may be oriented either way).
          Legal when the two target cells are free and distinct. 8 points move. Merges/splits
          cycles and self-loops freely; degrees unchanged.

  Energy. Maintain exact counts for every line holding >= 2 points; E = sum_L max(0, k_L - 2)
  (equivalently sum_L C(k_L, 3)). A move touches 4 or 8 points, so only O(n) line counters
  need updating - the O(n^4) lines are never enumerated per move.

This file is the convergence check she asked for at n = 36 and n = 40, before any C++ rewrite.
"""
from __future__ import annotations

import math
import random
import sys
import time
from itertools import combinations


class Rot4Search:
    def __init__(self, n, seed=0):
        assert n % 2 == 0
        self.n = n
        self.h = n // 2
        self.rng = random.Random(seed)
        self.line_pairs = {}     # line key -> number of selected point pairs on it
        self.pts = set()
        self.edges = set()       # occupied orbits (r, c)

    # ---- geometry -------------------------------------------------------
    def orbit(self, r, c):
        n = self.n
        return [(r, c), (n - 1 - c, r), (n - 1 - r, n - 1 - c), (c, n - 1 - r)]

    @staticmethod
    def line_key(p, q):
        """Canonical key of the line through p and q: primitive direction + invariant."""
        dx, dy = q[0] - p[0], q[1] - p[1]
        g = math.gcd(dx, dy)
        dx, dy = dx // g, dy // g
        if dx < 0 or (dx == 0 and dy < 0):
            dx, dy = -dx, -dy
        # invariant: dy*x - dx*y ; plus the second independent invariant fixes the line
        return (dx, dy, dy * p[0] - dx * p[1])

    # ---- energy bookkeeping ----------------------------------------------
    def _bump(self, a, b, delta):
        k = self.line_key(a, b)
        v = self.line_pairs.get(k, 0) + delta
        if v:
            self.line_pairs[k] = v
        else:
            self.line_pairs.pop(k, None)

    def _add_point(self, p):
        for q in self.pts:
            self._bump(p, q, +1)
        self.pts.add(p)

    def _del_point(self, p):
        self.pts.discard(p)
        for q in self.pts:
            self._bump(p, q, -1)

    def energy(self):
        """E = sum over lines of max(0, k_L - 2), recovering k_L from the pair count C(k_L, 2)."""
        e = 0
        for pc in self.line_pairs.values():
            root = math.isqrt(1 + 8 * pc)
            if root * root != 1 + 8 * pc or (1 + root) % 2:
                continue                      # not a triangular number: inconsistent state
            k = (1 + root) // 2
            if k > 2:
                e += k - 2
        return e

    # ---- state transitions -----------------------------------------------
    def apply(self, old, new):
        """Replace orbit `old` by orbit `new` (both (r,c) pairs)."""
        for p in self.orbit(*old):
            self._del_point(p)
        self.edges.discard(old)
        for p in self.orbit(*new):
            self._add_point(p)
        self.edges.add(new)

    def swap2(self, e1, e2, f1, f2):
        """Replace occupied orbits (e1, e2) by (f1, f2); degrees are preserved by construction."""
        for e in (e1, e2):
            for p in self.orbit(*e):
                self._del_point(p)
            self.edges.discard(e)
        for f in (f1, f2):
            for p in self.orbit(*f):
                self._add_point(p)
            self.edges.add(f)

    # ---- moves -----------------------------------------------------------
    def random_feasible(self):
        """Build a 2-regular edge set on h vertices, then repair until degrees are exact."""
        h = self.h
        for _ in range(200):
            self.edges = set()
            self.pts = set()
            self.line_pairs = {}
            verts = list(range(h))
            # a random 2-factor: permutation made of cycles, edges (v, next(v))
            self.rng.shuffle(verts)
            cand = set()
            m = h  # need exactly h orbits since sum x = h
            pairs = []
            for i in range(h):
                pairs.append((verts[i], verts[(i + 1) % h]))
            for e in pairs:
                cand.add(e)
            if len(cand) != m:
                continue
            self.edges = cand
            ok = True
            for v in range(h):
                deg = sum(1 for (a, b) in self.edges if a == v) + sum(1 for (a, b) in self.edges if b == v)
                if deg != 2:
                    ok = False
                    break
            if not ok:
                continue
            for (r, c) in self.edges:
                for p in self.orbit(r, c):
                    if p in self.pts:
                        ok = False
                        break
                    self._add_point(p)
                if not ok:
                    break
            if ok and len(self.pts) == 2 * self.n:
                return True
        return False

    def neighbors(self):
        h = self.h
        E = list(self.edges)
        # move 1: flip
        for (r, c) in E:
            if r != c:
                t = (c, r)
                if t not in self.edges:
                    yield (1, (r, c), t)
        # move 2: 2-opt re-pairing over the 4 endpoints, both orientations
        for i in range(len(E)):
            for j in range(i + 1, len(E)):
                a, b = E[i]
                c, d = E[j]
                ends = [(a, b), (c, d)]
                for (p1, q1), (p2, q2) in [((a, c), (b, d)), ((a, d), (b, c))]:
                    for o1 in ((p1, q1), (q1, p1)):
                        for o2 in ((p2, q2), (q2, p2)):
                            if o1 == o2 or o1 in self.edges or o2 in self.edges:
                                continue
                            if o1[0] == o1[1] or o2[0] == o2[1]:
                                pass
                            yield (2, E[i], E[j], o1, o2)

    def apply_move(self, mv):
        if mv[0] == 1:
            self.apply(mv[1], mv[2])
        else:
            self.swap2(mv[1], mv[2], mv[3], mv[4])

    def revert(self, mv):
        if mv[0] == 1:
            self.apply(mv[2], mv[1])
        else:
            self.swap2(mv[3], mv[4], mv[1], mv[2])

    def hill(self, max_steps=200000, time_limit=120.0):
        t0 = time.time()
        e = self.energy()
        steps = 0
        while e > 0 and steps < max_steps and time.time() - t0 < time_limit:
            best = None
            for mv in self.neighbors():
                self.apply_move(mv)
                ne = self.energy()
                self.revert(mv)
                if best is None or ne < best[0]:
                    best = (ne, mv)
                if ne == 0:
                    break
            if best is None:
                return e, steps, "no moves"
            if best[0] >= e:
                return e, steps, "local minimum"
            self.apply_move(best[1])
            e = best[0]
            steps += 1
        return e, steps, ("SOLVED" if e == 0 else "budget")


def run(n, seed, time_limit=120.0):
    s = Rot4Search(n, seed=seed)
    if not s.random_feasible():
        return None, "could not build feasible start"
    from n3il_check import check
    e0 = s.energy()
    e, steps, why = s.hill(time_limit=time_limit)
    if e == 0:
        ok, why2 = check(sorted(s.pts), n)
        inv = set(((n - 1 - y, x) for x, y in s.pts)) == s.pts
        return (sorted(s.pts), ok, inv, steps, e0), why2
    return None, "energy %d after %d steps (%s)" % (e, steps, why)


if __name__ == "__main__":
    sys.path.insert(0, ".")
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 120.0
    for seed in range(3):
        r, msg = run(n, seed=seed, time_limit=tl)
        if r:
            pts, ok, inv, steps, e0 = r
            print("  n=%d seed=%d SOLVED steps=%d initial energy=%d checker=%s rot4=%s"
                  % (n, seed, steps, e0, ok, inv), flush=True)
        else:
            print("  n=%d seed=%d -> %s" % (n, seed, msg), flush=True)
