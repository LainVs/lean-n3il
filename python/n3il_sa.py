# -*- coding: utf-8 -*-
"""Experiment C1: conflict-oriented Metropolis simulated annealing on the strict 2-regular manifold.

Schedule is the researcher's, transcribed literally (docs/gemini-n3il-r7 capture, 四.1):

  energy      E_orb = E / 4   (she proved E is always a multiple of 4 under even-n rot4)
  proposal    ONE neighbour per step, never a full neighbourhood scan:
                o1 <- with prob 0.85 a selected orbit lying on some line with k_L >= 3,
                     else uniform among the h selected orbits;
                if o1 = (r,c) is non-diagonal and (c,r) is free -> propose the 1-orbit flip with
                  prob 0.15; otherwise pick another selected orbit o2 uniformly and propose one
                  legal 2-orbit switch target pair uniformly.
  acceptance  Metropolis on E_orb: dE <= 0 always accepted; dE > 0 accepted with prob exp(-dE/T)
  cooling     geometric, T0 = 1.5 -> T_end = 0.08, per-step ratio (T_end/T0)^(1/S)
  budget      n=36: 10 restarts x S=100,000, wall cap 120 s
              n=40: 10 restarts x S=200,000, wall cap 180 s
  stop        the first run that reaches E = 0, then the independent checker must agree.

Implementation note that matters for correctness: energy is kept as per-line POINT counts, so
adding a point costs one increment per distinct line through it and the delta is
    dE = #{lines through the point that already hold >= 2 points}
for an addition (and the mirror image for a removal). I did NOT derive line sizes from pair counts
by inverting C(k,2): during an incremental update the pair count is momentarily non-triangular and
the inversion would be wrong. Both forms are checked against each other in the self-test.
"""
from __future__ import annotations

import itertools
import math
import random
import sys
import time
from collections import defaultdict

from n3il_rot4 import orbit_of


def line_key(p, q):
    dx, dy = q[0] - p[0], q[1] - p[1]
    g = math.gcd(dx, dy) or 1
    dx, dy = dx // g, dy // g
    if dx < 0 or (dx == 0 and dy < 0):
        dx, dy = -dx, -dy
    return (dx, dy, dy * p[0] - dx * p[1])


def canon(p, n, h):
    for q in orbit_of(p[0], p[1], n):
        if q[0] < h and q[1] < h:
            return q
    raise AssertionError


class SA:
    def __init__(self, n, seed=0):
        self.n, self.h = n, n // 2
        self.rng = random.Random(seed)
        self.pts = set()
        self.edges = set()
        self.cnt = defaultdict(int)     # line key -> number of selected points on it
        self.E = 0                      # raw energy, sum of max(0, k-2)

    # ---- bookkeeping ----------------------------------------------------
    def _lines_through(self, p):
        """Distinct line keys from p to the current points, with how many current points lie
        on each. Counting occurrences (not just first sight) is the fix: a line created by the
        pair (p, q) already holds TWO points, and treating it as one under-counted every line,
        which silently drove the energy toward 0.
        """
        out = {}
        for q in self.pts:
            k = line_key(p, q)
            out[k] = out.get(k, 0) + 1
        return out

    def _add(self, p):
        """Invariant: cnt holds exactly the lines with >= 2 selected points, valued by that count.
        A line seen here with a single existing point is legitimately absent from cnt."""
        for k, c in self._lines_through(p).items():
            old = self.cnt.get(k)
            if old is None:
                if c != 1:
                    raise AssertionError("missing line %r should be recorded, saw %d points" % (k, c))
                old = 1
            elif old != c:
                raise AssertionError("line count drift: recorded %d, found %d" % (old, c))
            new = old + 1
            self.E += max(0, new - 2) - max(0, old - 2)
            self.cnt[k] = new
        self.pts.add(p)

    def _del(self, p):
        self.pts.discard(p)
        for k, c in self._lines_through(p).items():
            old = self.cnt.get(k)
            if old is None or old != c + 1:
                raise AssertionError("line count drift on delete: recorded %r, expect %d" % (old, c + 1))
            self.E += max(0, c - 2) - max(0, old - 2)
            if c >= 2:
                self.cnt[k] = c
            else:
                del self.cnt[k]

    def _add_orbit(self, o):
        for p in orbit_of(o[0], o[1], self.n):
            self._add(p)
        self.edges.add(o)

    def _del_orbit(self, o):
        for p in orbit_of(o[0], o[1], self.n):
            self._del(p)
        self.edges.discard(o)

    def energy_from_scratch(self):
        """Independent recomputation, used only by the self-test."""
        grp = defaultdict(set)
        for a, b in itertools.combinations(self.pts, 2):
            grp[line_key(a, b)].update((a, b))
        return sum(max(0, len(v) - 2) for v in grp.values())

    # ---- start ----------------------------------------------------------
    def feasible_start(self):
        h = self.h
        for _ in range(400):
            self.pts.clear(); self.edges.clear(); self.cnt.clear(); self.E = 0
            v = list(range(h))
            self.rng.shuffle(v)
            cand = set((v[i], v[(i + 1) % h]) for i in range(h))
            if len(cand) != h:
                continue
            ok = True
            for o in cand:
                for p in orbit_of(o[0], o[1], self.n):
                    if p in self.pts:
                        ok = False
                        break
                    self._add(p)
                if not ok:
                    break
                self.edges.add(o)
            if ok and len(self.pts) == 2 * self.n:
                return True
        return False

    # ---- proposal -------------------------------------------------------
    def _conflict_orbits(self):
        bad = set()
        for k, c in self.cnt.items():
            if c >= 3:
                dx, dy, inv = k
                for p in self.pts:
                    if dy * p[0] - dx * p[1] == inv:
                        bad.add(canon(p, self.n, self.h))
        return bad

    def propose(self):
        h = self.h
        E = list(self.edges)
        bad = self._conflict_orbits()
        if bad and self.rng.random() < 0.85:
            o1 = self.rng.choice(sorted(bad))
        else:
            o1 = self.rng.choice(E)
        r, c = o1
        if r != c and (c, r) not in self.edges and self.rng.random() < 0.15:
            return (1, o1, (c, r))
        others = [e for e in E if e != o1]
        if not others:
            return None
        o2 = self.rng.choice(others)
        a, b = o1
        cc, d = o2
        targets = []
        for (p1, q1), (p2, q2) in (((a, cc), (b, d)), ((a, d), (b, cc))):
            for o_1 in ((p1, q1), (q1, p1)):
                for o_2 in ((p2, q2), (q2, p2)):
                    if o_1 == o_2 or o_1 in self.edges or o_2 in self.edges:
                        continue
                    if o_1[0] >= h or o_1[1] >= h or o_2[0] >= h or o_2[1] >= h:
                        continue
                    targets.append((o_1, o_2))
        if not targets:
            return None
        t1, t2 = self.rng.choice(targets)
        return (2, o1, o2, t1, t2)

    def apply(self, mv):
        if mv[0] == 1:
            self._del_orbit(mv[1]); self._add_orbit(mv[2])
        else:
            self._del_orbit(mv[1]); self._del_orbit(mv[2])
            self._add_orbit(mv[3]); self._add_orbit(mv[4])

    def undo(self, mv):
        if mv[0] == 1:
            self._del_orbit(mv[2]); self._add_orbit(mv[1])
        else:
            self._del_orbit(mv[3]); self._del_orbit(mv[4])
            self._add_orbit(mv[1]); self._add_orbit(mv[2])

    # ---- run ------------------------------------------------------------
    def anneal(self, S, T0=1.5, T1=0.08, wall=None):
        t0 = time.time()
        ratio = (T1 / T0) ** (1.0 / S)
        T = T0
        steps = accepted = 0
        best = self.E
        while steps < S and self.E > 0:
            if wall and time.time() - t0 > wall:
                break
            mv = self.propose()
            T *= ratio
            steps += 1
            if mv is None:
                continue
            e_before = self.E
            self.apply(mv)
            d = (self.E - e_before) / 4.0
            if d <= 0 or self.rng.random() < math.exp(-d / T):
                accepted += 1
                if self.E < best:
                    best = self.E
            else:
                self.undo(mv)
            if self.E == 0:
                break
        return steps, accepted, best, time.time() - t0


def one_run(n, S, seed, wall):
    s = SA(n, seed=seed)
    if not s.feasible_start():
        return None
    s0 = s.E
    steps, acc, best, secs = s.anneal(S, wall=wall)
    if s.E == 0:
        from n3il_check import check
        ok, why = check(sorted(s.pts), n)
        inv = set(((n - 1 - y, x) for x, y in s.pts)) == s.pts
        return dict(solved=True, start=s0, steps=steps, acc=acc, secs=secs,
                    tput=steps / max(secs, 1e-9), ok=ok, inv=inv,
                    orbits=len(s.edges), points=len(s.pts), state=s)
    return dict(solved=False, start=s0, best_orb=best // 4, steps=steps, acc=acc,
                secs=secs, tput=steps / max(secs, 1e-9), final_orb=s.E // 4)


if __name__ == "__main__":
    sys.path.insert(0, ".")
    import json

    n = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    S = {"36": 100000, "40": 200000}.get(str(n), 100000)
    wall = {"36": 120.0, "40": 180.0}.get(str(n), 120.0)
    restarts = 10
    per_run = wall / restarts
    START = time.time()
    print("C1 n=%d  S=%d  total wall cap=%.0fs  restarts=%d (per-run %.1fs)"
          % (n, S, wall, restarts, per_run), flush=True)
    for i in range(restarts):
        r = one_run(n, S, seed=1000 + i, wall=per_run)
        if r is None:
            print("  run %d: no feasible start" % i, flush=True)
            continue
        if r["solved"]:
            print("  run %d: SOLVED start E_orb=%d steps=%d acc=%d %.1fs %.0f steps/s "
                  "checker=%s rot4=%s orbits=%d points=%d"
                  % (i, r["start"] // 4, r["steps"], r["acc"], r["secs"], r["tput"],
                     r["ok"], r["inv"], r["orbits"], r["points"]), flush=True)
            if r["ok"] and r["inv"]:
                s = r["state"]
                json.dump({"n": n, "points": [[int(a), int(b)] for a, b in sorted(s.pts)]},
                          open("n3il_witness_n%d_C1.json" % n, "w"))
                print("     written n3il_witness_n%d_C1.json" % n, flush=True)
                break
        else:
            print("  run %d: best E_orb=%d final=%d start=%d steps=%d acc=%d %.1fs %.0f steps/s"
                  % (i, r["best_orb"], r["final_orb"], r["start"] // 4, r["steps"], r["acc"],
                     r["secs"], r["tput"]), flush=True)
        if time.time() - START > wall:
            print("  wall cap reached", flush=True)
            break
