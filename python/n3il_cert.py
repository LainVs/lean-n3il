# -*- coding: utf-8 -*-
"""Mirror of the author's SlopeTree certificate (logistics, not design).

Purpose: take a point configuration found by the solver and emit the exact certificate format that
lean_project/n3il_pkg's `checkNoThreeInLine` expects, so the researcher never has to hand-type a
160-node tree, and so I can report the resulting term size before anyone commits to an n.

The semantics reproduced here are READ OFF the delivered Lean, not invented:

    checkSlopeTree p lo hi (.node u l r) =
        lexLtBool p u && optCrossLo p lo u && optCrossHi p hi u
        && checkSlopeTree p lo (some u) l && checkSlopeTree p (some u) hi r
    optCrossLo p (some a) u = 0 < crossInt p a u      (u strictly CCW of a, about p)
    optCrossHi p (some b) u = 0 < crossInt p u b      (b strictly CCW of u, about p)

so a tree is a BST whose in-order walk is angular order about p, in the open sector (lo, hi),
and every node is lexicographically after the pivot.
"""
from __future__ import annotations


def cross(p, q, r) -> int:
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def lex_lt(p, q) -> bool:
    return p[0] < q[0] or (p[0] == q[0] and p[1] < q[1])


def angle_key(p, q) -> float:
    """Total order on directions from p consistent with the cross-product test.

    `cross(p, a, b) > 0` means b is CCW of a. The checker only admits nodes with `lexLt p u`,
    i.e. directions with dx > 0 or (dx = 0 and dy > 0) - a **closed half-plane of width π**. Inside
    that region the signed angle lives in (-pi/2, pi/2], where cross > 0 is exactly
    "native atan2 order". Applying `% (2*pi)` is WRONG: it wraps the right half-plane across the
    seam and breaks the angular order the tree must satisfy.
    """
    import math
    return math.atan2(q[1] - p[1], q[0] - p[0])


def build_tree(p, pts):
    """Balanced BST over the angularly sorted points that are lex-after p. Returns nested tuples.

    Node = (point, left, right); leaf-less empty = None.
    """
    cand = sorted((q for q in pts if lex_lt(p, q)), key=lambda q: angle_key(p, q))
    if not cand:
        return None
    mid = len(cand) // 2
    return (cand[mid], build_tree(p, cand[:mid]), build_tree(p, cand[mid + 1:]))


def check_tree(p, lo, hi, t, depth=0):
    """Python mirror of checkSlopeTree; returns True/False exactly like the Bool version."""
    if t is None:
        return True
    u, l, r = t
    if not lex_lt(p, u):
        return False
    if lo is not None and not (0 < cross(p, lo, u)):
        return False
    if hi is not None and not (0 < cross(p, u, hi)):
        return False
    return (check_tree(p, lo, u, l, depth + 1) and check_tree(p, u, hi, r, depth + 1))


def certificate(pts, n):
    """The (points, trees) pair checkNoThreeInLine consumes, plus term-size statistics."""
    ordered = sorted(pts, key=lambda q: (q[0], q[1]))
    trees = [build_tree(p, ordered) for p in ordered]
    nodes = sum(count(t) for t in trees)
    return ordered, trees, nodes


def count(t):
    return 0 if t is None else 1 + count(t[0 + 1]) + count(t[2])


def lean_list_point(pts) -> str:
    """Explicit constructor form. `{ x := .., y := .. }` structure literals plus dot-notation
    `.node` parse ambiguously when nested, so every application is written out and parenthesized."""
    return "[" + ", ".join("NoThreeInLineCert.Point.mk %d %d" % (x, y) for x, y in pts) + "]"


def lean_tree(t) -> str:
    if t is None:
        return "NoThreeInLineCert.SlopeTree.empty"
    u, l, r = t
    return ("(NoThreeInLineCert.SlopeTree.node (NoThreeInLineCert.Point.mk %d %d) %s %s)"
            % (u[0], u[1], lean_tree(l), lean_tree(r)))


def lean_trees(trees) -> str:
    return "[" + ",\n  ".join(lean_tree(t) for t in trees) + "]"


if __name__ == "__main__":
    import sys
    import time

    sys.path.insert(0, ".")
    from n3il_check import check
    from n3il_sat import solve

    print("n  points  tree nodes  my mirror accepts all trees   checker")
    for n in (4, 6, 8, 10, 12, 14):
        t0 = time.time()
        pts, _ = solve(n, 2 * n)
        if pts is None:
            print("%-3d SAT failure" % n)
            continue
        ordered, trees, nodes = certificate(pts, n)
        alls = all(check_tree(p, None, None, t) for p, t in zip(ordered, trees))
        ok, why = check(ordered, n)
        print("%-3d %-8d %-12d %-26s %s   (%.1fs)"
              % (n, len(ordered), nodes, alls, ok, time.time() - t0), flush=True)
