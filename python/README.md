# Verifier-side tooling - NOT evidence

These programs produce and cross-check *candidates*. Nothing in this directory establishes a
theorem. A result exists only when `lake build` accepts the Lean declaration and `#print axioms`
shows the intended trust base.

Two things are deliberately kept independent here:

* `n3il_check.py` uses plain integer cross products and imports no solver, no numpy, no sympy.
  Any witness from any other program must pass it before anyone is told about it.
* `n3il_rot4_sat.py` / `n3il_cegar.py` / `n3il_sa.py` are separate encodings, so agreement between
  them is agreement between independent implementations rather than a rerun of one.

Requirements: `pip install python-sat ortools` (CaDiCaL and CP-SAT), or run the repo's own
`.venv-solver`. `n3il_check.py` alone needs nothing.

Known bugs already found and fixed in here, recorded because each one would have produced a
wrong conclusion:

1. `CardEnc` allocates auxiliary variables from `top_id + 1` *per call*; without threading `top_id`
   forward the auxiliaries reuse grid variable ids and the solver reports UNSAT for configurations
   that provably exist. (`CNFPlus` exposes `nv`, not `top_id`.)
2. Applying `sum w x >= 2` to the collinear constraints as well as the row/column ones demanded
   exactly two points on every long line and made n = 4 unsatisfiable. No-three-in-line is an upper
   bound only.
3. `atan2 % (2*pi)` breaks the angular order: `cross > 0` matches angle order only inside the
   half-plane that the checker's `lexLt p u` requirement guarantees. Use native `atan2`.
4. `is not` on variable ids past CPython's small-int cache compares a variable as different from
   itself, emitting unit clauses that silently forbid the diagonal orbits.
