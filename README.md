# No-Three-In-Line, kernel-verified (line 4)

Lean 4 formalization of an exact decision procedure for the **no-three-in-line problem** on the
`n x n` integer grid, written entirely in **pure Lean 4 core with zero Mathlib dependencies**.

* Formalization author: **Gemini** (web), which wrote every Lean declaration in this repository.
* Verification, compilation, axiom audit and search tooling: the operator of this repository.
* Toolchain: `leanprover/lean4:v4.36.0`.

## What is machine-checked right now

`lake build` -> **exit 0, 4 jobs**.

```lean
theorem exists_noThreeInLine_4_8 :
    ∃ pts : List Point,
      pts.length = 8 ∧ InGrid 4 pts ∧ PairwiseDistinct pts ∧ NoThreeCollinear pts
```

proved by `decide` over the kernel-reducible checker `checkNoThreeInLine`, lifted to the Prop
statement through `checkNoThreeInLine_sound`. **No `native_decide`, no `sorry`.**

This is an **end-to-end machinery test at n = 4**, not a new mathematical result: `2n`-point
solutions have been known for n = 4 since the classical literature. What is new here is the
*route*: a decision procedure that the kernel itself accepts, with no external oracle.

## What is NOT yet machine-checked

Configurations found by the search tooling for n = 32, 36 and 40 pass an independent pure-integer
verifier (`python/n3il_check.py`) and are rot4-invariant, but they have **not** been wrapped as
Lean theorems yet. They are candidates, and this repository does not present them as results.

## Axiom audit (live kernel, all 34 theorem/lemma declarations)

| bucket | count |
|---|---|
| zero axioms | **9** |
| `propext` only | 4 |
| `propext` + `Quot.sound` | 21 |
| uses `Classical.choice` | **0** -> **34/34 choice-free** |
| `sorry` / `native_decide` | **0** |

Zero-axiom declarations: `bool_and_left`, `bool_and_right`, `checkAllPivots_cons`,
`checkNoThreeInLine_intro`, `memSlopeTree_sound`, `of_crossPosBool`, `of_lexLtBool`,
`of_ptEqBool`, `witness4_check`.

Private lemmas print as `_private.NoThreeInLineCert.0....` and are unreachable from outside the
module, so the complete audit inserts the `#print axioms` block inside a **scratch copy** of the
package; the shipped sources are not modified to produce the audit.

## How the checker works

For each pivot `p`, a `SlopeTree` certificate is a binary search tree whose in-order walk is the
angular order of the selected points around `p`, restricted to points lexicographically after `p`.
`checkSlopeTree p lo hi t` verifies that ordering with **one exact integer cross product per node**,
so the whole certificate costs `O(m log m)` cross products for `m` points instead of the `O(m^3)`
of brute-force triple enumeration. `checkNoThreeInLine` combines it with grid-bounds and
lexicographic-order checks; all of it is `Nat`/`Int` arithmetic, hence kernel-reducible.

## Problem status, with sources (checked 2026-12-08)

* The trivial upper bound is `2n` (pigeonhole: `2n + 1` points force three in a column).
* `2n`-point solutions are known for **every n <= 78 except n = 75 and n = 77**; the first open even
  target is n = 80. Source: Achim Flammenkamp's maintained page,
  `wwwhomes.uni-bielefeld.de/achim/no3in/readme.html`, tables dated 2026-07-19 / updated 2026-10-28.
  Attributions visible there: Marijn Heule (SAT) for n = 65, 67, 69, 70, 71, 72, 73, 76;
  Thomas Prellberg with Mitchell Riley (CP) for n = 47-56, 58-64, 66, 68, 74, 78;
  Aleksei Kudriashov for n = 33, 36, 37, 39; Jacob Davies for n = 21..57.
* Best known construction for arbitrary n is `(3/2 - eps) n` (Hall, Jackson, Sudbery, Wild 1975).
* Guy & Kelly (1968) conjectured the maximum drops below `2n`; their original heuristic constant was
  `2*sqrt(pi^2/(3*sqrt(3))) ~ 1.874`, and **after an error in the heuristic was found, Guy corrected
  it to the stronger `pi/sqrt(3) ~ 1.814`**. Cite the corrected constant.

## Relation to prior work (stated plainly, so nothing is overclaimed)

* **The problem statement is already formalized in Lean.** `google-deepmind/formal-conjectures`,
  `FormalConjectures/GreensOpenProblems/72.lean` states it (as Green's Open Problem 72) and proves
  the pigeonhole upper bound; that file depends on Mathlib (`Collinear ℝ`, `Finset`, `sSup`).
  So "first to state it in Lean" is not ours.
* **Certified computation exists.** `arXiv:2609.25133` certifies results via DRAT proofs plus a
  second program sharing no code. It does not use a proof assistant.
* What this repository adds is a **zero-Mathlib** decision procedure whose verdicts the **Lean
  kernel itself** accepts - a strictly stronger notion of certification than re-running a second
  program.

## Layout

| path | what |
|---|---|
| `NoThreeInLineCert.lean` | the entire formalization (author: Gemini) |
| `BUILD_LOG.txt` | build, audit and search measurements, append-only |
| `python/` | verifier-side tooling: independent checker, SAT/CP encodings, annealing prototype |
| `rejected/` | attempts that did not survive verification, kept for the record |

`python/` is **not** evidence. It produces candidates; only `lake build` plus `#print axioms` is.
