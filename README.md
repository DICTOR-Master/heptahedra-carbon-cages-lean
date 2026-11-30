# The DICTO Heptahedra in Lean

A Lean 4 / Mathlib formalisation of **Corollary 2, Proposition 3 and the cone part of Theorem 7 of DICTO's paper #126**,
*The DICTO Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space* (Zenodo 2026,
[doi:10.5281/zenodo.24698638](https://doi.org/10.5281/zenodo.24698638)).

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

Take any tetrahedron `O, X₁, X₂, X₃`, keep the corner `O`, and cut each other corner off by the plane parallel to the
opposite face, a third of the way along its edges (`cutTet`). The piece is a heptahedron (3 triangles, 3 pentagons, 1 hexagon).

* **Every tetrahedron** (`corollary2`). The translates of the piece and of its point reflection by the lattice spanned by
  `(2/3)(Xᵢ - O)` cover space, and two different tiles have disjoint interiors. For the regular tetrahedron this is the
  tiling of Conway and Torquato (2006).
* **Parallelepiped halves** (`par_eq_union`, `half2_eq_refl`, `cutTet_eq_half1`). The plane `s + t + r = 3/2` through the
  centre of the parallelepiped `o + s a + t b + r c` splits it into two halves, each the point reflection of the other; the cut
  tetrahedron is the first half for the edges `(2/3)(Xᵢ - O)`.
* **Shells and windows, cone part** (`half1_shift_cone`, `half2_shift_cone`, `window_cover`). Pieces moved by whole-number
  steps stay in the cone of their tetrahedron, and every cone point with `s + t + r < d + 1` lies in a first half of depth at
  most `d` (the build of the growth rule) or a second half of depth at most `d - 1` (the window pieces).

## Correspondence with the paper

| #126 | Lean (`Challenge.lean`) |
|---|---|
| Corollary 2, tiling part | `corollary2` |
| Proposition 3 | `par_eq_union`, `half2_eq_refl`, `cutTet_eq_half1` |
| Theorem 7, cone part | `half1_shift_cone`, `half2_shift_cone`, `window_cover` |

Not formalised: the congruence clause of Corollary 2; that the cones of a convex solid's tetrahedra have disjoint interiors
and the counts of Theorem 7; Propositions 4 (Dehn), 5 (fractal dissection), 6 (pits) and 8 (every dimension).

## Proof account

The proofs are in the library `DictoHeptahedra` (namespace `DictoHeptahedraProof`): `Halves` (Proposition 3), `Corollary`
(the cut tetrahedron is the first half; cover by floors of the coordinates; strict parts of two tiles meet only if the tiles
are equal, by uniqueness of coordinates), `Tiling` (interior points satisfy the strict inequalities: from an interior point
one can step a little along each edge and along the diagonal and stay in the tile), `Shells` (cone and cover). `Solution.lean`
transfers each theorem by definitional unfolding.

## Checking

`lake build`, then `scripts/verify-comparator.sh` (Lean's kernel and the toolchain's independent kernels NanoDa and
con-ron). Axioms: `propext`, `Classical.choice`, `Quot.sound` only. Negative controls (in the paper's study record): cutting at
3/5 instead of a third, and the window bound `d + 2` instead of `d + 1`, break the proofs; a changed Challenge statement is
rejected by the comparator.

## Licence

Apache-2.0 (code); the paper is CC BY-SA 4.0.
