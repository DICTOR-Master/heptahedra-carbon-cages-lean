# Vendored sources: Euler's formula for convex polyhedra

The theorem `DictoHeptahedra.Platonic.platonic_types_of_polytope` (the five Platonic types for actual convex polyhedra
in real three-space) uses Euler's formula V - E + F = 2 for the geometric faces of a convex polytope. That proof is not
ours. The files it needs are copied here, so that the entry builds against Mathlib alone.

## `vendor/eulers-gem/` (Michal Wallace)

- Source: <https://github.com/tangentproofs/eulers-gem>, directory `lean/`, commit
  `02c67906ae6b427f7c5c73fab0c89e7956a8a3c1`.
- Authors as in the file headers: Michal Wallace, Grok Bot (tangentproofs). The main Euler-Poincaré proof (after
  Paulson's Isabelle development), face finiteness, every edge of a polytope has exactly two vertices
  (`ncard_vertices_of_edge`), the `Set.ncard` double counting, the Euler relation for polyhedral cones, and the
  definitions `affDim`, `IsPolytope`, `IsFaceOf`, `facesOfDim` restated in `Challenge.lean`.
- Files (17): `EulersGem/AffDim`, `CellGeometry`, `Cone`, `ConeFaceCell`, `ConeSlice`, `EdgeVertices`, `Embed`,
  `EulerChar`, `EulerPoincare`, `FaceCell`, `Faces`, `Hyperplane`, `Platonic`, `PlatonicOfEuler`, `Polytope`,
  `PolytopeFaces`, `SimplexEuler` (the import closure of what is used).
- Licence: the file headers state "Copyright (c) 2026 Michal Wallace / tangentproofs" and "Released under Apache 2.0
  license"; the repository's `LICENSE` file is the MIT licence (copyright 2024 tangentstorm). Both permit this
  redistribution. The headers are kept unchanged and the repository's `LICENSE` is copied as
  `vendor/eulers-gem/LICENSE`.

## `vendor/euler-polyhedron/` (Kim Morrison)

- Source: <https://github.com/kim-em/euler-polyhedron>, commit `f3e9e90d5f2a3cde517ed8e51a8d59cdeae092cb`.
- Authors as in the file headers: Kim Morrison, Codex. The final layers: a finite convex hull has a finite halfspace
  presentation (Fourier-Motzkin elimination), which removes the halfspace hypothesis and gives
  `EulerPolyhedron.euler_polyhedron` for every polytope `p` with `affDim p = 3`.
- Files (4): `EulerPolyhedron`, `EulerPolyhedron/Elimination`, `EulerPolyhedron/Representation`,
  `EulerPolyhedron/Halfspaces`.
- Licence: Apache-2.0 (`vendor/euler-polyhedron/LICENSE`); headers kept unchanged.

## Changes made here

Only the Lean module header and one comment line, so that the files can be imported by this entry's modules: the keyword
`module` before the imports, `import` changed to `public import`, and `@[expose] public section` after the imports; in
each of the 19 changed files the line `-- Changed for vendoring (DICTO, 22 Dec 2026): Lean module header only; see
vendor/NOTICE.md.` directly below the unchanged original header (`Elimination` and `Representation` were already modules
and are unchanged). No statement or proof was changed. Upstream both projects use Lean v4.35.0-rc1 with Mathlib commit
`09a9e06e`; here they build unchanged on this entry's toolchain v4.35.0-rc2 with Mathlib `v4.35.0-rc2`.

## Ours

`DictoHeptahedra/EdgeTwoFaces.lean` (not in either upstream project at the vendored commits): every edge of a
3-dimensional convex polytope lies in exactly two 2-faces (through the tangent cone at the midpoint of the edge, whose
faces correspond to the faces of the polytope through the edge; the Euler relation for polyhedral cones leaves exactly
two 2-faces), a 3-dimensional polytope has at least four vertices (Krein-Milman), and the case of exactly two 2-faces is
excluded. `DictoHeptahedra/EulerBridge.lean`: the counting step and the completed classification
`EulerBridge.platonic_types_of_polytope'`, which assumes only `IsPolytope p`, `affDim p = 3`, `a` edges in every 2-face
and `b` edges at every vertex.

## `DictoHeptahedra/Canon/` (ours: The Dehn Canon)

Not a third-party source. Thirteen modules of DICTO's own library *The Dehn Canon*
(<https://github.com/DICTOR-Master/dehn-canon-lean>, commit `5839a825f67e59e524db5bc7223d284ccb379eee`; Palomar
PALOMAR-2026-11-20-000003; Zenodo, DICTO DOI: 10.5281/zenodo.24383552) are included rather than required as a Git
dependency: `DehnCanon1`, `Dehn2Poly`, `Dehn2Local`, `Dehn2Sum`, `Dehn2Cut`, `Dehn2Motion`, `DehnCanon2`, `Dehn2Edges`,
`Dehn2R3`, `Dehn3Sector`, `Dehn3Solids`, `Dehn4Similar`, `Dehn4Simplex` (the import closure of what Proposition 4 uses: the invariant
`dehnSet` of a set, its additivity over dissections, its invariance under rigid motions, its scaling, and that it is not
zero for the regular tetrahedron; and, in `Dehn4Simplex`, the Dehn invariant of a tetrahedron given by its corners and
face normals as a sum over its six edges, used by `DictoHeptahedra/DehnPlatonic.lean`). They are unchanged except that
their imports read `DictoHeptahedra.Canon`, and that `Dehn4Simplex` imports `Dehn4Similar` in place of `Dehn4Rational`,
none of whose declarations it uses; the
namespace is `DehnCanon.Library`. `DictoHeptahedra/DehnCut.lean` (new in this entry) proves Proposition 4 from them.
