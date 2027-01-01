# The DICTO Heptahedra in Lean

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-04-000069.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000069)

A Lean 4 / Mathlib formalisation of **Corollary 2, Propositions 3, 4, 5, 6 and 9, Theorems 7 and 8 (for every convex
solid cut from its centre, its faces cut by diagonals or from a point; every skin of the icosahedron and dodecahedron
builds a Goldberg cage; the subdivided net of every class), and Proposition 10 (the star law: parts (a), the one-tetrahedron part of (c) and the
close-packed vertex star of (b)) of DICTO's paper #126**, *The DICTO
Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space* (Version 4, 4 December 2026,
DICTO DOI: [10.5281/zenodo.24830778](https://doi.org/10.5281/zenodo.24830778); all versions
[10.5281/zenodo.24698637](https://doi.org/10.5281/zenodo.24698637)).

**Known, new, and the question answered.** The piece is known as a type: a plane through the centre of a parallelepiped that
cuts all six faces divides it into two congruent space-filling heptahedra (Goldberg 1978, Section 4 and types 7-XVI, 7-XVII;
Goldberg 1977 for the halves of the cube and of rhombohedra cut at right angles to the main diagonal), and for the regular
tetrahedron the piece and its tiling are in Conway and Torquato (2006). DICTO found the pieces independently, by another
route, and Goldberg's general fact is credited. The cages are classical too: the Goldberg polyhedra GP(h, k) (Goldberg 1937),
the icosahedral triangulations of class (h, k) (Caspar and Klug 1962; Coxeter 1971), whose duals include the carbon cages
C20, C60, C80, C240, …. New in the source and proved here for every depth `d`: build the pieces outward from the centre of a
solid, cone by cone over its surface triangles; then the pieces of skin `d` touching through their pentagon faces form exactly
the dual graph of the surface cut into `(d + 1)²` small triangles per face (`global_network`), one piece for each vertex of
that graph and one pentagon contact for each edge. For the dodecahedron and icosahedron builds (proved to satisfy the
hypothesis from exact coordinates) this is the network of the Goldberg cages GP(d + 1, d + 1) (C60, C240, C540, C960, …) and
GP(d + 1, 0) (C20, C80, C180, C320, …), for every `d` by graph isomorphisms with GP built from Coxeter's net (`ico_skin_GP`,
`dod_skin_GP`), and for `d = 0` to `3` also by kernel-checked isomorphisms with independently built cage graphs; the bodies
of the octahedron and cube builds give the cube graph and the truncated octahedron. Question answered (DICTO's):
which pieces cut from the centre of a solid fill space, and what do their skins build around it? And where do the cut
corners go: the corner cut at a point is the one-third homothety of its tetrahedron (1/27 of the volume, the heptahedron
keeping exactly 8/9), and at an atom of the close-packed honeycomb the 48 corners cut there form one solid star.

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

* **Skins and their bond networks, Theorem 8 core** (`Challenge.lean`, section Theorem 8). In the cone coordinates
  `coordMap o a b c x = o + x₀ a + x₁ b + x₂ c` the piece at `n ∈ ℤ³` is the half `∑ tᵢ ≤ 3/2` of the unit cell at `n`
  (`t = x - n`) and the window piece the other half (`coordMap_piece`, `coordMap_window`: the translates of `half1`, `half2`).
  A contact of positive area is three points not on a line in the intersection (`areaContact`); when the three steps
  `a, b, c` are linearly independent, the affine coordinate map keeps it both ways (`areaContact_image_iff`, whose hypothesis
  is this independence; for dependent steps the map is not one to one and the equivalence can fail).
  - Unit-cube contact lemma (`pent_contact_iff`, `pent_piece_piece`, `pent_window_window`, `pent_overlap`,
    `contact_in_pentagons`): in the whole lattice tiling a pentagon face of the piece at `n` and a pentagon face of the window
    piece at `m` overlap in positive area exactly when `m = n - e_k`; then the overlap is the hexagon `1/2 ≤ ∑ tᵢ ≤ 3/2` on
    the plane `x_k = n_k`, and it is the whole contact of the two pieces. Two different pieces, or two different window
    pieces, never have overlapping pentagon faces.
  - One cone (`skin_network`, `skin_network_real`, `skin_piece_window`): skin `d` is the pieces with `∑ nᵢ = d` and the
    window pieces with `∑ mᵢ = d - 1` (`n, m ≥ 0`). For two different members, a pentagon contact, and also any contact of
    positive area, happens exactly when their sections by the plane `∑ xᵢ = d + 1` share a side. These sections are the up
    triangles (pieces) and down triangles (window pieces) of the triangle `xᵢ ≥ 0, ∑ xᵢ = d + 1` cut into `(d + 1)²`
    (`section_eq`, `skin_sections_cover`, `sections_no_overlap`). So the bond network of skin `d` in one cone is the dual
    graph of that subdivision.
  - A wall between two cones (`wall_piece_piece`, `wall_window_window`, `wall_piece_window`): for the neighbouring cone
    over the same two steps `a, b` with third step `α a + β b - γ c`, `γ > 0`, two pieces meet in positive area exactly when
    both sit on the wall in the same wall cell, and then their pentagon faces on the wall overlap; two window pieces on the
    wall in the same wall cell meet in positive area, inside a triangle face, and no pentagon face of a window piece takes
    part in a contact across the wall; a piece and a window piece of the two cones never meet in positive area (they may
    share a segment).

* **The whole build, Theorem 8** (`Challenge.lean`, last section). `ClosedFan` is the cone-adjacency hypothesis (independent
  steps; across each wall a partner cone sharing two steps with its third step strictly on the other side; any two cones
  that are not partners separated by a linear form vanishing at most along one edge ray).
  - `global_network`: in a closed fan, two different members of skin `d` have a bond (a pentagon contact) exactly when
    their small triangles share a side; the bond network of skin `d` is the dual graph of the surface cut into `(d + 1)²`
    small triangles per face.
  - `ico_closedFan`, `dod_closedFan`: the icosahedron build (20 cones over the faces of the icosahedron) and the
    dodecahedron build (60 cones over the cone triangulation of the dodecahedron; pentakis dodecahedron as a combinatorial name only) are closed fans, proved from exact
    coordinates in `ℤ[φ]` by kernel-checked certificates (wall coefficients by Cramer's rule, a separating plane for every
    other pair), for any positive placement `λ` of the corners along their directions. `ico_surface`, `dod_surface` are
    finite coordinate checks: 12 (32) directions, 20 (60) different triangles whose corners are at the edge distance (for
    the dodecahedron build, a face-centre direction `c` and two vertices at the edge distance on the face of `c`, where
    `c · v` is largest); for the icosahedron these are its faces; for the dodecahedron the check is of the cone triangulation (each face coned from its centre direction), and the name pentakis dodecahedron is combinatorial: the check verifies the edge and face-direction incidences, not strict support (at the listed coordinates two triangles of adjacent faces can share a supporting plane), and no facet claim is made for a radial realization.
  - `fan_disjoint`, `ico_fills`, `dod_fills`, `oct_fills`, `cub_fills`: **the builds fill space.** In any closed fan
    two different members of the build (pieces and window pieces of any skins) have disjoint interiors
    (`fan_disjoint`). For the icosahedron, dodecahedron, octahedron and cube builds, every point of `ℝ³` lies in a
    member of some skin, and two different members have disjoint interiors (`FillsSpace`), for any positive placement
    `λ` of the corners. The closed-fan certificates give wall adjacency and separation only (in a space of more than
    three dimensions the general hypothesis `ClosedFan` allows all steps in a proper subspace); the cover is a
    separate argument: one linear form per cone such that across each wall the neighbour's form agrees on the two
    shared steps and is smaller on the third (a convex lifting of the fan, checked exactly in `ℤ[φ]`); for a point
    `x`, take the cone whose form is largest at `x`; its three steps are independent (the one clause of the closed-fan
    certificate used here), so `x` has coordinates in it, and each is nonnegative because the neighbour's form is not
    larger at `x`; the member at the floor of the coordinates contains `x`.
  - `ico_network`, `dod_network`: the global statement for the two builds; `ico_pieces`, `dod_pieces`: skin `d` has
    `20 (d + 1)²` and `60 (d + 1)²` members; `ico_bonds`, `dod_bonds`: every member has exactly three bonds, and there are
    `30 (d + 1)²` and `90 (d + 1)²` bonds.
  - `ico_skin0_C20`, `ico_skin1_C80`, `ico_skin2_C180`, `ico_skin3_C320`, `dod_skin0_C60`, `dod_skin1_C240`,
    `dod_skin2_C540`, `dod_skin3_C960`: for skins 0 to 3 the bond graph is isomorphic to the Goldberg graphs C20, C80,
    C180, C320 (GP(1,0), GP(2,0), GP(3,0), GP(4,0)) and C60, C240, C540, C960 (GP(1,1), GP(2,2), GP(3,3), GP(4,4)). These
    are built independently: the dodecahedron and the truncated icosahedron from coordinates, then chamfers (C80, C240,
    C320 = chamfer of C80, C960 = chamfer of C240) and leapfrogs (C180 = leapfrog of C60, C540 = leapfrog of C180), each
    stage tabulated and checked against its definition by the kernel. That these eight graphs are the Goldberg
    graphs of their classes is proved, not cited: `cages_GP` gives an isomorphism of each with Coxeter's net (`coxGraph m 0`
    and `coxGraph m m`, `m = 1, …, 4`). Each isomorphism is a permutation found by search and checked by the kernel.
  - **Every skin** (`AllSkins.lean`, `CoxNet.lean`). `ico_skin_GC`, `dod_skin_GC`: for every closed fan of the two builds
    (every positive placement `λ`) and every `d`, the bond graph of skin `d` is isomorphic to `gcGraph L (d + 1)`, the
    dual graph of the `(d + 1)`-fold subdivision of the build surface (small triangles, points written as integer
    combinations of the corner labels, joined when they share a side): GC(d + 1, 0) of C20 and of C60, whose duals the
    two surfaces are (`icoL_dual_C20`, `dodL_dual_C60`, in the library). `coxGraph h k` is GP(h, k) built structurally
    from Coxeter's class-`(h, k)` net on the icosahedron (Coxeter 1971): the unit triangles of the lattice `a + bτ` in a
    face (scaled by `T = h² + hk + k²`, unfolded across an edge into the neighbouring face as in `gpNet`) whose centre
    lies in the face, joined when they share a side. `gc_GP_ico`, `gc_GP_dod`: GC(m, 0)[C20] = GP(m, 0) and
    GC(m, 0)[C60] = GP(m, m) as graph isomorphisms for every `m ≥ 1`; for class `(m, m)` a corner and the two
    neighbouring face centres span a lattice triangle of side `m`, and the 60 such triangles are the triangles of the
    cone triangulation of the dodecahedron (pentakis dodecahedron as a combinatorial name). `ico_skin_GP`, `dod_skin_GP` combine them: skin `d` is GP(d + 1, 0), resp. GP(d + 1, d + 1),
    for every `d`. Exact integer proofs for all `m`, not finite checks.
  - **DICTO's Penta-die (#35), an addition** (`PentaData.lean` to `PentaBuild.lean`, `Faces.lean`, `PentaFaces.lean`,
    `CoxBox.lean` to `CoxCount.lean`, `PentaDie.lean`, `PentaCage.lean`). The Penta-die has 72 pentagon faces (12 regular,
    60 congruent) and 110 corners. The fair Penta-die of #35 is fixed by solid-angle equations, not by exact coordinates;
    the build here is the member of its family with exact coordinates in `ℚ(√5)`: 12 faces on the planes
    `g c · y = φ²`, `c = (0, φ, 1)`, and 60 on `g (c + μ (1, φ², 0)) · y = ρ φ²` (`g` the 60 rotations of the
    icosahedron), `μ = 7√5/12`, `ρ = 23/16 + 29√5/48`. It has the faces and corners of the Penta-die and is not claimed
    fair. `pd_surface`: it is a convex solid with 110 corners and 72 pentagon faces, 12 regular and 60 congruent (finite
    checks in `ℤ[φ]`). The build has one cone per face side, 360 cones (the centre of a face and two neighbouring
    corners). `pd_closedFan`: it is a closed fan, from the coordinates. `pd_bonds`: skin `d` has `360 (d + 1)²` members,
    three bonds each, `540 (d + 1)²` bonds. `pd_skin_GC`: for every skin `d` the bond network is the dual graph of the
    `(d + 1)`-fold subdivision of the surface. `pd_faces`: for every skin `d` that network has exactly 30 octagons and 72
    pentagons, and hexagons elsewhere (a point of the subdivision lies in as many small triangles as its corner has cones,
    8 at the 30 corners where 4 faces meet, 6 at the other 80 corners, 5 at the 72 face centres, and in 6 at every other
    point: `faceSize_corner`, `faceSize_other` for any closed fan, the corner counts by `decide +kernel`).
    `cox_card`: Coxeter's net of class `(h, k)`, as defined here (`coxGraph`), has exactly `20 (h² + hk + k²)` triangles,
    for all integers `(h, k) ≠ (0, 0)`; proved from the definition, with no theorem of Goldberg or Coxeter.
    `pentaDie_T_impossible`: `h² + hk + k² = 18 (n + 1)²` has no solution in natural numbers for any `n` (2-adic descent:
    `x² + xy + y² = 2c²` forces `c = 0`). `pd_not_GP`: no skin of the Penta-die build is isomorphic to `coxGraph h k`, for
    all integers `h`, `k`. `cones360_not_GP`: the same for every build of 360 cones, whatever its coordinates, so for every
    member of the family, the fair one included. `pentaDie_not_cage`: the same against every graph with
    `20 (h² + hk + k²)` vertices.
* **The octahedron and cube builds (the swap)** (`OctBody.lean`, `OcBuilds.lean`). `octBody`: the 8 half cubes of the
  octahedron with vertices `±3 e_i` make exactly the truncated octahedron `|xᵢ| ≤ 2, |x₀| + |x₁| + |x₂| ≤ 3`, and two of
  them meet only on a coordinate plane (`octBody_disjoint`). `oct_closedFan`, `cub_closedFan`, `oct_surface`,
  `cub_surface`, `oct_network`, `cub_network`, `oct_bonds`, `cub_bonds`: the octahedron build (8 cones) and the cube build
  (24 cones over the face-centre subdivision of the cube; tetrakis hexahedron as a combinatorial name only) are closed fans from exact coordinates, with the global network theorem,
  `8 (d + 1)²` and `24 (d + 1)²` members and three bonds each. `oct_skin0_Q3`, `cub_skin0_truncOct`: the octahedron build's
  body has the bond network of the cube, and the cube build's body that of the truncated octahedron (the permutohedron of
  order 4), both graphs from coordinates.

* **Every class (h, k), M3 — `class_bodies` compared, the explicit solids in the library** (`Builds2.lean`, `GPNet.lean`, `ClassData.lean`, `ClassIsoData.lean`, `ClassBuilds.lean`). For
  the heptahedron sets of classes (1,1), (2,0), (2,1), (3,1), (3,2) (as in the paper's Figures 8, 9: the class-(h, k) lattice
  points on the icosahedron, projected to the sphere, cut from the centre over the faces of their convex hull):
  `c*_closedFan` (closed fans, by an exact convexity certificate, `closedFan_of_convex`), `c*_network`, `c*_bonds`, and
  `c*_body_GP`: the body's bond network is isomorphic to GP(h, k) = `gpNet h k`, the dual of the class-(h, k) geodesic
  triangulation computed from the triangular-lattice net on the icosahedron (Goldberg's and Coxeter's definition; no
  Goldberg–Coxeter operation cited). The chiral classes give C140, C260, C380. A graph isomorphism does not distinguish
  GP(h, k) from its mirror GP(k, h). These theorems are dependencies of `class_bodies` and are checked with it by all three
  kernels; they are not separate comparator targets. `class_bodies` (compared): for each of the five classes there are cone steps forming a closed fan whose body (skin 0) bond graph is isomorphic to the finite graph `gpNet h k N`; the statement names no particular solid, has no convexity predicate and does not relate `gpNet` to `coxGraph`. The explicit solids behind it (the lattice points on the icosahedron cut over the faces of their convex hull, convex by `closedFan_of_convex`) are its proof, in the library.

* **Convex solids cut either way: Theorems 7 and 8 as one statement** (`CutSolid`, `cut_solid`, `mix_cut`). Theorem 7 of
  the paper is one statement, for a convex solid cut from its centre into tetrahedra over triangles; a face that is not a
  triangle may be cut by diagonals or from a point inside it, and one solid may have faces of both kinds. `CutSolid c L ctr`
  is that hypothesis, with the centre at `0` and the points inside faces marked by `ctr`: every triangle has three
  different corners and no two triangles have the same corners (`inj`, `ne`); unmarked corners are corners of
  the solid (`ext`: a linear form equal to `1` there and smaller at every other corner); a marked point is a corner of a
  triangle, at most one per triangle (`cen`, `one`); triangle `t` has coordinate forms `w k` (`1` on its corner `k`, `0` on
  the other two) whose sum is `1` on the plane of its face, with the solid on the side of the centre; a marked point in
  that plane is a corner of `t`, and the side of `t` opposite a marked corner is a side of the face (`sup`); triangles in
  one plane have no common interior point (`disj`); every side lies on another triangle (`adj`). That the triangles of a
  face cover it, and the position of one triangle beyond a side of another, are derived, not assumed. `cut_solid`: for
  every such solid with at least one triangle (`hN`) and every positive placement of its corners along their rays, the build is a closed fan, it fills space
  without overlap, and skin `d` is the dual graph of the surface cut into `(d + 1)²` small triangles per triangle.
  `mix_cut`: the cube with its top cut from its centre point, its four side faces cut by diagonals chosen cyclically and
  its bottom cut by a diagonal is such a solid. A convex lifting of the whole fan need not exist (the cube with its four
  side diagonals chosen cyclically has none), so the cover is proved in two levels (the face, then the triangle within the
  face). With no marked point `CutSolid` is the library's
  `DiagSolid` (`DiagSolid.cut`; library instances `pyr_diag`, `cyc_diag`). `ConvexSolid` (every face that is not a triangle
  cut from a point; `convex_closedFan`, `convex_fills`, `convex_skin_GC`) is a separate statement and is left as it is: it
  is not derived from `CutSolid`, and `ConvexSolid → CutSolid` is not proved, because `ConvexSolid` does not state that
  corners are extreme.

* **Theorem 8 for every class** (`gc_GP_class`, `class_net_exists`). Let the triangles `L` be the class-`(h, k)` net: every triangle has three different corners (`hL`), there is an
  injective point map `P` of the corner labels (`hP`) and a bijection `E` of the triangles of `L` with the geodesic
  triangles of Coxeter's net of class `(h, k)`, under which every triangle goes to the set of its three corner
  points (`hE`). Then the dual
  graph of the `(d + 1)`-fold subdivision of `L` is the dual graph of Coxeter's net of class `((d + 1) h, (d + 1) k)`:
  `gcGraph L (d + 1) ≃g coxGraph ((d + 1) h) ((d + 1) k)`, for all integers `(h, k) ≠ (0, 0)` and every `d`. Such `L`,
  `P`, `E` exist for every class (`class_net_exists`). With `cut_solid`, skin `d` of a convex solid cut over the
  class-`(h, k)` net is GP((d + 1) h, (d + 1) k).

* **Proposition 4, the cuts must sum to one** (`dehn_cut`, `regular_cut`; section Dehn). `cutTetC O X₁ X₂ X₃ c₁ c₂ c₃` is
  the tetrahedron with its outer corners cut at fractions `cᵢ ≥ 0`, `cᵢ + cⱼ ≤ 1` (at thirds it is `cutTet`). In Euclidean
  three-space the Dehn invariant of the piece is `(1 − c₁ − c₂ − c₃) D(T)`, and when `D(T) ≠ 0` it is zero exactly when
  `c₁ + c₂ + c₃ = 1`; for the regular tetrahedron, whose invariant is not zero, the equivalence holds outright
  (`regular_cut`). The Dehn invariant is `dehnSet` of DICTO's library *The Dehn Canon* (PALOMAR-2026-11-20-000003), defined
  from the solid as a set of points; thirteen of its modules are included in `DictoHeptahedra/Canon/` (`vendor/NOTICE.md`),
  and its definitions are restated in `Challenge.lean`. The step from "fills space" to "Dehn invariant zero" is Debrunner's
  theorem, cited by the paper and not proved here.

* **Proposition 5, the dust** (`fractal_dust`). The remainder `⋂ n, fracR O X n` of the fractal dissection of a non-flat
  tetrahedron lies in the face `X₀ X₁ X₂`, is totally disconnected, and has Hausdorff dimension 1 (Mathlib's `dimH`); both
  bounds are proved from the definition.

* **Proposition 9, every dimension** (section EveryDim). With `d` edges in place of three: a parallelotope is the union of
  its halves `∑ sᵢ ≤ d/2` and `∑ sᵢ ≥ d/2` (`parN_eq_union`), the second the point reflection of the first
  (`half2N_eq_reflN`); the first is the simplex with barycentric coordinates at most `2/d` (for every `d ≥ 1`; the cap is inactive for `d ≤ 2`, and for `d ≥ 3` it cuts each outer
  corner off at the fraction `1 − 2/d` of its edges, a third for `d = 3`) (`cutSimplex_eq_half1N`); the lattice
  translates of the two halves cover space when the edges span it (`halvesN_cover`), and when the edges are
  independent their strict parts meet only when they are the same half of the same cell (`halvesN_tile`). The `2ᵈ` half cubes at the origin form `bccCell d = {|xᵢ| ≤ 1, ∑ |xᵢ| ≤ d/2}`
  (`crossBody`) and meet only on coordinate planes (`crossBody_disjoint`); this cell is the Voronoi cell of the
  body-centred cubic lattice `2ℤᵈ ∪ (2ℤᵈ + (1, …, 1))` (`bccCell_voronoi`) and tiles space by it (`bccCell_cover`,
  `bccCell_disjoint`). For `d = 3` it is the truncated octahedron at half the size (`truncOct_eq_bccCell`), the convex hull
  of the 24 permutations of `(0, ±1, ±2)` (`truncOct_hull`); for `d = 4` it is the 24-cell, the convex hull of the 24
  permutations of `(±1, ±1, 0, 0)` (`bccCell_four`).

* **The star law, Proposition 10** (`Challenge.lean`, section Stars). The corner cut at `v` is the image of the tetrahedron
  under the homothety of centre `v` and ratio `1/3` (`cornerAt_eq_third`); a tetrahedron is its heptahedron and its three cut
  corners (`tetra_eq_cut_union`); the corner has `1/27` of the volume for any Haar measure in dimension 3
  (`volume_cornerAt`), and in `ℝ³` the heptahedron has exactly `8/9` (`volume_cutTet`). The vertex star of the
  tetrahedral-octahedral honeycomb (atom `0`, neighbours `(±6, ±6, 0)`, …; 48 corners indexed by `SIdx`): the corners
  cover the octahedron `|x₀| + |x₁| + |x₂| ≤ 2` (`fcc_star_cover`), their open cones are disjoint (`fcc_star_disjoint`),
  each wall through the atom belongs to exactly two corners (`fcc_star_walls`, kernel computation in 18 blocks), and there
  are 48 (`fcc_star_card`).

* **The five Platonic types for actual convex polyhedra** (`Challenge.lean`, section Platonic; classical: Euclid XIII;
  Euler, Schläfli). `platonic_types_of_polytope`: let `p` be a convex polytope in `ℝ³` (the convex hull of finitely many
  points, `IsPolytope`) of affine dimension 3, with `V, E, F` the numbers of its geometric faces (`IsFaceOf`: convex extreme
  subsets) of dimension 0, 1, 2. If every 2-face contains exactly `a` edges and every vertex lies in exactly `b` edges,
  then `(a, b, V, E, F)` is `(3, 3, 4, 6, 4)`, `(3, 4, 6, 12, 8)`, `(4, 3, 8, 12, 6)`, `(3, 5, 12, 30, 20)` or
  `(5, 3, 20, 30, 12)`: the types of the tetrahedron, octahedron, cube, icosahedron and dodecahedron. Nothing else is
  assumed: Euler's formula `V - E + F = 2` is Michal Wallace's proof (eulers-gem, a Lean port of L. C. Paulson's Isabelle
  proof) with Kim Morrison's final layers (euler-polyhedron), vendored in `vendor/`; that every edge lies in exactly two 2-faces, and `a, b ≥ 3`, are proved here.
  `platonic_types` is the counting step alone, with Euler's formula as a hypothesis. The four definitions are Wallace's
  (`EulersGem.affDim`, `EulersGem.IsPolytope`, `EulersGem.IsFaceOf`, `EulersGem.Platonic.facesOfDim`); definition bodies
  restated verbatim in `Challenge.lean`, doc comments ours. `platonic_solids_types`: the five Platonic solids themselves,
  each the convex hull of its corners (the regular tetrahedron, octahedron and cube in integer coordinates, the icosahedron
  and dodecahedron with the golden ratio `gold`), are convex polytopes of affine dimension 3 with the five types
  `(a, b, V, E, F)`, in the same definitions; so each type occurs. The proof is a certificate for each solid (corners,
  supporting planes of all faces, crossing rules), checked by the kernel.

## Correspondence with the paper

| #126 | Lean (`Challenge.lean`) |
|---|---|
| Corollary 2, tiling part | `corollary2` |
| Theorem 1 (the regular piece) | the instance `O = (0,0,0)`, `X = (3,3,0), (3,0,3), (0,3,3)` of `corollary2` (steps `(2,2,0), (2,0,2), (0,2,2)`, reflection through `(2,2,2)`): `theorem1_regular`, `regular_steps`, `regular_refl`, proved in the library, not compared (the Challenge is at Palomar's size limit) |
| Proposition 3 (the clause "no common interior point" is in `corollary2`, for independent spanning edges; for the two halves alone, with independent edges: `halves_interior_disjoint`, proved in the library, not compared (the Challenge is at Palomar's size limit)) | `par_eq_union`, `half2_eq_refl`, `cutTet_eq_half1` |
| Theorem 7, cone part | `half1_shift_cone`, `half2_shift_cone`, `window_cover` |
| Theorem 7 (a), (b): no two pieces or window pieces of a build have a common interior point (any closed fan) | `fan_disjoint` |
| Theorem 8, proof: contacts read in unit cubes (the affine coordinate map of three linearly independent steps keeps them) | `areaContact_image_iff`, `coordMap_piece`, `coordMap_window` |
| Theorem 8, proof: piece at `n` and window piece at `n - e_k`, pentagons overlap in the hexagon `1/2 ≤ tᵢ + tⱼ ≤ 3/2` | `pent_contact_iff`, `pent_overlap`, `contact_in_pentagons`, `skin_piece_window` |
| Theorem 8, proof: no other contacts inside a cone | `pent_piece_piece`, `pent_window_window`, `skin_network` |
| Theorem 8, proof: up triangles = pieces, down triangles = windows; the network in a cone is the dual of the `(d + 1)²` subdivision | `section_eq`, `skin_sections_cover`, `sections_no_overlap`, `skin_network`, `skin_network_real` |
| Theorem 8, proof: across a cone wall, whole pentagons for pieces, small triangles for window pieces, no contact of positive area between a piece and a window piece (they may share a segment) | `wall_piece_piece`, `wall_window_window`, `wall_piece_window` |
| Theorem 8: the pentagon-contact network of skin `d` has the graph of the dual of `Δ_{d+1}` (whole build, any closed fan; the two builds) | `global_network`, `ico_network`, `dod_network` |
| Theorem 8, hypothesis, wall adjacency and separation: independent steps, across each wall a partner cone with its third step strictly on the other side, a separating plane for every other pair (from exact coordinates) | `ico_closedFan`, `dod_closedFan`, `oct_closedFan`, `cub_closedFan` |
| Theorem 8, the surfaces: finite coordinate checks of the triangle tables: the faces of the icosahedron and octahedron, and the cone triangulations (face-centre subdivisions) of the dodecahedron and cube, pentakis and tetrakis as combinatorial names | `ico_surface`, `dod_surface`, `oct_surface`, `cub_surface` |
| Theorems 7 and 8, hypothesis: the pieces and window pieces of all skins fill space without overlap, so the cones over the triangles cover space (the four builds) | `ico_fills`, `dod_fills`, `oct_fills`, `cub_fills`, `fan_disjoint` |
| Theorem 8 (a): one heptahedron per atom, 3 bonds per piece | `ico_pieces`, `dod_pieces`, `ico_bonds`, `dod_bonds` |
| Theorem 8 (a): C20, C80, C180, C320 (icosahedron), C60, C240, C540, C960 (dodecahedron) | `ico_skin0_C20` … `ico_skin3_C320`, `dod_skin0_C60` … `dod_skin3_C960` |
| Theorem 8 (a), every skin `d`: GC(d + 1, 0) of C20 and of C60 (any closed fan of the two builds) | `ico_skin_GC`, `dod_skin_GC` |
| Theorem 8 (a), every skin `d`: GP(d + 1, 0) and GP(d + 1, d + 1), from Coxeter's net; GC(m, 0)[C20] = GP(m, 0), GC(m, 0)[C60] = GP(m, m) for every `m ≥ 1` | `ico_skin_GP`, `dod_skin_GP`, `gc_GP_ico`, `gc_GP_dod` |
| Addition: DICTO's Penta-die (#35), exact member of its family: a convex solid with 72 pentagon faces (12 regular, 60 congruent) and 110 corners; its build of 360 cones is a closed fan; every skin `d`: `360 (d + 1)²` members, the dual graph of the subdivided surface, 30 octagons, 72 pentagons, hexagons elsewhere | `pd_surface`, `pd_closedFan`, `pd_bonds`, `pd_skin_GC`, `pd_faces` |
| Addition: Coxeter's net of class `(h, k)` has `20 (h² + hk + k²)` triangles; no skin of the Penta-die build, nor of any build of 360 cones, is GP(h, k) | `cox_card`, `pd_not_GP`, `cones360_not_GP`, `pentaDie_T_impossible`, `pentaDie_not_cage` |
| Theorem 8 (a): the octahedron body is the truncated octahedron; the cube and octahedron networks (Figure 10) | `octBody`, `octBody_disjoint`, `oct_skin0_Q3`, `cub_skin0_truncOct`, `oct_bonds`, `cub_bonds` |
| Corollary 2, congruence clause: the point reflection of the piece is directly congruent to the piece exactly when the piece has a mirror plane | `corollary2_congruent` |
| Theorems 7 and 8 for every convex solid cut the paper's way (triangular faces whole, every other face cut from a point of the face): its build is a closed fan, fills space without overlap, and skin `d` has the dual graph of the subdivided surface; the tetrahedron as an instance | `convex_closedFan`, `convex_fills`, `convex_skin_GC`, `tet_convex` |
| Theorem 7, counts: `(d + 1)(d + 2)/2` pieces and `d(d + 1)/2` window pieces of depth `d` in a cone, `(d + 1)(d + 2)(2d + 3)/6` members to depth `d`, including window pieces | `skin_counts` |
| Theorems 7 and 8, one statement: a convex solid cut from its centre, each face cut by diagonals or from a point inside it; closed fan, fills space, skin `d` the dual graph of the subdivided surface; the cube cut both ways as an instance | `cut_solid` (hypothesis `CutSolid`), `mix_cut` |
| Theorem 8 for every class: the `(d + 1)`-fold subdivision of the class-`(h, k)` net is GP((d + 1) h, (d + 1) k); the net exists for every class | `gc_GP_class`, `class_net_exists` |
| Proposition 4: the Dehn invariant of the piece cut at `c₁, c₂, c₃` is `(1 − c₁ − c₂ − c₃) D(T)`; zero exactly when the cuts sum to one (`D(T) ≠ 0`; the regular tetrahedron) | `dehn_cut`, `regular_cut` |
| Proposition 5: the tetrahedron is the union of the heptahedra `h_w(H)` over all words `w` in three letters and of a remainder of volume zero; the pieces of two different words have no common interior point; the remainder lies in a face, is totally disconnected and has Hausdorff dimension 1 | `fractal_dissection`, `fractal_disjoint`, `fractal_dust` |
| Proposition 9, `d` edges: the halves of a parallelotope, the cut simplex, cover and no overlap | `parN_eq_union`, `half2N_eq_reflN`, `cutSimplex_eq_half1N`, `halvesN_cover`, `halvesN_tile` |
| Proposition 9, the body: the half cubes at the origin form the Voronoi cell of the body-centred cubic lattice, which tiles; the truncated octahedron (`d = 3`) and the 24-cell (`d = 4`) by their corners | `crossBody`, `crossBody_disjoint`, `bccCell_voronoi`, `bccCell_cover`, `bccCell_disjoint`, `truncOct_eq_bccCell`, `truncOct_hull`, `bccCell_four` |
| Proposition 6: the pit at each outer corner is covered by the pieces moved one step | `pit_covered` |
| Theorem 8 (a): the cage graphs C20 to C320 and C60 to C960 are GP(m, 0) and GP(m, m) of Coxeter's net, `m = 1, …, 4` (no citation needed) | `cages_GP` |
| Theorem 8 (b), classes (1,1), (2,0), (2,1), (3,1), (3,2): cone steps forming a closed fan whose body bond graph is isomorphic to `gpNet h k N` (the explicit solids are in the proof) | `class_bodies` |
| Proposition 10 (a) and the one-tetrahedron part of (c): the cut corner is the one-third homothety; 1/27 and 8/9 of the volume | `cornerAt_eq_third`, `tetra_eq_cut_union`, `volume_cornerAt`, `volume_cutTet` |
| Proposition 10 (b), the close-packed vertex star: one solid star of 48 corners | `fcc_star_cover`, `fcc_star_disjoint`, `fcc_star_walls`, `fcc_star_card` |
| A convex polyhedron with a edges per face and b per vertex has the counts of one of the five Platonic solids D, I, C, T, O of #126 (classical; not a theorem of #126) | `platonic_types_of_polytope`, `platonic_types`; controls `no_four_four_polytope`, `affDim_needed` |
| The five Platonic solids, by the coordinates of their corners, have the five types (classical; not a theorem of #126) | `platonic_solids_types` |

Not formalised, with the obstacle for each.

* **Theorem 8 (b), a convex solid in every class.** `cut_solid` gives skin `d` of every convex solid cut from its centre as
  `gcGraph L (d + 1)`, `gc_GP_class` identifies it with GP((d + 1) h, (d + 1) k) whenever the triangles are the
  class-`(h, k)` net, and `class_bodies` gives, for five classes, a closed fan whose body graph is isomorphic to `gpNet h k N`. That a convex solid with this net exists in
  every class is Steinitz's theorem, which the paper cites; Mathlib does not have it.
* **Proposition 4, "can fill space only if".** `dehn_cut` proves the formula and, when `D(T) ≠ 0`, that the invariant is zero exactly when
  the cuts sum to one (if `D(T) = 0` it is zero for every admissible cut); `regular_cut` is the regular tetrahedron case. That a polyhedron that tiles space has Dehn invariant zero is Debrunner's theorem (Arch. Math. 35,
  1980), cited by the paper and not proved here. `D(T) ≠ 0` is proved for the regular tetrahedron (`regular_cut`) and,
  in the library, for the centre tetrahedra of the tetrahedron, the octahedron, the icosahedron and the dodecahedron
  (`dehn_centreT_ne_zero`, `dehn_centreO_ne_zero`, `dehn_centreI_ne_zero`, `dehn_centreD_ne_zero`, each with its
  `…_cut_zero_iff`; proved in the library, not compared (the Challenge is at Palomar's size limit)). The paper's two examples are proved in the
  library as well, not compared: the cuts `1/2, 1/2, 0` (`half_half_zero_tiles`, for every tetrahedron with
  independent spanning edges: the piece moved by `i a + j b + 2k c` and its point reflection moved by
  `i a + j b + (2k + 1) c`, with `a, b, c` the halves of the edges from `O`, cover the space without a common interior
  point; `regular_half_half_zero_tiles`), and the cube's tetrahedron uncut (`cubeTet_eq`, `cubeTet_cover`,
  `cubeTet_disjoint`, `cubeTet_congruent`: its images under the permutations of the coordinates, two changes of sign
  and the translations by `2ℤ³` cover the space, no two with a common interior point, each an isometric image).
* **Proposition 10 (b) in general, (c) for a honeycomb, (d), (e).** These quantify over locally finite face-to-face honeycombs with chosen
  centres; no such structure, with the triangulation of space by its tetrahedra, is formalised here or in Mathlib. Only the
  vertex star of the tetrahedral-octahedral honeycomb is proved, from its 48 explicit corners.

Smaller clauses of these statements, proved in the library, not compared (the Challenge is at Palomar's size limit), modules `Clauses`, `DehnCentre`, `DehnPlatonic` and `Prop4Examples`: the
outer bounds of Theorem 7 (c) (a build piece of depth at most `d` lies in the tetrahedron scaled by `(2d + 3)/3`, a window
piece of the build of depth `d` in the tetrahedron scaled by `(2d + 4)/3`, and both bounds are reached:
`build_in_scaled`, `window_in_scaled`, `piece_reach`, `window_reach`; the inner bound is `window_cover`); Theorem 7 (d)
(the window piece is a translate of the piece of the tetrahedron reflected in the centre, which belongs to the solid when
the solid is centrally symmetric: `window_translate`); in Theorem 8 (a), every skin `d` of the cube build is the dual
graph of the subdivided face-centre subdivision of the cube (tetrakis hexahedron as a combinatorial name), with six squares, `12 (d + 1)² − 4` hexagons and no other face, so 44 and
104 hexagons at skins 1 and 2 (`cub_skin_GC`, `cub_faces`, `cub_hexagons`; the `24 (d + 1)²` members and three bonds each
are `cub_bonds`). Not formalised: in Proposition 9 (a), that every zonotope is a union of such halves (Shephard, cited by
the paper).

## Notes on the statements

The comparator compares statements, not comments, and `Challenge.lean` is kept within the size limit of the statement
surface; the longer notes on its sections, definitions and statements are here, under the names they explain.
`Solution.lean` carries the same notes as doc comments.

### Sections

- **The piece.** Keep the corner `O` of a tetrahedron `O, X₁, X₂, X₃` and cut each other corner off by the plane parallel to the opposite face, a third of the way along its edges (`cutTet`). Corollary 2: it tiles space with its point reflection, by the lattice spanned by `(2/3)(Xᵢ - O)`. The piece is half of a parallelepiped cut through its centre, a space-filling type found by Goldberg (Geom. Dedicata 1978); for the regular tetrahedron this is the tiling of Conway and Torquato (PNAS 2006). Also: DICTO's Penta-die (#35), an exact member of its family built from coordinates, is at no skin a Goldberg polyhedron; (classical, last section) the five Platonic types D, I, C, T, O in ℝ³.
- **Theorem 8 (skins have the networks of Goldberg cages): the cone part and the walls.** Cone coordinates: `coordMap o a b c x = o + x₀ a + x₁ b + x₂ c` with the steps `a, b, c = (2/3)(Xᵢ - O)`. The piece at `n ∈ ℤ³` is the half `∑ tᵢ ≤ 3/2` (`t = x - n`) of the unit cell at `n`, the window piece the other half (`coordMap_piece`, `coordMap_window`: the translates of `half1`, `half2`). A contact of positive area is three points not on a line in the intersection (`areaContact`); for these convex pieces and faces this is overlap in positive area.
- **Theorem 8 for the whole build; the icosahedron and dodecahedron builds.** A closed fan (`ClosedFan`) is the cone-adjacency hypothesis: independent steps per cone; across each wall a partner cone sharing two steps, its third step strictly on the other side; any two cones that are not partners separated by a linear form vanishing at most along one edge ray. The two concrete builds are given by exact data in `ℤ[φ]` (`a + b φ` as `(a, b)`) and are proved to be closed fans from their coordinates. The Goldberg graphs are built from coordinates (dodecahedron, truncated icosahedron), the chamfer (Goldberg–Coxeter operation GC(2,0)) and the leapfrog (GC(1,1)). In any closed fan two different members have disjoint interiors (`fan_disjoint`); the four builds cover space (`FillsSpace`, `ico_fills`, …).
- **DICTO's Penta-die (#35): the build of an exact member of its family, every skin, and the faces of its networks.** The Penta-die has 72 pentagon faces (12 regular, 60 congruent) and 110 corners; the fair one is fixed by solid-angle equations. The member here has exact coordinates: 12 faces on the planes `g c · y = φ²`, `c = (0, φ, 1)`, 60 on `g (c + μ (1, φ², 0)) · y = ρ φ²` (`g` the 60 rotations of the icosahedron), `μ = 7√5/12`, `ρ = 23/16 + 29√5/48`; it has the Penta-die's faces and corners and is not claimed fair. `pdCorners`: its corners times one common factor, in `Z[φ]`. The build: one cone per face side.
- **Proposition 10: the star law.** The corner cut at `v` (a third of the way along the edges from `v`) is the one-third homothety, centre `v`, of the tetrahedron; it has `1/27` of the volume, and the heptahedron keeps `8/9`. At an atom of the close-packed (tetrahedral-octahedral) honeycomb the 48 corners cut there (24 from tetrahedra, 24 from octahedra) form one solid star: they cover a neighbourhood of the atom, their open cones are disjoint, and each inner wall belongs to exactly two corners.
- **The five Platonic types.** The five Platonic types (classical: Euclid XIII; Euler, Schläfli): the counting step, and the theorem for actual convex polyhedra in real three-space, proved with Euler's formula from Wallace's eulers-gem and Morrison's euler-polyhedron (vendored in `vendor/` with their licences, see `vendor/NOTICE.md`). The four definitions are Wallace's (`EulersGem.affDim`, `EulersGem.IsPolytope`, `EulersGem.IsFaceOf`, `EulersGem.Platonic.facesOfDim`); definition bodies restated verbatim, doc comments ours.

### Definitions and statements

- `corollary2`: **Corollary 2 (every tetrahedron cut at three corners by a third tiles space).** For a tetrahedron `O, X₁, X₂, X₃` (edges from `O` independent and spanning), the lattice translates of the cut tetrahedron and of its point reflection cover space, and two different tiles have disjoint interiors.
- `pent_contact_iff`: **Unit-cube contact lemma (pentagons).** In the lattice tiling by pieces and window pieces, a pentagon face of the piece at `n` and a pentagon face of the window piece at `m` overlap in positive area exactly when `m = n - e_k` for some `k`.
- `pent_overlap`: **The overlap is a hexagon**: the pentagon of the piece at `n` on `s_k = n_k` and the pentagon of the window piece at `n - e_k` overlap in the points of the cell on that plane with `1/2 ≤ ∑ tᵢ ≤ 3/2` (`t = s - n`).
- `skin_sections_cover`: **The sections cover the triangle** `sᵢ ≥ 0, ∑ sᵢ = d + 1`: every point of it lies in the up triangle of a piece of skin `d` or in the down triangle of a window piece of skin `d`.
- `skin_network`: **Theorem 8, one cone.** For two different members of skin `d` in one cone, a pentagon contact, and also any contact of positive area, happens exactly when their small triangles in the plane `∑ sᵢ = d + 1` share a side. So the bond network of skin `d` in a cone is the dual graph of the triangle cut into `(d + 1)²` small triangles (pieces up, window pieces down).
- `wall_piece_piece`: **Wall, pieces.** A piece of one cone (index `n ≥ 0`) and a piece of the neighbouring cone (index `n' ≥ 0`, coordinates of the neighbour) meet in positive area exactly when both sit on the wall (`n₂ = 0`) in the same wall cell (`n' = n`); then they meet in their pentagon faces on the wall.
- `wall_window_window`: **Wall, window pieces.** A window piece of one cone and one of the neighbouring cone meet in positive area exactly when both sit on the wall in the same wall cell; they meet in a triangle face (on the wall), and no pentagon face of either takes part in any contact of positive area across the wall.
- `stepsOf`: The steps of the build with directions `dirs` and triangles `tri` (`N` cones from the centre `0`), corner `v` placed at `λ_v` times its direction: two thirds of the edges.
- `icoSurfOk`: The icosahedron surface: 12 directions, the vertices `(0, ±1, ±φ)` (cyclic); 20 different triangles, each of three vertices at mutual distance 2 (an edge of the icosahedron), so they are its 20 faces.
- `dodSurfOk`: The cone triangulation of the dodecahedron (pentakis dodecahedron as a combinatorial name): labels 0 to 19 the dodecahedron's vertices, 20 to 31 its face-centre directions; 60 different triangles `(c, a, b)` with `a, b` vertices at the edge distance `2/φ` lying on the face of `c` (largest value of `c · v` over all vertices `v`).
- `tiPoly`: The truncated icosahedron: vertices `(0, ±1, ±3φ)`, `(±1, ±(2+φ), ±2φ)`, `(±φ, ±2, ±(2φ+1))` and cyclic; pentagon normals `(0, ±1, ±φ)`, hexagon normals `(±1, ±1, ±1)` and `(0, ±φ, ±1/φ)`, cyclic.
- `cubSurfOk`: The face-centre subdivision of the cube (tetrakis hexahedron as a combinatorial name): labels 0 to 7 the cube's vertices `(±1, ±1, ±1)`, 8 to 13 its face centres; 24 different triangles `(c, a, b)` with `a, b` adjacent cube vertices on the face of `c`.
- `global_network`: **Theorem 8, the whole build.** For a closed fan (the cone-adjacency hypothesis), two different members of skin `d` have a bond exactly when their small triangles share a side: the bond network is the dual graph of the surface cut into `(d + 1)²` small triangles per face.
- `coxPt`: Lattice point `a + b τ` of a face with corners `A`, scaled by `T = h² + hk + k²`, unfolded across one edge if needed (`netPt` with labels: `U A + S B + R C` is the function `A ↦ U, B ↦ S, C ↦ R`).
- `cages_GP`: **The eight cages built by chamfer and leapfrog are the Goldberg polyhedra of Coxeter's net**, `GP(m, 0)` and `GP(m, m)` for `m = 1, 2, 3, 4`: no theorem about chamfer or leapfrog is taken from the literature.
- `class_bodies`: **Theorem 8 (b), five classes**: sets of heptahedra whose bodies have the networks of GP(1,1), GP(2,0), GP(2,1), GP(3,1) and GP(3,2) (C60, C80 and the chiral C140, C260, C380): for each, cone steps forming a closed fan whose body bond graph is isomorphic to `gpNet h k N`; the explicit convex solids are in the proof, not the statement; Steinitz's theorem is not used.
- `ConvexSolid`: **A convex solid cut from its centre `0`** (Theorems 7 and 8, the general case): corners `c` (the corners of the solid, and a face centre, marked by `ctr`, for each face cut from one); triangles `L`, three different corners each, no two with the same corners. Every triangle lies in the plane `f = 1` of its face, every other corner on the side of the centre (`f < 1`) or on the same face (`f = 1`); `h` is `0` on the solid's corners of the triangle, `-1` on its face centre, negative on the other corners of the face (`h = 0` for a face left whole). Every side (opposite corner `k`) lies on another triangle without corner `k`.
- `convex_skin_GC`: **Theorem 8 for every convex solid cut from its centre**: the bond network of skin `d` is the dual graph of its surface cut into `(d + 1)²` small triangles per triangle.
- `skin_counts`: **The counts of Theorem 7**, in one cone: shell `d` has `(d + 1)(d + 2)/2` pieces, `d (d + 1)/2` window pieces come in with it, and the filled build of depth `d` has `(d + 1)(d + 2)(2d + 3)/6` members, including window pieces (1, 5, 14, 30, 55, …).
- `pentaDie_T_impossible`: **The arithmetic behind `pd_not_GP`**: `h ^ 2 + h k + k ^ 2 = 18 (n + 1) ^ 2` has no solution, for any `n` (the skin-`n` network of the Penta-die build has `360 (n + 1) ^ 2` members, Coxeter's net of class `(h, k)` has `20 (h ^ 2 + h k + k ^ 2)` triangles).
- `pentaSurfOk`: **A convex solid with 110 corners and 72 pentagon faces, 12 regular and 60 congruent**, as finite checks: 110 different corners; 72 faces of five different corners; every face in a plane with the centre and every other corner strictly on one side; every side of a face on exactly one other face; faces 0 to 11 with five equal sides and five equal diagonals; faces 12 to 71 with the ten corner distances of face 12, in order; face 12 with two unequal sides.
- `pd_faces`: **Penta-die build, every skin `d`: 30 octagons, 72 pentagons, hexagons elsewhere.** Exactly 30 points of the subdivision lie in eight small triangles, exactly 72 in five, every other one in six (a function that is no point of it: in none).
- `cox_card`: **Coxeter's net of class `(h, k)` has exactly `20 (h² + hk + k²)` triangles** (the vertices of `coxGraph h k`), for all integers `(h, k) ≠ (0, 0)`; counted from the definition, no theorem of Goldberg or Coxeter used.
- `pd_not_GP`: **The Penta-die build is no Goldberg polyhedron at any skin**: its skin-`d` bond network is isomorphic to Coxeter's net `coxGraph h k` of no class, for all integers `h`, `k`, every skin `d` and every placement `λ`.
- `cones360_not_GP`: **No build of 360 cones is a Goldberg polyhedron at any skin**, whatever its coordinates (so for every member of the Penta-die family, the fair one included): for any steps `s`, the skin-`d` bond network is isomorphic to no `coxGraph h k`.
- `fractal_dissection`: **Proposition 5 (the fractal dissection).** A tetrahedron is the union of the heptahedra `h_w(H)`, one for each word, and of a remainder of volume zero (the points in a copy of every length).
- `ZcZ`: The cell centre of the corner's tetrahedron: octahedron centre `(±6, 0, 0)`, … or tetrahedron centre `(±3, ±3, ±3)` (the atom at `0`, its 12 neighbours at `(±6, ±6, 0)`, …).
- `platonic_types`: **The five Platonic types, counting step.** `V - E + F = 2` assumed; every face a `p`-gon, `q` faces at every corner: `(p, q, V, E, F)` is that of the tetrahedron, octahedron, cube, icosahedron or dodecahedron.
- `platonic_types_of_polytope`: **The five Platonic types for convex polyhedra.** A convex polytope in real three-space of affine dimension 3 with every 2-face containing exactly `a` edges and every vertex in exactly `b` edges has `(a, b, V, E, F)` one of the five Platonic types, `V, E, F` the numbers of its geometric faces of dimension 0, 1, 2. Euler's formula is proved, not assumed.

## Proof account

The proofs are in the library `DictoHeptahedra` (namespace `DictoHeptahedraProof`): `Halves` (Proposition 3), `Corollary`
(the cut tetrahedron is the first half; cover by floors of the coordinates; strict parts of two tiles meet only if the tiles
are equal, by uniqueness of coordinates), `Tiling` (interior points satisfy the strict inequalities: from an interior point
one can step a little along each edge and along the diagonal and stay in the tile), `Shells` (cone and cover), `Glue` (permuted cone coordinates; walls and separated cones; the global network, the three
bond partners `nbr`, counts), `ZPhi` (exact `ℤ[φ]` arithmetic with a proved sign test), `BuildData`, `Builds` (the two builds
and their certificates), `GPGraphs`, `IsoDefs`, `IsoData`, `Iso` (Goldberg graphs and isomorphism certificates), `Skins` (Theorem 8: contacts of positive area as three points
not on a line; two coordinates fixed, or one coordinate and the coordinate sum fixed, leave only a line; two different cells
meet only where every differing coordinate is one fixed number; the cone wall by uniqueness of coordinates), `Fill` (the
builds fill space: two members of one cone cannot share an open set, across a wall or a separating form a common open set
would force a cone coordinate to vanish, and stepping a little along that cone's step leaves it; the cover by a convex
lifting, one linear form per cone, checked in `ℤ[φ]` by `decide +kernel`, and the floor of the cone coordinates),
`AllSkins` (every skin: the bond graph of a closed fan with consistent corner labels is the subdivision graph, by matching
the three bond partners with the three side-sharing small triangles), `CoxNet` (Coxeter's net: for class `(m, 0)` the
lattice triangles of a face are the small triangles of its subdivision; for class `(m, m)` the point map from the
pentakis labels to the icosahedron labels, linear with a correction by minima, and its left inverse; tables of the 120
half-triangles checked by `decide +kernel`), `PentaData`, `PentaCore`, `PentaConv1`, `PentaConv2`, `PentaBuild` (the
Penta-die member: corners and faces in `ℤ[φ]`, the closed fan by the convex-solid certificate, in blocks), `Faces`
(the small triangles at a point of the subdivision: at a corner as many as its cones, elsewhere six or none), `PentaFaces`
(the corner counts of the Penta-die build), `CoxBox` (an ideal of the triangular lattice of norm `n` has `n` points in a
box of side `n`), `CoxLattice` (a face has `2 I + E = 2 T` triangle centres, `I` inside and `E` on its sides; a triangle
with its centre in the face is across at most one side), `CoxPoints`, `CoxCharts`, `CoxPair` (the point of the net in one
formula; turning a chart and crossing a side give the same triangle; the centre is recovered from the sum of the three
points), `CoxCount` (one centre, one triangle; a centre inside belongs to one face, on a side to exactly two;
`20 T` triangles), `PentaDie` (2-adic descent), `PentaCage` (no build of 360 cones is GP(h, k)). The large kernel certificates (the dodecahedron build's closed fan, the isomorphisms of skins 1 to 3, the
chamfer and leapfrog tables of C540 and C960) are split into blocks, each its own declaration evaluated by `decide +kernel`
and combined by `all_range_of_blocks` and `list_eq_of_blocks`, so that each stays near 1 GB in the independent checkers.
`Solution.lean` transfers each theorem by definitional unfolding.
The Platonic types: `EdgeTwoFaces` (every edge of a 3-dimensional convex polytope lies in exactly two 2-faces: take the
midpoint `x` of the edge and the tangent cone `K` of `p` at `x`; the maps `G ↦ {y ∈ p | y - x ∈ G}` and
`g ↦ conicHull (g - x)` match the faces of `K` with the faces of `p` through the edge, keeping dimension; every nonempty face
of `K` contains the line of the edge, so `K` has no 0-face, one 1-face and one 3-face, and the Euler relation for polyhedral
cones (Wallace's `faceEulerSum_polyhedral_cone_diff_zero`, after Paulson) leaves exactly two 2-faces; also
`four_le_vertices`, a 3-dimensional polytope has at least four vertices, by Krein-Milman, and `no_two_faces_regular`, it
does not have exactly two 2-faces when every vertex lies in an edge: both faces would contain every edge, hence every
vertex, hence the polytope) and `EulerBridge` (double counting `aF = 2E`, `bV = 2E` with Wallace's two-vertices-per-edge
lemma and the two faces per edge; Euler's formula; then `a, b ≥ 3`: `b = 0` or `a = 0` would leave no edges against four
vertices, `b = 1` gives `V = 2E` and `F = 2 − E ≥ 0` with `E ≥ 2`, so `E = 2`, `F = 0`, against `aF = 2E`, `b = 2` gives
`V = E` and `F = 2`, excluded by `no_two_faces_regular`, and `a = 1` or `a = 2` gives `F ≥ E` and so `V ≤ 2`; then the
counting step). Euler's formula itself is `EulerPolyhedron.euler_polyhedron` from the vendored sources (`vendor/NOTICE.md`); the
bridge: `affDim_eq`, `facesOfDim_eq` (in `Solution.lean`, not compared); `IsPolytope` agrees by unfolding, `IsFaceOf` field
by field inside `facesOfDim_eq`.

Added modules: `ConvexFan` (a convex solid with triangular faces, given by a strict supporting form on each face, is a closed
fan: the two cones on an edge supply the partner, and the supporting forms are the convex lifting used for the cover; a
solid with face centres is reduced to this by moving each centre out along its ray by a small factor, which changes no
cone), `Fractal` (Proposition 5: one step is `tetra_eq_cut_union`; by induction on `n` the tetrahedron is the pieces of the
words shorter than `n` and the copies of the words of length `n`, which have together `9⁻ⁿ` of the volume; two pieces are
separated by a barycentric coordinate), `Counts` (the counts of Theorem 7 and the pits of Proposition 6), `CagesGP` (`cages_GP`, composing the isomorphisms
of skins 0 to 3 with `ico_skin_GP`, `dod_skin_GP`; `class_bodies` from `ClassBuilds`), `Mirror` and `Congruent` (the
congruence clause of Corollary 2: a rotation and translation carrying the piece to its point reflection, followed by the
point reflection, is an affine map of the piece onto itself with linear part of determinant -1; in cone coordinates it maps
the half cube onto itself, so it fixes `0`, the only corner in no parallelogram of corners, and permutes `e₀, e₁, e₂`, the
only other corners that are not a corner plus half a nonzero corner; a permutation of three things has cube 1 or is a
transposition, and a linear map with cube the identity has determinant 1, so two steps are exchanged and the third fixed,
and an isometry doing this is the reflection in the plane normal to their difference; conversely a mirror followed by the
point reflection is a half turn and a translation), `ConvexFanDiag`, `DiagSolids`, `CutSolid`, `MixSolid` (faces cut by
diagonals: across a side the other triangle is unique and its third corner strictly on the other side of the wall, also
within one face; two triangles that are not partners are separated by the difference of the two plane forms, or within a
face by the form of a side, turned a little about a corner when it vanishes on two corners; the cover has two levels: for
a point take the faces whose plane form is largest there, and among their triangles one that maximises a height, which
across a diagonal changes by a positive multiple of the form of the diagonal; a solid with marked points is reduced to
this by moving each marked point out a little along its ray, which changes no cone), `CoxRefineA`, `CoxRefineB`,
`CoxRefineC` (Theorem 8 for every class: `Psi` sends a point of the subdivision, weights on corner labels, to its point of
the finer net; it is injective, because two records of one point in the charts of the faces have the same weights at the
same labels; it sends every small triangle to a geodesic triangle of the finer net; and it reaches every one, because both
sides have `20 (d + 1)² (h² + hk + k²)` triangles, by `cox_card`), `Canon/` and `DehnCut` (Proposition 4: in the
coordinates of the three edges from `O` the tetrahedron is the piece and three corners; corner `i` is the tetrahedron
scaled by `cᵢ` and translated, or a single point when `cᵢ = 0`; the Dehn Canon gives additivity over the dissection,
invariance under translation and the scaling by `cᵢ`, and that the invariant of the regular tetrahedron is not zero),
`FractalDim` (the dust: it lies in the `3ⁿ` copies of the words of length `n`, each of diameter at most `3⁻ⁿ` times that
of the tetrahedron, so its 1-dimensional Hausdorff measure is finite; a linear form with values `0, 1/2, 1` on the steps
maps it onto an interval, base-3 digits, and a Lipschitz map does not raise the dimension), `EveryDim` (Proposition 9 with
`d` edges, by the same steps as `Halves` and `Corollary`; the cell as Voronoi cell by comparing with the lattice points
`±2eᵢ` and `(±1, …, ±1)`), `PolyMask`, `PolyFaces`, `PolyCert`, `PlatonicData`, `PlatonicOccur` (the face lattice of an
explicit polytope from a certificate: a list of corner sets with supporting planes, and crossing rules valid for every
face, two segments between corners that cross; if the list is closed under adding a corner and applying the rules, the
faces are exactly the listed ones; coordinates in `ℤ[φ]`, every check evaluated by the kernel; for these five polytopes
only, not a decision procedure), `Clauses` (smaller clauses, not compared: Theorem 1 as the instance of Corollary 2;
the halves of a parallelepiped with independent edges have no common interior point; the outer bounds of Theorem 7 (c)
by adding the whole-number steps to the coordinates of a half; Theorem 7 (d): the second half is the first half of the
parallelepiped with the opposite edges, moved by the sum of the edges; the faces of the cube build's skins from
`faceSize_corner` and `faceSize_other`, the hexagons counted by counting the pairs of a point and a small triangle at
it), `DehnCentre` (not compared: the regular tetrahedron is cut from its centre into four tetrahedra, each the image of
the first under a half turn about a coordinate axis, so its Dehn invariant is four times theirs; the cube `[-1, 1]³` is
the regular tetrahedron and four corners, each the point reflection of twice the centre tetrahedron of the octahedron,
and the cube has Dehn invariant zero), `DehnPlatonic` (not compared: the Dehn invariant of a tetrahedron as the sum
over its six edges, from the Dehn Canon's `IsTetraData.dehnSet_eq`; for the centre tetrahedron of the icosahedron three
edges have the angle `2π/5` and three the angle `arccos c` with `c² = (2 − φ)/3`; for that of the dodecahedron five edges
have the angles `2π/5`, `π/3`, `π/3`, `π/2`, `π/2` and one the angle `arccos c` with `c² = (3 − φ)/5`; `cos (4 arccos c)`
is `1/9`, resp. `−3/5`, so `arccos c` is not a rational multiple of `π` by Niven's theorem, Mathlib's `niven`. Only
one angle has to be shown irrational, so the method of independence at a prime of Conway, Radin and Sadun, as in
PALOMAR-2026-12-21-000041, is not needed), `Prop4Examples` (not compared: in the coordinates along the half edges the two
kinds of sets are given by inequalities, and the proof takes the whole parts of the coordinates; for the cube's
tetrahedron `|x₀| ≤ x₁ ≤ x₂ ≤ 1` the coordinates are reduced to `[-1, 1]` and sorted by absolute value).

## Why it is of interest

* **A solid build whose skins have the networks of carbon cages.** Goldberg polyhedra and the class-(h, k) geodesic
  triangulations are the standard models of fullerene cages and of icosahedral virus capsids (Goldberg 1937; Caspar and Klug
  1962; Coxeter 1971). Here they appear as the contact networks of a space-filling build: the build is solid inside its last
  skin (the cone part of Theorem 7, `window_cover`), the four builds fill space without overlap (`ico_fills`, `dod_fills`,
  `oct_fills`, `cub_fills`), every member of a skin is the heptahedron cut from its cone's tetrahedron (a piece)
  or its point reflection (a window piece), and the pentagon contacts between the pieces of a skin form the cage's graph, one piece for each atom and one contact for each bond.
* **Every depth at once.** The network statement is proved for every `d` by a local-to-global argument (a contact lemma in a
  unit cell, one cone, the walls between cones, and a cone-adjacency hypothesis `ClosedFan` checked from exact coordinates in
  `ℤ[φ]` for the icosahedron and dodecahedron builds), not by enumeration; the counts `20 (d + 1)²`, `60 (d + 1)²` and three
  bonds per piece follow. The identification with GP(d + 1, 0) and GP(d + 1, d + 1) is proved for every `d` (`ico_skin_GP`,
  `dod_skin_GP`, GP from Coxeter's net); for `d ≤ 3` there are also kernel-checked graph isomorphisms against cage graphs
  built independently from coordinates, chamfers and leapfrogs.
* **Audience.** Space-filling polyhedra and tilings (Goldberg; Conway and Torquato; Gabbrielli, Jiao and Torquato), the
  combinatorics of Goldberg polyhedra and of the Goldberg–Coxeter construction (Dutour Sikirić and Deza 2004), and
  mathematical chemistry of fullerenes and carbon onions: the running totals 60, 300, 840, 1800 of the filled dodecahedron
  build at depths 0 to 3 equal the numbers of atoms in the first one to four shells of the icosahedral carbon onion C60, C240,
  C540, … (OEIS A063497).

## Literature and sources checked

As listed in the paper: Goldberg 1978 (Section 4, types 7-XVI and 7-XVII, read) and 1977 (Section 4); Conway and Torquato 2006;
Gabbrielli, Jiao and Torquato 2012; OEIS A063497 (read 3 December 2026); Goldberg 1937, Caspar and Klug 1962 and Coxeter 1971
are cited from secondary reports, not read; Dutour Sikirić and Deza 2004 (chamfer and leapfrog as Goldberg–Coxeter
operations) is background only: no claim here depends on it (`cages_GP`). A web search (3 December 2026) for heptahedra or tetrahedra cut from the centre of geodesic polyhedra and fullerenes
found none. As far as these sources show, the use of these pieces to build the cages' networks skin by skin, one piece per
atom, is new; the pieces as a type and the cages are not. The related entry `dicto-heptahedra-networks-lean` (registered as
PALOMAR-2026-12-18-000123; DICTO's paper #136, The DICTO Heptahedra networks) formalises other statements about the same heptahedra, in its own Lean code: whether the
lattice continues across each wall of the builds of the Platonic solids, the cuboctahedron and the rhombic dodecahedron, the
convex unions of pieces, and the icosahedral network as a projection from six dimensions. Shared with that entry, in
substance: the piece and its window as the two halves of a cut unit cell, the cut cell grid filling one cone (here
`cutTet_eq_half1`, `coordMap_piece`, `coordMap_window`, `window_cover`), and the cover of space by the twenty cones over the
icosahedron (there `cones_cover`; here a part of `ico_fills`). Specific to this entry: Corollary 2, the contact networks of
Theorem 8 (the unit-cell contact lemma, the walls, `global_network`, the counts, the cage isomorphisms and, new in this
version, every skin as GC(d + 1, 0) and as GP from Coxeter's net), the filling of
space without overlap by the icosahedron, dodecahedron, octahedron and cube builds (`fan_disjoint`, `ico_fills`,
`dod_fills`, `oct_fills`, `cub_fills`), Proposition 10, the Platonic types, the Penta-die build with the count of
Coxeter's net, Theorems 7 and 8 for every convex solid (`cut_solid`, `convex_fills`), Theorem 8 for every class
(`gc_GP_class`), and Propositions 4, 5, 6 and 9 (new in this version; that entry also defines the body-centred
cubic lattice in three dimensions, its `bcc`, but not its Voronoi cell). We know of no other formalisation of these
statements.
For the Platonic types: the classification is classical, and Wallace's eulers-gem already proves it in Lean
(`schlafli_pair_mem_of_regular_polytope`) with every edge in two faces and a halfspace presentation as hypotheses; Morrison's
euler-polyhedron removes the second, and the first, with `a, b ≥ 3`, is proved here (`EdgeTwoFaces`; not in either
upstream project at the vendored commits).

## Files

- `Challenge.lean`: the statement surface (definitions and statements, every proof `sorry`), 120 compared theorems; read this
  first, with the notes on the statements above.
- `Solution.lean`: the same definitions and statements with proofs, each transferred from the library by definitional
  unfolding.
- `DictoHeptahedra/`: the proof library (see the proof account).
- `vendor/`: Euler's formula for convex polyhedra, by Michal Wallace (eulers-gem) and Kim Morrison (euler-polyhedron),
  with their licences; sources, commits and the one change made (Lean module headers) in `vendor/NOTICE.md`.
- `CLAIMS.md`: each claim and the compared theorems that prove it.
- `comparator.json`: the 120 compared theorems and the permitted axioms.
- `formalization.yaml`: metadata (v0.4).

## Build and check

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
CON_RON_JOBS=1 ./scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. `scripts/verify-comparator.sh` runs the toolchain's
`lake comparator` with Lean's kernel and the independent kernels NanoDa and con-ron. Axioms: `propext`, `Classical.choice`,
`Quot.sound` only; no `sorry` outside `Challenge.lean`, no `native_decide`; the certificates (closed fans, cage graphs,
isomorphisms) are kernel evaluations (`decide +kernel`).

Controls (run during development, not part of this repository; the two Platonic controls below are compared
theorems). Changed library statements fail to compile: cutting at 3/5 instead of a third, and the window bound `d + 2` instead
of `d + 1`; for Theorem 8, the window piece at `n + e_k` instead of `n - e_k` in the pentagon lemma, the sections taken at
`∑ xᵢ = d + 2` instead of `d + 1`, and the neighbour's third step allowed in the wall plane (`γ ≥ 0` instead of `γ > 0`); for
the whole build, the icosahedron data with one corner direction reversed fails the certificate check, a C240 certificate
composed with a transposition fails the isomorphism check, and the global statement with every contact of positive area in
place of the pentagon contacts does not follow (window pieces of neighbouring cones meet along small triangles). For
Proposition 10, these fail to compile: the star cover claimed out to `3` (the corners reach only `2` along the axes), the
disjointness claimed for the closed cones, a corner cut at a half taken for the one-third homothety, and the wall count with
one corner removed (the kernel evaluates it to false). Changed Challenge statements (`n + e_k` in `pent_contact_iff`,
`(d + 2)²` in `ico_pieces`, skin 2 for C960, `9 *` for `27 *` in `volume_cornerAt`, one corner per wall in
`fcc_star_walls`) are rejected by the comparator.
For the Platonic types the false variants are refuted in Lean and compared: the square-tiling type `(4, 4)` is impossible for
a convex polyhedron (`no_four_four_polytope`), and without `affDim p = 3` the statement is false (`affDim_needed`, the empty
polytope).

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Authorship

DICTO: the idea of the heptahedron, the construction (centre tetrahedra, three corners cut, pits covered by the solid's
own pieces), the name DICTO Heptahedra, the shells, and the correspondence of the skins with Goldberg cages (Theorem 8); DICTO proposed the T and O heptahedra
connecting and turning, from which the stars came (Proposition 10).
Proofs, computations, the Lean statements and proofs, and drafting were done with Claude (Anthropic); see
`formalization.yaml`, section `automation`. The paper has not had human peer review; no
independent human line-by-line audit of the Lean code has been made.

## Licence

Apache-2.0 (`LICENSE`). The paper is CC BY-SA 4.0. The vendored sources in `vendor/` keep their own licences and headers
(`vendor/NOTICE.md`): eulers-gem by Michal Wallace (headers Apache 2.0; repository licence MIT), a Lean port of L. C.
Paulson's Isabelle proof (*Euler's Polyhedron Formula*, Archive of Formal Proofs,
<https://isa-afp.org/entries/Euler_Polyhedron_Formula.html>), and euler-polyhedron by Kim Morrison (Apache-2.0).
