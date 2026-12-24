module

public import Mathlib
public import DictoHeptahedra.PlatonicData

@[expose] public section
/-!
# Each of the five Platonic types occurs

`EulerBridge.platonic_types_of_polytope'` shows that a convex polytope of affine dimension 3 in which every 2-face has `a`
edges and every vertex lies in `b` edges has `(a, b, V, E, F)` one of five types. Here each type is shown to occur: the
regular tetrahedron, octahedron, cube (integer coordinates), icosahedron and dodecahedron (coordinates in `ℤ[φ]`) of
`PlatonicData` are convex polytopes of affine dimension 3 with those incidences and those numbers of faces, in the same
definitions (`platonic_types_occur`). The proof is a certificate for each of the five polytopes (corners, supporting
planes of all faces, crossing rules, checked by the kernel), not a decision procedure for face lattices.

What is proved is the type of each polytope: the numbers `(a, b, V, E, F)`. Each certificate is that of the Platonic solid itself, given by the coordinates of its corners (`tetrahedron_type`,
`octahedron_type`, `cube_type`, `icosahedron_type`, `dodecahedron_type`, with `gold` the golden ratio). That every
polytope of a given type is combinatorially that solid is not stated here.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Set EulersGem EulersGem.Platonic

/-- The statement "the polytope `p` has type `(a, b, V, E, F)`". -/
def HasType (p : Set (EuclideanSpace ℝ (Fin 3))) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  IsPolytope p ∧ affDim p = 3 ∧ (∀ f ∈ facesOfDim p 2, {e ∈ facesOfDim p 1 | e ⊆ f}.ncard = t.1) ∧
    (∀ v ∈ facesOfDim p 0, {e ∈ facesOfDim p 1 | v ⊆ e}.ncard = t.2.1) ∧
    (facesOfDim p 0).ncard = t.2.2.1 ∧ (facesOfDim p 1).ncard = t.2.2.2.1 ∧ (facesOfDim p 2).ncard = t.2.2.2.2

/-- The certified polytope `tetCert.body` has type `(3, 3, 4, 6, 4)`. -/
theorem tet_type : HasType tetCert.body (3, 3, 4, 6, 4) :=
  tetCert.type_of_checks tet_supp tet_rule tet_list tet_close tet_count

/-- The certified polytope `octCert.body` has type `(3, 4, 6, 12, 8)`. -/
theorem oct_type : HasType octCert.body (3, 4, 6, 12, 8) :=
  octCert.type_of_checks oct_supp oct_rule oct_list oct_close oct_count

/-- The certified polytope `cubCert.body` has type `(4, 3, 8, 12, 6)`. -/
theorem cub_type : HasType cubCert.body (4, 3, 8, 12, 6) :=
  cubCert.type_of_checks cub_supp cub_rule cub_list cub_close cub_count

/-- The certified polytope `icoCert.body` has type `(3, 5, 12, 30, 20)`. -/
theorem ico_type : HasType icoCert.body (3, 5, 12, 30, 20) :=
  icoCert.type_of_checks ico_supp ico_rule ico_list ico_close ico_count

/-- The certified polytope `dodCert.body` has type `(5, 3, 20, 30, 12)`. -/
theorem dod_type : HasType dodCert.body (5, 3, 20, 30, 12) :=
  dodCert.type_of_checks dod_supp dod_rule dod_list dod_close dod_count

/-- The polytope of the certificate `tetCert` is the convex hull of the corners of the regular tetrahedron. -/
theorem tet_body : tetCert.body = convexHull ℝ
    {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]} := by
  rw [PCert.body_eq rfl]
  congr 1
  ext x
  simp [tetCert, evV, ev, add_comm]

/-- **The regular tetrahedron**, the convex hull of its corners, has type `(3, 3, 4, 6, 4)`. -/
theorem tetrahedron_type : HasType (convexHull ℝ
    {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]}) (3, 3, 4, 6, 4) :=
  tet_body ▸ tet_type

/-- The polytope of the certificate `octCert` is the convex hull of the corners of the octahedron. -/
theorem oct_body : octCert.body = convexHull ℝ
    {!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]} := by
  rw [PCert.body_eq rfl]
  congr 1
  ext x
  simp [octCert, evV, ev, add_comm]

/-- **The octahedron**, the convex hull of its corners, has type `(3, 4, 6, 12, 8)`. -/
theorem octahedron_type : HasType (convexHull ℝ
    {!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]}) (3, 4, 6, 12, 8) :=
  oct_body ▸ oct_type

/-- The polytope of the certificate `cubCert` is the convex hull of the corners of the cube. -/
theorem cub_body : cubCert.body = convexHull ℝ
    {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1], !₂[-1, 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1],
      !₂[-1, -1, -1]} := by
  rw [PCert.body_eq rfl]
  congr 1
  ext x
  simp [cubCert, evV, ev, add_comm]

/-- **The cube**, the convex hull of its corners, has type `(4, 3, 8, 12, 6)`. -/
theorem cube_type : HasType (convexHull ℝ
    {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1], !₂[-1, 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1],
      !₂[-1, -1, -1]}) (4, 3, 8, 12, 6) :=
  cub_body ▸ cub_type

/-- The polytope of the certificate `icoCert` is the convex hull of the corners of the icosahedron. -/
theorem ico_body : icoCert.body = convexHull ℝ
    {!₂[0, 1, gold], !₂[gold, 0, 1], !₂[1, gold, 0], !₂[0, 1, -gold], !₂[-gold, 0, 1], !₂[1, -gold, 0],
      !₂[0, -1, gold], !₂[gold, 0, -1], !₂[-1, gold, 0], !₂[0, -1, -gold], !₂[-gold, 0, -1], !₂[-1, -gold, 0]} := by
  rw [PCert.body_eq rfl]
  congr 1
  ext x
  simp [icoCert, evV, ev, add_comm]

/-- **The icosahedron**, the convex hull of its corners, has type `(3, 5, 12, 30, 20)`. -/
theorem icosahedron_type : HasType (convexHull ℝ
    {!₂[0, 1, gold], !₂[gold, 0, 1], !₂[1, gold, 0], !₂[0, 1, -gold], !₂[-gold, 0, 1], !₂[1, -gold, 0],
      !₂[0, -1, gold], !₂[gold, 0, -1], !₂[-1, gold, 0], !₂[0, -1, -gold], !₂[-gold, 0, -1], !₂[-1, -gold, 0]}) (3, 5, 12, 30, 20) :=
  ico_body ▸ ico_type

/-- The polytope of the certificate `dodCert` is the convex hull of the corners of the dodecahedron. -/
theorem dod_body : dodCert.body = convexHull ℝ
    {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1], !₂[-1, 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1],
      !₂[-1, -1, -1], !₂[0, gold - 1, gold], !₂[gold, 0, gold - 1], !₂[gold - 1, gold, 0], !₂[0, gold - 1, -gold],
      !₂[-gold, 0, gold - 1], !₂[gold - 1, -gold, 0], !₂[0, 1 - gold, gold], !₂[gold, 0, 1 - gold],
      !₂[1 - gold, gold, 0], !₂[0, 1 - gold, -gold], !₂[-gold, 0, 1 - gold], !₂[1 - gold, -gold, 0]} := by
  rw [PCert.body_eq rfl]
  congr 1
  ext x
  simp [dodCert, evV, ev, sub_eq_add_neg, add_comm]

/-- **The dodecahedron**, the convex hull of its corners, has type `(5, 3, 20, 30, 12)`. -/
theorem dodecahedron_type : HasType (convexHull ℝ
    {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1], !₂[-1, 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1],
      !₂[-1, -1, -1], !₂[0, gold - 1, gold], !₂[gold, 0, gold - 1], !₂[gold - 1, gold, 0], !₂[0, gold - 1, -gold],
      !₂[-gold, 0, gold - 1], !₂[gold - 1, -gold, 0], !₂[0, 1 - gold, gold], !₂[gold, 0, 1 - gold],
      !₂[1 - gold, gold, 0], !₂[0, 1 - gold, -gold], !₂[-gold, 0, 1 - gold], !₂[1 - gold, -gold, 0]}) (5, 3, 20, 30, 12) :=
  dod_body ▸ dod_type

/-- **The five Platonic solids have the five types**: the regular tetrahedron, the octahedron, the cube, the icosahedron
and the dodecahedron, each the convex hull of its corners (`gold` the golden ratio), are convex polytopes of affine
dimension 3 whose 2-faces have `a` edges each, whose vertices lie in `b` edges each, with `V`, `E`, `F` faces of
dimensions 0, 1, 2, for `(a, b, V, E, F)` the type listed with each. -/
theorem platonic_solids_types : ∀ q ∈ ([
    (convexHull ℝ {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]}, (3, 3, 4, 6, 4)),
    (convexHull ℝ {!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]}, (3, 4, 6, 12, 8)),
    (convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1], !₂[-1, 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[-1, -1, -1]}, (4, 3, 8, 12, 6)),
    (convexHull ℝ {!₂[0, 1, gold], !₂[gold, 0, 1], !₂[1, gold, 0], !₂[0, 1, -gold], !₂[-gold, 0, 1], !₂[1, -gold, 0], !₂[0, -1, gold], !₂[gold, 0, -1], !₂[-1, gold, 0], !₂[0, -1, -gold], !₂[-gold, 0, -1], !₂[-1, -gold, 0]}, (3, 5, 12, 30, 20)),
    (convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1], !₂[-1, 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[-1, -1, -1], !₂[0, gold - 1, gold], !₂[gold, 0, gold - 1], !₂[gold - 1, gold, 0], !₂[0, gold - 1, -gold], !₂[-gold, 0, gold - 1], !₂[gold - 1, -gold, 0], !₂[0, 1 - gold, gold], !₂[gold, 0, 1 - gold], !₂[1 - gold, gold, 0], !₂[0, 1 - gold, -gold], !₂[-gold, 0, 1 - gold], !₂[1 - gold, -gold, 0]}, (5, 3, 20, 30, 12))] :
    List (Set (EuclideanSpace ℝ (Fin 3)) × ℕ × ℕ × ℕ × ℕ × ℕ)), IsPolytope q.1 ∧ affDim q.1 = 3 ∧
      (∀ f ∈ facesOfDim q.1 2, {e ∈ facesOfDim q.1 1 | e ⊆ f}.ncard = q.2.1) ∧
      (∀ v ∈ facesOfDim q.1 0, {e ∈ facesOfDim q.1 1 | v ⊆ e}.ncard = q.2.2.1) ∧
      (facesOfDim q.1 0).ncard = q.2.2.2.1 ∧ (facesOfDim q.1 1).ncard = q.2.2.2.2.1 ∧
      (facesOfDim q.1 2).ncard = q.2.2.2.2.2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact tetrahedron_type
  · exact octahedron_type
  · exact cube_type
  · exact icosahedron_type
  · exact dodecahedron_type

/-- **Each of the five Platonic types occurs**: for each of the five types there is a convex polytope in real
three-space of affine dimension 3 whose 2-faces have `a` edges each, whose vertices lie in `b` edges each, with `V`, `E`,
`F` faces of dimensions 0, 1, 2. -/
theorem platonic_types_occur : ∀ t ∈ [(3, 3, 4, 6, 4), (3, 4, 6, 12, 8), (4, 3, 8, 12, 6), (3, 5, 12, 30, 20),
    (5, 3, 20, 30, 12)], ∃ p : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope p ∧ affDim p = 3 ∧
      (∀ f ∈ facesOfDim p 2, {e ∈ facesOfDim p 1 | e ⊆ f}.ncard = t.1) ∧
      (∀ v ∈ facesOfDim p 0, {e ∈ facesOfDim p 1 | v ⊆ e}.ncard = t.2.1) ∧
      (facesOfDim p 0).ncard = t.2.2.1 ∧ (facesOfDim p 1).ncard = t.2.2.2.1 ∧ (facesOfDim p 2).ncard = t.2.2.2.2 := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, tetrahedron_type⟩
  · exact ⟨_, octahedron_type⟩
  · exact ⟨_, cube_type⟩
  · exact ⟨_, icosahedron_type⟩
  · exact ⟨_, dodecahedron_type⟩

end DictoHeptahedraProof
