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

What is proved is the type of each polytope: the numbers `(a, b, V, E, F)`. That a polytope of a given type is
combinatorially the Platonic solid of that type is not stated here.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Set EulersGem EulersGem.Platonic

/-- The statement "the polytope `p` has type `(a, b, V, E, F)`". -/
def HasType (p : Set (EuclideanSpace ℝ (Fin 3))) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  IsPolytope p ∧ affDim p = 3 ∧ (∀ f ∈ facesOfDim p 2, {e ∈ facesOfDim p 1 | e ⊆ f}.ncard = t.1) ∧
    (∀ v ∈ facesOfDim p 0, {e ∈ facesOfDim p 1 | v ⊆ e}.ncard = t.2.1) ∧
    (facesOfDim p 0).ncard = t.2.2.1 ∧ (facesOfDim p 1).ncard = t.2.2.2.1 ∧ (facesOfDim p 2).ncard = t.2.2.2.2

/-- The regular tetrahedron `(1, 1, 1), (1, −1, −1), (−1, 1, −1), (−1, −1, 1)` has type `(3, 3, 4, 6, 4)`. -/
theorem tetrahedron_type : HasType tetCert.body (3, 3, 4, 6, 4) :=
  tetCert.type_of_checks tet_supp tet_rule tet_list tet_close tet_count

/-- The octahedron `(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)` has type `(3, 4, 6, 12, 8)`. -/
theorem octahedron_type : HasType octCert.body (3, 4, 6, 12, 8) :=
  octCert.type_of_checks oct_supp oct_rule oct_list oct_close oct_count

/-- The cube `(±1, ±1, ±1)` has type `(4, 3, 8, 12, 6)`. -/
theorem cube_type : HasType cubCert.body (4, 3, 8, 12, 6) :=
  cubCert.type_of_checks cub_supp cub_rule cub_list cub_close cub_count

/-- The icosahedron `(0, ±1, ±φ), (±φ, 0, ±1), (±1, ±φ, 0)` has type `(3, 5, 12, 30, 20)`. -/
theorem icosahedron_type : HasType icoCert.body (3, 5, 12, 30, 20) :=
  icoCert.type_of_checks ico_supp ico_rule ico_list ico_close ico_count

/-- The dodecahedron `(±1, ±1, ±1), (0, ±1/φ, ±φ), (±φ, 0, ±1/φ), (±1/φ, ±φ, 0)` has type `(5, 3, 20, 30, 12)`. -/
theorem dodecahedron_type : HasType dodCert.body (5, 3, 20, 30, 12) :=
  dodCert.type_of_checks dod_supp dod_rule dod_list dod_close dod_count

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
