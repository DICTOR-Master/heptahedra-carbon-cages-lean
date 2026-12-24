module

public import Mathlib
public import DictoHeptahedra.Tiling
public import DictoHeptahedra.Shells
public import DictoHeptahedra.Faces
public import DictoHeptahedra.OcBuilds

@[expose] public section

/-!
# Smaller clauses of Theorems 1, 7 and 8 and of Proposition 3 of #126

Library theorems, not compared.

* Theorem 1 (the regular piece): the instance `O = (0, 0, 0)`, `X = (3, 3, 0), (3, 0, 3), (0, 3, 3)` of Corollary 2
  (`theorem1_regular`), with its steps `(2, 2, 0), (2, 0, 2), (0, 2, 2)` and the point reflection through `(2, 2, 2)`
  (`regular_steps`, `regular_refl`).
* Proposition 3, last clause: with independent edges the two halves of the parallelepiped have no common interior point
  (`halves_interior_disjoint`).
* Theorem 7 (c), outer bounds: a build piece of depth at most `d` lies in the tetrahedron scaled by `(2d + 3)/3` about
  `O`, a window piece of the build of depth `d` in the tetrahedron scaled by `(2d + 4)/3` (`build_in_scaled`,
  `window_in_scaled`; in cone coordinates `piece_outer`, `window_outer`), and both bounds are reached (`piece_reach`,
  `window_reach`).
* Theorem 7 (d): the window piece is a translate of the piece of the tetrahedron reflected in `O`
  (`window_translate`); that tetrahedron belongs to the solid when the solid is centrally symmetric.
* Theorem 8 (a), the cube build: every skin `d` is the dual graph of the subdivided tetrakis hexahedron
  (`cub_skin_GC`), with exactly six squares, `12 (d + 1)² − 4` hexagons and no other face (`cub_faces`); 44 and 104
  hexagons at skins 1 and 2 (`cub_hexagons`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function Finset

section Halves

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Theorem 7 (c), build pieces.** A piece moved by whole-number steps with `i + j + k ≤ d` lies below the plane
`s + t + r = d + 3/2` of its cone. -/
theorem piece_outer (o a b c : V) (d i j k : ℕ) (h : i + j + k ≤ d) {x : V} (hx : x ∈ half1 o a b c) :
    ∃ s t r : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧ s + t + r ≤ d + 3 / 2 ∧ x + latv a b c i j k = pt o a b c s t r := by
  obtain ⟨s, t, r, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := hx
  have hd : (i : ℝ) + j + k ≤ d := by exact_mod_cast h
  refine ⟨s + i, t + j, r + k, add_nonneg h1 (Nat.cast_nonneg i), add_nonneg h2 (Nat.cast_nonneg j),
    add_nonneg h3 (Nat.cast_nonneg k), by linarith, ?_⟩
  simp only [pt, latv, Int.cast_natCast]; module

/-- **Theorem 7 (c), window pieces.** A window piece of the build of depth `d` (`i + j + k + 1 ≤ d`) lies below the
plane `s + t + r = d + 2`. -/
theorem window_outer (o a b c : V) (d i j k : ℕ) (h : i + j + k + 1 ≤ d) {x : V} (hx : x ∈ half2 o a b c) :
    ∃ s t r : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧ s + t + r ≤ d + 2 ∧ x + latv a b c i j k = pt o a b c s t r := by
  obtain ⟨s, t, r, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := hx
  have hd : (i : ℝ) + j + k + 1 ≤ d := by exact_mod_cast h
  refine ⟨s + i, t + j, r + k, add_nonneg h1 (Nat.cast_nonneg i), add_nonneg h3 (Nat.cast_nonneg j),
    add_nonneg h5 (Nat.cast_nonneg k), by linarith, ?_⟩
  simp only [pt, latv, Int.cast_natCast]; module

/-- The bound `d + 3/2` is reached by a piece of depth `d`. -/
theorem piece_reach (o a b c : V) (d : ℕ) :
    ∃ x ∈ half1 o a b c, x + latv a b c d 0 0 = pt o a b c ((d : ℝ) + 1) (1 / 2) 0 := by
  refine ⟨pt o a b c 1 (1 / 2) 0, ⟨1, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, rfl⟩, ?_⟩
  simp only [pt, latv, Int.cast_natCast, Int.cast_zero]; module

/-- The bound `d + 2` is reached by a window piece of the build of depth `d = e + 1`. -/
theorem window_reach (o a b c : V) (e : ℕ) :
    ∃ x ∈ half2 o a b c, x + latv a b c e 0 0 = pt o a b c ((e : ℝ) + 1) 1 1 := by
  refine ⟨pt o a b c 1 1 1, ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, rfl⟩, ?_⟩
  simp only [pt, latv, Int.cast_natCast, Int.cast_zero]; module

/-- **Theorem 7 (c): the unfilled build lies in the solid scaled by `(2d + 3)/3`.** A piece of depth at most `d` lies
in the tetrahedron `O, X₁, X₂, X₃` scaled by `(2d + 3)/3` about `O`. -/
theorem build_in_scaled (O X₁ X₂ X₃ : V) (d i j k : ℕ) (h : i + j + k ≤ d) {x : V} (hx : x ∈ cutTet O X₁ X₂ X₃) :
    ∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ ≤ (2 * d + 3) / 3 ∧
      x + latv (stp O X₁) (stp O X₂) (stp O X₃) i j k = O + l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O) := by
  rw [cutTet_eq_half1] at hx
  obtain ⟨s, t, r, h1, h2, h3, h4, e⟩ := piece_outer _ _ _ _ d i j k h hx
  refine ⟨2 / 3 * s, 2 / 3 * t, 2 / 3 * r, by positivity, by positivity, by positivity, by linarith, ?_⟩
  simp only [stp]; rw [e]; simp only [pt]; module

/-- **Theorem 7 (c): the window pieces reach the solid scaled by `(2d + 4)/3`.** A window piece of the build of depth
`d` lies in the tetrahedron scaled by `(2d + 4)/3` about `O`. -/
theorem window_in_scaled (O X₁ X₂ X₃ : V) (d i j k : ℕ) (h : i + j + k + 1 ≤ d) {x : V}
    (hx : x ∈ refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃) :
    ∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ ≤ (2 * d + 4) / 3 ∧
      x + latv (stp O X₁) (stp O X₂) (stp O X₃) i j k = O + l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O) := by
  simp only [stp] at hx
  rw [cutTet_eq_half1, ← half2_eq_refl] at hx
  obtain ⟨s, t, r, h1, h2, h3, h4, e⟩ := window_outer _ _ _ _ d i j k h hx
  refine ⟨2 / 3 * s, 2 / 3 * t, 2 / 3 * r, by positivity, by positivity, by positivity, by linarith, ?_⟩
  simp only [stp]; rw [e]; simp only [pt]; module

/-- The second half is a translate of the first half of the parallelepiped with the opposite edges. -/
theorem half2_eq_shift_neg (o a b c : V) : half2 o a b c = tshift (a + b + c) (half1 o (-a) (-b) (-c)) := by
  ext x; rw [mem_tshift]; constructor
  · rintro ⟨s, t, r, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    exact ⟨1 - s, 1 - t, 1 - r, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by simp only [pt]; module⟩
  · rintro ⟨s, t, r, h1, h2, h3, h4, h5, h6, h7, e⟩
    refine ⟨1 - s, 1 - t, 1 - r, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, ?_⟩
    have hx : x = (x - (a + b + c)) + (a + b + c) := by abel
    rw [hx, e]; simp only [pt]; module

/-- **Theorem 7 (d).** The window piece (the point reflection of the piece in the centre of its parallelepiped) is a
translate of the piece of the tetrahedron reflected in `O`, with corners `O - (Xᵢ - O)`. -/
theorem window_translate (O X₁ X₂ X₃ : V) : refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃ =
    tshift (stp O X₁ + stp O X₂ + stp O X₃) (cutTet O (O - (X₁ - O)) (O - (X₂ - O)) (O - (X₃ - O))) := by
  have e : ∀ X : V, (2 / 3 : ℝ) • (O - (X - O) - O) = -((2 / 3 : ℝ) • (X - O)) := fun X => by module
  simp only [stp]
  rw [cutTet_eq_half1 O X₁ X₂ X₃, ← half2_eq_refl, half2_eq_shift_neg, cutTet_eq_half1, e, e, e]

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- **Proposition 3, last clause.** With independent edges the two halves have no common interior point. -/
theorem halves_interior_disjoint (o a b c : V)
    (hind : ∀ s t r : ℝ, s • a + t • b + r • c = 0 → s = 0 ∧ t = 0 ∧ r = 0) :
    Disjoint (interior (half1 o a b c)) (interior (half2 o a b c)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have t0 : ∀ S : Set V, tshift (0 : V) S = S := fun S => by simp [tshift]
  have a1 := interior_half1_sub o a b c hind 0 (x := x) (by rwa [t0])
  have a2 := interior_half2_sub o a b c hind 0 (x := x) (by rwa [t0])
  exact disjoint12 o a b c hind x 0 0 0 0 0 0 (by simpa [latv] using a1) (by simpa [latv] using a2)

/-- The statement of Corollary 2 for a tetrahedron: the lattice translates of the piece and of its point reflection
cover space, and two different tiles have disjoint interiors. -/
def TilesWithReflection (O X₁ X₂ X₃ : V) : Prop :=
  (∀ x : V, ∃ i j k : ℤ,
      x ∈ tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k) (cutTet O X₁ X₂ X₃) ∨
      x ∈ tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k)
        (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)) ∧
  (∀ i j k i' j' k' : ℤ, (i, j, k) ≠ (i', j', k') →
    Disjoint (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k) (cutTet O X₁ X₂ X₃)))
      (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i' j' k') (cutTet O X₁ X₂ X₃)))) ∧
  (∀ i j k i' j' k' : ℤ, (i, j, k) ≠ (i', j', k') →
    Disjoint (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k)
        (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)))
      (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i' j' k')
        (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)))) ∧
  (∀ i j k i' j' k' : ℤ,
    Disjoint (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k) (cutTet O X₁ X₂ X₃)))
      (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i' j' k')
        (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃))))

end Halves

/-- **Theorem 1 (the regular piece).** The regular tetrahedron `(0, 0, 0), (3, 3, 0), (3, 0, 3), (0, 3, 3)` cut at
three corners by a third tiles space with its point reflection: the instance of Corollary 2. -/
theorem theorem1_regular : TilesWithReflection (0 : Fin 3 → ℝ) ![3, 3, 0] ![3, 0, 3] ![0, 3, 3] := by
  refine corollary2 _ _ _ _ (fun x => ⟨(x 0 + x 1 - x 2) / 6, (x 0 - x 1 + x 2) / 6, (-x 0 + x 1 + x 2) / 6, ?_⟩)
    (fun l₁ l₂ l₃ h => ?_)
  · ext i; fin_cases i <;> simp <;> ring
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Its steps are `(2, 2, 0), (2, 0, 2), (0, 2, 2)`. -/
theorem regular_steps : stp (0 : Fin 3 → ℝ) ![3, 3, 0] = ![2, 2, 0] ∧ stp (0 : Fin 3 → ℝ) ![3, 0, 3] = ![2, 0, 2] ∧
    stp (0 : Fin 3 → ℝ) ![0, 3, 3] = ![0, 2, 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> · ext i; fin_cases i <;> simp [stp] <;> norm_num

/-- Its point reflection is the reflection through `(2, 2, 2)`. -/
theorem regular_refl (x : Fin 3 → ℝ) :
    refl (0 : Fin 3 → ℝ) (stp 0 ![3, 3, 0]) (stp 0 ![3, 0, 3]) (stp 0 ![0, 3, 3]) x = (2 : ℝ) • ![2, 2, 2] - x := by
  ext i; fin_cases i <;> simp [refl, stp] <;> ring

/-! ## The faces of the cube build's skins -/

/-- Double counting of points and sets. -/
lemma sum_card_filter_mem {α : Type*} [DecidableEq α] (G : Finset (Finset α)) :
    ∑ p ∈ G.biUnion id, (G.filter fun S => p ∈ S).card = ∑ S ∈ G, S.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter]
  congr 1
  ext p
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨S, hS, h⟩, h⟩⟩

lemma mem_biUnion_iff_card {α : Type*} [DecidableEq α] (G : Finset (Finset α)) (p : α) :
    p ∈ G.biUnion id ↔ (G.filter fun S => p ∈ S).card ≠ 0 := by
  constructor
  · intro h
    obtain ⟨S, hS, hp⟩ := mem_biUnion.mp h
    exact (card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, hp⟩⟩).ne'
  · intro h
    obtain ⟨S, hS⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    exact mem_biUnion.mpr ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩

/-- Corner labels of the cube build (8 cube vertices, 6 face centres). -/
def cubL (t : Fin 24) (i : Fin 3) : Fin 14 := ⟨cubData.triN t i % 14, Nat.mod_lt _ (by norm_num)⟩

theorem cub_labels : Labels (bPart cubData 24) (bSg cubData 24) (bSg' cubData 24) cubL :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Every skin of the cube build is the dual graph of the subdivided tetrakis hexahedron.** -/
theorem cub_skin_GC (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) (d : ℕ) :
    Nonempty (bondGraph (bSteps cubData 24 lam) d ≃g gcGraph cubL (d + 1)) :=
  bond_iso_gc (cub_closedFan lam hlam) cub_labels d

/-- At every label there are four or six cones; four at exactly six labels (the face centres). -/
theorem cub_degs : (∀ v : Fin 14, labDeg cubL v = 4 ∨ labDeg cubL v = 6) ∧
    (univ.filter fun v : Fin 14 => labDeg cubL v = 4).card = 6 := by
  decide +kernel

/-- **Theorem 8 (a), the cube build, every skin `d`: six squares, `12 (d + 1)² − 4` hexagons, no other face.** In the
`(d + 1)`-fold subdivision of the surface exactly 6 points lie in four small triangles, exactly `12 (d + 1)² − 4` in
six, and every other function in none. -/
theorem cub_faces (d : ℕ) : {p : Fin 14 → ℤ | faceSize cubL (d + 1) p = 4}.ncard = 6 ∧
    {p : Fin 14 → ℤ | faceSize cubL (d + 1) p = 6}.ncard = 12 * (d + 1) ^ 2 - 4 ∧
    ∀ p : Fin 14 → ℤ, faceSize cubL (d + 1) p = 0 ∨ faceSize cubL (d + 1) p = 4 ∨ faceSize cubL (d + 1) p = 6 := by
  have hF := cub_closedFan (fun _ => 1) (fun _ => one_pos)
  have hL := cub_labels
  obtain ⟨h1, h4⟩ := cub_degs
  have hinj : Injective (cpt ((d : ℤ) + 1) : Fin 14 → Fin 14 → ℤ) := fun v w h => by
    have := congrFun h v
    simp only [cpt, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    omega
  have hcl : ∀ p : Fin 14 → ℤ, faceSize cubL (d + 1) p = 0 ∨ faceSize cubL (d + 1) p = 4 ∨
      faceSize cubL (d + 1) p = 6 := by
    intro p
    by_cases hc : ∃ v, p = cpt ((d : ℤ) + 1) v
    · obtain ⟨v, rfl⟩ := hc
      rw [faceSize_corner hF hL]
      rcases h1 v with h | h <;> omega
    · push_neg at hc
      rcases faceSize_other hF hL d p hc with h | h <;> omega
  have key : {p : Fin 14 → ℤ | faceSize cubL (d + 1) p = 4} =
      ↑((univ.filter fun v : Fin 14 => labDeg cubL v = 4).image (cpt ((d : ℤ) + 1))) := by
    ext p
    simp only [Set.mem_setOf_eq, coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · intro hp
      by_cases hc : ∃ v, p = cpt ((d : ℤ) + 1) v
      · obtain ⟨v, rfl⟩ := hc
        rw [faceSize_corner hF hL] at hp
        exact ⟨v, hp, rfl⟩
      · push_neg at hc
        rcases faceSize_other hF hL d p hc with h | h <;> omega
    · rintro ⟨v, hv, rfl⟩
      rw [faceSize_corner hF hL]; exact hv
  have c4 : {p : Fin 14 → ℤ | faceSize cubL (d + 1) p = 4}.ncard = 6 := by
    rw [key, Set.ncard_coe_finset, card_image_of_injective _ hinj, h4]
  refine ⟨c4, ?_, hcl⟩
  have hG : (gcVerts cubL (d + 1)).card = 24 * (d + 1) ^ 2 := by
    unfold gcVerts
    rw [Nat.add_sub_cancel, card_image_of_injOn, card_skinMembers]
    intro P hP Q hQ h
    exact smallTri_inj hF hL (mem_skinMembers.mp (mem_coe.mp hP)) (mem_skinMembers.mp (mem_coe.mp hQ)) h
  have h3 : ∀ S ∈ gcVerts cubL (d + 1), S.card = 3 := by
    intro S hS
    unfold gcVerts at hS
    obtain ⟨P, -, rfl⟩ := mem_image.mp hS
    unfold smallTri
    rw [card_image_of_injective _ (fun i j h => by
      by_contra hne
      exact tcorner_ne P.2 hne (lpt_inj (hL.inj P.1) h))]
    simp
  have hmem : ∀ p : Fin 14 → ℤ, p ∈ (gcVerts cubL (d + 1)).biUnion id ↔ faceSize cubL (d + 1) p ≠ 0 :=
    fun p => mem_biUnion_iff_card _ p
  have hsum : ∑ p ∈ (gcVerts cubL (d + 1)).biUnion id, faceSize cubL (d + 1) p = 3 * (24 * (d + 1) ^ 2) := by
    have := sum_card_filter_mem (gcVerts cubL (d + 1))
    rw [sum_congr rfl h3, sum_const, hG, smul_eq_mul, mul_comm] at this
    exact this
  have hsplit := sum_filter_add_sum_filter_not ((gcVerts cubL (d + 1)).biUnion id)
    (fun p => faceSize cubL (d + 1) p = 4) (fun p => faceSize cubL (d + 1) p)
  have a4 : ∀ p ∈ ((gcVerts cubL (d + 1)).biUnion id).filter (fun p => faceSize cubL (d + 1) p = 4),
      faceSize cubL (d + 1) p = 4 := fun p hp => (mem_filter.mp hp).2
  have a6 : ∀ p ∈ ((gcVerts cubL (d + 1)).biUnion id).filter (fun p => ¬ faceSize cubL (d + 1) p = 4),
      faceSize cubL (d + 1) p = 6 := fun p hp => by
    have h0 := (hmem p).mp (mem_filter.mp hp).1
    have hn := (mem_filter.mp hp).2
    rcases hcl p with h | h | h
    · exact absurd h h0
    · exact absurd h hn
    · exact h
  rw [sum_congr rfl a4, sum_congr rfl a6, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hsum] at hsplit
  have e4 : {p : Fin 14 → ℤ | faceSize cubL (d + 1) p = 4} =
      ↑(((gcVerts cubL (d + 1)).biUnion id).filter (fun p => faceSize cubL (d + 1) p = 4)) := by
    ext p
    simp only [Set.mem_setOf_eq, mem_coe, mem_filter]
    exact ⟨fun h => ⟨(hmem p).mpr (by omega), h⟩, fun h => h.2⟩
  have e6 : {p : Fin 14 → ℤ | faceSize cubL (d + 1) p = 6} =
      ↑(((gcVerts cubL (d + 1)).biUnion id).filter (fun p => ¬ faceSize cubL (d + 1) p = 4)) := by
    ext p
    simp only [Set.mem_setOf_eq, mem_coe, mem_filter]
    exact ⟨fun h => ⟨(hmem p).mpr (by omega), by omega⟩, fun h => a6 p (mem_filter.mpr h)⟩
  rw [e4, Set.ncard_coe_finset] at c4
  rw [e6, Set.ncard_coe_finset]
  rw [c4] at hsplit
  generalize (d + 1) ^ 2 = q at hsplit ⊢
  omega

/-- **Skins 1 and 2 of the cube build have 44 and 104 hexagons.** -/
theorem cub_hexagons : {p : Fin 14 → ℤ | faceSize cubL (1 + 1) p = 6}.ncard = 44 ∧
    {p : Fin 14 → ℤ | faceSize cubL (2 + 1) p = 6}.ncard = 104 :=
  ⟨by have := (cub_faces 1).2.1; simpa using this, by have := (cub_faces 2).2.1; simpa using this⟩

end DictoHeptahedraProof
