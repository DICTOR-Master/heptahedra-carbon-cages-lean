module

public import Mathlib
public import DictoHeptahedra.DehnCut

@[expose] public section

/-!
# Proposition 4 of #126 for the centre tetrahedra of the tetrahedron and of the octahedron

Library theorems, not compared. The Dehn invariant `dehnSet` is not zero for

* the centre tetrahedron of the regular tetrahedron (centre `0`, a face `(1,1,-1), (1,-1,1), (-1,1,1)`):
  `dehn_centreT_ne_zero`. The regular tetrahedron `tetraSet` is cut from its centre into four such tetrahedra (`pyr k`:
  the points of `tetraSet` where the form of face `k` is largest), each the image of the first under a half turn
  about a coordinate axis; so `D(tetraSet) = 4 D(pyr 0)`, and `D(tetraSet) ≠ 0` (the Dehn Canon).
* the centre tetrahedron of the octahedron (centre `0`, a face `(1,0,0), (0,1,0), (0,0,1)`): `dehn_centreO_ne_zero`.
  The cube `[-1, 1]³` is `tetraSet` and four corners (`corner k`: the points of the cube beyond face `k` of
  `tetraSet`), each the image of the first under a half turn; the first is the point reflection of twice the centre
  tetrahedron; so `0 = D(cube) = D(tetraSet) + 8 D(centre tetrahedron)`.

Hence Proposition 4 for both (`centreT_cut_zero_iff`, `centreO_cut_zero_iff`): the cut piece has Dehn invariant zero
exactly when the cuts sum to one.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open scoped RealInnerProductSpace Pointwise
open Set Module DehnCanon.Library

namespace DehnCentre

/-- Which coordinates the half turn `k` negates. -/
def sg : Fin 4 → Fin 3 → Bool :=
  ![![false, false, false], ![true, true, false], ![true, false, true], ![false, true, true]]

/-- How the half turn `k` permutes the four faces. -/
def sw : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

lemma fin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
lemma fin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
lemma sw_zero : ∀ k, sw k 0 = k := by decide
lemma sw_sw : ∀ k l, sw k (sw k l) = l := by decide

/-- The identity and the half turns about the three coordinate axes. -/
noncomputable def flip (k : Fin 4) : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if sg k i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma flip_apply (k : Fin 4) (x : R3) (i : Fin 3) : flip k x i = if sg k i then -x i else x i := by
  rw [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  show (if sg k i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x i) = _
  split_ifs <;> simp

lemma flip_flip (k : Fin 4) (x : R3) : flip k (flip k x) = x := by
  ext i
  rw [flip_apply, flip_apply]
  split_ifs <;> simp

lemma image_flip (k : Fin 4) (S : Set R3) : flip k '' S = flip k ⁻¹' S :=
  congrFun (Set.image_eq_preimage_of_inverse (flip_flip k) (flip_flip k)) S

lemma tetN_coord (x : R3) : ⟪tetN 0, x⟫ = x 0 + x 1 + x 2 ∧ ⟪tetN 1, x⟫ = -x 0 - x 1 + x 2 ∧
    ⟪tetN 2, x⟫ = -x 0 + x 1 - x 2 ∧ ⟪tetN 3, x⟫ = x 0 - x 1 - x 2 := by
  have h0 : ⟪tetN 0, x⟫ = ⟪(!₂[1, 1, 1] : R3), x⟫ := rfl
  have h1 : ⟪tetN 1, x⟫ = ⟪(!₂[-1, -1, 1] : R3), x⟫ := rfl
  have h2 : ⟪tetN 2, x⟫ = ⟪(!₂[-1, 1, -1] : R3), x⟫ := rfl
  have h3 : ⟪tetN 3, x⟫ = ⟪(!₂[1, -1, -1] : R3), x⟫ := rfl
  rw [h0, h1, h2, h3, inner3, inner3, inner3, inner3]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma flip_inner (k l : Fin 4) (x : R3) : ⟪tetN l, flip k x⟫ = ⟪tetN (sw k l), x⟫ := by
  obtain ⟨a0, a1, a2, a3⟩ := tetN_coord x
  obtain ⟨b0, b1, b2, b3⟩ := tetN_coord (flip k x)
  rcases fin4 k with rfl | rfl | rfl | rfl <;> rcases fin4 l with rfl | rfl | rfl | rfl <;>
    simp [sw, sg, flip_apply, a0, a1, a2, a3, b0, b1, b2, b3] <;> ring

/-- Separation by a linear form: no common interior point. -/
lemma disj_form {A B : Set R3} (c : R3) (r : ℝ) (hc : 0 < ⟪c, c⟫) (hA : ∀ x ∈ A, ⟪c, x⟫ ≤ r)
    (hB : ∀ x ∈ B, r ≤ ⟪c, x⟫) : Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  obtain ⟨ε, hε, hy⟩ := step_of_interior hxA c
  have h1 := hA _ hy
  have h2 := hB _ (interior_subset hxB)
  rw [inner_add_right, inner_smul_right] at h1
  nlinarith [mul_pos hε hc]

lemma tetN_sub_pos {k l : Fin 4} (hkl : k ≠ l) : 0 < ⟪tetN l - tetN k, tetN l - tetN k⟫ := by
  simp only [inner_sub_left, inner_sub_right, tetN_inner, if_true, if_neg hkl, if_neg (Ne.symm hkl)]
  norm_num

/-! ### The regular tetrahedron cut from its centre -/

/-- The part of the regular tetrahedron over face `k`, seen from the centre. -/
def pyr (k : Fin 4) : Set R3 := {x | ⟪tetN k, x⟫ ≤ 1 ∧ ∀ l, ⟪tetN l, x⟫ ≤ ⟪tetN k, x⟫}

lemma pyr_sub (k : Fin 4) : pyr k ⊆ tetraSet := fun _ hx l => (hx.2 l).trans hx.1

lemma pyr_poly (k : Fin 4) : IsPoly (pyr k) := by
  refine ⟨isPoly_tetra.1.subset (pyr_sub k), Option (Fin 4), inferInstance,
    fun o => o.elim (tetN k) fun l => tetN l - tetN k, fun o => o.elim 1 fun _ => 0, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩ (_ | l)
    · exact h1
    · show ⟪tetN l - tetN k, x⟫ ≤ 0
      rw [inner_sub_left]; linarith [h2 l]
  · intro h
    refine ⟨h none, fun l => ?_⟩
    have : ⟪tetN l - tetN k, x⟫ ≤ 0 := h (some l)
    rw [inner_sub_left] at this; linarith

lemma pyr_union : (⋃ k, pyr k) = tetraSet := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩; exact pyr_sub k hk
  · intro hx
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun l => ⟪tetN l, x⟫) ⟨0, Finset.mem_univ _⟩
    exact ⟨k, hx k, fun l => hk l (Finset.mem_univ l)⟩

lemma pyr_disj : Pairwise fun k l : Fin 4 => Disjoint (interior (pyr k)) (interior (pyr l)) := by
  intro k l hkl
  refine disj_form (tetN l - tetN k) 0 (tetN_sub_pos hkl) (fun x hx => ?_) (fun x hx => ?_)
  · rw [inner_sub_left]; linarith [hx.2 l]
  · rw [inner_sub_left]; linarith [hx.2 k]

lemma pyr_image (k : Fin 4) : flip k '' pyr 0 = pyr k := by
  rw [image_flip]
  ext x
  show (⟪tetN 0, flip k x⟫ ≤ 1 ∧ ∀ l, ⟪tetN l, flip k x⟫ ≤ ⟪tetN 0, flip k x⟫) ↔ _
  simp only [flip_inner, sw_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l => by have := h2 (sw k l); rwa [sw_sw] at this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l => h2 _⟩

lemma dehn_pyr (k : Fin 4) : dehnSet (pyr k) = dehnSet (pyr 0) := by
  rw [← pyr_image k]
  exact dehnSet_image (flip k).toAffineIsometryEquiv (pyr 0)

theorem dehn_pyr_ne_zero : dehnSet (pyr 0) ≠ 0 := by
  have h := dehnSet_dissection isPoly_tetra pyr_poly pyr_union pyr_disj
  simp only [dehn_pyr, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  intro h0
  rw [h0, smul_zero] at h
  exact dehnSet_tetra_ne_zero h

theorem pyr_eq : tetra (0 : R3) !₂[1, 1, -1] !₂[1, -1, 1] !₂[-1, 1, 1] = pyr 0 := by
  ext x
  obtain ⟨a0, a1, a2, a3⟩ := tetN_coord x
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, hs, rfl⟩
    have e0 : (0 + a • ((!₂[1, 1, -1] : R3) - 0) + b • ((!₂[1, -1, 1] : R3) - 0) + d • ((!₂[-1, 1, 1] : R3) - 0)) 0 =
        a + b - d := by simp <;> ring
    have e1 : (0 + a • ((!₂[1, 1, -1] : R3) - 0) + b • ((!₂[1, -1, 1] : R3) - 0) + d • ((!₂[-1, 1, 1] : R3) - 0)) 1 =
        a - b + d := by simp <;> ring
    have e2 : (0 + a • ((!₂[1, 1, -1] : R3) - 0) + b • ((!₂[1, -1, 1] : R3) - 0) + d • ((!₂[-1, 1, 1] : R3) - 0)) 2 =
        -a + b + d := by simp <;> ring
    rw [e0, e1, e2] at a0 a1 a2 a3
    refine ⟨by linarith [a0], fun l => ?_⟩
    rcases fin4 l with rfl | rfl | rfl | rfl
    · exact le_refl _
    · linarith [a0, a1]
    · linarith [a0, a2]
    · linarith [a0, a3]
  · rintro ⟨h1, h2⟩
    have b1 := h2 1
    have b2 := h2 2
    have b3 := h2 3
    rw [a0] at h1 b1 b2 b3
    rw [a1] at b1
    rw [a2] at b2
    rw [a3] at b3
    refine ⟨(x 0 + x 1) / 2, (x 0 + x 2) / 2, (x 1 + x 2) / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext i
    fin_cases i <;> simp <;> ring

/-! ### The cube cut into the regular tetrahedron and four corners -/

lemma cube_iff (x : R3) : x ∈ cubeSet 1 ↔ ∀ i, |x i| ≤ 1 := by
  constructor
  · intro hx i
    have h1 := hx (i, true)
    have h2 := hx (i, false)
    rw [inner_cubeN] at h1 h2
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h p
    rw [inner_cubeN]
    have := abs_le.1 (h p.1)
    split_ifs <;> linarith [this.1, this.2]

/-- The corner of the cube beyond face `k` of the regular tetrahedron. -/
def corner (k : Fin 4) : Set R3 := {x | x ∈ cubeSet 1 ∧ 1 ≤ ⟪tetN k, x⟫}

lemma corner_poly (k : Fin 4) : IsPoly (corner k) := by
  refine ⟨(isPoly_cube 1).1.subset fun _ hx => hx.1, Option (Fin 3 × Bool), inferInstance,
    fun o => o.elim (-tetN k) cubeN, fun o => o.elim (-1) fun _ => 1, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩ (_ | p)
    · show ⟪-tetN k, x⟫ ≤ -1
      rw [inner_neg_left]; linarith
    · exact h1 p
  · intro h
    refine ⟨fun p => h (some p), ?_⟩
    have : ⟪-tetN k, x⟫ ≤ -1 := h none
    rw [inner_neg_left] at this; linarith

lemma tetra_sub_cube : tetraSet ⊆ cubeSet 1 := by
  intro x hx
  obtain ⟨a0, a1, a2, a3⟩ := tetN_coord x
  have h0 : ⟪tetN 0, x⟫ ≤ 1 := hx 0
  have h1 : ⟪tetN 1, x⟫ ≤ 1 := hx 1
  have h2 : ⟪tetN 2, x⟫ ≤ 1 := hx 2
  have h3 : ⟪tetN 3, x⟫ ≤ 1 := hx 3
  rw [cube_iff]
  intro i
  rcases fin3 i with rfl | rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩

lemma cube_pair {x : R3} (hx : x ∈ cubeSet 1) {k l : Fin 4} (hkl : k ≠ l) : ⟪tetN k, x⟫ + ⟪tetN l, x⟫ ≤ 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := tetN_coord x
  rw [cube_iff] at hx
  have c0 := abs_le.1 (hx 0)
  have c1 := abs_le.1 (hx 1)
  have c2 := abs_le.1 (hx 2)
  rcases fin4 k with rfl | rfl | rfl | rfl <;> rcases fin4 l with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hkl | linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]

/-- The five parts of the cube. -/
def part (o : Option (Fin 4)) : Set R3 := o.elim tetraSet corner

lemma part_poly (o : Option (Fin 4)) : IsPoly (part o) := by
  cases o
  · exact isPoly_tetra
  · exact corner_poly _

lemma part_union : (⋃ o, part o) = cubeSet 1 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨_ | k, h⟩
    · exact tetra_sub_cube h
    · exact h.1
  · intro hx
    by_cases h : ∀ k, ⟪tetN k, x⟫ ≤ 1
    · exact ⟨none, h⟩
    · push Not at h
      obtain ⟨k, hk⟩ := h
      exact ⟨some k, hx, hk.le⟩

lemma tetN_pos (k : Fin 4) : 0 < ⟪tetN k, tetN k⟫ := by rw [tetN_inner, ite_eq_left rfl]; norm_num

lemma part_disj : Pairwise fun o o' : Option (Fin 4) => Disjoint (interior (part o)) (interior (part o')) := by
  have hTK : ∀ k, Disjoint (interior tetraSet) (interior (corner k)) := fun k =>
    disj_form (tetN k) 1 (tetN_pos k) (fun x hx => hx k) (fun x hx => hx.2)
  have hKK : ∀ k l, k ≠ l → Disjoint (interior (corner k)) (interior (corner l)) := fun k l hkl => by
    refine disj_form (tetN l - tetN k) 0 (tetN_sub_pos hkl) (fun x hx => ?_) (fun x hx => ?_)
    · rw [inner_sub_left]; linarith [cube_pair hx.1 hkl, hx.2]
    · rw [inner_sub_left]; linarith [cube_pair hx.1 hkl, hx.2]
  rintro (_ | k) (_ | l) hne
  · exact absurd rfl hne
  · exact hTK l
  · exact (hTK k).symm
  · exact hKK k l (fun h => hne (by rw [h]))

lemma flip_cube (k : Fin 4) (x : R3) : flip k x ∈ cubeSet 1 ↔ x ∈ cubeSet 1 := by
  rw [cube_iff, cube_iff]
  refine forall_congr' fun i => ?_
  rw [flip_apply]
  split_ifs
  · rw [abs_neg]
  · rfl

lemma corner_image (k : Fin 4) : flip k '' corner 0 = corner k := by
  rw [image_flip]
  ext x
  show (flip k x ∈ cubeSet 1 ∧ 1 ≤ ⟪tetN 0, flip k x⟫) ↔ _
  rw [flip_cube, flip_inner, sw_zero]
  rfl

lemma dehn_corner (k : Fin 4) : dehnSet (corner k) = dehnSet (corner 0) := by
  rw [← corner_image k]
  exact dehnSet_image (flip k).toAffineIsometryEquiv (corner 0)

theorem dehn_corner_ne_zero : dehnSet (corner 0) ≠ 0 := by
  have h := dehnSet_dissection (isPoly_cube 1) part_poly part_union part_disj
  rw [Fintype.sum_option, dehnSet_cube 1 one_pos] at h
  simp only [part, Option.elim, dehn_corner, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  intro h0
  rw [h0, smul_zero, add_zero] at h
  exact dehnSet_tetra_ne_zero h.symm

/-- The centre tetrahedron of the octahedron `|x₀| + |x₁| + |x₂| ≤ 1`, in coordinates. -/
lemma centreO_iff (x : R3) : x ∈ tetra (0 : R3) !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] ↔
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 := by
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, hs, rfl⟩
    have e0 : (0 + a • ((!₂[1, 0, 0] : R3) - 0) + b • ((!₂[0, 1, 0] : R3) - 0) + d • ((!₂[0, 0, 1] : R3) - 0)) 0 = a := by
      simp
    have e1 : (0 + a • ((!₂[1, 0, 0] : R3) - 0) + b • ((!₂[0, 1, 0] : R3) - 0) + d • ((!₂[0, 0, 1] : R3) - 0)) 1 = b := by
      simp
    have e2 : (0 + a • ((!₂[1, 0, 0] : R3) - 0) + b • ((!₂[0, 1, 0] : R3) - 0) + d • ((!₂[0, 0, 1] : R3) - 0)) 2 = d := by
      simp
    rw [e0, e1, e2]
    exact ⟨ha, hb, hd, hs⟩
  · rintro ⟨h0, h1, h2, hs⟩
    refine ⟨x 0, x 1, x 2, h0, h1, h2, hs, ?_⟩
    ext i
    fin_cases i <;> simp

/-- The corner of the cube at `(1, 1, 1)` is the point reflection in `(1/2, 1/2, 1/2)` of twice the centre
tetrahedron of the octahedron. -/
lemma corner_eq : corner 0 = AffineIsometryEquiv.pointReflection ℝ (!₂[1 / 2, 1 / 2, 1 / 2] : R3) ''
    ((2 : ℝ) • tetra (0 : R3) !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1]) := by
  have hp : ∀ (z : R3) (i : Fin 3),
      (AffineIsometryEquiv.pointReflection ℝ (!₂[1 / 2, 1 / 2, 1 / 2] : R3) z) i = 1 - z i := by
    intro z i
    rw [AffineIsometryEquiv.pointReflection_apply]
    rcases fin3 i with rfl | rfl | rfl <;> simp <;> ring
  ext x
  obtain ⟨a0, -, -, -⟩ := tetN_coord x
  constructor
  · rintro ⟨hc, hk⟩
    rw [cube_iff] at hc
    rw [a0] at hk
    have c0 := abs_le.1 (hc 0)
    have c1 := abs_le.1 (hc 1)
    have c2 := abs_le.1 (hc 2)
    refine ⟨(2 : ℝ) • (!₂[(1 - x 0) / 2, (1 - x 1) / 2, (1 - x 2) / 2] : R3), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [centreO_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨by linarith [c0.2], by linarith [c1.2], by linarith [c2.2], by linarith⟩
    · ext i
      rw [hp]
      rcases fin3 i with rfl | rfl | rfl <;> simp <;> ring
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    rw [centreO_iff] at hy
    obtain ⟨h0, h1, h2, hs⟩ := hy
    obtain ⟨b0, -, -, -⟩ := tetN_coord (AffineIsometryEquiv.pointReflection ℝ (!₂[1 / 2, 1 / 2, 1 / 2] : R3) ((2 : ℝ) • y))
    refine ⟨?_, ?_⟩
    · rw [cube_iff]
      intro i
      rw [hp]
      have : ((2 : ℝ) • y) i = 2 * y i := by simp
      rw [this]
      rcases fin3 i with rfl | rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [b0, hp, hp, hp]
      have e : ∀ i, ((2 : ℝ) • y) i = 2 * y i := fun i => by simp
      rw [e, e, e]
      linarith

theorem dehn_centreO : dehnSet (corner 0) = (2 : ℝ) • dehnSet (tetra (0 : R3) !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1]) := by
  rw [corner_eq, dehnSet_image, dehnSet_smul_set (by norm_num)]

end DehnCentre

open DehnCentre

/-- **The centre tetrahedron of the regular tetrahedron has Dehn invariant not zero.** -/
theorem dehn_centreT_ne_zero : dehnSet (tetra (0 : R3) !₂[1, 1, -1] !₂[1, -1, 1] !₂[-1, 1, 1]) ≠ 0 := by
  rw [pyr_eq]; exact dehn_pyr_ne_zero

/-- **The centre tetrahedron of the octahedron has Dehn invariant not zero.** -/
theorem dehn_centreO_ne_zero : dehnSet (tetra (0 : R3) !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1]) ≠ 0 := by
  intro h0
  have h := dehn_centreO
  rw [h0, smul_zero] at h
  exact dehn_corner_ne_zero h

lemma indep3 {u v w : R3} (h : ∀ a b d : ℝ, a • u + b • v + d • w = 0 → a = 0 ∧ b = 0 ∧ d = 0) :
    LinearIndependent ℝ ![u - 0, v - 0, w - 0] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at hg
  obtain ⟨h0, h1, h2⟩ := h _ _ _ hg
  intro i
  fin_cases i
  exacts [h0, h1, h2]

/-- **Proposition 4 for the centre tetrahedron of the regular tetrahedron.** -/
theorem centreT_cut_zero_iff {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (h₁₂ : c₁ + c₂ ≤ 1)
    (h₁₃ : c₁ + c₃ ≤ 1) (h₂₃ : c₂ + c₃ ≤ 1) :
    dehnSet (cutTetC (0 : R3) !₂[1, 1, -1] !₂[1, -1, 1] !₂[-1, 1, 1] c₁ c₂ c₃) = 0 ↔ c₁ + c₂ + c₃ = 1 := by
  refine dehn_cut_zero_iff _ _ _ _ (indep3 fun a b d h => ?_) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ dehn_centreT_ne_zero
  have e0 := congrArg (fun v : R3 => v 0) h
  have e1 := congrArg (fun v : R3 => v 1) h
  have e2 := congrArg (fun v : R3 => v 2) h
  simp at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Proposition 4 for the centre tetrahedron of the octahedron.** -/
theorem centreO_cut_zero_iff {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (h₁₂ : c₁ + c₂ ≤ 1)
    (h₁₃ : c₁ + c₃ ≤ 1) (h₂₃ : c₂ + c₃ ≤ 1) :
    dehnSet (cutTetC (0 : R3) !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] c₁ c₂ c₃) = 0 ↔ c₁ + c₂ + c₃ = 1 := by
  refine dehn_cut_zero_iff _ _ _ _ (indep3 fun a b d h => ?_) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ dehn_centreO_ne_zero
  have e0 := congrArg (fun v : R3 => v 0) h
  have e1 := congrArg (fun v : R3 => v 1) h
  have e2 := congrArg (fun v : R3 => v 2) h
  simp at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

end DictoHeptahedraProof
