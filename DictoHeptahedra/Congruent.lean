module

public import Mathlib
public import DictoHeptahedra.Mirror
public import DictoHeptahedra.Corollary

@[expose] public section

/-!
# The congruence clause of Corollary 2 of #126: the theorem

`corollary2_congruent`: for a tetrahedron `O, X₁, X₂, X₃` of Euclidean three-space, the point reflection of the piece is
directly congruent to the piece (a rotation, that is a linear isometry of determinant 1, followed by a translation)
exactly when the piece has a mirror plane.

If a rotation and translation `x ↦ g x + v` carries the piece to its point reflection, then `σ = (point reflection) ∘ (g, v)`
carries the piece onto itself, and its linear part `-g` has determinant `-1`. In cone coordinates `σ` is an affine map of
the half cube onto itself, so it fixes `O` and permutes the three steps (`Mirror.coord_sym`). A permutation of three
things has cube `1` or is a transposition; in the first case the cube of the linear part is the identity, against
determinant `-1`. So `-g` exchanges two steps `aᵢ, aⱼ` and fixes the third; being an isometry it is the reflection in the
plane through `O` normal to `aᵢ - aⱼ`. Conversely, a mirror followed by the point reflection is a half turn and a
translation.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function Module

/-- Directly congruent: a rotation (a linear isometry of determinant `1`) followed by a translation carries `A` onto `B`. -/
def DirectlyCongruent (A B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)),
    LinearMap.det (g.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 ∧
      (fun x => g x + v) '' A = B

/-- A mirror plane (through `p`, normal `n`): the reflection in it carries `A` onto itself. -/
def HasMirror (A : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ p n : EuclideanSpace ℝ (Fin 3), n ≠ 0 ∧ (fun x => x - (2 * inner ℝ (x - p) n / inner ℝ n n) • n) '' A = A

namespace Mirror

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The linear part of the cone coordinates. -/
def lin (a b c : E3) : (Fin 3 → ℝ) →ₗ[ℝ] E3 :=
  (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight a + (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight b +
    (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight c

lemma lin_apply (a b c : E3) (x : Fin 3 → ℝ) : lin a b c x = x 0 • a + x 1 • b + x 2 • c := by simp [lin]

lemma lin_single (a b c : E3) (i : Fin 3) : lin a b c (Pi.single i 1) = ![a, b, c] i := by
  fin_cases i <;> simp [lin_apply]

lemma single_smul_one (m : Fin 3) (x : ℝ) : (Pi.single m x : Fin 3 → ℝ) = x • Pi.single m 1 := by
  funext t
  by_cases h : t = m <;> simp [Pi.single_apply, h]

/-- The piece is the image of the half cube under the cone coordinates. -/
lemma cut_eq (O X₁ X₂ X₃ : E3) :
    cutTet O X₁ X₂ X₃ = (fun x => O + lin (stp O X₁) (stp O X₂) (stp O X₃) x) '' K := by
  ext x
  constructor
  · rintro ⟨l₁, l₂, l₃, h1, h2, h3, hs, g1, g2, g3, rfl⟩
    refine ⟨![3 / 2 * l₁, 3 / 2 * l₂, 3 / 2 * l₃], mk_mem (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith), ?_⟩
    show O + lin (stp O X₁) (stp O X₂) (stp O X₃) ![3 / 2 * l₁, 3 / 2 * l₂, 3 / 2 * l₃] = _
    rw [lin_apply]
    show O + ((3 / 2 * l₁) • stp O X₁ + (3 / 2 * l₂) • stp O X₂ + (3 / 2 * l₃) • stp O X₃) = _
    simp only [stp]
    module
  · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
    have y0 := hy 0
    have y1 := hy 1
    have y2 := hy 2
    refine ⟨2 / 3 * y 0, 2 / 3 * y 1, 2 / 3 * y 2, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_⟩
    simp only [lin_apply, stp]
    module

private lemma perm3 : ∀ π : Equiv.Perm (Fin 3), π * π * π = 1 ∨
    ∃ i j k : Fin 3, i ≠ j ∧ (∀ m, m = i ∨ m = j ∨ m = k) ∧ π i = j ∧ π j = i ∧ π k = k := by decide

theorem mirror_of_congruent (O X₁ X₂ X₃ : E3)
    (hind : ∀ l₁ l₂ l₃ : ℝ, l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O) = 0 → l₁ = 0 ∧ l₂ = 0 ∧ l₃ = 0)
    (h : DirectlyCongruent (cutTet O X₁ X₂ X₃)
      (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)) : HasMirror (cutTet O X₁ X₂ X₃) := by
  obtain ⟨g, v, hdet, hg⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, a = stp O X₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = stp O X₂ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = stp O X₃ := ⟨_, rfl⟩
  have hH := cut_eq O X₁ X₂ X₃
  rw [← ha, ← hb, ← hc] at hg hH
  have hinj : Injective (lin a b c) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [lin_apply, ha, hb, hc] at hx
    simp only [stp, smul_smul] at hx
    obtain ⟨h0, h1, h2⟩ := hind _ _ _ hx
    funext i
    fin_cases i <;> simp <;> linarith
  have hbij : Bijective (lin a b c) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin 3 → ℝ) ≃ₗ[ℝ] E3, ∀ x, Φ x = lin a b c x := ⟨LinearEquiv.ofBijective _ hbij, fun _ => rfl⟩
  have hsymm : ∀ z, lin a b c (Φ.symm z) = z := fun z => by rw [← hΦ]; exact Φ.apply_symm_apply z
  obtain ⟨ctr, hctr⟩ : ∃ ctr : E3, ∀ x, refl O a b c x = (2 : ℝ) • ctr - x := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS, hSdet⟩ : ∃ S : E3 →ₗ[ℝ] E3, (∀ x, S x = -g x) ∧ LinearMap.det S = -1 :=
    ⟨(-1 : ℝ) • (g.toLinearEquiv : E3 →ₗ[ℝ] E3), fun x => by simp, by
      rw [LinearMap.det_smul, hdet, finrank_euclideanSpace_fin]; norm_num⟩
  obtain ⟨u, hu⟩ : ∃ u : E3, u = (2 : ℝ) • ctr - v := ⟨_, rfl⟩
  have hσ : (fun x => S x + u) '' cutTet O X₁ X₂ X₃ = cutTet O X₁ X₂ X₃ := by
    have e : (fun x => S x + u) = refl O a b c ∘ (fun x => g x + v) := by
      funext x
      simp only [comp_apply, hctr, hS, hu]
      abel
    have e2 : refl O a b c ∘ refl O a b c = id := by
      funext x
      simp only [comp_apply, hctr, id]
      abel
    rw [e, Set.image_comp, hg, ← Set.image_comp, e2, Set.image_id]
  obtain ⟨M, hMx, hdetM⟩ : ∃ M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), (∀ x, M x = Φ.symm (S (Φ x))) ∧
      LinearMap.det M = -1 :=
    ⟨(Φ.symm : E3 →ₗ[ℝ] (Fin 3 → ℝ)) ∘ₗ S ∘ₗ (Φ.symm.symm : (Fin 3 → ℝ) →ₗ[ℝ] E3), fun x => rfl, by
      rw [LinearMap.det_conj]; exact hSdet⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = Φ.symm (S O + u - O) := ⟨_, rfl⟩
  have hK : (fun x => M x + w) '' K = K := by
    have hφ : Injective (fun x : Fin 3 → ℝ => O + lin a b c x) := fun x y h => hinj (add_left_cancel h)
    apply hφ.image_injective
    rw [← Set.image_comp]
    have e : (fun x : Fin 3 → ℝ => O + lin a b c x) ∘ (fun x => M x + w) =
        (fun x => S x + u) ∘ (fun x : Fin 3 → ℝ => O + lin a b c x) := by
      funext x
      simp only [comp_apply, hMx, hw, map_add, hsymm, hΦ]
      abel
    rw [e, Set.image_comp, ← hH, hσ]
  have hMinj : Injective M := fun x y h => by
    rw [hMx, hMx] at h
    have h1 := Φ.symm.injective h
    rw [hS, hS, neg_inj] at h1
    exact Φ.injective (g.injective h1)
  obtain ⟨hw0, π, hπ⟩ := coord_sym M hMinj w hK
  have hfix : S O + u = O := by
    rw [hw0] at hw
    exact sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff Φ.symm).mp hw.symm)
  have hSA : ∀ i, S (![a, b, c] i) = ![a, b, c] (π i) := by
    intro i
    have h1 := hπ i
    rw [hMx] at h1
    have h2 := congrArg Φ h1
    rw [LinearEquiv.apply_symm_apply, hΦ, hΦ, lin_single, lin_single] at h2
    exact h2
  rcases perm3 π with h3 | ⟨i, j, k, hij, hcov, hi, hj, hk⟩
  · exfalso
    have hMMM : M ∘ₗ M ∘ₗ M = LinearMap.id := by
      apply LinearMap.pi_ext
      intro m x
      rw [single_smul_one]
      simp only [LinearMap.comp_apply, map_smul, hπ, LinearMap.id_apply]
      have : π (π (π m)) = m := by
        have := congrArg (fun p : Equiv.Perm (Fin 3) => p m) h3
        simpa using this
      rw [this]
    have h4 := congrArg LinearMap.det hMMM
    rw [LinearMap.det_comp, LinearMap.det_comp, hdetM, LinearMap.det_id] at h4
    norm_num at h4
  · obtain ⟨A, hA⟩ : ∃ A : Fin 3 → E3, A = ![a, b, c] := ⟨_, rfl⟩
    rw [← hA] at hSA
    have Si : S (A i) = A j := by rw [hSA, hi]
    have Sj : S (A j) = A i := by rw [hSA, hj]
    have Sk : S (A k) = A k := by rw [hSA, hk]
    have hAne : A i ≠ A j := fun h => by
      rw [hA, ← lin_single, ← lin_single] at h
      have h1 := congrFun (hinj h) i
      simp [Pi.single_apply, hij] at h1
    obtain ⟨n, hn⟩ : ∃ n : E3, n = A i - A j := ⟨_, rfl⟩
    have hn0 : n ≠ 0 := by rw [hn]; exact sub_ne_zero.mpr hAne
    have iso : ∀ x y, inner ℝ (S x) (S y) = inner ℝ x y := fun x y => by
      rw [hS, hS, inner_neg_neg, LinearIsometryEquiv.inner_map_map]
    have hkn : inner ℝ n (A k) = 0 := by
      have h1 := iso n (A k)
      rw [hn, map_sub, Si, Sj, Sk, inner_sub_left, inner_sub_left] at h1
      rw [hn, inner_sub_left]
      linarith
    have hii : inner ℝ (A i) (A i) = inner ℝ (A j) (A j) := by
      have h1 := iso (A i) (A i)
      rw [Si] at h1
      exact h1.symm
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = inner ℝ n n := ⟨_, rfl⟩
    have hN0 : N ≠ 0 := by rw [hN]; exact inner_self_ne_zero.mpr hn0
    have hni : 2 * inner ℝ n (A i) = N := by
      rw [hN, hn, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (A i) (A j)]
      linarith
    have hnj : 2 * inner ℝ n (A j) = -N := by
      rw [hN, hn, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (A i) (A j)]
      linarith
    obtain ⟨Rl, hRl⟩ : ∃ Rl : E3 →ₗ[ℝ] E3, ∀ y, Rl y = y - (2 * inner ℝ n y / N) • n :=
      ⟨{ toFun := fun y => y - (2 * inner ℝ n y / N) • n
         map_add' := fun x y => by
           simp only [inner_add_right]
           module
         map_smul' := fun r x => by
           simp only [inner_smul_right, RingHom.id_apply]
           module }, fun y => rfl⟩
    have hcomp : S ∘ₗ (Φ : (Fin 3 → ℝ) →ₗ[ℝ] E3) = Rl ∘ₗ (Φ : (Fin 3 → ℝ) →ₗ[ℝ] E3) := by
      apply LinearMap.pi_ext
      intro m x
      rw [single_smul_one]
      simp only [LinearMap.comp_apply, map_smul, LinearEquiv.coe_coe, hΦ, lin_single]
      congr 1
      rw [hRl, ← hA]
      rcases hcov m with rfl | rfl | rfl
      · have e : 2 * inner ℝ n (A m) / N = 1 := by rw [hni]; exact div_self hN0
        rw [Si, e, one_smul, hn]; abel
      · have e : 2 * inner ℝ n (A m) / N = -1 := by rw [hnj, neg_div, div_self hN0]
        rw [Sj, e, neg_one_smul, hn]; abel
      · have e : 2 * inner ℝ n (A m) / N = 0 := by rw [hkn]; simp
        rw [Sk, e, zero_smul, sub_zero]
    have hSR : ∀ y : E3, S y = y - (2 * inner ℝ n y / N) • n := fun y => by
      obtain ⟨x, rfl⟩ := Φ.surjective y
      exact (LinearMap.congr_fun hcomp x).trans (hRl _)
    refine ⟨O, n, hn0, ?_⟩
    have hfun : (fun x : E3 => x - (2 * inner ℝ (x - O) n / inner ℝ n n) • n) = fun x => S x + u := by
      funext x
      have h1 : (S O + u) + (S x - S O) = S x + u := by abel
      rw [← h1, hfix, ← map_sub, hSR, ← hN, real_inner_comm]
      abel
    rw [hfun]
    exact hσ

/-- A mirror followed by a point reflection is a half turn and a translation. -/
theorem congruent_of_mirror (A : Set E3) (ctr : E3) (h : HasMirror A) :
    DirectlyCongruent A ((fun x => (2 : ℝ) • ctr - x) '' A) := by
  obtain ⟨p, n, hn, hA⟩ := h
  haveI : Fact (finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hdet : LinearMap.det ((ℝ ∙ n).reflection.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 := by
    have h1 := (ℝ ∙ n).det_reflection
    rw [Submodule.finrank_orthogonal_span_singleton (n := 2) hn] at h1
    rw [show ((-1 : ℝ)) ^ 2 = 1 by norm_num] at h1
    exact h1
  have hN : inner ℝ n n ≠ 0 := inner_self_ne_zero.mpr hn
  refine ⟨(ℝ ∙ n).reflection, (2 : ℝ) • ctr - (2 * inner ℝ p n / inner ℝ n n) • n, hdet, ?_⟩
  have e : (fun x => (ℝ ∙ n).reflection x + ((2 : ℝ) • ctr - (2 * inner ℝ p n / inner ℝ n n) • n)) =
      (fun x => (2 : ℝ) • ctr - x) ∘ fun x => x - (2 * inner ℝ (x - p) n / inner ℝ n n) • n := by
    funext x
    have hnn : ((‖n‖ : ℝ)) ^ 2 = inner ℝ n n := (real_inner_self_eq_norm_sq n).symm
    simp only [comp_apply, Submodule.reflection_singleton_apply, inner_sub_left, RCLike.ofReal_real_eq_id, id]
    rw [hnn, real_inner_comm x n]
    module
  rw [e, Set.image_comp, hA]

end Mirror

/-- **Corollary 2, the congruence clause.** For a tetrahedron `O, X₁, X₂, X₃` the point reflection of the piece is
directly congruent to the piece exactly when the piece has a mirror plane. -/
theorem corollary2_congruent (O X₁ X₂ X₃ : EuclideanSpace ℝ (Fin 3))
    (hind : ∀ l₁ l₂ l₃ : ℝ, l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O) = 0 → l₁ = 0 ∧ l₂ = 0 ∧ l₃ = 0) :
    DirectlyCongruent (cutTet O X₁ X₂ X₃) (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃) ↔
      HasMirror (cutTet O X₁ X₂ X₃) :=
  ⟨Mirror.mirror_of_congruent O X₁ X₂ X₃ hind, fun h => Mirror.congruent_of_mirror _ _ h⟩

end DictoHeptahedraProof
