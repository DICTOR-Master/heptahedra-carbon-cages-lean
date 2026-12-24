module

public import Mathlib
public import DictoHeptahedra.Fractal

@[expose] public section
/-!
# The dimension of the dust (Proposition 5 of #126)

The remainder `A = ⋂ n, fracR O X n` of the fractal dissection of a tetrahedron `O, X₀, X₁, X₂` has Hausdorff dimension 1
(`fractal_dimH`) and lies in the face `X₀ X₁ X₂` (`dust_subset_face`) and is totally disconnected
(`dust_totallyDisconnected`; together `fractal_dust`). Mathlib has no theorem on
self-similar sets, so both bounds are proved from the definition.

* Upper bound (`dust_dimH_le`, any `O`, `X`): `A` lies in the `3ⁿ` copies `h_w(T)` of the words of length `n`, each of
  diameter at most `3⁻ⁿ diam T`; so the 1-dimensional Hausdorff measure of `A` is at most `diam T`, which is finite.
* Lower bound (`dust_dimH_ge`, non-flat tetrahedron): take the linear form `φ` with `φ(Xᵢ − O) = i/2`. Then
  `φ(hᵢ(y)) − φ(O) = (φ(y) − φ(O)) / 3 + i/3`, so the copies of length `n` are mapped onto the whole interval
  `[φ(O), φ(O) + 1]` (digits in base 3); the copies are compact and decrease with `n`, so `φ` maps `A` onto that interval,
  and a Lipschitz map does not raise the dimension.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open MeasureTheory MeasureTheory.Measure Filter Topology Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma tetra_isCompact (v P₁ P₂ P₃ : E) : IsCompact (tetra v P₁ P₂ P₃) := by
  have hK : IsCompact {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1} := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ?_ ?_
    · have h1 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const (by fun_prop)
      have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1} := isClosed_le continuous_const (by fun_prop)
      have h3 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} := isClosed_le continuous_const (by fun_prop)
      have h4 : IsClosed {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 ≤ 1} := isClosed_le (by fun_prop) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hs⟩
      simp only at ha hb hc hs
      exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ⟨hc, by linarith⟩⟩
  have hc := hK.image (f := fun p : ℝ × ℝ × ℝ => v + p.1 • (P₁ - v) + p.2.1 • (P₂ - v) + p.2.2 • (P₃ - v))
    (by fun_prop)
  convert hc using 1
  ext x
  constructor
  · rintro ⟨a, b, c, ha, hb, hc', hs, rfl⟩
    exact ⟨(a, b, c), ⟨ha, hb, hc', hs⟩, rfl⟩
  · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc', hs⟩, rfl⟩
    exact ⟨a, b, c, ha, hb, hc', hs, rfl⟩

lemma third_sub (v x y : E) : third v x - third v y = (1 / 3 : ℝ) • (x - y) := by
  simp only [third]; module

lemma third_lipschitz (v : E) : LipschitzWith (3⁻¹ : ℝ≥0) (third v) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, third_sub, norm_smul]
    simp

lemma hw_lipschitz (X : Fin 3 → E) (w : List (Fin 3)) : LipschitzWith ((3⁻¹ : ℝ≥0) ^ w.length) (hw X w) := by
  induction w with
  | nil => simpa [hw] using (LipschitzWith.id : LipschitzWith 1 (id : E → E))
  | cons i w ih =>
    have h := (third_lipschitz (X i)).comp ih
    simpa [hw, pow_succ'] using h

lemma third_mem_tetra (O : E) (X : Fin 3 → E) (i : Fin 3) {y : E} (hy : y ∈ tetra O (X 0) (X 1) (X 2)) :
    third (X i) y ∈ tetra O (X 0) (X 1) (X 2) := by
  rw [fractal_step O X]; exact Or.inr (Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩)

lemma fracR_zero (O : E) (X : Fin 3 → E) : fracR O X 0 = tetra O (X 0) (X 1) (X 2) := by
  ext x
  constructor
  · rintro ⟨w, hw0, z, hz, rfl⟩
    rw [List.length_eq_zero_iff.mp hw0]; exact hz
  · intro hx; exact ⟨[], rfl, x, hx, rfl⟩

lemma fracR_anti (O : E) (X : Fin 3 → E) (n : ℕ) : fracR O X (n + 1) ⊆ fracR O X n := by
  induction n with
  | zero =>
    rw [fracR_succ, fracR_zero]
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact third_mem_tetra O X i hy
  | succ n ih =>
    have h2 := fracR_succ O X n
    rw [fracR_succ O X (n + 1)]
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    rw [h2]; exact Set.mem_iUnion.mpr ⟨i, y, ih hy, rfl⟩

lemma third_continuous (v : E) : Continuous (third v) := (third_lipschitz v).continuous

lemma fracR_isCompact (O : E) (X : Fin 3 → E) (n : ℕ) : IsCompact (fracR O X n) := by
  induction n with
  | zero => rw [fracR_zero]; exact tetra_isCompact _ _ _ _
  | succ n ih => rw [fracR_succ]; exact isCompact_iUnion fun i => ih.image (third_continuous (X i))

/-- **Proposition 5, the dimension, upper bound.** The remainder has Hausdorff dimension at most 1. -/
theorem dust_dimH_le (O : E) (X : Fin 3 → E) : dimH (⋂ n, fracR O X n) ≤ 1 := by
  borelize E
  set T := tetra O (X 0) (X 1) (X 2) with hT
  have hD : ediam T ≠ ⊤ := (tetra_isCompact _ _ _ _).isBounded.ediam_ne_top
  have hdiam : ∀ (n : ℕ) (w : List.Vector (Fin 3) n), ediam (hw X w.1 '' T) ≤ (3⁻¹ : ℝ≥0∞) ^ n * ediam T :=
    fun n w => by
      have h := (hw_lipschitz X w.1).ediam_image_le T
      rw [w.2, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat] at h
      exact h
  have hmeas : μH[1] (⋂ n, fracR O X n) ≤ ediam T := by
    refine (hausdorffMeasure_le_liminf_sum (l := atTop) 1 _ (fun n : ℕ => (3⁻¹ : ℝ≥0∞) ^ n * ediam T) ?_
      (fun n (w : List.Vector (Fin 3) n) => hw X w.1 '' T) (Eventually.of_forall hdiam)
      (Eventually.of_forall fun n => ?_)).trans ?_
    · have h := ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3⁻¹ : ℝ≥0∞)) (by
          rw [ENNReal.inv_lt_one]; norm_num)) (Or.inr hD)
      simpa using h
    · intro x hx
      obtain ⟨w, hwl, hxw⟩ := Set.mem_iInter.mp hx n
      exact Set.mem_iUnion.mpr ⟨⟨w, hwl⟩, hxw⟩
    · have hle : ∀ n : ℕ, ∑ w : List.Vector (Fin 3) n, ediam (hw X w.1 '' T) ^ (1 : ℝ) ≤ ediam T := fun n => by
        calc ∑ w : List.Vector (Fin 3) n, ediam (hw X w.1 '' T) ^ (1 : ℝ)
            ≤ ∑ _w : List.Vector (Fin 3) n, (3⁻¹ : ℝ≥0∞) ^ n * ediam T :=
              Finset.sum_le_sum fun w _ => by rw [ENNReal.rpow_one]; exact hdiam n w
          _ = ediam T := by
              rw [Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                Nat.cast_pow, ← mul_pow]
              have h3 : ((3 : ℕ) : ℝ≥0∞) * 3⁻¹ = 1 := by
                rw [Nat.cast_ofNat]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
              rw [h3, one_pow, one_mul]
      exact (liminf_le_liminf (Eventually.of_forall hle)).trans_eq (liminf_const _)
  have h := dimH_le_of_hausdorffMeasure_ne_top (d := 1) (s := ⋂ n, fracR O X n)
    (by simpa using (hmeas.trans_lt hD.lt_top).ne)
  simpa using h

/-- A linear form with given values on the three edges from `O`. -/
lemma exists_edge_form [FiniteDimensional ℝ E] (O : E) (X : Fin 3 → E) (hind : LinearIndependent ℝ fun i => X i - O)
    (g : Fin 3 → ℝ) : ∃ φ : E →ₗ[ℝ] ℝ, ∀ i : Fin 3, φ (X i - O) = g i := by
  let b := Module.Basis.span hind
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.constr ℝ g)
  refine ⟨φ, fun i => ?_⟩
  have h1 : (b i : E) = X i - O := congrArg Subtype.val (Module.Basis.span_apply hind i)
  have h2 := congrArg (fun g => g (b i)) hφ
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis] at h2
  rw [← h1]; exact h2

/-- The copies of every length are mapped onto the whole interval. -/
lemma fracR_form_onto (O : E) (X : Fin 3 → E) (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ i : Fin 3, φ (X i - O) = ((i : ℕ) : ℝ) / 2)
    (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ x ∈ fracR O X n, φ x = φ O + t := by
  have hX : ∀ i : Fin 3, φ (X i) = φ O + ((i : ℕ) : ℝ) / 2 := fun i => by
    have := hφ i; rw [map_sub] at this; linarith
  have hthird : ∀ (i : Fin 3) (y : E), φ (third (X i) y) = φ O + ((i : ℕ) : ℝ) / 3 + (φ y - φ O) / 3 := fun i y => by
    simp only [third, map_add, map_smul, map_sub, smul_eq_mul, hX i]; ring
  induction n with
  | zero =>
    intro t h0 h1
    refine ⟨O + (1 - t) • (X 0 - O) + (0 : ℝ) • (X 1 - O) + t • (X 2 - O), ?_, ?_⟩
    · rw [fracR_zero]; exact ⟨1 - t, 0, t, by linarith, le_refl _, h0, by linarith, rfl⟩
    · simp only [map_add, map_smul, smul_eq_mul, hφ]; norm_num
  | succ n ih =>
    intro t h0 h1
    have key : ∀ (i : Fin 3) (s : ℝ), 0 ≤ s → s ≤ 1 → t = ((i : ℕ) : ℝ) / 3 + s / 3 →
        ∃ x ∈ fracR O X (n + 1), φ x = φ O + t := fun i s hs0 hs1 hts => by
      obtain ⟨y, hy, hys⟩ := ih s hs0 hs1
      refine ⟨third (X i) y, ?_, ?_⟩
      · rw [fracR_succ]; exact Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
      · rw [hthird, hys, hts]; ring
    by_cases h13 : t ≤ 1 / 3
    · exact key 0 (3 * t) (by linarith) (by linarith) (by norm_num)
    · by_cases h23 : t ≤ 2 / 3
      · exact key 1 (3 * t - 1) (by linarith) (by linarith) (by norm_num; ring)
      · exact key 2 (3 * t - 2) (by linarith) (by linarith) (by norm_num; ring)

/-- **Proposition 5, the dimension, lower bound.** For a non-flat tetrahedron the remainder has Hausdorff dimension at
least 1. -/
theorem dust_dimH_ge [FiniteDimensional ℝ E] (O : E) (X : Fin 3 → E) (hind : LinearIndependent ℝ fun i => X i - O) :
    1 ≤ dimH (⋂ n, fracR O X n) := by
  obtain ⟨φ, hφ⟩ := exists_edge_form O X hind fun i => ((i : ℕ) : ℝ) / 2
  set φc : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ with hφc
  have honto : Set.Icc (φ O) (φ O + 1) ⊆ φc '' ⋂ n, fracR O X n := by
    intro c hc
    have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => fracR O X n ∩ φc ⁻¹' {c})
      (fun n => Set.inter_subset_inter_left _ (fracR_anti O X n))
      (fun n => by
        obtain ⟨x, hx, hxc⟩ := fracR_form_onto O X φ hφ n (c - φ O) (by linarith [hc.1]) (by linarith [hc.2])
        exact ⟨x, hx, by simp [hφc, hxc]⟩)
      ((fracR_isCompact O X 0).inter_right (isClosed_singleton.preimage φc.continuous))
      (fun n => (fracR_isCompact O X n).isClosed.inter (isClosed_singleton.preimage φc.continuous))
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hx n).1, ?_⟩
    exact (Set.mem_iInter.mp hx 0).2
  have hI : dimH (Set.Icc (φ O) (φ O + 1)) = 1 := by
    have h := Real.dimH_of_mem_nhds (x := φ O + 1 / 2) (s := Set.Icc (φ O) (φ O + 1))
      (Icc_mem_nhds (by linarith) (by linarith))
    simpa using h
  calc (1 : ℝ≥0∞) = dimH (Set.Icc (φ O) (φ O + 1)) := hI.symm
    _ ≤ dimH (φc '' ⋂ n, fracR O X n) := dimH_mono honto
    _ ≤ dimH (⋂ n, fracR O X n) := φc.lipschitzWith.dimH_image_le _

/-- **Proposition 5, the dimension of the dust.** The remainder of the fractal dissection of a non-flat tetrahedron has
Hausdorff dimension 1. -/
theorem fractal_dimH [FiniteDimensional ℝ E] (O : E) (X : Fin 3 → E) (hind : LinearIndependent ℝ fun i => X i - O) :
    dimH (⋂ n, fracR O X n) = 1 :=
  le_antisymm (dust_dimH_le O X) (dust_dimH_ge O X hind)

/-- **Proposition 5, the dust lies in the far face.** Every point of the remainder of a non-flat tetrahedron is a point
of the triangle `X₀ X₁ X₂`. -/
theorem dust_subset_face [FiniteDimensional ℝ E] (O : E) (X : Fin 3 → E)
    (hind : LinearIndependent ℝ fun i => X i - O) : (⋂ n, fracR O X n) ⊆
      {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • X 0 + b • X 1 + c • X 2} := by
  obtain ⟨ψ, hψ⟩ := exists_edge_form O X hind fun _ => 1
  have hco : ∀ a b c : ℝ, ψ (O + a • (X 0 - O) + b • (X 1 - O) + c • (X 2 - O) - O) = a + b + c := fun a b c => by
    rw [show O + a • (X 0 - O) + b • (X 1 - O) + c • (X 2 - O) - O =
      a • (X 0 - O) + b • (X 1 - O) + c • (X 2 - O) by abel]
    simp only [map_add, map_smul, smul_eq_mul, hψ, mul_one]
  have hlow : ∀ n : ℕ, ∀ x ∈ fracR O X n, 1 - (1 / 3 : ℝ) ^ n ≤ ψ (x - O) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [fracR_zero] at hx
      obtain ⟨a, b, c, ha, hb, hc, -, rfl⟩ := hx
      rw [hco, pow_zero]; linarith
    | succ n ih =>
      intro x hx
      rw [fracR_succ] at hx
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      have h1 := ih y hy
      have h2 : ψ (third (X i) y - O) = 2 / 3 + ψ (y - O) / 3 := by
        rw [show third (X i) y - O = (2 / 3 : ℝ) • (X i - O) + (1 / 3 : ℝ) • (y - O) by simp only [third]; module]
        simp only [map_add, map_smul, smul_eq_mul, hψ]; ring
      rw [h2, pow_succ]; linarith
  intro x hx
  have hx0 := Set.mem_iInter.mp hx 0
  rw [fracR_zero] at hx0
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hx0
  have hge : 1 ≤ a + b + c := by
    have ht : Tendsto (fun n : ℕ => 1 - (1 / 3 : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_sub 1
    rw [sub_zero] at ht
    refine le_of_tendsto' ht fun n => ?_
    have h := hlow n _ (Set.mem_iInter.mp hx n)
    rw [hco] at h; exact h
  have h1 : 1 - a - b - c = 0 := by linarith
  refine ⟨a, b, c, ha, hb, hc, by linarith, ?_⟩
  calc O + a • (X 0 - O) + b • (X 1 - O) + c • (X 2 - O)
      = a • X 0 + b • X 1 + c • X 2 + (1 - a - b - c) • O := by module
    _ = a • X 0 + b • X 1 + c • X 2 := by rw [h1, zero_smul, add_zero]

lemma fracR_subset_tetra (O : E) (X : Fin 3 → E) (n : ℕ) : fracR O X n ⊆ tetra O (X 0) (X 1) (X 2) := by
  induction n with
  | zero => rw [fracR_zero]
  | succ n ih => exact (fracR_anti O X n).trans ih

/-- **Proposition 5, the dust is totally disconnected.** A connected subset of the remainder of a non-flat tetrahedron
has at most one point: the three copies of the tetrahedron are apart (the coordinate at `Xᵢ` is at least `2/3` on the
copy at `Xᵢ` and at most `1/3` on the other two), so a connected subset of the copies of length `n` lies in one of
them, and its coordinates vary by at most `3⁻ⁿ`. -/
theorem dust_totallyDisconnected [FiniteDimensional ℝ E] (O : E) (X : Fin 3 → E)
    (hind : LinearIndependent ℝ fun i => X i - O) : IsTotallyDisconnected (⋂ n, fracR O X n) := by
  choose ψ hψ using fun j : Fin 3 => exists_edge_form O X hind fun i => if i = j then (1 : ℝ) else 0
  have hcont : ∀ j, Continuous fun p : E => ψ j (p - O) := fun j =>
    (LinearMap.toContinuousLinearMap (ψ j)).continuous.comp (continuous_id.sub continuous_const)
  have hco : ∀ (j : Fin 3) (a b c : ℝ), ψ j (O + a • (X 0 - O) + b • (X 1 - O) + c • (X 2 - O) - O) =
      a * (if (0 : Fin 3) = j then 1 else 0) + b * (if (1 : Fin 3) = j then 1 else 0) +
        c * (if (2 : Fin 3) = j then 1 else 0) := fun j a b c => by
    rw [show O + a • (X 0 - O) + b • (X 1 - O) + c • (X 2 - O) - O =
      a • (X 0 - O) + b • (X 1 - O) + c • (X 2 - O) by abel]
    simp only [map_add, map_smul, smul_eq_mul, hψ]
  have hrange : ∀ j, ∀ x ∈ tetra O (X 0) (X 1) (X 2), 0 ≤ ψ j (x - O) ∧ ψ j (x - O) ≤ 1 := by
    rintro j x ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    rw [hco]
    fin_cases j <;> simp <;> constructor <;> linarith
  have hthird : ∀ (i j : Fin 3) (z : E), ψ j (third (X i) z - O) =
      2 / 3 * (if i = j then 1 else 0) + ψ j (z - O) / 3 := fun i j z => by
    rw [show third (X i) z - O = (2 / 3 : ℝ) • (X i - O) + (1 / 3 : ℝ) • (z - O) by simp only [third]; module]
    simp only [map_add, map_smul, smul_eq_mul, hψ]; ring
  have key : ∀ n : ℕ, ∀ t : Set E, t ⊆ fracR O X n → IsPreconnected t → ∀ x ∈ t, ∀ y ∈ t, ∀ j,
      |ψ j (x - O) - ψ j (y - O)| ≤ (1 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht _ x hx y hy j
      have h1 := hrange j x (fracR_subset_tetra O X 0 (ht hx))
      have h2 := hrange j y (fracR_subset_tetra O X 0 (ht hy))
      rw [pow_zero, abs_sub_le_iff]; constructor <;> linarith
    | succ n ih =>
      intro t ht hpc x hx y hy j
      have hx' := ht hx
      rw [fracR_succ] at hx'
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hx'
      have hall : ∀ y ∈ t, ∃ z' ∈ fracR O X n, y = third (X i) z' := by
        intro y hy
        have hy' := ht hy
        rw [fracR_succ] at hy'
        obtain ⟨k, z', hz', rfl⟩ := Set.mem_iUnion.mp hy'
        by_cases hki : k = i
        · subst hki; exact ⟨z', hz', rfl⟩
        · exfalso
          have hpi := hpc.image (fun p : E => ψ i (p - O)) (hcont i).continuousOn
          have hu : ψ i (third (X k) z' - O) ≤ 1 / 3 := by
            rw [hthird]; simp only [hki, ↓reduceIte]
            have := (hrange i z' (fracR_subset_tetra O X n hz')).2
            linarith
          have hv : 2 / 3 ≤ ψ i (third (X i) z - O) := by
            rw [hthird]; simp only [↓reduceIte]
            have := (hrange i z (fracR_subset_tetra O X n hz)).1
            linarith
          have hsub := hpi.Icc_subset ⟨_, hy, rfl⟩ ⟨_, hx, rfl⟩
          obtain ⟨p, hp, hp2⟩ := hsub (show (1 / 2 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
          have hp' := ht hp
          rw [fracR_succ] at hp'
          obtain ⟨m, q, hq, rfl⟩ := Set.mem_iUnion.mp hp'
          have hq' := hrange i q (fracR_subset_tetra O X n hq)
          simp only [hthird] at hp2
          by_cases hmi : m = i
          · subst hmi; simp only [↓reduceIte] at hp2; linarith [hq'.1]
          · simp only [hmi, ↓reduceIte] at hp2; linarith [hq'.2]
      let s : E → E := fun p => X i + (3 : ℝ) • (p - X i)
      have hs : ∀ z', s (third (X i) z') = z' := fun z' => by simp only [s, third]; module
      have hsc : Continuous s := by fun_prop
      have ht' : s '' t ⊆ fracR O X n := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z', hz', rfl⟩ := hall y hy
        rw [hs]; exact hz'
      obtain ⟨zy, hzy, rfl⟩ := hall y hy
      have h := ih (s '' t) ht' (hpc.image s hsc.continuousOn) z ⟨_, hx, hs z⟩ zy ⟨_, hy, hs zy⟩ j
      rw [hthird, hthird, pow_succ]
      rw [show 2 / 3 * (if i = j then (1 : ℝ) else 0) + ψ j (z - O) / 3 -
        (2 / 3 * (if i = j then (1 : ℝ) else 0) + ψ j (zy - O) / 3) = (ψ j (z - O) - ψ j (zy - O)) / 3 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
  intro t ht hpc x hx y hy
  have heq : ∀ j, ψ j (x - O) = ψ j (y - O) := by
    intro j
    by_contra hne
    have hpos : 0 < |ψ j (x - O) - ψ j (y - O)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 3 : ℝ) < 1)
    have := key n t (fun p hp => Set.mem_iInter.mp (ht hp) n) hpc x hx y hy j
    linarith
  have hxT := fracR_subset_tetra O X 0 (Set.mem_iInter.mp (ht hx) 0)
  have hyT := fracR_subset_tetra O X 0 (Set.mem_iInter.mp (ht hy) 0)
  obtain ⟨a, b, c, -, -, -, -, rfl⟩ := hxT
  obtain ⟨a', b', c', -, -, -, -, rfl⟩ := hyT
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  rw [hco, hco] at h0 h1 h2
  simp at h0 h1 h2
  rw [h0, h1, h2]

/-- **Proposition 5, the dust.** The remainder of the fractal dissection of a non-flat tetrahedron lies in the face
`X₀ X₁ X₂`, is totally disconnected, and has Hausdorff dimension 1. -/
theorem fractal_dust [FiniteDimensional ℝ E] (O : E) (X : Fin 3 → E) (hind : LinearIndependent ℝ fun i => X i - O) :
    (⋂ n, fracR O X n) ⊆ {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      x = a • X 0 + b • X 1 + c • X 2} ∧ IsTotallyDisconnected (⋂ n, fracR O X n) ∧
      dimH (⋂ n, fracR O X n) = 1 :=
  ⟨dust_subset_face O X hind, dust_totallyDisconnected O X hind, fractal_dimH O X hind⟩

end DictoHeptahedraProof
