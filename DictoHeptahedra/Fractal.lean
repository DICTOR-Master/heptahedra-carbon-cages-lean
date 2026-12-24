module

public import Mathlib
public import DictoHeptahedra.Stars

@[expose] public section
/-!
# The fractal dissection (Proposition 5 of #126)

A tetrahedron `T = O, X₀, X₁, X₂` is its heptahedron `H` and the three corners cut at `Xᵢ`, each the image of `T` under the
homothety `hᵢ` of centre `Xᵢ` and ratio `1/3`. Repeating this in each corner: for every `n`, `T` is the union of the pieces
`h_w(H)` over the words `w` of length less than `n` and of the copies `h_w(T)` over the words of length `n`
(`fractal_level`). So `T` is the union of all the pieces `h_w(H)` and of the set `A` of the points that lie in a copy of
every length, and `A` has volume zero: the copies of length `n` have together `9⁻ⁿ` of the volume of `T`
(`fractal_dissection`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open MeasureTheory Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The homothety of a word: `h_w = h_{w₁} ∘ h_{w₂} ∘ ⋯`, `hᵢ` of centre `X i` and ratio `1/3`. -/
noncomputable def hw (X : Fin 3 → V) : List (Fin 3) → V → V
  | [] => id
  | i :: w => third (X i) ∘ hw X w

lemma tetra_swap0 (v P₁ P₂ P₃ : V) : tetra P₁ v P₂ P₃ = tetra v P₁ P₂ P₃ := by
  ext x; constructor <;> rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩ <;>
    exact ⟨1 - a - b - c, b, c, by linarith, hb, hc, by linarith, by module⟩

lemma tetra_swap1 (v P₁ P₂ P₃ : V) : tetra P₂ v P₁ P₃ = tetra v P₁ P₂ P₃ := by
  ext x; constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    exact ⟨b, 1 - a - b - c, c, hb, by linarith, hc, by linarith, by module⟩
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    exact ⟨1 - a - b - c, a, c, by linarith, ha, hc, by linarith, by module⟩

lemma tetra_swap2 (v P₁ P₂ P₃ : V) : tetra P₃ v P₁ P₂ = tetra v P₁ P₂ P₃ := by
  ext x; constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    exact ⟨b, c, 1 - a - b - c, hb, hc, by linarith, by linarith, by module⟩
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    exact ⟨1 - a - b - c, a, b, by linarith, ha, hb, by linarith, by module⟩

/-- One step: the tetrahedron is its heptahedron and its three one-third copies. -/
lemma fractal_step (O : V) (X : Fin 3 → V) : tetra O (X 0) (X 1) (X 2) =
    cutTet O (X 0) (X 1) (X 2) ∪ ⋃ i, third (X i) '' tetra O (X 0) (X 1) (X 2) := by
  have h := tetra_eq_cut_union O (X 0) (X 1) (X 2)
  rw [cornerAt_eq_third, cornerAt_eq_third, cornerAt_eq_third, tetra_swap0 O (X 0) (X 1) (X 2),
    tetra_swap1 O (X 0) (X 1) (X 2), tetra_swap2 O (X 0) (X 1) (X 2)] at h
  ext x
  constructor
  · intro hx
    rw [h] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Set.mem_iUnion.mpr ⟨0, hx⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨1, hx⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨2, hx⟩)
  · rintro (hx | hx)
    · rw [h]; exact Or.inl (Or.inl (Or.inl hx))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [h]
      fin_cases i
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi

/-- The copies of the tetrahedron of the words of length `n`. -/
def fracR (O : V) (X : Fin 3 → V) (n : ℕ) : Set V :=
  {x | ∃ w : List (Fin 3), w.length = n ∧ x ∈ hw X w '' tetra O (X 0) (X 1) (X 2)}

lemma fracR_succ (O : V) (X : Fin 3 → V) (n : ℕ) : fracR O X (n + 1) = ⋃ i, third (X i) '' fracR O X n := by
  ext x
  simp only [fracR, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨w, hw1, z, hz, rfl⟩
    match w, hw1 with
    | i :: u, hu => exact ⟨i, hw X u z, ⟨u, by simpa using hu, z, hz, rfl⟩, rfl⟩
  · rintro ⟨i, y, ⟨u, hu, z, hz, rfl⟩, rfl⟩
    exact ⟨i :: u, by simp [hu], z, hz, rfl⟩

/-- **Proposition 5, level `n`.** -/
theorem fractal_level (O : V) (X : Fin 3 → V) (n : ℕ) : tetra O (X 0) (X 1) (X 2) =
    {x | ∃ w : List (Fin 3), w.length < n ∧ x ∈ hw X w '' cutTet O (X 0) (X 1) (X 2)} ∪ fracR O X n := by
  induction n with
  | zero =>
    ext x
    simp only [fracR, Set.mem_union, Set.mem_ofPred_eq, Nat.not_lt_zero, false_and, exists_false, false_or]
    constructor
    · intro hx; exact ⟨[], rfl, x, hx, rfl⟩
    · rintro ⟨w, hw0, z, hz, rfl⟩
      rw [List.length_eq_zero_iff.mp hw0]; exact hz
  | succ n ih =>
    have hsub : ∀ i y, y ∈ tetra O (X 0) (X 1) (X 2) → third (X i) y ∈ tetra O (X 0) (X 1) (X 2) := fun i y hy => by
      rw [fractal_step O X]; exact Or.inr (Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩)
    ext x
    constructor
    · intro hx
      rw [fractal_step O X] at hx
      rcases hx with hx | hx
      · exact Or.inl ⟨[], Nat.succ_pos n, x, hx, rfl⟩
      · obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
        rw [ih] at hy
        rcases hy with ⟨u, hu, z, hz, rfl⟩ | ⟨u, hu, z, hz, rfl⟩
        · exact Or.inl ⟨i :: u, by simp only [List.length_cons]; omega, z, hz, rfl⟩
        · exact Or.inr ⟨i :: u, by simp [hu], z, hz, rfl⟩
    · rintro (⟨w, hw1, z, hz, rfl⟩ | ⟨w, hw1, z, hz, rfl⟩)
      · match w, hw1 with
        | [], _ => rw [fractal_step O X]; exact Or.inl hz
        | i :: u, hu =>
          refine hsub i _ ?_
          rw [ih]; exact Or.inl ⟨u, by simp only [List.length_cons] at hu; omega, z, hz, rfl⟩
      · match w, hw1 with
        | i :: u, hu =>
          refine hsub i _ ?_
          rw [ih]; exact Or.inr ⟨u, by simpa using hu, z, hz, rfl⟩

/-- **Proposition 5, the union.** The tetrahedron is the union of all its pieces `h_w(H)` and of the remainder. -/
theorem fractal_union (O : V) (X : Fin 3 → V) : tetra O (X 0) (X 1) (X 2) =
    (⋃ w, hw X w '' cutTet O (X 0) (X 1) (X 2)) ∪ ⋂ n, fracR O X n := by
  ext x
  constructor
  · intro hx
    by_cases h : ∃ w, x ∈ hw X w '' cutTet O (X 0) (X 1) (X 2)
    · exact Or.inl (Set.mem_iUnion.mpr h)
    · refine Or.inr (Set.mem_iInter.mpr fun n => ?_)
      rw [fractal_level O X n] at hx
      rcases hx with ⟨w, -, hw1⟩ | hx
      · exact absurd ⟨w, hw1⟩ h
      · exact hx
  · rintro (hx | hx)
    · obtain ⟨w, hw1⟩ := Set.mem_iUnion.mp hx
      rw [fractal_level O X (w.length + 1)]
      exact Or.inl ⟨w, Nat.lt_succ_self _, hw1⟩
    · rw [fractal_level O X 0]
      exact Or.inr (Set.mem_iInter.mp hx 0)

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma tetra_finite (μ : Measure E) [μ.IsAddHaarMeasure] (v P₁ P₂ P₃ : E) : μ (tetra v P₁ P₂ P₃) < ⊤ := by
  have hc : IsCompact ((fun p : ℝ × ℝ × ℝ => v + p.1 • (P₁ - v) + p.2.1 • (P₂ - v) + p.2.2 • (P₃ - v)) ''
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).image (by fun_prop)
  refine lt_of_le_of_lt (measure_mono ?_) hc.measure_lt_top
  rintro x ⟨a, b, c, ha, hb, hc', hs, rfl⟩
  exact ⟨(a, b, c), ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ⟨hc', by linarith⟩⟩, rfl⟩

lemma fracR_measure (μ : Measure E) [μ.IsAddHaarMeasure] (h3 : Module.finrank ℝ E = 3) (O : E) (X : Fin 3 → E) (n : ℕ) :
    μ (fracR O X n) ≤ μ (tetra O (X 0) (X 1) (X 2)) * (9⁻¹ : ENNReal) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    refine measure_mono ?_
    rintro x ⟨w, hw0, z, hz, rfl⟩
    rw [List.length_eq_zero_iff.mp hw0]; exact hz
  | succ n ih =>
    have h27 : ∀ i, μ (third (X i) '' fracR O X n) = 27⁻¹ * μ (fracR O X n) := fun i => by
      rw [← volume_third μ h3 (X i) (fracR O X n), ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    have h9 : (3 : ENNReal) * 27⁻¹ = 9⁻¹ := by
      rw [show (27 : ENNReal) = 3 * 9 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    calc μ (fracR O X (n + 1)) ≤ ∑ i, μ (third (X i) '' fracR O X n) := by
          rw [fracR_succ]; exact measure_iUnion_fintype_le μ _
      _ = 9⁻¹ * μ (fracR O X n) := by
          rw [Fin.sum_univ_three, h27, h27, h27, ← h9]; ring
      _ ≤ 9⁻¹ * (μ (tetra O (X 0) (X 1) (X 2)) * (9⁻¹ : ENNReal) ^ n) := by gcongr
      _ = μ (tetra O (X 0) (X 1) (X 2)) * (9⁻¹ : ENNReal) ^ (n + 1) := by rw [pow_succ]; ring

/-- **Proposition 5 (the fractal dissection).** A tetrahedron is the union of the heptahedra `h_w(H)`, one for each word `w`
in three letters, and of a remainder of volume zero. -/
theorem fractal_dissection (μ : Measure E) [μ.IsAddHaarMeasure] (h3 : Module.finrank ℝ E = 3) (O : E) (X : Fin 3 → E) :
    tetra O (X 0) (X 1) (X 2) = (⋃ w, hw X w '' cutTet O (X 0) (X 1) (X 2)) ∪ ⋂ n, fracR O X n ∧
      μ (⋂ n, fracR O X n) = 0 := by
  refine ⟨fractal_union O X, ?_⟩
  have hfin := tetra_finite μ O (X 0) (X 1) (X 2)
  have ht : Tendsto (fun n : ℕ => μ (tetra O (X 0) (X 1) (X 2)) * (9⁻¹ : ENNReal) ^ n) atTop
      (𝓝 (μ (tetra O (X 0) (X 1) (X 2)) * 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hfin.ne)
  rw [mul_zero] at ht
  exact le_antisymm (ge_of_tendsto' ht fun n =>
    (measure_mono (Set.iInter_subset _ n)).trans (fracR_measure μ h3 O X n)) bot_le

end Measure

section Disjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two sets on the two sides of a level set of a linear form have disjoint interiors. -/
lemma disjoint_interior_of_sep {A B : Set E} (g : E →ₗ[ℝ] ℝ) (c : ℝ) (u : E) (hu : 0 < g u)
    (hA : ∀ x ∈ A, g x ≤ c) (hB : ∀ x ∈ B, c ≤ g x) : Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hcA : ContinuousAt (fun t : ℝ => x + t • u) 0 := by fun_prop
  have hcB : ContinuousAt (fun t : ℝ => x - t • u) 0 := by fun_prop
  have hA' : (fun t : ℝ => x + t • u) ⁻¹' interior A ∈ 𝓝 (0 : ℝ) :=
    hcA.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hxA))
  have hB' : (fun t : ℝ => x - t • u) ⁻¹' interior B ∈ 𝓝 (0 : ℝ) :=
    hcB.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hxB))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hA' hB')
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  obtain ⟨h1, h2⟩ := hsub hmem
  have a1 := hA _ (interior_subset h1)
  have a2 := hB _ (interior_subset h2)
  rw [map_add, map_smul, smul_eq_mul] at a1
  rw [map_sub, map_smul, smul_eq_mul] at a2
  nlinarith [mul_pos (half_pos hε) hu]

lemma third_inj (v : E) : Function.Injective (third v) := fun a b h => by
  simp only [third] at h
  have h1 : (1 / 3 : ℝ) • (a - v) = (1 / 3 : ℝ) • (b - v) := add_left_cancel h
  have h2 := smul_right_injective E (by norm_num : (1 / 3 : ℝ) ≠ 0) h1
  exact sub_left_injective h2

lemma disjoint_interior_third (v : E) {A B : Set E} (h : Disjoint (interior A) (interior B)) :
    Disjoint (interior (third v '' A)) (interior (third v '' B)) := by
  have hc : Continuous (third v) := by unfold third; fun_prop
  have key : ∀ S : Set E, ∀ x ∈ interior (third v '' S), ∃ y ∈ interior S, third v y = x := by
    intro S x hx
    obtain ⟨y, -, rfl⟩ := interior_subset hx
    refine ⟨y, ?_, rfl⟩
    have ho : IsOpen (third v ⁻¹' interior (third v '' S)) := isOpen_interior.preimage hc
    refine interior_maximal (fun z hz => ?_) ho hx
    obtain ⟨z', hz', hzz⟩ := interior_subset hz
    rwa [← third_inj v hzz]
  rw [Set.disjoint_left]
  intro x hxA hxB
  obtain ⟨y, hy, rfl⟩ := key A x hxA
  obtain ⟨y', hy', hyy⟩ := key B _ hxB
  rw [third_inj v hyy] at hy'
  exact Set.disjoint_left.mp h hy hy'

/-- **Proposition 5, no overlap.** For a tetrahedron (edges from `O` independent) the pieces `h_w(H)` of two different
words have no common interior point. -/
theorem fractal_disjoint [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) (O : E) (X : Fin 3 → E)
    (hind : LinearIndependent ℝ fun i => X i - O) (w w' : List (Fin 3)) (hne : w ≠ w') :
    Disjoint (interior (hw X w '' cutTet O (X 0) (X 1) (X 2))) (interior (hw X w' '' cutTet O (X 0) (X 1) (X 2))) := by
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by simp [h3])
  have hδ : ∀ i j, b.coord i (X j - O) = if j = i then 1 else 0 := fun i j => by
    have e : X j - O = b j := by simp [b]
    rw [e, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hXv : ∀ i j, b.coord i (X j) = b.coord i O + if j = i then 1 else 0 := fun i j => by
    rw [← hδ i j, map_sub]; ring
  have hT : ∀ i, ∀ y ∈ tetra O (X 0) (X 1) (X 2), b.coord i O ≤ b.coord i y ∧ b.coord i y ≤ b.coord i O + 1 := by
    rintro i y ⟨a, bb, c, ha, hb, hc, hs, rfl⟩
    simp only [map_add, map_smul, smul_eq_mul, hδ]
    fin_cases i <;> simp <;> constructor <;> linarith
  have hH : ∀ i, ∀ y ∈ cutTet O (X 0) (X 1) (X 2), b.coord i y ≤ b.coord i O + 2 / 3 := by
    rintro i y ⟨a, bb, c, ha, hb, hc, hs, g1, g2, g3, rfl⟩
    simp only [map_add, map_smul, smul_eq_mul, hδ]
    fin_cases i <;> simp <;> linarith
  have h3v : ∀ i j y, b.coord i (third (X j) y) = (2 / 3) * (b.coord i O + if j = i then 1 else 0) + b.coord i y / 3 := by
    intro i j y
    simp only [third, map_add, map_smul, map_sub, smul_eq_mul, hXv]; ring
  have hsubT : ∀ u : List (Fin 3), hw X u '' cutTet O (X 0) (X 1) (X 2) ⊆ tetra O (X 0) (X 1) (X 2) := fun u => by
    rw [fractal_union O X]
    exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun w => hw X w '' cutTet O (X 0) (X 1) (X 2)) u) _
  have hcons : ∀ (i : Fin 3) (u : List (Fin 3)), hw X (i :: u) '' cutTet O (X 0) (X 1) (X 2) ⊆
      third (X i) '' tetra O (X 0) (X 1) (X 2) := by
    rintro i u _ ⟨z, hz, rfl⟩
    exact ⟨hw X u z, hsubT u ⟨z, hz, rfl⟩, rfl⟩
  have hpos : ∀ i, 0 < b.coord i (X i - O) := fun i => by rw [hδ]; simp
  have hHC : ∀ i, Disjoint (interior (cutTet O (X 0) (X 1) (X 2))) (interior (third (X i) '' tetra O (X 0) (X 1) (X 2))) :=
    fun i => disjoint_interior_of_sep (b.coord i) (b.coord i O + 2 / 3) _ (hpos i) (hH i) (by
      rintro _ ⟨y, hy, rfl⟩
      have := (hT i y hy).1
      rw [h3v]; simp only [if_true]; linarith)
  induction w generalizing w' with
  | nil =>
    match w', hne with
    | j :: u', _ =>
      have e : hw X [] '' cutTet O (X 0) (X 1) (X 2) = cutTet O (X 0) (X 1) (X 2) := by simp [hw]
      rw [e]
      exact (hHC j).mono_right (interior_mono (hcons j u'))
  | cons i u ih =>
    match w', hne with
    | [], _ =>
      have e : hw X [] '' cutTet O (X 0) (X 1) (X 2) = cutTet O (X 0) (X 1) (X 2) := by simp [hw]
      rw [e]
      exact ((hHC i).mono_right (interior_mono (hcons i u))).symm
    | j :: u', hne' =>
      by_cases hij : i = j
      · subst hij
        have huu : u ≠ u' := fun h => hne' (by rw [h])
        have e : ∀ v : List (Fin 3), hw X (i :: v) '' cutTet O (X 0) (X 1) (X 2) =
            third (X i) '' (hw X v '' cutTet O (X 0) (X 1) (X 2)) := fun v => by rw [Set.image_image]; rfl
        rw [e, e]
        exact disjoint_interior_third _ (ih u' huu)
      · refine Disjoint.mono (interior_mono (hcons i u)) (interior_mono (hcons j u')) ?_
        refine (disjoint_interior_of_sep (b.coord i) (b.coord i O + 2 / 3) _ (hpos i) ?_ ?_).symm
        · rintro _ ⟨y, hy, rfl⟩
          have := (hT i y hy).2
          rw [h3v, if_neg (fun h => hij h.symm)]; linarith
        · rintro _ ⟨y, hy, rfl⟩
          have := (hT i y hy).1
          rw [h3v]; simp only [if_true]; linarith

end Disjoint

end DictoHeptahedraProof
