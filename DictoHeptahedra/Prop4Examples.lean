module

public import Mathlib
public import DictoHeptahedra.DehnCentre

@[expose] public section

/-!
# The two examples of Proposition 4 of #126

Library theorems, not compared.

* "Only the sum is forced (cuts 1/2, 1/2, 0 of the regular tetrahedron also fill space)": `half_half_zero_tiles`, for
  every tetrahedron `O, X₁, X₂, X₃` with independent spanning edges; `regular_half_half_zero_tiles` is the regular
  tetrahedron. With `a, b, c` the halves of the edges from `O`, the piece `cutTetC O X₁ X₂ X₃ (1/2) (1/2) 0` moved by
  the lattice vectors `i a + j b + 2k c`, and its point reflection moved by `i a + j b + (2k + 1) c`, cover the space, and
  no two of these sets have a common interior point. In the coordinates `x = O + s a + t b + r c` the first sets are
  `0 ≤ s - i ≤ 1`, `0 ≤ t - j ≤ 1`, `0 ≤ r - 2k`, `(s - i) + (t - j) + (r - 2k) ≤ 2`, the second ones
  `0 ≤ s - i ≤ 1`, `0 ≤ t - j ≤ 1`, `r ≤ 2k + 2`, `(s - i) + (t - j) + (r - 2k) ≥ 2`; the proof takes the whole parts
  of `s`, `t` and `r/2`.
* "The cube's tetrahedron (centre, face centre, two ends of an edge) tiles space uncut": `cubeTet_cover`,
  `cubeTet_disjoint`, `cubeTet_congruent`. The tetrahedron is `|x₀| ≤ x₁ ≤ x₂ ≤ 1` (`cubeTet_eq`); its images under
  the permutations of the coordinates, two changes of sign and the translations by `2 ℤ³` (24 in each cube) cover the
  space, no two have a common interior point, and each is the image of the tetrahedron under an isometry.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Set

namespace HalfHalf

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Half of the edge from `O` to `X`. -/
noncomputable def hlf (O X : V) : V := (1 / 2 : ℝ) • (X - O)

/-- The points whose coordinates lie in `R`. -/
def reg (o a b c : V) (R : Set (ℝ × ℝ × ℝ)) : Set V := {x | ∃ s t r : ℝ, (s, t, r) ∈ R ∧ x = pt o a b c s t r}

/-- The coordinates of the piece at `(i, j, 2k)`. -/
def RA (i j k : ℤ) : Set (ℝ × ℝ × ℝ) :=
  {p | (i : ℝ) ≤ p.1 ∧ p.1 ≤ i + 1 ∧ (j : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ j + 1 ∧ (2 * k : ℝ) ≤ p.2.2 ∧
    p.1 + p.2.1 + p.2.2 ≤ i + j + 2 * k + 2}

/-- The coordinates of the reflected piece at `(i, j, 2k + 1)`. -/
def RB (i j k : ℤ) : Set (ℝ × ℝ × ℝ) :=
  {p | (i : ℝ) ≤ p.1 ∧ p.1 ≤ i + 1 ∧ (j : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ j + 1 ∧ p.2.2 ≤ 2 * k + 2 ∧
    (i : ℝ) + j + 2 * k + 2 ≤ p.1 + p.2.1 + p.2.2}

section sets

variable (O X₁ X₂ X₃ : V)

lemma shiftA_sub (i j k : ℤ) :
    tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k)) (cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0) ⊆
      reg O (hlf O X₁) (hlf O X₂) (hlf O X₃) (RA i j k) := by
  intro x hx
  obtain ⟨l₁, l₂, l₃, h1, h2, h3, h4, h5, h6, h7, e⟩ := mem_tshift.mp hx
  refine ⟨2 * l₁ + i, 2 * l₂ + j, 2 * l₃ + 2 * k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try (dsimp only; linarith)
  have e' : x = (O + l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O)) +
      latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k) := by rw [← e]; abel
  rw [e']; simp only [pt, latv, hlf]; push_cast; module

lemma shiftA_of {x : V} {s t r : ℝ} {i j k : ℤ} (hR : (s, t, r) ∈ RA i j k)
    (e : x = pt O (hlf O X₁) (hlf O X₂) (hlf O X₃) s t r) :
    x ∈ tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k)) (cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  dsimp only at h1 h2 h3 h4 h5 h6
  rw [mem_tshift]
  refine ⟨(s - i) / 2, (t - j) / 2, (r - 2 * k) / 2, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_⟩
  rw [e]; simp only [pt, latv, hlf]; push_cast; module

lemma refl_refl (o a b c x : V) : refl o a b c (refl o a b c x) = x := by simp only [refl]; module

lemma shiftB_sub (i j k : ℤ) :
    tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k + 1))
        (refl O (hlf O X₁) (hlf O X₂) (hlf O X₃) '' cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0) ⊆
      reg O (hlf O X₁) (hlf O X₂) (hlf O X₃) (RB i j k) := by
  intro x hx
  obtain ⟨z, ⟨l₁, l₂, l₃, h1, h2, h3, h4, h5, h6, h7, e⟩, hz⟩ := mem_tshift.mp hx
  refine ⟨1 - 2 * l₁ + i, 1 - 2 * l₂ + j, 1 - 2 * l₃ + (2 * k + 1), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    try (dsimp only; linarith)
  have e' : x = refl O (hlf O X₁) (hlf O X₂) (hlf O X₃) (O + l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O)) +
      latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k + 1) := by rw [← e, hz]; abel
  rw [e']; simp only [pt, latv, hlf, refl]; push_cast; module

lemma shiftB_of {x : V} {s t r : ℝ} {i j k : ℤ} (hR : (s, t, r) ∈ RB i j k)
    (e : x = pt O (hlf O X₁) (hlf O X₂) (hlf O X₃) s t r) :
    x ∈ tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k + 1))
      (refl O (hlf O X₁) (hlf O X₂) (hlf O X₃) '' cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  dsimp only at h1 h2 h3 h4 h5 h6
  rw [mem_tshift]
  refine ⟨O + ((1 - (s - i)) / 2) • (X₁ - O) + ((1 - (t - j)) / 2) • (X₂ - O) + ((1 - (r - (2 * k + 1))) / 2) • (X₃ - O),
    ⟨(1 - (s - i)) / 2, (1 - (t - j)) / 2, (1 - (r - (2 * k + 1))) / 2, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
  rw [e]; simp only [pt, latv, hlf, refl]; push_cast; module

end sets

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- An interior point of a set of points with coordinates in a half-space has its coordinates strictly inside. -/
lemma interior_reg_lt (o a b c : V) (hind : ∀ s t r : ℝ, s • a + t • b + r • c = 0 → s = 0 ∧ t = 0 ∧ r = 0)
    {R : Set (ℝ × ℝ × ℝ)} (α₁ α₂ α₃ β : ℝ) (hα : 0 < α₁ * α₁ + α₂ * α₂ + α₃ * α₃)
    (hR : ∀ s t r : ℝ, (s, t, r) ∈ R → α₁ * s + α₂ * t + α₃ * r ≤ β) {x : V} (hx : x ∈ interior (reg o a b c R))
    {s t r : ℝ} (e : x = pt o a b c s t r) : α₁ * s + α₂ * t + α₃ * r < β := by
  obtain ⟨ε, hε, s', t', r', hmem, e'⟩ := step_of_interior hx (α₁ • a + α₂ • b + α₃ • c)
  have hpt : pt o a b c s' t' r' = pt o a b c (s + ε * α₁) (t + ε * α₂) (r + ε * α₃) := by
    rw [← e', e]; simp only [pt]; module
  obtain ⟨q1, q2, q3⟩ := pt_inj o a b c hind hpt
  have h := hR _ _ _ hmem
  rw [q1, q2, q3] at h
  nlinarith [mul_pos hε hα]

lemma strictA (o a b c : V) (hind : ∀ s t r : ℝ, s • a + t • b + r • c = 0 → s = 0 ∧ t = 0 ∧ r = 0) {i j k : ℤ}
    {x : V} (hx : x ∈ interior (reg o a b c (RA i j k))) : ∃ s t r : ℝ, x = pt o a b c s t r ∧
      (i : ℝ) < s ∧ s < i + 1 ∧ (j : ℝ) < t ∧ t < j + 1 ∧ (2 * k : ℝ) < r ∧ s + t + r < i + j + 2 * k + 2 := by
  obtain ⟨s, t, r, -, e⟩ := interior_subset hx
  have h1 := interior_reg_lt o a b c hind (-1) 0 0 (-i) (by norm_num) (fun s t r h => by linarith [h.1]) hx e
  have h2 := interior_reg_lt o a b c hind 1 0 0 (i + 1) (by norm_num) (fun s t r h => by linarith [h.2.1]) hx e
  have h3 := interior_reg_lt o a b c hind 0 (-1) 0 (-j) (by norm_num) (fun s t r h => by linarith [h.2.2.1]) hx e
  have h4 := interior_reg_lt o a b c hind 0 1 0 (j + 1) (by norm_num) (fun s t r h => by linarith [h.2.2.2.1]) hx e
  have h5 := interior_reg_lt o a b c hind 0 0 (-1) (-(2 * k)) (by norm_num)
    (fun s t r h => by linarith [h.2.2.2.2.1]) hx e
  have h6 := interior_reg_lt o a b c hind 1 1 1 (i + j + 2 * k + 2) (by norm_num)
    (fun s t r h => by linarith [h.2.2.2.2.2]) hx e
  exact ⟨s, t, r, e, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma strictB (o a b c : V) (hind : ∀ s t r : ℝ, s • a + t • b + r • c = 0 → s = 0 ∧ t = 0 ∧ r = 0) {i j k : ℤ}
    {x : V} (hx : x ∈ interior (reg o a b c (RB i j k))) : ∃ s t r : ℝ, x = pt o a b c s t r ∧
      (i : ℝ) < s ∧ s < i + 1 ∧ (j : ℝ) < t ∧ t < j + 1 ∧ r < 2 * k + 2 ∧ (i : ℝ) + j + 2 * k + 2 < s + t + r := by
  obtain ⟨s, t, r, -, e⟩ := interior_subset hx
  have h1 := interior_reg_lt o a b c hind (-1) 0 0 (-i) (by norm_num) (fun s t r h => by linarith [h.1]) hx e
  have h2 := interior_reg_lt o a b c hind 1 0 0 (i + 1) (by norm_num) (fun s t r h => by linarith [h.2.1]) hx e
  have h3 := interior_reg_lt o a b c hind 0 (-1) 0 (-j) (by norm_num) (fun s t r h => by linarith [h.2.2.1]) hx e
  have h4 := interior_reg_lt o a b c hind 0 1 0 (j + 1) (by norm_num) (fun s t r h => by linarith [h.2.2.2.1]) hx e
  have h5 := interior_reg_lt o a b c hind 0 0 1 (2 * k + 2) (by norm_num)
    (fun s t r h => by linarith [h.2.2.2.2.1]) hx e
  have h6 := interior_reg_lt o a b c hind (-1) (-1) (-1) (-(i + j + 2 * k + 2)) (by norm_num)
    (fun s t r h => by linarith [h.2.2.2.2.2]) hx e
  exact ⟨s, t, r, e, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Two whole numbers within one of the same real number, on the same side, are equal. -/
lemma int_eq {i i' : ℤ} {s : ℝ} (h1 : (i : ℝ) < s) (h2 : s < i + 1) (h1' : (i' : ℝ) < s) (h2' : s < i' + 1) :
    i = i' := by
  have a1 : (i : ℝ) < i' + 1 := by linarith
  have a2 : (i' : ℝ) < i + 1 := by linarith
  have b1 : i < i' + 1 := by exact_mod_cast a1
  have b2 : i' < i + 1 := by exact_mod_cast a2
  omega

lemma int_lt {k k' : ℤ} (h : (2 * k : ℝ) < 2 * k' + 2) : k ≤ k' := by
  have a1 : (k : ℝ) < k' + 1 := by linarith
  have b1 : k < k' + 1 := by exact_mod_cast a1
  omega

end HalfHalf

open HalfHalf

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V]

/-- **Cuts 1/2, 1/2, 0 also fill space.** The tetrahedron with two outer corners cut at a half, moved by the vectors
`i a + j b + 2k c`, and its point reflection moved by `i a + j b + (2k + 1) c` (`a, b, c` the halves of the edges from
`O`) cover the space, and no two of these sets have a common interior point. -/
theorem half_half_zero_tiles (O X₁ X₂ X₃ : V)
    (hspan : ∀ x : V, ∃ l₁ l₂ l₃ : ℝ, x = O + l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O))
    (hind : ∀ l₁ l₂ l₃ : ℝ, l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O) = 0 → l₁ = 0 ∧ l₂ = 0 ∧ l₃ = 0) :
    (∀ x : V, ∃ i j k : ℤ,
        x ∈ tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k)) (cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0) ∨
        x ∈ tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k + 1))
          (refl O (hlf O X₁) (hlf O X₂) (hlf O X₃) '' cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0)) ∧
    (∀ i j k i' j' k' : ℤ, (i, j, k) ≠ (i', j', k') →
      Disjoint
        (interior (tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k)) (cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0)))
        (interior (tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i' j' (2 * k'))
          (cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0)))) ∧
    (∀ i j k i' j' k' : ℤ, (i, j, k) ≠ (i', j', k') →
      Disjoint
        (interior (tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k + 1))
          (refl O (hlf O X₁) (hlf O X₂) (hlf O X₃) '' cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0)))
        (interior (tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i' j' (2 * k' + 1))
          (refl O (hlf O X₁) (hlf O X₂) (hlf O X₃) '' cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0)))) ∧
    (∀ i j k i' j' k' : ℤ,
      Disjoint
        (interior (tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i j (2 * k)) (cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0)))
        (interior (tshift (latv (hlf O X₁) (hlf O X₂) (hlf O X₃) i' j' (2 * k' + 1))
          (refl O (hlf O X₁) (hlf O X₂) (hlf O X₃) '' cutTetC O X₁ X₂ X₃ (1 / 2) (1 / 2) 0)))) := by
  have hind' : ∀ s t r : ℝ, s • hlf O X₁ + t • hlf O X₂ + r • hlf O X₃ = 0 → s = 0 ∧ t = 0 ∧ r = 0 := by
    intro s t r h
    obtain ⟨e1, e2, e3⟩ := hind (s / 2) (t / 2) (r / 2) (by rw [← h]; simp only [hlf]; module)
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun x => ?_, fun i j k i' j' k' hne => ?_, fun i j k i' j' k' hne => ?_, fun i j k i' j' k' => ?_⟩
  · obtain ⟨l₁, l₂, l₃, e⟩ := hspan x
    have e' : x = pt O (hlf O X₁) (hlf O X₂) (hlf O X₃) (2 * l₁) (2 * l₂) (2 * l₃) := by
      rw [e]; simp only [pt, hlf]; module
    have f1 := Int.floor_le (2 * l₁)
    have f2 := Int.lt_floor_add_one (2 * l₁)
    have f3 := Int.floor_le (2 * l₂)
    have f4 := Int.lt_floor_add_one (2 * l₂)
    have f5 := Int.floor_le (l₃)
    have f6 := Int.lt_floor_add_one (l₃)
    refine ⟨⌊2 * l₁⌋, ⌊2 * l₂⌋, ⌊l₃⌋, ?_⟩
    by_cases hc : 2 * l₁ + 2 * l₂ + 2 * l₃ ≤ ⌊2 * l₁⌋ + ⌊2 * l₂⌋ + 2 * ⌊l₃⌋ + 2
    · exact Or.inl (shiftA_of O X₁ X₂ X₃ ⟨f1, f2.le, f3, f4.le, by show (2 * (⌊l₃⌋ : ℝ)) ≤ 2 * l₃; linarith, hc⟩ e')
    · push Not at hc
      exact Or.inr (shiftB_of O X₁ X₂ X₃ ⟨f1, f2.le, f3, f4.le, by show 2 * l₃ ≤ 2 * (⌊l₃⌋ : ℝ) + 2; linarith, hc.le⟩ e')
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨s, t, r, e, a1, a2, a3, a4, a5, a6⟩ := strictA O (hlf O X₁) (hlf O X₂) (hlf O X₃) hind' (interior_mono (shiftA_sub O X₁ X₂ X₃ _ _ _) hx)
    obtain ⟨s', t', r', e', b1, b2, b3, b4, b5, b6⟩ := strictA O (hlf O X₁) (hlf O X₂) (hlf O X₃) hind' (interior_mono (shiftA_sub O X₁ X₂ X₃ _ _ _) hx')
    obtain ⟨q1, q2, q3⟩ := pt_inj _ _ _ _ hind' (e.symm.trans e')
    subst q1 q2 q3
    have hi := int_eq a1 a2 b1 b2
    have hj := int_eq a3 a4 b3 b4
    subst hi hj
    have hk : k = k' := le_antisymm (int_lt (by linarith)) (int_lt (by linarith))
    exact hne (by rw [hk])
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨s, t, r, e, a1, a2, a3, a4, a5, a6⟩ := strictB O (hlf O X₁) (hlf O X₂) (hlf O X₃) hind' (interior_mono (shiftB_sub O X₁ X₂ X₃ _ _ _) hx)
    obtain ⟨s', t', r', e', b1, b2, b3, b4, b5, b6⟩ := strictB O (hlf O X₁) (hlf O X₂) (hlf O X₃) hind' (interior_mono (shiftB_sub O X₁ X₂ X₃ _ _ _) hx')
    obtain ⟨q1, q2, q3⟩ := pt_inj _ _ _ _ hind' (e.symm.trans e')
    subst q1 q2 q3
    have hi := int_eq a1 a2 b1 b2
    have hj := int_eq a3 a4 b3 b4
    subst hi hj
    have hk : k = k' := le_antisymm (int_lt (by linarith)) (int_lt (by linarith))
    exact hne (by rw [hk])
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨s, t, r, e, a1, a2, a3, a4, a5, a6⟩ := strictA O (hlf O X₁) (hlf O X₂) (hlf O X₃) hind' (interior_mono (shiftA_sub O X₁ X₂ X₃ _ _ _) hx)
    obtain ⟨s', t', r', e', b1, b2, b3, b4, b5, b6⟩ := strictB O (hlf O X₁) (hlf O X₂) (hlf O X₃) hind' (interior_mono (shiftB_sub O X₁ X₂ X₃ _ _ _) hx')
    obtain ⟨q1, q2, q3⟩ := pt_inj _ _ _ _ hind' (e.symm.trans e')
    subst q1 q2 q3
    have hi := int_eq a1 a2 b1 b2
    have hj := int_eq a3 a4 b3 b4
    subst hi hj
    have hk : k ≤ k' := int_lt (by linarith)
    have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
    linarith

end

open DehnCanon.Library in
/-- **Cuts 1/2, 1/2, 0 of the regular tetrahedron fill space.** -/
theorem regular_half_half_zero_tiles :
    (∀ x : R3, ∃ i j k : ℤ,
        x ∈ tshift (latv (hlf (!₂[-1, -1, -1] : R3) !₂[1, 1, -1]) (hlf (!₂[-1, -1, -1] : R3) !₂[1, -1, 1])
          (hlf (!₂[-1, -1, -1] : R3) !₂[-1, 1, 1]) i j (2 * k))
          (cutTetC (!₂[-1, -1, -1] : R3) !₂[1, 1, -1] !₂[1, -1, 1] !₂[-1, 1, 1] (1 / 2) (1 / 2) 0) ∨
        x ∈ tshift (latv (hlf (!₂[-1, -1, -1] : R3) !₂[1, 1, -1]) (hlf (!₂[-1, -1, -1] : R3) !₂[1, -1, 1])
          (hlf (!₂[-1, -1, -1] : R3) !₂[-1, 1, 1]) i j (2 * k + 1))
          (refl (!₂[-1, -1, -1] : R3) (hlf (!₂[-1, -1, -1] : R3) !₂[1, 1, -1]) (hlf (!₂[-1, -1, -1] : R3) !₂[1, -1, 1])
            (hlf (!₂[-1, -1, -1] : R3) !₂[-1, 1, 1]) ''
            cutTetC (!₂[-1, -1, -1] : R3) !₂[1, 1, -1] !₂[1, -1, 1] !₂[-1, 1, 1] (1 / 2) (1 / 2) 0)) := by
  refine (half_half_zero_tiles (!₂[-1, -1, -1] : R3) !₂[1, 1, -1] !₂[1, -1, 1] !₂[-1, 1, 1] (fun x => ?_)
    (fun a b d h => ?_)).1
  · refine ⟨(x 0 + x 1 - x 2 + 1) / 4, (x 0 - x 1 + x 2 + 1) / 4, (-x 0 + x 1 + x 2 + 1) / 4, ?_⟩
    ext i
    rcases DehnCentre.fin3 i with rfl | rfl | rfl <;> simp <;> ring
  · have e0 := congrArg (fun v : R3 => v 0) h
    have e1 := congrArg (fun v : R3 => v 1) h
    have e2 := congrArg (fun v : R3 => v 2) h
    simp at e0 e1 e2
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The cube's tetrahedron -/

namespace CubeTet

open DehnCanon.Library DehnCentre

/-- The cube's tetrahedron: centre `0`, face centre `(0, 0, 1)`, and the two ends `(±1, 1, 1)` of an edge. -/
def cubeTet : Set R3 := {x | |x 0| ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1}

theorem cubeTet_eq : tetra (0 : R3) !₂[0, 0, 1] !₂[1, 1, 1] !₂[-1, 1, 1] = cubeTet := by
  ext x
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, hs, rfl⟩
    have e0 : (0 + a • ((!₂[0, 0, 1] : R3) - 0) + b • ((!₂[1, 1, 1] : R3) - 0) + d • ((!₂[-1, 1, 1] : R3) - 0)) 0 =
        b - d := by simp <;> ring
    have e1 : (0 + a • ((!₂[0, 0, 1] : R3) - 0) + b • ((!₂[1, 1, 1] : R3) - 0) + d • ((!₂[-1, 1, 1] : R3) - 0)) 1 =
        b + d := by simp
    have e2 : (0 + a • ((!₂[0, 0, 1] : R3) - 0) + b • ((!₂[1, 1, 1] : R3) - 0) + d • ((!₂[-1, 1, 1] : R3) - 0)) 2 =
        a + b + d := by simp
    show |_| ≤ _ ∧ _ ≤ _ ∧ _ ≤ (1 : ℝ)
    rw [e0, e1, e2]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    refine ⟨x 2 - x 1, (x 1 + x 0) / 2, (x 1 - x 0) / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext i
    rcases fin3 i with rfl | rfl | rfl <;> simp <;> ring

/-- The sign `+1` or `-1`. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

lemma sgn_sq (e : Bool) : sgn e * sgn e = 1 := by cases e <;> simp [sgn]

lemma sgn_cancel (e : Bool) (u : ℝ) : sgn e * (sgn e * u) = u := by
  linear_combination u * sgn_sq e

lemma sgn_step (e : Bool) (u ε : ℝ) : sgn e * (u + ε * sgn e) = sgn e * u + ε := by
  linear_combination ε * sgn_sq e

lemma sgn_step_neg (e : Bool) (u ε : ℝ) : sgn e * (u + ε * -sgn e) = sgn e * u - ε := by
  linear_combination (-ε) * sgn_sq e

lemma sgn_abs (u : ℝ) : sgn (decide (0 ≤ u)) * u = |u| := by
  by_cases h : 0 ≤ u
  · simp [sgn, h, abs_of_nonneg h]
  · simp [sgn, h, abs_of_neg (not_le.1 h)]

lemma abs_of_sgn {e : Bool} {u : ℝ} (h : 0 ≤ sgn e * u) : sgn e * u = |u| := by
  cases e <;> simp only [sgn] at h ⊢
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

lemma sgn_inj {e e' : Bool} {u : ℝ} (h : 0 < sgn e * u) (h' : 0 < sgn e' * u) : e = e' := by
  cases e <;> cases e' <;> simp only [sgn] at h h' <;> first | rfl | (exfalso; linarith)

/-- The coordinate `i` measured from the centre `2 n` of a cube. -/
def off (n : Fin 3 → ℤ) (x : R3) (i : Fin 3) : ℝ := x i - 2 * n i

/-- The copy of the tetrahedron in the cube at `2 n`: smallest coordinate `σ 0`, middle one `σ 1` with the sign `e₂`,
largest one `σ 2` with the sign `e₁`. -/
def cpiece (σ : Equiv.Perm (Fin 3)) (e₁ e₂ : Bool) (n : Fin 3 → ℤ) : Set R3 :=
  {x | |off n x (σ 0)| ≤ sgn e₂ * off n x (σ 1) ∧ sgn e₂ * off n x (σ 1) ≤ sgn e₁ * off n x (σ 2) ∧
    sgn e₁ * off n x (σ 2) ≤ 1}

/-- The tetrahedron itself is one of the copies. -/
theorem cpiece_one : cpiece 1 true true 0 = cubeTet := by
  ext x
  simp [cpiece, cubeTet, off, sgn]

/-- **The copies cover the space.** -/
theorem cubeTet_cover (x : R3) : ∃ (σ : Equiv.Perm (Fin 3)) (e₁ e₂ : Bool) (n : Fin 3 → ℤ), x ∈ cpiece σ e₁ e₂ n := by
  let n : Fin 3 → ℤ := fun i => ⌊(x i + 1) / 2⌋
  have hu : ∀ i, |off n x i| ≤ 1 := by
    intro i
    have f1 := Int.floor_le ((x i + 1) / 2)
    have f2 := Int.lt_floor_add_one ((x i + 1) / 2)
    have e : off n x i = x i - 2 * (⌊(x i + 1) / 2⌋ : ℝ) := rfl
    rw [e, abs_le]
    constructor <;> linarith
  let a : Fin 3 → ℝ := fun i => |off n x i|
  have hm := Tuple.monotone_sort a
  refine ⟨Tuple.sort a, decide (0 ≤ off n x (Tuple.sort a 2)), decide (0 ≤ off n x (Tuple.sort a 1)), n, ?_⟩
  simp only [cpiece, Set.mem_ofPred_eq]
  rw [sgn_abs, sgn_abs]
  exact ⟨hm (by decide : (0 : Fin 3) ≤ 1), hm (by decide : (1 : Fin 3) ≤ 2), hu _⟩

lemma off_step (n : Fin 3 → ℤ) (x : R3) (ε c : ℝ) (i j : Fin 3) :
    off n (x + ε • (c • EuclideanSpace.single i (1 : ℝ))) j = off n x j + (if j = i then ε * c else 0) := by
  simp only [off]
  split_ifs with h <;> simp [h]
  ring

/-- An interior point of a copy satisfies the inequalities strictly. -/
lemma cpiece_strict {σ : Equiv.Perm (Fin 3)} {e₁ e₂ : Bool} {n : Fin 3 → ℤ} {x : R3}
    (hx : x ∈ interior (cpiece σ e₁ e₂ n)) :
    |off n x (σ 0)| < sgn e₂ * off n x (σ 1) ∧ sgn e₂ * off n x (σ 1) < sgn e₁ * off n x (σ 2) ∧
      sgn e₁ * off n x (σ 2) < 1 := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ε, hε, k1, -, -⟩ := step_of_interior hx (-sgn e₂ • EuclideanSpace.single (σ 1) (1 : ℝ))
    rw [off_step, off_step, ite_eq_right h01, ite_eq_left rfl, add_zero, sgn_step_neg] at k1
    linarith
  · obtain ⟨ε, hε, -, k2, -⟩ := step_of_interior hx (-sgn e₁ • EuclideanSpace.single (σ 2) (1 : ℝ))
    rw [off_step, off_step, ite_eq_right h12, ite_eq_left rfl, add_zero, sgn_step_neg] at k2
    linarith
  · obtain ⟨ε, hε, -, -, k3⟩ := step_of_interior hx (sgn e₁ • EuclideanSpace.single (σ 2) (1 : ℝ))
    rw [off_step, ite_eq_left rfl, sgn_step] at k3
    linarith

lemma cpiece_chain {σ : Equiv.Perm (Fin 3)} {e₁ e₂ : Bool} {n : Fin 3 → ℤ} {x : R3}
    (hx : x ∈ interior (cpiece σ e₁ e₂ n)) :
    |off n x (σ 0)| < |off n x (σ 1)| ∧ |off n x (σ 1)| < |off n x (σ 2)| ∧ |off n x (σ 2)| < 1 ∧
      0 < sgn e₂ * off n x (σ 1) ∧ 0 < sgn e₁ * off n x (σ 2) := by
  obtain ⟨s1, s2, s3⟩ := cpiece_strict hx
  have p1 : 0 < sgn e₂ * off n x (σ 1) := lt_of_le_of_lt (abs_nonneg _) s1
  have p2 : 0 < sgn e₁ * off n x (σ 2) := p1.trans s2
  rw [← abs_of_sgn p1.le, ← abs_of_sgn p2.le]
  exact ⟨s1, s2, s3, p1, p2⟩

/-- A function on three indices is put in strictly increasing order by one permutation only. -/
lemma perm_unique {a : Fin 3 → ℝ} {σ σ' : Equiv.Perm (Fin 3)} (h : a (σ 0) < a (σ 1) ∧ a (σ 1) < a (σ 2))
    (h' : a (σ' 0) < a (σ' 1) ∧ a (σ' 1) < a (σ' 2)) : σ = σ' := by
  obtain ⟨j0, e0⟩ := σ.surjective (σ' 0)
  obtain ⟨j1, e1⟩ := σ.surjective (σ' 1)
  obtain ⟨j2, e2⟩ := σ.surjective (σ' 2)
  rw [← e0, ← e1, ← e2] at h'
  rcases fin3 j0 with rfl | rfl | rfl <;> rcases fin3 j1 with rfl | rfl | rfl <;>
    rcases fin3 j2 with rfl | rfl | rfl <;>
    first
    | (exfalso; linarith [h.1, h.2, h'.1, h'.2])
    | (refine Equiv.ext fun i => ?_
       rcases fin3 i with rfl | rfl | rfl
       exacts [e0, e1, e2])

/-- **No two copies have a common interior point.** -/
theorem cubeTet_disjoint {σ σ' : Equiv.Perm (Fin 3)} {e₁ e₂ e₁' e₂' : Bool} {n n' : Fin 3 → ℤ}
    (hne : (σ, e₁, e₂, n) ≠ (σ', e₁', e₂', n')) :
    Disjoint (interior (cpiece σ e₁ e₂ n)) (interior (cpiece σ' e₁' e₂' n')) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨c1, c2, c3, c4, c5⟩ := cpiece_chain hx
  obtain ⟨d1, d2, d3, d4, d5⟩ := cpiece_chain hx'
  have hall : ∀ i, |off n x i| < 1 := by
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rcases fin3 j with rfl | rfl | rfl <;> linarith
  have hall' : ∀ i, |off n' x i| < 1 := by
    intro i
    obtain ⟨j, rfl⟩ := σ'.surjective i
    rcases fin3 j with rfl | rfl | rfl <;> linarith
  have hn : n = n' := by
    funext i
    have a := abs_lt.1 (hall i)
    have b := abs_lt.1 (hall' i)
    simp only [off] at a b
    have a1 : (n i : ℝ) < n' i + 1 := by linarith [a.1, a.2, b.1, b.2]
    have a2 : (n' i : ℝ) < n i + 1 := by linarith [a.1, a.2, b.1, b.2]
    have b1 : n i < n' i + 1 := by exact_mod_cast a1
    have b2 : n' i < n i + 1 := by exact_mod_cast a2
    omega
  subst hn
  have hσ : σ = σ' := perm_unique (a := fun i => |off n x i|) ⟨c1, c2⟩ ⟨d1, d2⟩
  subst hσ
  have h1 : e₁ = e₁' := sgn_inj c5 d5
  have h2 : e₂ = e₂' := sgn_inj c4 d4
  subst h1 h2
  exact hne rfl

/-- **Every copy is the image of the tetrahedron under an isometry.** -/
theorem cubeTet_congruent (σ : Equiv.Perm (Fin 3)) (e₁ e₂ : Bool) (n : Fin 3 → ℤ) :
    ∃ g : R3 ≃ᵃⁱ[ℝ] R3, cpiece σ e₁ e₂ n = g '' cubeTet := by
  let s : Fin 3 → Bool := ![true, e₂, e₁]
  let F : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ
  let P : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let v : R3 := WithLp.toLp 2 fun i => 2 * (n i : ℝ)
  let g : R3 ≃ᵃⁱ[ℝ] R3 := (F.trans P).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ R3 v)
  have hF : ∀ (y : R3) (i : Fin 3), F y i = sgn (s i) * y i := by
    intro y i
    rw [LinearIsometryEquiv.piLpCongrRight_apply]
    show (if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ) (y i) = _
    cases s i <;> simp [sgn]
  have hP : ∀ (z : R3) (i : Fin 3), P z (σ i) = z i := by
    intro z i
    simp [P, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hg : ∀ (y : R3) (i : Fin 3), off n (g y) (σ i) = sgn (s i) * y i := by
    intro y i
    have e : g y = v + P (F y) := rfl
    have e2 : (v + P (F y)) (σ i) = 2 * (n (σ i) : ℝ) + P (F y) (σ i) := rfl
    rw [off, e, e2, hP, hF]; ring
  have hiff : ∀ y : R3, g y ∈ cpiece σ e₁ e₂ n ↔ y ∈ cubeTet := by
    intro y
    have t0 : sgn (s 0) = 1 := rfl
    have t1 : sgn (s 1) = sgn e₂ := rfl
    have t2 : sgn (s 2) = sgn e₁ := rfl
    simp only [cpiece, cubeTet, Set.mem_ofPred_eq, hg, t0, t1, t2, sgn_cancel, one_mul]
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨g.symm x, (hiff _).1 (by rwa [g.apply_symm_apply]), g.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hiff y).2 hy

end CubeTet

end DictoHeptahedraProof
