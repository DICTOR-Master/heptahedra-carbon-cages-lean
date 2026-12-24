module

public import Mathlib
public import DictoHeptahedra.OctBody

@[expose] public section

/-!
# Proposition 9 of #126: every dimension

`d` edges in place of three. A parallelotope `o + ∑ sᵢ aᵢ` (`0 ≤ sᵢ ≤ 1`) is the union of its halves `∑ sᵢ ≤ d/2` and
`∑ sᵢ ≥ d/2` (`parN_eq_union`), the second the point reflection of the first (`half2N_eq_reflN`); the first is the simplex
`O, Xᵢ` with each outer corner cut at `λᵢ ≤ 2/d` (`cutSimplex_eq_half1N`); the lattice translates of the two halves cover
space (`halvesN_cover`) and their strict parts meet only when they are the same half of the same cell (`halvesN_tile`).

The `2ᵈ` half cubes with edges `± eᵢ` are the centre pyramids of the cross-polytope `∑ |xᵢ| ≤ d/2` cut by `|xᵢ| ≤ 1`
(`crossPiece`); together they form `bccCell d = {|xᵢ| ≤ 1, ∑ |xᵢ| ≤ d/2}` (`crossBody`), which is the Voronoi cell of the
lattice `2ℤᵈ ∪ (2ℤᵈ + (1, …, 1))` (`bccCell_voronoi`) and tiles space by that lattice (`bccCell_cover`,
`bccCell_disjoint`). For `d = 3` it is the truncated octahedron `truncOct` at half the size (`truncOct_eq_bccCell`), the
convex hull of the 24 permutations of `(0, ±1, ±2)` (`truncOct_hull`); for `d = 4` it is the 24-cell, the convex hull of
the 24 permutations of `(±1, ±1, 0, 0)` (`bccCell_four`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Finset

section HalvesN

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}

/-- The point with parameters `s`. -/
def ptN (o : V) (a : Fin d → V) (s : Fin d → ℝ) : V := o + ∑ i, s i • a i

def parN (o : V) (a : Fin d → V) : Set V := {x | ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ x = ptN o a s}

/-- The first half: `∑ sᵢ ≤ d/2`. -/
def half1N (o : V) (a : Fin d → V) : Set V :=
  {x | ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∑ i, s i ≤ (d : ℝ) / 2 ∧ x = ptN o a s}

def half2N (o : V) (a : Fin d → V) : Set V :=
  {x | ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ (d : ℝ) / 2 ≤ ∑ i, s i ∧ x = ptN o a s}

/-- The point reflection through the centre `o + (∑ aᵢ) / 2`. -/
noncomputable def reflN (o : V) (a : Fin d → V) (x : V) : V := (2 : ℝ) • (o + (1 / 2 : ℝ) • ∑ i, a i) - x

theorem parN_eq_union (o : V) (a : Fin d → V) : parN o a = half1N o a ∪ half2N o a := by
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases h : ∑ i, s i ≤ (d : ℝ) / 2
    · exact Or.inl ⟨s, hs, h, rfl⟩
    · exact Or.inr ⟨s, hs, by linarith, rfl⟩
  · rintro (⟨s, hs, -, rfl⟩ | ⟨s, hs, -, rfl⟩) <;> exact ⟨s, hs, rfl⟩

theorem reflN_ptN (o : V) (a : Fin d → V) (s : Fin d → ℝ) : reflN o a (ptN o a s) = ptN o a (fun i => 1 - s i) := by
  simp only [reflN, ptN, sub_smul, one_smul, Finset.sum_sub_distrib]; module

lemma sum_one_sub (s : Fin d → ℝ) : ∑ i, (1 - s i) = (d : ℝ) - ∑ i, s i := by
  simp [Finset.sum_sub_distrib]

/-- **The second half is the point reflection of the first.** -/
theorem half2N_eq_reflN (o : V) (a : Fin d → V) : half2N o a = reflN o a '' half1N o a := by
  ext x; constructor
  · rintro ⟨s, hs, h, rfl⟩
    refine ⟨ptN o a (fun i => 1 - s i), ⟨fun i => 1 - s i, fun i => ⟨by linarith [(hs i).2], by linarith [(hs i).1]⟩,
      by rw [sum_one_sub]; linarith, rfl⟩, ?_⟩
    rw [reflN_ptN]; simp only [sub_sub_cancel]
  · rintro ⟨y, ⟨s, hs, h, rfl⟩, rfl⟩
    rw [reflN_ptN]
    exact ⟨fun i => 1 - s i, fun i => ⟨by linarith [(hs i).2], by linarith [(hs i).1]⟩, by rw [sum_one_sub]; linarith, rfl⟩

/-- The simplex `O, X₁, …, X_d` with each outer corner cut by the plane `λᵢ = 2/d`. -/
def cutSimplex (O : V) (X : Fin d → V) : Set V :=
  {x | ∃ l : Fin d → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ 2 / (d : ℝ)) ∧ ∑ i, l i ≤ 1 ∧ x = O + ∑ i, l i • (X i - O)}

/-- **The cut simplex is a half parallelotope**, with edges `(2/d)(Xᵢ - O)`. -/
theorem cutSimplex_eq_half1N (hd : 0 < d) (O : V) (X : Fin d → V) :
    cutSimplex O X = half1N O (fun i => (2 / (d : ℝ)) • (X i - O)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  ext x; constructor
  · rintro ⟨l, hl, h, rfl⟩
    refine ⟨fun i => (d : ℝ) / 2 * l i, fun i => ⟨mul_nonneg (by positivity) (hl i).1, ?_⟩, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hl i).2 (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
      rwa [show (d : ℝ) / 2 * (2 / d) = 1 by field_simp] at this
    · rw [← Finset.mul_sum]; nlinarith
    · simp only [ptN, smul_smul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; field_simp
  · rintro ⟨s, hs, h, rfl⟩
    refine ⟨fun i => 2 / (d : ℝ) * s i, fun i => ⟨mul_nonneg (by positivity) (hs i).1, ?_⟩, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hs i).2 (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
      linarith
    · rw [← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
      rwa [show 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 by field_simp] at this
    · simp only [ptN, smul_smul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring

/-- The lattice vector with integer coordinates `z`. -/
def latN (a : Fin d → V) (z : Fin d → ℤ) : V := ∑ i, (z i : ℝ) • a i

/-- **Cover**: every point lies in a lattice translate of one of the two halves. -/
theorem halvesN_cover (o : V) (a : Fin d → V) (hspan : ∀ x : V, ∃ s : Fin d → ℝ, x = ptN o a s) (x : V) :
    ∃ z : Fin d → ℤ, x - latN a z ∈ half1N o a ∪ half2N o a := by
  obtain ⟨s, rfl⟩ := hspan x
  refine ⟨fun i => ⌊s i⌋, ?_⟩
  rw [← parN_eq_union]
  refine ⟨fun i => Int.fract (s i), fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  simp only [ptN, latN, Int.fract, sub_smul, Finset.sum_sub_distrib]; abel

/-- The strict part of the first (`up = false`) or second (`up = true`) half. -/
def openHalfN (o : V) (a : Fin d → V) (up : Bool) : Set V :=
  {x | ∃ s : Fin d → ℝ, (∀ i, 0 < s i ∧ s i < 1) ∧
    (if up then (d : ℝ) / 2 < ∑ i, s i else ∑ i, s i < (d : ℝ) / 2) ∧ x = ptN o a s}

/-- **No overlap**: strict parts of two translated halves meet only if they are the same half of the same cell. -/
theorem halvesN_tile (o : V) (a : Fin d → V) (hind : ∀ c : Fin d → ℝ, ∑ i, c i • a i = 0 → ∀ i, c i = 0)
    (x : V) (z z' : Fin d → ℤ) (up up' : Bool) (h1 : x - latN a z ∈ openHalfN o a up)
    (h2 : x - latN a z' ∈ openHalfN o a up') : z = z' ∧ up = up' := by
  obtain ⟨s, hs, hu, e⟩ := h1
  obtain ⟨s', hs', hu', e'⟩ := h2
  have h0 : ∑ i, ((z i : ℝ) + s i - (z' i + s' i)) • a i = 0 := by
    have : latN a z + ptN o a s - (latN a z' + ptN o a s') = 0 := by rw [← e, ← e']; abel
    rw [← this]
    simp only [latN, ptN, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel
  have hc := hind _ h0
  have hz : ∀ i, z i = z' i := fun i =>
    int_eq_of_frac (s := s i) (s' := s' i) (by linarith [hc i]) (hs i).1 (hs i).2 (hs' i).1 (hs' i).2
  have hss : s = s' := funext fun i => by
    have h1 := hc i; have h2 := hz i
    have : (z i : ℝ) = z' i := by exact_mod_cast h2
    linarith
  subst hss
  refine ⟨funext hz, ?_⟩
  cases up <;> cases up' <;> simp_all <;> linarith

end HalvesN

/-! ## The cross-polytope and the body-centred cubic cell -/

section Cross

variable {d : ℕ}

/-- `{|xᵢ| ≤ 1, ∑ |xᵢ| ≤ d/2}`. -/
def bccCell (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, |x i| ≤ 1) ∧ ∑ i, |x i| ≤ (d : ℝ) / 2}

def sgnB (b : Bool) : ℝ := if b then -1 else 1

lemma sgnB_sq (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> simp [sgnB]

/-- The edges of the half cube in the orthant with signs `ε` (`true`: negative). -/
def orthStep (ε : Fin d → Bool) (i : Fin d) : Fin d → ℝ := Pi.single i (sgnB (ε i))

lemma ptN_orth (ε : Fin d → Bool) (s : Fin d → ℝ) (i : Fin d) : ptN 0 (orthStep ε) s i = sgnB (ε i) * s i := by
  simp [ptN, orthStep, Finset.sum_apply, Pi.single_apply, mul_comm]

lemma abs_sgnB_mul (b : Bool) {y : ℝ} (hy : 0 ≤ y) : |sgnB b * y| = y := by
  cases b <;> simp [sgnB, abs_of_nonneg hy]

/-- **The half cube of the orthant `ε` is the centre pyramid of the cross-polytope `∑ |xᵢ| ≤ d/2` over that orthant,
cut by `|xᵢ| ≤ 1`.** -/
theorem crossPiece (ε : Fin d → Bool) :
    half1N 0 (orthStep ε) = {x | (∀ i, 0 ≤ sgnB (ε i) * x i) ∧ ∑ i, |x i| ≤ (d : ℝ) / 2 ∧ ∀ i, |x i| ≤ 1} := by
  ext x; constructor
  · rintro ⟨s, hs, h, rfl⟩
    have ha : ∀ i, |ptN 0 (orthStep ε) s i| = s i := fun i => by rw [ptN_orth]; exact abs_sgnB_mul _ (hs i).1
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · rw [ptN_orth, ← mul_assoc, sgnB_sq, one_mul]; exact (hs i).1
    · simp only [ha]; exact h
    · rw [ha]; exact (hs i).2
  · rintro ⟨h1, h2, h3⟩
    have ha : ∀ i, sgnB (ε i) * x i = |x i| := fun i => by
      have := h1 i
      cases hε : ε i <;> simp only [hε, sgnB, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_mul] at this ⊢
      · exact (abs_of_nonneg this).symm
      · exact (abs_of_nonpos (by linarith)).symm
    refine ⟨fun i => |x i|, fun i => ⟨abs_nonneg _, h3 i⟩, h2, ?_⟩
    funext i
    rw [ptN_orth, ← ha i, ← mul_assoc, sgnB_sq, one_mul]

/-- **The `2ᵈ` half cubes together are the body-centred cubic cell.** -/
theorem crossBody : (⋃ ε : Fin d → Bool, half1N 0 (orthStep ε)) = bccCell d := by
  ext x
  simp only [Set.mem_iUnion, crossPiece]
  constructor
  · rintro ⟨ε, -, h2, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩
    refine ⟨fun i => decide (x i < 0), fun i => ?_, h2, h3⟩
    by_cases h : x i < 0
    · simp only [sgnB, h, decide_true, ite_true]; linarith
    · simp only [sgnB, h, decide_false, Bool.false_eq_true, ite_false]; linarith

/-- Two different half cubes of the body meet only on a coordinate hyperplane. -/
theorem crossBody_disjoint {ε ε' : Fin d → Bool} (h : ε ≠ ε') {x : Fin d → ℝ}
    (hx : x ∈ half1N 0 (orthStep ε)) (hx' : x ∈ half1N 0 (orthStep ε')) : ∃ i, x i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [crossPiece] at hx hx'
  have a := hx.1 i; have b := hx'.1 i
  refine ⟨i, ?_⟩
  cases hε : ε i <;> cases hε' : ε' i <;> simp only [hε, hε', sgnB, Bool.false_eq_true, ite_false, ite_true] at a b hi
  · exact absurd rfl hi
  · linarith
  · linarith
  · exact absurd rfl hi

/-- The body-centred cubic lattice `2ℤᵈ ∪ (2ℤᵈ + (1, …, 1))`. -/
def bccLat (d : ℕ) : Set (Fin d → ℝ) := {p | ∃ z : Fin d → ℤ, (∀ i, p i = 2 * z i) ∨ (∀ i, p i = 2 * z i + 1)}

lemma int_abs_le_sq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    nlinarith [sq_abs (z : ℝ)]

lemma odd_abs_ge (z : ℤ) : (1 : ℝ) ≤ |2 * (z : ℝ) + 1| := by
  have : (1 : ℤ) ≤ |2 * z + 1| := Int.one_le_abs (by omega)
  exact_mod_cast this

/-- **The body-centred cubic cell is the Voronoi cell of the body-centred cubic lattice**: the points at least as near
to `0` as to every other lattice point. -/
theorem bccCell_voronoi (d : ℕ) :
    bccCell d = {x | ∀ p ∈ bccLat d, ∑ i, x i ^ 2 ≤ ∑ i, (x i - p i) ^ 2} := by
  ext x; constructor
  · rintro ⟨h1, h2⟩ p ⟨z, hz | hz⟩
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [hz i]
      have hx := h1 i
      have a1 : x i * z i ≤ |x i| * |(z i : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
      have a2 := int_abs_le_sq (z i)
      nlinarith [abs_nonneg (z i : ℝ), abs_nonneg (x i)]
    · have key : ∀ i, 1 - 2 * |x i| ≤ (x i - p i) ^ 2 - x i ^ 2 := fun i => by
        have hx := h1 i
        have hp := odd_abs_ge (z i)
        rw [← hz i] at hp
        have a1 : x i * p i ≤ |x i| * |p i| := by rw [← abs_mul]; exact le_abs_self _
        nlinarith [sq_abs (p i), abs_nonneg (x i), mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hx),
          mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hp)]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) => key i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum] at hs
      linarith
  · intro hx
    constructor
    · intro i
      have e1 := hx (Pi.single i 2) ⟨Pi.single i 1, Or.inl fun j => by
        by_cases h : j = i <;> simp [Pi.single_apply, h]⟩
      have e2 := hx (Pi.single i (-2)) ⟨Pi.single i (-1), Or.inl fun j => by
        by_cases h : j = i <;> simp [Pi.single_apply, h]⟩
      have s1 : ∑ j, (x j - (Pi.single i (2 : ℝ) : Fin d → ℝ) j) ^ 2 - ∑ j, x j ^ 2 = 4 - 4 * x i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hj; simp [Pi.single_apply, hj]
        · simp
      have s2 : ∑ j, (x j - (Pi.single i (-2 : ℝ) : Fin d → ℝ) j) ^ 2 - ∑ j, x j ^ 2 = 4 + 4 * x i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hj; simp [Pi.single_apply, hj]
        · simp
      rw [abs_le]; constructor <;> linarith
    · have e := hx (fun i => if x i < 0 then -1 else 1) ⟨fun i => if x i < 0 then -1 else 0, Or.inr fun i => by
        by_cases h : x i < 0 <;> simp [h]; norm_num⟩
      have key : ∀ i, (x i - (if x i < 0 then (-1 : ℝ) else 1)) ^ 2 - x i ^ 2 = 1 - 2 * |x i| := fun i => by
        by_cases h : x i < 0
        · rw [if_pos h, abs_of_neg h]; ring
        · rw [if_neg h, abs_of_nonneg (not_lt.1 h)]; ring
      have hs : ∑ i, ((x i - (if x i < 0 then (-1 : ℝ) else 1)) ^ 2 - x i ^ 2) = ∑ i, (1 - 2 * |x i|) :=
        Finset.sum_congr rfl fun i _ => key i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum] at hs
      linarith

/-- **Cover**: every point lies in a lattice translate of the cell. -/
theorem bccCell_cover (x : Fin d → ℝ) : ∃ p ∈ bccLat d, x - p ∈ bccCell d := by
  set y : Fin d → ℝ := fun i => x i - 2 * round (x i / 2) with hy
  have hy1 : ∀ i, |y i| ≤ 1 := fun i => by
    have := abs_sub_round (x i / 2)
    rw [abs_le] at this ⊢
    simp only [hy]; constructor <;> linarith [this.1, this.2]
  by_cases h : ∑ i, |y i| ≤ (d : ℝ) / 2
  · refine ⟨fun i => 2 * round (x i / 2), ⟨fun i => round (x i / 2), Or.inl fun i => rfl⟩, ?_, ?_⟩
    · intro i; exact hy1 i
    · exact h
  · refine ⟨fun i => 2 * (round (x i / 2) + (if y i < 0 then -1 else 0) : ℤ) + 1,
      ⟨fun i => round (x i / 2) + (if y i < 0 then -1 else 0), Or.inr fun i => rfl⟩, ?_⟩
    have key : ∀ i, |(x - fun i => 2 * ((round (x i / 2) + (if y i < 0 then -1 else 0) : ℤ) : ℝ) + 1) i| = 1 - |y i| :=
      fun i => by
        have h1 := hy1 i
        rw [abs_le] at h1
        have e : x i = y i + 2 * round (x i / 2) := by simp only [hy]; ring
        simp only [Pi.sub_apply]
        by_cases hneg : y i < 0
        · rw [if_pos hneg, abs_of_neg hneg]; push_cast
          rw [abs_of_nonneg (by linarith [h1.1])]; linarith
        · rw [if_neg hneg, abs_of_nonneg (not_lt.1 hneg)]; push_cast
          rw [abs_of_nonpos (by linarith [h1.2])]; linarith
    constructor
    · intro i; rw [key]; linarith [abs_nonneg (y i)]
    · simp only [key, Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith

/-- **No overlap**: the strict parts of two translates of the cell meet only if the translates are the same. -/
theorem bccCell_disjoint {p p' : Fin d → ℝ} (hp : p ∈ bccLat d) (hp' : p' ∈ bccLat d) (x : Fin d → ℝ)
    (h1 : (∀ i, |x i - p i| < 1) ∧ ∑ i, |x i - p i| < (d : ℝ) / 2)
    (h2 : (∀ i, |x i - p' i| < 1) ∧ ∑ i, |x i - p' i| < (d : ℝ) / 2) : p = p' := by
  obtain ⟨z, hz⟩ := hp
  obtain ⟨z', hz'⟩ := hp'
  have tri : ∀ i, |p i - p' i| ≤ |x i - p i| + |x i - p' i| := fun i => by
    have := abs_sub_le (p i) (x i) (p' i); rwa [abs_sub_comm (p i) (x i)] at this
  have even : ∀ w : Fin d → ℤ, (∀ i, p i - p' i = 2 * w i) → p = p' := fun w hw => funext fun i => by
    have h3 := tri i; rw [hw i] at h3
    have h4 : |(2 * (w i : ℝ))| < 2 := by linarith [h1.1 i, h2.1 i]
    have h5 : |2 * w i| < 2 := by exact_mod_cast h4
    have h6 : w i = 0 := by rw [abs_lt] at h5; omega
    have := hw i; rw [h6] at this; simp at this; linarith
  have odd : ∀ w : Fin d → ℤ, (∀ i, p i - p' i = 2 * w i + 1) → p = p' := fun w hw => by
    exfalso
    have h3 : ∑ i : Fin d, (1 : ℝ) ≤ ∑ i, (|x i - p i| + |x i - p' i|) := Finset.sum_le_sum fun i _ => by
      have := odd_abs_ge (w i); rw [← hw i] at this; linarith [tri i]
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
    linarith [h1.2, h2.2]
  rcases hz with hz | hz <;> rcases hz' with hz' | hz'
  · exact even (fun i => z i - z' i) fun i => by rw [hz i, hz' i]; push_cast; ring
  · exact odd (fun i => z i - z' i - 1) fun i => by rw [hz i, hz' i]; push_cast; ring
  · exact odd (fun i => z i - z' i) fun i => by rw [hz i, hz' i]; push_cast; ring
  · exact even (fun i => z i - z' i) fun i => by rw [hz i, hz' i]; push_cast; ring

end Cross

/-! ## The truncated octahedron and the 24-cell by their corners -/

section Hull

variable {n : ℕ}

/-- The points with one coordinate `± c`, another `± (s - c)`, the rest `0`. -/
def capVerts (n : ℕ) (c s : ℝ) : Set (Fin n → ℝ) :=
  {v | ∃ i j, i ≠ j ∧ |v i| = c ∧ |v j| = s - c ∧ ∀ k, k ≠ i → k ≠ j → v k = 0}

def capBody (n : ℕ) (c s : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, |x i| ≤ c) ∧ ∑ i, |x i| ≤ s}

lemma capBody_convex (c s : ℝ) : Convex ℝ (capBody n c s) := by
  intro x hx y hy a b ha hb hab
  have key : ∀ i, |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨fun i => (key i).trans ?_, (Finset.sum_le_sum fun i _ => key i).trans ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left (hx.1 i) ha
    have e2 := mul_le_mul_of_nonneg_left (hy.1 i) hb
    have e3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e1 := mul_le_mul_of_nonneg_left hx.2 ha
    have e2 := mul_le_mul_of_nonneg_left hy.2 hb
    have e3 : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
    linarith

lemma capVerts_finite (c s : ℝ) : (capVerts n c s).Finite := by
  refine Set.Finite.subset (Set.Finite.pi' fun _ : Fin n => (Set.toFinite ({c, -c, s - c, -(s - c), 0} : Set ℝ))) ?_
  rintro v ⟨i, j, -, hi, hj, h0⟩ k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hki : k = i
  · subst hki; rcases abs_choice (v k) with h | h <;> rw [h] at hi
    · exact Or.inl hi
    · exact Or.inr (Or.inl (by linarith))
  · by_cases hkj : k = j
    · subst hkj; rcases abs_choice (v k) with h | h <;> rw [h] at hj
      · exact Or.inr (Or.inr (Or.inl hj))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h0 k hki hkj))))

/-- **A capped cross-polytope is the convex hull of its corners.** -/
theorem capBody_eq_hull (hn : 2 ≤ n) (c s : ℝ) (h1 : c ≤ s) (h2 : s ≤ 2 * c) :
    capBody n c s = convexHull ℝ (capVerts n c s) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    have hcl : IsClosed (convexHull ℝ (capVerts n c s)) :=
      Set.Finite.isClosed_convexHull ℝ (capVerts_finite c s)
    obtain ⟨f, t, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hnot
    set φ : Fin n → ℝ := fun i => f (Pi.single i 1) with hφ
    have hfv : ∀ v : Fin n → ℝ, f v = ∑ i, v i * φ i := fun v => by
      have hv' : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc f v = f (∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by rw [← hv']
        _ = _ := by simp [map_sum, map_smul, hφ]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image univ (fun i => |φ i|) univ_nonempty
    have hne : (univ.erase i1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨i2, hi2m, hi2⟩ := Finset.exists_max_image (univ.erase i1) (fun i => |φ i|) hne
    have h12 : i2 ≠ i1 := (Finset.mem_erase.1 hi2m).1
    set sg : ℝ → ℝ := fun u => if 0 ≤ u then 1 else -1 with hsg
    have sg_mul : ∀ u, sg u * u = |u| := fun u => by
      simp only [hsg]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.1 h)]; ring
    have sg_abs : ∀ u, |sg u| = 1 := fun u => by simp only [hsg]; split_ifs <;> simp
    set v : Fin n → ℝ := fun k => if k = i1 then c * sg (φ i1) else if k = i2 then (s - c) * sg (φ i2) else 0 with hv
    have hc : 0 ≤ c := by linarith
    have hvV : v ∈ capVerts n c s := by
      refine ⟨i1, i2, h12.symm, ?_, ?_, fun k hk1 hk2 => ?_⟩
      · simp only [hv, ite_true]; rw [abs_mul, sg_abs, mul_one, abs_of_nonneg hc]
      · simp only [hv, if_neg h12, ite_true]; rw [abs_mul, sg_abs, mul_one, abs_of_nonneg (by linarith)]
      · simp only [hv, if_neg hk1, if_neg hk2]
    have hfv' : f v = c * |φ i1| + (s - c) * |φ i2| := by
      rw [hfv, Fintype.sum_eq_add i1 i2 h12.symm]
      · simp only [hv, ite_true, if_neg h12]; rw [mul_assoc, sg_mul, mul_assoc, sg_mul]
      · rintro k ⟨hk1, hk2⟩; simp only [hv, if_neg hk1, if_neg hk2, zero_mul]
    have hlt := (hf v (subset_convexHull ℝ _ hvV)).trans hfx
    rw [hfv', hfv x] at hlt
    have b1 : ∑ i, x i * φ i ≤ ∑ i, |x i| * |φ i| :=
      Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
    have b2 : ∑ i, |x i| * |φ i| = |x i1| * |φ i1| + ∑ i ∈ univ.erase i1, |x i| * |φ i| :=
      (Finset.add_sum_erase univ _ (mem_univ i1)).symm
    have b3 : ∑ i ∈ univ.erase i1, |x i| * |φ i| ≤ (∑ i ∈ univ.erase i1, |x i|) * |φ i2| := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hi2 i hi) (abs_nonneg _)
    have b4 : |x i1| + ∑ i ∈ univ.erase i1, |x i| = ∑ i, |x i| := Finset.add_sum_erase univ (fun i => |x i|) (mem_univ i1)
    have b5 := hi1 i2 (mem_univ _)
    have b6 := hx.1 i1
    have b7 := hx.2
    have b8 : 0 ≤ ∑ i ∈ univ.erase i1, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    nlinarith [abs_nonneg (φ i2), abs_nonneg (x i1), mul_nonneg (sub_nonneg.2 b6) (sub_nonneg.2 b5),
      mul_nonneg (abs_nonneg (φ i2)) (sub_nonneg.2 (show ∑ i ∈ univ.erase i1, |x i| ≤ s - |x i1| by linarith))]
  · refine convexHull_min ?_ (capBody_convex c s)
    rintro v ⟨i, j, hij, hi, hj, h0⟩
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hki : k = i
      · rw [hki, hi]
      · by_cases hkj : k = j
        · rw [hkj, hj]; linarith
        · rw [h0 k hki hkj, abs_zero]; linarith
    · rw [Fintype.sum_eq_add i j hij]
      · rw [hi, hj]; linarith
      · rintro k ⟨hk1, hk2⟩; rw [h0 k hk1 hk2, abs_zero]

/-- **For `d = 4` the body-centred cubic cell is the 24-cell**: the convex hull of the 24 points with two coordinates
`± 1` and two `0` (the permutations of `(±1, ±1, 0, 0)`). -/
theorem bccCell_four : bccCell 4 = convexHull ℝ
    {v : Fin 4 → ℝ | ∃ i j, i ≠ j ∧ |v i| = 1 ∧ |v j| = 1 ∧ ∀ k, k ≠ i → k ≠ j → v k = 0} := by
  have h := capBody_eq_hull (n := 4) (by norm_num) 1 2 (by norm_num) (by norm_num)
  have e : capBody 4 1 2 = bccCell 4 := by ext x; simp only [capBody, bccCell, Set.mem_ofPred_eq]; norm_num
  rw [← e, h]; congr 1; ext v; simp only [capVerts, Set.mem_ofPred_eq]; norm_num

/-- **For `d = 3` the body-centred cubic cell is the truncated octahedron** (the O body `truncOct`, at half its size). -/
theorem truncOct_eq_bccCell : truncOct = (fun x : Fin 3 → ℝ => (2 : ℝ) • x) '' bccCell 3 := by
  ext x
  simp only [truncOct, bccCell, Set.mem_ofPred_eq, Set.mem_image, Fin.sum_univ_three]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(1 / 2 : ℝ) • x, ⟨fun i => ?_, ?_⟩, by ext i; simp⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; norm_num; linarith [h1 i]
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; norm_num; linarith
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; norm_num
    exact ⟨fun i => by linarith [h1 i], by linarith⟩

/-- **The truncated octahedron is the convex hull of the 24 permutations of `(0, ±1, ±2)`.** -/
theorem truncOct_hull : truncOct = convexHull ℝ
    {v : Fin 3 → ℝ | ∃ i j, i ≠ j ∧ |v i| = 2 ∧ |v j| = 1 ∧ ∀ k, k ≠ i → k ≠ j → v k = 0} := by
  have h := capBody_eq_hull (n := 3) (by norm_num) 2 3 (by norm_num) (by norm_num)
  have e : capBody 3 2 3 = truncOct := by
    ext x; simp only [capBody, truncOct, Set.mem_ofPred_eq, Fin.sum_univ_three]
  rw [← e, h]; congr 1; ext v; simp only [capVerts, Set.mem_ofPred_eq]; norm_num

end Hull

end DictoHeptahedraProof
