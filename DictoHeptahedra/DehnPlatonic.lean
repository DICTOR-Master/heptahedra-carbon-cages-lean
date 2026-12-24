module

public import Mathlib
public import DictoHeptahedra.DehnCentre
public import DictoHeptahedra.Canon.Dehn4Simplex

@[expose] public section

/-!
# Proposition 4 of #126 for the centre tetrahedra of the icosahedron and of the dodecahedron

Library theorems, not compared. With `gold = (1 + √5)/2`:

* the centre tetrahedron of the icosahedron with corners the cyclic permutations of `(0, ±1, ±gold)` (centre `0` and
  the face `(0, 1, gold), (0, -1, gold), (gold, 0, 1)`) has Dehn invariant not zero: `dehn_centreI_ne_zero`;
* the centre tetrahedron of the dodecahedron with faces `⟨(1, 0, gold), x⟩ ≤ 5 gold + 5` and its images (centre `0`,
  the centre `(gold + 2, 0, 3 gold + 1)` of that face and the two ends `(0, ±(5 gold - 5), 5 gold)` of an edge of it)
  has Dehn invariant not zero: `dehn_centreD_ne_zero`.

Hence Proposition 4 for both (`centreI_cut_zero_iff`, `centreD_cut_zero_iff`).

Proof. The Dehn invariant of a tetrahedron given by its corners and face normals is the sum over its six edges of
length ⊗ angle (`IsTetraData.dehnSet_eq`, DICTO's Dehn Canon, PALOMAR-2026-11-20-000003). For the icosahedron's
tetrahedron the three edges from the centre have the angle `2π/5` and the three edges of the face the angle
`arccos c`, `c² = (2 - gold)/3` (half the dihedral angle of the icosahedron). For the dodecahedron's tetrahedron
five edges have the angles `2π/5`, `π/3`, `π/3`, `π/2`, `π/2` and the edge of the dodecahedron the angle `arccos c`,
`c² = (3 - gold)/5` (half the dihedral angle of the dodecahedron). `cos (4 arccos c)` is `1/9`, resp. `-3/5`, a
rational number other than `0, ±1/2, ±1`, so `arccos c` is not a rational multiple of `π` by Niven's theorem
(Mathlib `Real.niven`). So one angle only has to be shown irrational, and the method of independence at a prime
(Conway, Radin and Sadun; as in #96, reading-the-voids-lean, PALOMAR-2026-12-21-000041) is not needed here.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open scoped RealInnerProductSpace
open Set Module DehnCanon.Library TensorProduct

namespace DehnPlatonic

/-- The golden ratio. -/
noncomputable def gold : ℝ := (1 + √5) / 2

lemma h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

lemma g2 : gold ^ 2 = gold + 1 := by unfold gold; linear_combination (1 / 4) * h5
lemma g3 : gold ^ 3 = 2 * gold + 1 := by linear_combination (gold + 1) * g2
lemma g4 : gold ^ 4 = 3 * gold + 2 := by linear_combination (gold ^ 2 + gold + 2) * g2
lemma g_gt : 1 < gold := by
  have : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold gold; linarith
lemma g_lt : gold < 2 := by
  have : √5 < (3 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold gold; linarith

/-- Identities of polynomials in `gold`. -/
macro "gring" : tactic => `(tactic| first | ring1 | (ring_nf; simp only [g2, g3, g4]; ring1))

lemma inner33 (a b c x y z : ℝ) : ⟪(!₂[a, b, c] : R3), !₂[x, y, z]⟫ = a * x + b * y + c * z := by
  rw [inner3]; rfl

lemma r3_ex (x : R3) : ∃ a b c : ℝ, x = !₂[a, b, c] := by
  refine ⟨x 0, x 1, x 2, ?_⟩
  ext i
  rcases DehnCentre.fin3 i with rfl | rfl | rfl <;> rfl

/-! ### Angles -/

lemma class_zero {θ : ℝ} (q : ℚ) (h : θ = q * Real.pi) : (Submodule.Quotient.mk θ : Angle) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ((mem_ratPi_iff _).2 ⟨q, h⟩)

lemma arccos_fifth : Real.arccos ((gold - 1) / 2) = 2 * Real.pi / 5 := by
  have hc : Real.cos (2 * Real.pi / 5) = (gold - 1) / 2 := by
    have e : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [e, Real.cos_two_mul, Real.cos_pi_div_five]
    unfold gold; linear_combination (1 / 8) * h5
  rw [← hc, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

lemma arccos_half : Real.arccos (1 / 2) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Niven's theorem for an angle whose fourfold has a rational cosine. -/
lemma arccos_not_ratPi {c : ℝ} (q : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hq : 2 * (2 * c ^ 2 - 1) ^ 2 - 1 = (q : ℝ))
    (hbad : (q : ℝ) ∉ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ)) : Real.arccos c ∉ ratPi := by
  intro h
  obtain ⟨r, hr⟩ := (mem_ratPi_iff _).1 h
  have h4 : Real.cos (4 * Real.arccos c) = q := by
    have e : (4 : ℝ) * Real.arccos c = 2 * (2 * Real.arccos c) := by ring
    rw [e, Real.cos_two_mul, Real.cos_two_mul, Real.cos_arccos (by linarith) hc1, hq]
  have hn := niven (θ := 4 * Real.arccos c) ⟨4 * r, by rw [hr]; push_cast; ring⟩ ⟨q, h4⟩
  rw [h4] at hn
  exact hbad hn

/-- The cosine from the Gram numbers. -/
lemma gram_cos {d X Y c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hXY : 0 < X * Y) (h : d ^ 2 = c ^ 2 * (X * Y)) :
    d / √(X * Y) = c := by
  rw [div_eq_iff (Real.sqrt_pos.2 hXY).ne']
  have e := congrArg Real.sqrt h
  rwa [Real.sqrt_sq hd, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at e

/-- The angle class at the edge between the corners `k`, `l`, where the faces `i`, `j` meet. -/
lemma theta_of (n : Fin 4 → R3) {k l i j : Fin 4} (hf : ∀ m : Fin 4, (m ≠ k ∧ m ≠ l) ↔ (m = i ∨ m = j))
    {X Y d c : ℝ} (hX : 0 < X) (hY : 0 < Y) (hd : 0 ≤ d) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hxx : ⟪n i, n i⟫ = X) (hyy : ⟪n j, n j⟫ = Y) (hxy : ⟪n i, n j⟫ = -d) (h : d ^ 2 = c ^ 2 * (X * Y)) :
    theta (cone n ({k, l}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos c) : Angle) := by
  have hXY : 0 < X * Y := mul_pos hX hY
  have hne : X * Y ≠ d ^ 2 := by
    rw [h]; intro h'
    have : c ^ 2 < 1 := by nlinarith
    nlinarith
  rw [theta_pair_of_gram n (compl_pair_eq hf) hX hxx hyy hxy hne, gram_cos hd hc0 hXY h]

/-- A tetrahedron given by `IsTetraData` is the tetrahedron `tetra` of its corners. -/
lemma sol_eq_tetra {n p : Fin 4 → R3} {b w : Fin 4 → ℝ} (h : IsTetraData n p b w) :
    sol n b = tetra (p 0) (p 1) (p 2) (p 3) := by
  ext x
  constructor
  · intro hx
    have hnn := (h.mem_sol_iff x).1 hx
    have hs := h.sum_one x
    have hr := h.rebuild x
    rw [Fin.sum_univ_four] at hs hr
    refine ⟨_, _, _, hnn 1, hnn 2, hnn 3, by linarith [hnn 0], ?_⟩
    have e0 : w 0 * (b 0 - ⟪n 0, x⟫) = 1 - w 1 * (b 1 - ⟪n 1, x⟫) - w 2 * (b 2 - ⟪n 2, x⟫) - w 3 * (b 3 - ⟪n 3, x⟫) := by
      linarith
    rw [e0] at hr
    conv_lhs => rw [← hr]
    module
  · rintro ⟨a, c, d, ha, hc, hd, hs, rfl⟩
    rw [h.mem_sol_iff]
    intro m
    have e : w m * (b m - ⟪n m, p 0 + a • (p 1 - p 0) + c • (p 2 - p 0) + d • (p 3 - p 0)⟫) =
        (1 - a - c - d) * (w m * (b m - ⟪n m, p 0⟫)) + a * (w m * (b m - ⟪n m, p 1⟫)) +
          c * (w m * (b m - ⟪n m, p 2⟫)) + d * (w m * (b m - ⟪n m, p 3⟫)) := by
      simp only [inner_add_right, inner_smul_right, inner_sub_right]; ring
    rw [e, h.delta, h.delta, h.delta, h.delta]
    rcases DehnCentre.fin4 m with rfl | rfl | rfl | rfl <;> simp <;> linarith

/-! ### The icosahedron -/

noncomputable def nI : Fin 4 → R3 :=
  ![!₂[1, 0, gold + 1], !₂[1, -(gold + 1), -gold], !₂[1, gold + 1, -gold], !₂[-1, 0, 0]]
noncomputable def pI : Fin 4 → R3 := ![!₂[0, 0, 0], !₂[0, 1, gold], !₂[0, -1, gold], !₂[gold, 0, 1]]
noncomputable def bI : Fin 4 → ℝ := ![2 * gold + 1, 0, 0, 0]
noncomputable def wI : Fin 4 → ℝ := ![2 * gold - 3, (2 - gold) / 2, (2 - gold) / 2, gold - 1]

/-- Unfolds the data of a tetrahedron at explicit indices. -/
macro "unf" : tactic => `(tactic| simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner33])

lemma isTetraI : IsTetraData nI pI bI wI where
  w_pos := by
    intro m
    rcases DehnCentre.fin4 m with rfl | rfl | rfl | rfl <;> simp only [wI] <;> unf <;>
      nlinarith [g_gt, g_lt, g2]
  delta := by
    intro m k
    rcases DehnCentre.fin4 m with rfl | rfl | rfl | rfl <;> rcases DehnCentre.fin4 k with rfl | rfl | rfl | rfl <;>
      (first | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)]) <;> simp only [nI, pI, bI, wI] <;> unf <;> gring
  sum_one := by
    intro x
    obtain ⟨x0, x1, x2, rfl⟩ := r3_ex x
    rw [Fin.sum_univ_four]; simp only [nI, bI, wI]; unf; gring
  rebuild := by
    intro x
    obtain ⟨x0, x1, x2, rfl⟩ := r3_ex x
    rw [Fin.sum_univ_four]; simp only [nI, pI, bI, wI]; unf
    ext i
    rcases DehnCentre.fin3 i with rfl | rfl | rfl <;> simp <;> gring

lemma zero3 : (!₂[0, 0, 0] : R3) = 0 := by
  ext i
  rcases DehnCentre.fin3 i with rfl | rfl | rfl <;> rfl

/-- The cosine of half the dihedral angle of the icosahedron. -/
noncomputable def cI : ℝ := √((2 - gold) / 3)
lemma cI_sq : cI ^ 2 = (2 - gold) / 3 := Real.sq_sqrt (by linarith [g_lt])
lemma cI_nn : 0 ≤ cI := Real.sqrt_nonneg _
lemma cI_lt : cI < 1 := by
  by_contra h
  push Not at h
  nlinarith [cI_sq, g_gt]
lemma cI_irr : Real.arccos cI ∉ ratPi :=
  arccos_not_ratPi (1 / 9) cI_nn cI_lt.le (by rw [cI_sq]; push_cast; gring) (by push_cast; norm_num)

/-- Gram numbers of explicit normals. -/
macro "gram" : tactic => `(tactic| (simp only [nI]; unf; gring))

lemma hg1 : (0 : ℝ) < 4 * gold + 4 := by linarith [g_gt]
lemma hg2 : (0 : ℝ) < 3 * gold + 3 := by linarith [g_gt]
lemma hgc0 : (0 : ℝ) ≤ (gold - 1) / 2 := by linarith [g_gt]
lemma hgc1 : (gold - 1) / 2 < 1 := by linarith [g_lt]
lemma hgd : (0 : ℝ) ≤ 2 * gold := by linarith [g_gt]

lemma fifth_zero : (Submodule.Quotient.mk (Real.arccos ((gold - 1) / 2)) : Angle) = 0 := by
  rw [arccos_fifth]; exact class_zero (2 / 5) (by push_cast; ring)

theorem dehn_solI : dehnSet (sol nI bI) = edgeTerm (2 + 2 + 2) (Real.arccos cI) := by
  have t01 : theta (cone nI ({0, 1}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nI (i := 2) (j := 3) (by decide) (X := 4 * gold + 4) (Y := 1) (d := 1) (c := (gold - 1) / 2)
      hg1 one_pos zero_le_one hgc0 hgc1 (by gram) (by gram) (by gram) (by gring)]
    exact fifth_zero
  have t02 : theta (cone nI ({0, 2}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nI (i := 1) (j := 3) (by decide) (X := 4 * gold + 4) (Y := 1) (d := 1) (c := (gold - 1) / 2)
      hg1 one_pos zero_le_one hgc0 hgc1 (by gram) (by gram) (by gram) (by gring)]
    exact fifth_zero
  have t03 : theta (cone nI ({0, 3}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nI (i := 1) (j := 2) (by decide) (X := 4 * gold + 4) (Y := 4 * gold + 4) (d := 2 * gold)
      (c := (gold - 1) / 2) hg1 hg1 hgd hgc0 hgc1 (by gram) (by gram) (by gram) (by gring)]
    exact fifth_zero
  have t12 := theta_of nI (k := 1) (l := 2) (i := 0) (j := 3) (by decide) (X := 3 * gold + 3) (Y := 1) (d := 1)
    (c := cI) hg2 one_pos zero_le_one cI_nn cI_lt (by gram) (by gram) (by gram) (by rw [cI_sq]; gring)
  have t13 := theta_of nI (k := 1) (l := 3) (i := 0) (j := 2) (by decide) (X := 3 * gold + 3) (Y := 4 * gold + 4)
    (d := 2 * gold) (c := cI) hg2 hg1 hgd cI_nn cI_lt (by gram) (by gram) (by gram) (by rw [cI_sq]; gring)
  have t23 := theta_of nI (k := 2) (l := 3) (i := 0) (j := 1) (by decide) (X := 3 * gold + 3) (Y := 4 * gold + 4)
    (d := 2 * gold) (c := cI) hg2 hg1 hgd cI_nn cI_lt (by gram) (by gram) (by gram) (by rw [cI_sq]; gring)
  have d12 : dist (pI 1) (pI 2) = 2 := dist3 _ _ (by norm_num) (by
    show ((0 : ℝ) - 0) ^ 2 + (1 - (-1)) ^ 2 + (gold - gold) ^ 2 = 2 ^ 2
    ring)
  have d13 : dist (pI 1) (pI 3) = 2 := dist3 _ _ (by norm_num) (by
    show ((0 : ℝ) - gold) ^ 2 + (1 - 0) ^ 2 + (gold - 1) ^ 2 = 2 ^ 2
    gring)
  have d23 : dist (pI 2) (pI 3) = 2 := dist3 _ _ (by norm_num) (by
    show ((0 : ℝ) - gold) ^ 2 + (-1 - 0) ^ 2 + (gold - 1) ^ 2 = 2 ^ 2
    gring)
  rw [isTetraI.dehnSet_eq, sum_tetPairs]
  dsimp only
  rw [t01, t02, t03, t12, t13, t23, d12, d13, d23, tmul_zero, tmul_zero, tmul_zero, zero_add, zero_add, zero_add,
    ← add_tmul, ← add_tmul]
  rfl

/-! ### The dodecahedron -/

noncomputable def nD : Fin 4 → R3 := ![!₂[1, 0, gold], !₂[-1, 0, 0], !₂[1, -gold, 1 - gold], !₂[1, gold, 1 - gold]]
noncomputable def pD : Fin 4 → R3 :=
  ![!₂[0, 0, 0], !₂[gold + 2, 0, 3 * gold + 1], !₂[0, 5 * gold - 5, 5 * gold], !₂[0, 5 - 5 * gold, 5 * gold]]
noncomputable def bD : Fin 4 → ℝ := ![5 * gold + 5, 0, 0, 0]
noncomputable def wD : Fin 4 → ℝ := ![(2 - gold) / 5, (3 - gold) / 5, 1 / 10, 1 / 10]

lemma isTetraD : IsTetraData nD pD bD wD where
  w_pos := by
    intro m
    rcases DehnCentre.fin4 m with rfl | rfl | rfl | rfl <;> simp only [wD] <;> unf <;>
      nlinarith [g_gt, g_lt, g2]
  delta := by
    intro m k
    rcases DehnCentre.fin4 m with rfl | rfl | rfl | rfl <;> rcases DehnCentre.fin4 k with rfl | rfl | rfl | rfl <;>
      (first | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)]) <;> simp only [nD, pD, bD, wD] <;> unf <;> gring
  sum_one := by
    intro x
    obtain ⟨x0, x1, x2, rfl⟩ := r3_ex x
    rw [Fin.sum_univ_four]; simp only [nD, bD, wD]; unf; gring
  rebuild := by
    intro x
    obtain ⟨x0, x1, x2, rfl⟩ := r3_ex x
    rw [Fin.sum_univ_four]; simp only [nD, pD, bD, wD]; unf
    ext i
    rcases DehnCentre.fin3 i with rfl | rfl | rfl <;> simp <;> gring

/-- The cosine of half the dihedral angle of the dodecahedron. -/
noncomputable def cD : ℝ := √((3 - gold) / 5)
lemma cD_sq : cD ^ 2 = (3 - gold) / 5 := Real.sq_sqrt (by linarith [g_lt])
lemma cD_nn : 0 ≤ cD := Real.sqrt_nonneg _
lemma cD_lt : cD < 1 := by
  by_contra h
  push Not at h
  nlinarith [cD_sq, g_gt]
lemma cD_irr : Real.arccos cD ∉ ratPi :=
  arccos_not_ratPi (-3 / 5) cD_nn cD_lt.le (by rw [cD_sq]; push_cast; gring) (by push_cast; norm_num)

macro "gramD" : tactic => `(tactic| (simp only [nD]; unf; gring))

lemma hg3 : (0 : ℝ) < gold + 2 := by linarith [g_gt]
lemma hgd2 : (0 : ℝ) ≤ 2 * gold - 2 := by linarith [g_gt]

lemma third_zero : (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) = 0 := by
  rw [arccos_half]; exact class_zero (1 / 3) (by push_cast; ring)

lemma right_zero : (Submodule.Quotient.mk (Real.arccos 0) : Angle) = 0 := by
  rw [Real.arccos_zero]; exact class_zero (1 / 2) (by push_cast; ring)

theorem dehn_solD : dehnSet (sol nD bD) = edgeTerm (10 * gold - 10) (Real.arccos cD) := by
  have t01 : theta (cone nD ({0, 1}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nD (i := 2) (j := 3) (by decide) (X := 4) (Y := 4) (d := 2 * gold - 2) (c := (gold - 1) / 2)
      (by norm_num) (by norm_num) hgd2 hgc0 hgc1 (by gramD) (by gramD) (by gramD) (by gring)]
    exact fifth_zero
  have t02 : theta (cone nD ({0, 2}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nD (i := 1) (j := 3) (by decide) (X := 1) (Y := 4) (d := 1) (c := 1 / 2)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) (by gramD) (by gramD) (by gramD) (by norm_num)]
    exact third_zero
  have t03 : theta (cone nD ({0, 3}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nD (i := 1) (j := 2) (by decide) (X := 1) (Y := 4) (d := 1) (c := 1 / 2)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) (by gramD) (by gramD) (by gramD) (by norm_num)]
    exact third_zero
  have t12 : theta (cone nD ({1, 2}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nD (i := 0) (j := 3) (by decide) (X := gold + 2) (Y := 4) (d := 0) (c := 0)
      hg3 (by norm_num) le_rfl le_rfl one_pos (by gramD) (by gramD) (by gramD) (by ring)]
    exact right_zero
  have t13 : theta (cone nD ({1, 3}ᶜ : Set (Fin 4))) = 0 := by
    rw [theta_of nD (i := 0) (j := 2) (by decide) (X := gold + 2) (Y := 4) (d := 0) (c := 0)
      hg3 (by norm_num) le_rfl le_rfl one_pos (by gramD) (by gramD) (by gramD) (by ring)]
    exact right_zero
  have t23 := theta_of nD (k := 2) (l := 3) (i := 0) (j := 1) (by decide) (X := gold + 2) (Y := 1) (d := 1)
    (c := cD) hg3 one_pos zero_le_one cD_nn cD_lt (by gramD) (by gramD) (by gramD) (by rw [cD_sq]; gring)
  have d23 : dist (pD 2) (pD 3) = 10 * gold - 10 := dist3 _ _ (by linarith [g_gt]) (by
    show ((0 : ℝ) - 0) ^ 2 + (5 * gold - 5 - (5 - 5 * gold)) ^ 2 + (5 * gold - 5 * gold) ^ 2 = (10 * gold - 10) ^ 2
    ring)
  rw [isTetraD.dehnSet_eq, sum_tetPairs]
  dsimp only
  rw [t01, t02, t03, t12, t13, t23, d23, tmul_zero, tmul_zero, tmul_zero, tmul_zero, tmul_zero, zero_add, zero_add,
    zero_add, zero_add, zero_add]
  rfl

lemma inner_comb {u v w : R3} {a b d : ℝ} (h : a • u + b • v + d • w = 0) (z : R3) :
    a * ⟪z, u⟫ + b * ⟪z, v⟫ + d * ⟪z, w⟫ = 0 := by
  have e := congrArg (fun y : R3 => ⟪z, y⟫) h
  simp only [inner_add_right, inner_smul_right, inner_zero_right] at e
  exact e

end DehnPlatonic

open DehnPlatonic

/-- **The centre tetrahedron of the icosahedron has Dehn invariant not zero.** -/
theorem dehn_centreI_ne_zero :
    dehnSet (tetra (0 : R3) !₂[0, 1, gold] !₂[0, -1, gold] !₂[gold, 0, 1]) ≠ 0 := by
  have e : tetra (0 : R3) !₂[0, 1, gold] !₂[0, -1, gold] !₂[gold, 0, 1] = sol nI bI := by
    rw [sol_eq_tetra isTetraI, ← zero3]; rfl
  rw [e, dehn_solI]
  exact edgeTerm_ne_zero (by norm_num) cI_irr

/-- **The centre tetrahedron of the dodecahedron has Dehn invariant not zero.** -/
theorem dehn_centreD_ne_zero :
    dehnSet (tetra (0 : R3) !₂[gold + 2, 0, 3 * gold + 1] !₂[0, 5 * gold - 5, 5 * gold]
      !₂[0, 5 - 5 * gold, 5 * gold]) ≠ 0 := by
  have e : tetra (0 : R3) !₂[gold + 2, 0, 3 * gold + 1] !₂[0, 5 * gold - 5, 5 * gold]
      !₂[0, 5 - 5 * gold, 5 * gold] = sol nD bD := by
    rw [sol_eq_tetra isTetraD, ← zero3]; rfl
  rw [e, dehn_solD]
  exact edgeTerm_ne_zero (by linarith [g_gt]) cD_irr

/-- **Proposition 4 for the centre tetrahedron of the icosahedron.** -/
theorem centreI_cut_zero_iff {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (h₁₂ : c₁ + c₂ ≤ 1)
    (h₁₃ : c₁ + c₃ ≤ 1) (h₂₃ : c₂ + c₃ ≤ 1) :
    dehnSet (cutTetC (0 : R3) !₂[0, 1, gold] !₂[0, -1, gold] !₂[gold, 0, 1] c₁ c₂ c₃) = 0 ↔ c₁ + c₂ + c₃ = 1 := by
  refine dehn_cut_zero_iff _ _ _ _ (indep3 fun a b d h => ?_) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ dehn_centreI_ne_zero
  have e0 := inner_comb h !₂[1, 0, 0]
  have e1 := inner_comb h !₂[0, 1, 0]
  have e2 := inner_comb h !₂[0, 0, 1]
  rw [inner33, inner33, inner33] at e0 e1 e2
  have hd : d = 0 := by
    have : d * gold = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [g_gt])
  have hab : a + b = 0 := by
    have : (a + b) * gold = 0 := by rw [hd] at e2; linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [g_gt])
  exact ⟨by linarith, by linarith, hd⟩

/-- **Proposition 4 for the centre tetrahedron of the dodecahedron.** -/
theorem centreD_cut_zero_iff {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (h₁₂ : c₁ + c₂ ≤ 1)
    (h₁₃ : c₁ + c₃ ≤ 1) (h₂₃ : c₂ + c₃ ≤ 1) :
    dehnSet (cutTetC (0 : R3) !₂[gold + 2, 0, 3 * gold + 1] !₂[0, 5 * gold - 5, 5 * gold]
      !₂[0, 5 - 5 * gold, 5 * gold] c₁ c₂ c₃) = 0 ↔ c₁ + c₂ + c₃ = 1 := by
  refine dehn_cut_zero_iff _ _ _ _ (indep3 fun a b d h => ?_) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ dehn_centreD_ne_zero
  have e0 := inner_comb h !₂[1, 0, 0]
  have e1 := inner_comb h !₂[0, 1, 0]
  have e2 := inner_comb h !₂[0, 0, 1]
  rw [inner33, inner33, inner33] at e0 e1 e2
  have ha : a = 0 := by
    have : a * (gold + 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [g_gt])
  have hbd : b - d = 0 := by
    have : (b - d) * (5 * gold - 5) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [g_gt])
  have hbd' : b + d = 0 := by
    have : (b + d) * gold = 0 := by rw [ha] at e2; linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [g_gt])
  exact ⟨ha, by linarith, by linarith⟩

end DictoHeptahedraProof
