module

public import Mathlib
public import DictoHeptahedra.ConvexFan

@[expose] public section

/-!
# Convex solids whose faces are cut by diagonals (Theorems 7 and 8 of #126)

`ConvexFan.lean` treats a convex solid whose faces that are not triangles are cut from a point of the face. Here every
corner of a triangle is a corner of the solid: a face that is not a triangle is cut into triangles by diagonals.
`DiagSolid` is the paper's hypothesis: every corner is a corner of the solid, every triangle lies in a plane with the
whole solid on the side of the centre, two triangles in one plane have no common interior point, and every side of a
triangle is a side of another triangle. That the triangles of a face cover it is not assumed; it follows.

* `frame_conv`, `frame_flat`: a corner in the plane of a triangle lies beyond exactly one of its sides, and another
  triangle of the same face lies beyond one side of the triangle (otherwise a point of a side of the second would be
  strictly inside the first, or a corner of the first would not be a corner of the solid).
* `DiagSolid.closedFan`: the cones over the triangles form a closed fan. Across a side the other triangle is unique
  (`side_unique`) and its third corner is strictly on the other side of the wall (`side_neg`), also when the two triangles
  lie in one face. Two triangles that are not partners are separated by a form (`sep_core`): the difference of the two
  plane forms, or within a face the form of a side, turned a little about a corner when it vanishes on two corners.
* `DiagSolid.fills`: the build fills space. A convex lifting of the whole fan need not exist (the cube with its four side
  diagonals chosen cyclically has none), so the cover has two levels (`cover`): for a point `x` take the faces whose
  plane form is largest at `x`, and among their triangles one that maximises the height `dLift`. Within a face the height
  of a triangle is minus the sum, over the other triangles `s` of the face, of the form of the side of `s` beyond which
  the triangle lies; across a diagonal two heights differ by a positive multiple of the form of the diagonal
  (`lift_diff`), since every other triangle of the face has both on the same side.
* `DiagSolid.skin_GC`: Theorem 8, the bond network of skin `d` is the dual graph of the surface cut into `(d + 1)²` small
  triangles per triangle.
* `DiagSolids.lean`: the square pyramid with its base cut by a diagonal and the cube with its four side diagonals
  chosen cyclically are such solids (`pyr_diag`, `cyc_diag`).
* `CutSolid.lean`: the same for a solid whose faces are cut either way, some by diagonals and some from a point.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function

/-- **A convex solid with its faces cut into triangles by diagonals**, the centre `0` inside: corners `c`, triangles `L`
with three different corners, no two with the same corners. Every corner is a corner of the solid (`ext`: a plane touches
the solid there only). Triangle `t` has coordinate forms `w k` (`1` on its corner `k`, `0` on its other two corners), and
`w 0 + w 1 + w 2 = 1` is a plane with every corner on the side of the centre (`sup`: the plane of its face). Two triangles
in one plane have no common interior point (`disj`, stated for the cones over them). Every side of a triangle (opposite
its corner `k`) lies on another triangle that does not have corner `k` (`adj`). -/
structure DiagSolid {N nV : ℕ} (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) : Prop where
  inj : ∀ t, Injective (L t)
  ne : ∀ t t', (∀ i, ∃ j, L t' j = L t i) → t = t'
  ext : ∀ v, ∃ g : Pt3 →ₗ[ℝ] ℝ, g (c v) = 1 ∧ ∀ u, u ≠ v → g (c u) < 1
  sup : ∀ t, ∃ w : Fin 3 → Pt3 →ₗ[ℝ] ℝ, (∀ i k, w k (c (L t i)) = if i = k then 1 else 0) ∧
    ∀ v, (w 0 + w 1 + w 2) (c v) ≤ 1
  disj : ∀ t t' (f : Pt3 →ₗ[ℝ] ℝ), t ≠ t' → (∀ i, f (c (L t i)) = 1) → (∀ j, f (c (L t' j)) = 1) →
    ∀ μ ν : Pt3, (∀ i, 0 < μ i) → (∀ i, 0 < ν i) → cmap (fun i => c (L t i)) μ ≠ cmap (fun i => c (L t' i)) ν
  adj : ∀ t (k : Fin 3), ∃ t', (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k

/-- The form of the plane of triangle `t`. -/
def dPl {N : ℕ} (w : Fin N → Fin 3 → Pt3 →ₗ[ℝ] ℝ) (t : Fin N) : Pt3 →ₗ[ℝ] ℝ := w t 0 + w t 1 + w t 2

/-- A `DiagSolid` with its coordinate forms chosen. -/
structure DiagFrame {N nV : ℕ} (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV)
    (w : Fin N → Fin 3 → Pt3 →ₗ[ℝ] ℝ) : Prop where
  inj : ∀ t, Injective (L t)
  ne : ∀ t t', (∀ i, ∃ j, L t' j = L t i) → t = t'
  adj : ∀ t (k : Fin 3), ∃ t', (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k
  dual : ∀ t i k, w t k (c (L t i)) = if i = k then 1 else 0
  conv : ∀ t v, (∀ i, L t i ≠ v) → dPl w t (c v) < 1 ∨
    (dPl w t (c v) = 1 ∧ ∃ k, w t k (c v) < 0 ∧ ∀ i, i ≠ k → 0 < w t i (c v))
  flat : ∀ t t', t' ≠ t → (∀ j, dPl w t (c (L t' j)) = 1) → ∃ k, ∀ j, w t k (c (L t' j)) ≤ 0

private lemma swap_vals : ∀ k : Fin 3, Equiv.swap 2 k 0 ≠ k ∧ Equiv.swap 2 k 1 ≠ k ∧
    Equiv.swap 2 k 0 ≠ Equiv.swap 2 k 1 ∧ Equiv.swap 2 k 2 = k ∧
    ∀ i, i ≠ k → i = Equiv.swap 2 k 0 ∨ i = Equiv.swap 2 k 1 := by decide

private lemma sum_swap (F : Fin 3 → ℝ) (k : Fin 3) :
    F 0 + F 1 + F 2 = F (Equiv.swap 2 k 0) + F (Equiv.swap 2 k 1) + F k := by
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [show Equiv.swap (2 : Fin 3) 0 0 = 2 by decide, show Equiv.swap (2 : Fin 3) 0 1 = 1 by decide]; ring
  · rw [show Equiv.swap (2 : Fin 3) 1 0 = 0 by decide, show Equiv.swap (2 : Fin 3) 1 1 = 2 by decide]; ring
  · rw [show Equiv.swap (2 : Fin 3) 2 0 = 0 by decide, show Equiv.swap (2 : Fin 3) 2 1 = 1 by decide]

private lemma fin3_pig : ∀ a b k j : Fin 3, a ≠ b → a ≠ k → b ≠ k → j ≠ k → j = a ∨ j = b := by decide

private lemma fin3_other : ∀ k m : Fin 3, m ≠ k → ∃ n, n ≠ k ∧ n ≠ m ∧ ∀ i, i ≠ n → i = k ∨ i = m := by decide

private lemma fin3_third' : ∀ a b : Fin 3, a ≠ b → ∃ k, k ≠ a ∧ k ≠ b := by decide

private lemma perm_two : ∀ j0 j1 : Fin 3, j0 ≠ j1 → ∃ τ : Equiv.Perm (Fin 3), τ 0 = j0 ∧ τ 1 = j1 := by decide

/-- A positive `ε` that keeps `F + ε G` negative at every corner where `F` is negative. -/
private lemma exists_eps_neg {nV : ℕ} (F G : Pt3 →ₗ[ℝ] ℝ) (c : Fin nV → Pt3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v, F (c v) < 0 → F (c v) + ε * G (c v) < 0 := by
  have hterm : ∀ v, 0 ≤ (if F (c v) < 0 then |G (c v)| / (-F (c v)) else 0) := fun v => by
    split_ifs with h
    · exact div_nonneg (abs_nonneg _) (by linarith)
    · exact le_rfl
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ v, if F (c v) < 0 then |G (c v)| / (-F (c v)) else 0 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun v _ => hterm v
  have hε0 : 0 < 1 / (1 + S) := one_div_pos.2 (by linarith)
  refine ⟨1 / (1 + S), hε0, fun v hv => ?_⟩
  have h1 : |G (c v)| / (-F (c v)) ≤ S := by
    have := Finset.single_le_sum (fun u _ => hterm u) (Finset.mem_univ v)
    rw [← hS] at this
    simpa only [hv, ↓reduceIte] using this
  have h2 : |G (c v)| ≤ S * (-F (c v)) := (div_le_iff₀ (by linarith)).mp h1
  have hε : 1 / (1 + S) * (1 + S) = 1 := one_div_mul_cancel (by linarith)
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = 1 / (1 + S) := ⟨_, rfl⟩
  rw [← hεd] at hε hε0 ⊢
  have a : ε * G (c v) ≤ ε * |G (c v)| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
  have b : ε * |G (c v)| ≤ ε * (S * (-F (c v))) := mul_le_mul_of_nonneg_left h2 hε0.le
  have d : ε * F (c v) < 0 := mul_neg_of_pos_of_neg hε0 hv
  have hεS : ε * S = 1 - ε := by linarith
  have e2 : ε * (S * (-F (c v))) = -F (c v) + ε * F (c v) := by
    calc ε * (S * (-F (c v))) = (ε * S) * (-F (c v)) := by ring
      _ = (1 - ε) * (-F (c v)) := by rw [hεS]
      _ = -F (c v) + ε * F (c v) := by ring
  linarith

section

variable {N nV : ℕ} {c : Fin nV → Pt3} {L : Fin N → Fin 3 → Fin nV} {w : Fin N → Fin 3 → Pt3 →ₗ[ℝ] ℝ}

lemma dPl_apply (t : Fin N) (x : Pt3) : dPl w t x = w t 0 x + w t 1 x + w t 2 x := rfl

private lemma sum3 (F : Fin 3 → ℝ) (a b d : Fin 3) (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d) :
    F 0 + F 1 + F 2 = F a + F b + F d := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases d with rfl | rfl | rfl <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | ring

private lemma fin3_cov : ∀ a b d j : Fin 3, a ≠ b → a ≠ d → b ≠ d → j = a ∨ j = b ∨ j = d := by decide

/-- A positive `ε` that keeps `a + ε b` positive in three coordinates. -/
private lemma eps3 (a b : Fin 3 → ℝ) (ha : ∀ m, 0 < a m) : ∃ ε : ℝ, 0 < ε ∧ ∀ m, 0 < a m + ε * b m := by
  have hterm : ∀ m, 0 ≤ (|b m| + 1) / a m := fun m => div_nonneg (by positivity) (ha m).le
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ m, (|b m| + 1) / a m := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun m _ => hterm m
  have hε0 : 0 < 1 / (1 + S) := one_div_pos.2 (by linarith)
  refine ⟨1 / (1 + S), hε0, fun m => ?_⟩
  have h1 : (|b m| + 1) / a m ≤ S := by
    rw [hS]; exact Finset.single_le_sum (fun u _ => hterm u) (Finset.mem_univ m)
  have h2 : |b m| + 1 ≤ S * a m := (div_le_iff₀ (ha m)).mp h1
  have hε : 1 / (1 + S) * (1 + S) = 1 := one_div_mul_cancel (by linarith)
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = 1 / (1 + S) := ⟨_, rfl⟩
  rw [← hεd] at hε hε0 ⊢
  have p1 : -(ε * |b m|) ≤ ε * b m := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (b m)) hε0.le
    linarith
  have p2 : ε * (|b m| + 1) ≤ ε * (S * a m) := mul_le_mul_of_nonneg_left h2 hε0.le
  have hεS : ε * S = 1 - ε := by linarith
  have e2 : ε * (S * a m) = a m - ε * a m := by
    calc ε * (S * a m) = (ε * S) * a m := by ring
      _ = (1 - ε) * a m := by rw [hεS]
      _ = a m - ε * a m := by ring
  have p3 : 0 < ε * a m := mul_pos hε0 (ha m)
  nlinarith

section Frame

variable (hS : DiagSolid c L) (hd : ∀ t i k, w t k (c (L t i)) = if i = k then 1 else 0)

include hd in
lemma dual_coord (t : Fin N) (μ : Pt3) (k : Fin 3) : w t k (cmap (fun i => c (L t i)) μ) = μ k := by
  rw [lin_cmap]
  simp only [hd]
  rcases fin3_cases k with rfl | rfl | rfl <;> simp

include hd in
lemma dual_expand (t : Fin N) (x : Pt3) : cmap (fun i => c (L t i)) (fun m => w t m x) = x := by
  have hi : Indep fun i => c (L t i) := fun y hy => by
    funext k
    have h := dual_coord hd t y k
    rw [hy, map_zero] at h
    simpa using h.symm
  obtain ⟨μ, rfl⟩ := hi.surj x
  congr 1
  funext m
  exact dual_coord hd t μ m

include hd in
lemma dual_ev (t : Fin N) (g : Pt3 →ₗ[ℝ] ℝ) (x : Pt3) :
    g x = w t 0 x * g (c (L t 0)) + w t 1 x * g (c (L t 1)) + w t 2 x * g (c (L t 2)) := by
  have h := lin_cmap g (fun i => c (L t i)) (fun m => w t m x)
  rw [dual_expand hd t x] at h
  exact h

include hd in
lemma dual_pl (t : Fin N) (i : Fin 3) : dPl w t (c (L t i)) = 1 := by
  rw [dPl_apply]
  simp only [hd]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

include hS hd in
/-- A corner in the plane of a triangle, not a corner of it, lies beyond exactly one of its sides: otherwise it or a corner
of the triangle would not be a corner of the solid. -/
private lemma frame_conv (t : Fin N) (v : Fin nV) (hv : ∀ i, L t i ≠ v) (h1 : dPl w t (c v) = 1) :
    ∃ k, w t k (c v) < 0 ∧ ∀ i, i ≠ k → 0 < w t i (c v) := by
  have hB : ∃ k, w t k (c v) < 0 := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    obtain ⟨g, g1, g2⟩ := hS.ext v
    have e := dual_ev hd t g (c v)
    rw [g1] at e
    rw [dPl_apply] at h1
    have b0 := g2 _ (hv 0)
    have b1 := g2 _ (hv 1)
    have b2 := g2 _ (hv 2)
    have p0 := mul_nonneg (hall 0) (sub_nonneg.2 b0.le)
    have p1 := mul_nonneg (hall 1) (sub_nonneg.2 b1.le)
    have p2 := mul_nonneg (hall 2) (sub_nonneg.2 b2.le)
    have z0 : w t 0 (c v) * (1 - g (c (L t 0))) = 0 := by nlinarith
    have z1 : w t 1 (c v) * (1 - g (c (L t 1))) = 0 := by nlinarith
    have z2 : w t 2 (c v) * (1 - g (c (L t 2))) = 0 := by nlinarith
    have y0 : w t 0 (c v) = 0 := (mul_eq_zero.mp z0).resolve_right (by linarith)
    have y1 : w t 1 (c v) = 0 := (mul_eq_zero.mp z1).resolve_right (by linarith)
    have y2 : w t 2 (c v) = 0 := (mul_eq_zero.mp z2).resolve_right (by linarith)
    linarith
  obtain ⟨k, hk⟩ := hB
  refine ⟨k, hk, fun i hi => ?_⟩
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨d, hdi, hdk⟩ := fin3_third' i k hi
  obtain ⟨g, g1, g2⟩ := hS.ext (L t d)
  have e := dual_ev hd t g (c v)
  rw [sum3 (fun m => w t m (c v) * g (c (L t m))) i k d hi hdi.symm hdk.symm, g1] at e
  have hs := h1
  rw [dPl_apply, sum3 (fun m => w t m (c v)) i k d hi hdi.symm hdk.symm] at hs
  have bv := g2 v (fun h => hv d h.symm)
  have bi := g2 (L t i) (fun h => hdi ((hS.inj t h).symm))
  have bk := g2 (L t k) (fun h => hdk ((hS.inj t h).symm))
  nlinarith [mul_nonneg (neg_nonneg.2 hneg) (sub_nonneg.2 bi.le), mul_nonneg (neg_nonneg.2 hk.le) (sub_nonneg.2 bk.le)]

include hS hd in
/-- A point of a side of `t'` (positive weights on two of its corners) is not strictly inside a triangle `t` of the same
plane: pushed a little towards the third corner of `t'` it would be an interior point of both. -/
private lemma edge_in {t t' : Fin N} (hne : t' ≠ t) (hcop : ∀ j, dPl w t (c (L t' j)) = 1) {j1 j2 : Fin 3}
    (h12 : j1 ≠ j2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hin : ∀ m, 0 < w t m (x • c (L t' j1) + y • c (L t' j2))) : False := by
  obtain ⟨j3, h31, h32⟩ := fin3_third' j1 j2 h12
  obtain ⟨ε, hε, hεm⟩ := eps3 (fun m => w t m (x • c (L t' j1) + y • c (L t' j2)))
    (fun m => w t m (c (L t' j3))) hin
  refine hS.disj t t' (dPl w t) hne.symm (dual_pl hd t) hcop
    (fun m => w t m (x • c (L t' j1) + y • c (L t' j2) + ε • c (L t' j3)))
    (fun j => w t' j (x • c (L t' j1) + y • c (L t' j2) + ε • c (L t' j3))) (fun m => ?_) (fun j => ?_)
    (by rw [dual_expand hd, dual_expand hd])
  · have := hεm m
    rw [map_add, map_smul (w t m) ε, smul_eq_mul]
    exact this
  · simp only [map_add, map_smul, smul_eq_mul, hd]
    rcases fin3_cov j1 j2 j3 j h12 h31.symm h32.symm with e | e | e
    · rw [e]; simp [h12.symm, h31, hx]
    · rw [e]; simp [h12, h32, hy]
    · rw [e]; simp [h31.symm, h32.symm, hε]

include hS hd in
/-- Another triangle of the same face lies beyond one side of the triangle. -/
private lemma frame_flat (t t' : Fin N) (hne : t' ≠ t) (hcop : ∀ j, dPl w t (c (L t' j)) = 1) :
    ∃ k, ∀ j, w t k (c (L t' j)) ≤ 0 := by
  have hj0 : ∃ j0, ∀ i, L t i ≠ L t' j0 := by
    by_contra hall
    simp only [not_exists, not_forall, not_not] at hall
    exact hne (hS.ne t' t hall)
  obtain ⟨j0, hj0⟩ := hj0
  obtain ⟨k, hk, hpos⟩ := frame_conv hS hd t _ hj0 (hcop j0)
  refine ⟨k, fun j => ?_⟩
  by_cases hj : ∃ i, L t i = L t' j
  · obtain ⟨i, hi⟩ := hj
    by_cases hik : i = k
    · exfalso
      have hjj : j ≠ j0 := fun e => hj0 i (by rw [hi, e])
      refine edge_in hS hd hne hcop hjj (x := 1 - w t k (c (L t' j0))) (y := 1) (by linarith) one_pos fun m => ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hi, hd, hik]
      by_cases hm : k = m
      · rw [← hm]; simp only [ite_true]; linarith
      · have := hpos m (fun e => hm e.symm)
        simp only [hm, ite_false]; linarith
    · rw [← hi, hd]
      simp [hik]
  · have hjt : ∀ i, L t i ≠ L t' j := fun i hi => hj ⟨i, hi⟩
    obtain ⟨k', hk', hpos'⟩ := frame_conv hS hd t _ hjt (hcop j)
    by_cases hkk : k' = k
    · rw [← hkk]; exact hk'.le
    exfalso
    have hβ := hpos' k (fun e => hkk e.symm)
    have hα' := hpos k' hkk
    have hjj : j0 ≠ j := fun e => by
      rw [e] at hk
      linarith
    have hx : 0 < w t k (c (L t' j)) - w t k' (c (L t' j)) := by linarith
    have hy : 0 < w t k' (c (L t' j0)) - w t k (c (L t' j0)) := by linarith
    have ek : w t k ((w t k (c (L t' j)) - w t k' (c (L t' j))) • c (L t' j0) +
        (w t k' (c (L t' j0)) - w t k (c (L t' j0))) • c (L t' j)) =
        w t k' (c (L t' j0)) * w t k (c (L t' j)) - w t k (c (L t' j0)) * w t k' (c (L t' j)) := by
      simp only [map_add, map_smul, smul_eq_mul]; ring
    have ek' : w t k' ((w t k (c (L t' j)) - w t k' (c (L t' j))) • c (L t' j0) +
        (w t k' (c (L t' j0)) - w t k (c (L t' j0))) • c (L t' j)) =
        w t k' (c (L t' j0)) * w t k (c (L t' j)) - w t k (c (L t' j0)) * w t k' (c (L t' j)) := by
      simp only [map_add, map_smul, smul_eq_mul]; ring
    by_cases hΔ : 0 < w t k' (c (L t' j0)) * w t k (c (L t' j)) - w t k (c (L t' j0)) * w t k' (c (L t' j))
    · refine edge_in hS hd hne hcop hjj hx hy fun m => ?_
      by_cases hmk : m = k
      · rw [hmk, ek]; exact hΔ
      by_cases hmk' : m = k'
      · rw [hmk', ek']; exact hΔ
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_pos (mul_pos hx (hpos m hmk)) (mul_pos hy (hpos' m hmk'))
    · rw [not_lt] at hΔ
      obtain ⟨d, hdk, hdk'⟩ := fin3_third' k k' (fun e => hkk e.symm)
      obtain ⟨g, g1, g2⟩ := hS.ext (L t d)
      have e := dual_ev hd t g ((w t k (c (L t' j)) - w t k' (c (L t' j))) • c (L t' j0) +
        (w t k' (c (L t' j0)) - w t k (c (L t' j0))) • c (L t' j))
      rw [sum3 (fun m => w t m ((w t k (c (L t' j)) - w t k' (c (L t' j))) • c (L t' j0) +
        (w t k' (c (L t' j0)) - w t k (c (L t' j0))) • c (L t' j)) * g (c (L t m))) k k' d (fun e => hkk e.symm)
        hdk.symm hdk'.symm, g1, ek, ek'] at e
      have hs : dPl w t ((w t k (c (L t' j)) - w t k' (c (L t' j))) • c (L t' j0) +
          (w t k' (c (L t' j0)) - w t k (c (L t' j0))) • c (L t' j)) =
          (w t k (c (L t' j)) - w t k' (c (L t' j))) + (w t k' (c (L t' j0)) - w t k (c (L t' j0))) := by
        rw [map_add, map_smul, map_smul, hcop, hcop, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      rw [dPl_apply, sum3 (fun m => w t m ((w t k (c (L t' j)) - w t k' (c (L t' j))) • c (L t' j0) +
        (w t k' (c (L t' j0)) - w t k (c (L t' j0))) • c (L t' j))) k k' d (fun e => hkk e.symm)
        hdk.symm hdk'.symm, ek, ek'] at hs
      have eg : g ((w t k (c (L t' j)) - w t k' (c (L t' j))) • c (L t' j0) +
          (w t k' (c (L t' j0)) - w t k (c (L t' j0))) • c (L t' j)) =
          (w t k (c (L t' j)) - w t k' (c (L t' j))) * g (c (L t' j0)) +
          (w t k' (c (L t' j0)) - w t k (c (L t' j0))) * g (c (L t' j)) := by
        simp only [map_add, map_smul, smul_eq_mul]
      rw [eg] at e
      have b0 := g2 (L t' j0) (fun h => hj0 d h.symm)
      have bj := g2 (L t' j) (fun h => hjt d h.symm)
      have bk := g2 (L t k) (fun h => hdk ((hS.inj t h).symm))
      have bk' := g2 (L t k') (fun h => hdk' ((hS.inj t h).symm))
      nlinarith [mul_nonneg (neg_nonneg.2 hΔ) (sub_nonneg.2 bk.le), mul_nonneg (neg_nonneg.2 hΔ) (sub_nonneg.2 bk'.le),
        mul_pos hx (sub_pos.2 b0), mul_pos hy (sub_pos.2 bj)]

end Frame

lemma DiagSolid.frame (hS : DiagSolid c L) : ∃ w, DiagFrame c L w := by
  choose w hd hle using hS.sup
  have hle' : ∀ t v, dPl w t (c v) ≤ 1 := hle
  refine ⟨w, hS.inj, hS.ne, hS.adj, hd, fun t v hv => ?_, frame_flat hS hd⟩
  rcases (hle' t v).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, frame_conv hS hd t v hv h⟩

/-- Two triangles in one plane, one beyond a side of the other, have no common interior point: the form of that side
separates them. -/
lemma disj_of_sides (hd : ∀ t i k, w t k (c (L t i)) = if i = k then 1 else 0)
    (hflat : ∀ t t', t' ≠ t → (∀ j, (w t 0 + w t 1 + w t 2) (c (L t' j)) = 1) → ∃ k, ∀ j, w t k (c (L t' j)) ≤ 0)
    (t t' : Fin N) (f : Pt3 →ₗ[ℝ] ℝ) (hne' : t ≠ t') (h1 : ∀ i, f (c (L t i)) = 1) (h2 : ∀ j, f (c (L t' j)) = 1)
    (μ ν : Pt3) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    cmap (fun i => c (L t i)) μ ≠ cmap (fun i => c (L t' i)) ν := fun heq => by
  have hf : ∀ x, f x = dPl w t x := fun x => by
    rw [dual_ev hd t f x, h1, h1, h1, dPl_apply]; ring
  obtain ⟨k, hk⟩ := hflat t t' hne'.symm fun j => by
    have := h2 j
    rw [hf] at this
    exact this
  have a := dual_coord hd t μ k
  rw [heq, lin_cmap] at a
  nlinarith [hμ k, mul_nonpos_of_nonneg_of_nonpos (hν 0).le (hk 0), mul_nonpos_of_nonneg_of_nonpos (hν 1).le (hk 1),
    mul_nonpos_of_nonneg_of_nonpos (hν 2).le (hk 2)]

/-- A solid given with its coordinate forms, every triangle of a plane beyond one side of each other triangle of that
plane, is a `DiagSolid`. -/
theorem diagSolid_of_sides (hinj : ∀ t, Injective (L t)) (hne : ∀ t t', (∀ i, ∃ j, L t' j = L t i) → t = t')
    (hext : ∀ v, ∃ g : Pt3 →ₗ[ℝ] ℝ, g (c v) = 1 ∧ ∀ u, u ≠ v → g (c u) < 1)
    (hd : ∀ t i k, w t k (c (L t i)) = if i = k then 1 else 0) (hle : ∀ t v, (w t 0 + w t 1 + w t 2) (c v) ≤ 1)
    (hflat : ∀ t t', t' ≠ t → (∀ j, (w t 0 + w t 1 + w t 2) (c (L t' j)) = 1) → ∃ k, ∀ j, w t k (c (L t' j)) ≤ 0)
    (hadj : ∀ t (k : Fin 3), ∃ t', (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k) : DiagSolid c L :=
  ⟨hinj, hne, hext, fun t => ⟨w t, hd t, hle t⟩, disj_of_sides hd hflat, hadj⟩

lemma DiagFrame.coord (hD : DiagFrame c L w) (t : Fin N) (μ : Pt3) (k : Fin 3) :
    w t k (cmap (fun i => c (L t i)) μ) = μ k := by
  rw [lin_cmap]
  simp only [hD.dual]
  rcases fin3_cases k with rfl | rfl | rfl <;> simp

/-- The three corners of a triangle are independent. -/
lemma DiagFrame.indC (hD : DiagFrame c L w) (t : Fin N) : Indep fun i => c (L t i) := fun x hx => by
  funext k
  have h := hD.coord t x k
  rw [hx, map_zero] at h
  simpa using h.symm

/-- The forms `w t` give the coordinates of a point in the frame of the three corners of `t`. -/
lemma DiagFrame.expand (hD : DiagFrame c L w) (t : Fin N) (x : Pt3) :
    cmap (fun i => c (L t i)) (fun m => w t m x) = x := by
  obtain ⟨μ, rfl⟩ := (hD.indC t).surj x
  congr 1
  funext m
  exact hD.coord t μ m

/-- A linear form in the frame of triangle `t`, the corner `k` written last. -/
lemma DiagFrame.ev (hD : DiagFrame c L w) (t : Fin N) (k : Fin 3) (g : Pt3 →ₗ[ℝ] ℝ) (x : Pt3) :
    g x = w t (Equiv.swap 2 k 0) x * g (c (L t (Equiv.swap 2 k 0))) +
      w t (Equiv.swap 2 k 1) x * g (c (L t (Equiv.swap 2 k 1))) + w t k x * g (c (L t k)) := by
  have h := lin_cmap g (fun i => c (L t i)) (fun m => w t m x)
  rw [hD.expand t x] at h
  rw [h]
  exact sum_swap (fun m => w t m x * g (c (L t m))) k

lemma dPl_ev (t : Fin N) (k : Fin 3) (x : Pt3) :
    dPl w t x = w t (Equiv.swap 2 k 0) x + w t (Equiv.swap 2 k 1) x + w t k x := by
  rw [dPl_apply]
  exact sum_swap (fun m => w t m x) k

lemma DiagFrame.pl_self (hD : DiagFrame c L w) (t : Fin N) (i : Fin 3) : dPl w t (c (L t i)) = 1 := by
  rw [dPl_apply]
  simp only [hD.dual]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

lemma DiagFrame.pl_le (hD : DiagFrame c L w) (t : Fin N) (v : Fin nV) : dPl w t (c v) ≤ 1 := by
  by_cases h : ∃ i, L t i = v
  · obtain ⟨i, rfl⟩ := h
    exact (hD.pl_self t i).le
  · rcases hD.conv t v (fun i hi => h ⟨i, hi⟩) with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le

/-- Triangle `t'` lies in the plane of triangle `t`. -/
def Cop (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) (w : Fin N → Fin 3 → Pt3 →ₗ[ℝ] ℝ) (t t' : Fin N) : Prop :=
  ∀ j, dPl w t (c (L t' j)) = 1

lemma DiagFrame.cop_eq (hD : DiagFrame c L w) {t t' : Fin N} (h : Cop c L w t t') (x : Pt3) :
    dPl w t x = dPl w t' x := by
  have h' : ∀ j, dPl w t (c (L t' j)) = 1 := h
  have e := hD.ev t' 2 (dPl w t) x
  simp only [h', mul_one] at e
  rw [e, dPl_ev t' 2]

lemma DiagFrame.cop_symm (hD : DiagFrame c L w) {t t' : Fin N} (h : Cop c L w t t') : Cop c L w t' t := fun j => by
  rw [← hD.cop_eq h, hD.pl_self]

/-- A corner in the plane of `t` that is not a corner of `t` lies on no side line of `t`. -/
lemma DiagFrame.conv' (hD : DiagFrame c L w) (t : Fin N) (v : Fin nV) (hv : ∀ i, L t i ≠ v)
    (h1 : dPl w t (c v) = 1) (k : Fin 3) : w t k (c v) ≠ 0 := by
  rcases hD.conv t v hv with h | ⟨-, k0, a, b⟩
  · exact absurd h1 h.ne
  · by_cases hk : k = k0
    · rw [hk]; exact a.ne
    · exact (b k hk).ne'

/-- Such a corner lies beyond one side only. -/
lemma DiagFrame.neg_unique (hD : DiagFrame c L w) (t : Fin N) (v : Fin nV) (hv : ∀ i, L t i ≠ v)
    (h1 : dPl w t (c v) = 1) {k k' : Fin 3} (hk : w t k (c v) ≤ 0) (hk' : w t k' (c v) ≤ 0) : k = k' := by
  rcases hD.conv t v hv with h | ⟨-, k0, -, b⟩
  · exact absurd h1 h.ne
  · have e1 : k = k0 := by
      by_contra h
      exact absurd (b k h) (not_lt.2 hk)
    have e2 : k' = k0 := by
      by_contra h
      exact absurd (b k' h) (not_lt.2 hk')
    rw [e1, e2]

/-- Triangle `t'` has the two corners of side `k` of triangle `t`, and not its corner `k`. -/
def Side (L : Fin N → Fin 3 → Fin nV) (t : Fin N) (k : Fin 3) (t' : Fin N) : Prop :=
  (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k

lemma DiagFrame.side_third (hD : DiagFrame c L w) {t t' : Fin N} {k : Fin 3} (h : Side L t k t') :
    ∃ k', ∀ i, L t i ≠ L t' k' := by
  obtain ⟨s0, s1, s01, -, s3⟩ := swap_vals k
  obtain ⟨j0, hj0⟩ := h.1 _ s0
  obtain ⟨j1, hj1⟩ := h.1 _ s1
  have hj : j0 ≠ j1 := fun e => s01 (hD.inj t (by rw [← hj0, ← hj1, e]))
  obtain ⟨k', hk0, hk1⟩ := fin3_third' j0 j1 hj
  refine ⟨k', fun i hi => ?_⟩
  by_cases hik : i = k
  · exact h.2 k' (by rw [← hi, hik])
  · rcases s3 i hik with e | e
    · exact hk0 (hD.inj t' (by rw [← hi, e, hj0]))
    · exact hk1 (hD.inj t' (by rw [← hi, e, hj1]))

lemma DiagFrame.side_pos (hD : DiagFrame c L w) {t t' : Fin N} {k : Fin 3} (h : Side L t k t') {k' : Fin 3}
    (hk' : ∀ i, L t i ≠ L t' k') :
    (∀ i, i ≠ k → ∃ j, j ≠ k' ∧ L t' j = L t i) ∧ ∀ j, j ≠ k' → ∃ i, i ≠ k ∧ L t i = L t' j := by
  have h1 : ∀ i, i ≠ k → ∃ j, j ≠ k' ∧ L t' j = L t i := fun i hi => by
    obtain ⟨j, hj⟩ := h.1 i hi
    exact ⟨j, fun e => hk' i (by rw [← hj, e]), hj⟩
  refine ⟨h1, fun j hj => ?_⟩
  obtain ⟨s0, s1, s01, -, -⟩ := swap_vals k
  obtain ⟨j0, hj0, e0⟩ := h1 _ s0
  obtain ⟨j1, hj1, e1⟩ := h1 _ s1
  have hne : j0 ≠ j1 := fun e => s01 (hD.inj t (by rw [← e0, ← e1, e]))
  rcases fin3_pig j0 j1 k' j hne hj0 hj1 hj with e | e
  · exact ⟨_, s0, by rw [e, e0]⟩
  · exact ⟨_, s1, by rw [e, e1]⟩

/-- Across a side, the form of the side of one triangle is a multiple of the form of the side of the other. -/
lemma DiagFrame.side_factor (hD : DiagFrame c L w) {t t' : Fin N} {k : Fin 3} (h : Side L t k t') {k' : Fin 3}
    (hk' : ∀ i, L t i ≠ L t' k') (x : Pt3) : w t' k' x = w t k x * w t' k' (c (L t k)) := by
  obtain ⟨s0, s1, -, -, -⟩ := swap_vals k
  obtain ⟨j0, hj0, e0⟩ := (hD.side_pos h hk').1 _ s0
  obtain ⟨j1, hj1, e1⟩ := (hD.side_pos h hk').1 _ s1
  have e := hD.ev t k (w t' k') x
  rw [← e0, ← e1] at e
  simp only [hD.dual, hj0, hj1, ↓reduceIte, mul_zero, zero_add] at e
  exact e

/-- **Across a side the third corner of the other triangle is strictly on the other side**, also within a face. -/
lemma DiagFrame.side_neg (hD : DiagFrame c L w) {t t' : Fin N} {k : Fin 3} (h : Side L t k t') {k' : Fin 3}
    (hk' : ∀ i, L t i ≠ L t' k') : w t k (c (L t' k')) < 0 := by
  obtain ⟨s0, s1, -, -, s3⟩ := swap_vals k
  obtain ⟨hp1, hp2⟩ := hD.side_pos h hk'
  have hne : t' ≠ t := fun e => by
    subst e
    exact h.2 k rfl
  have c0 : dPl w t' (c (L t (Equiv.swap 2 k 0))) = 1 := by
    obtain ⟨j, -, e⟩ := hp1 _ s0
    rw [← e]; exact hD.pl_self t' j
  have c1 : dPl w t' (c (L t (Equiv.swap 2 k 1))) = 1 := by
    obtain ⟨j, -, e⟩ := hp1 _ s1
    rw [← e]; exact hD.pl_self t' j
  have e := hD.ev t k (dPl w t') (c (L t' k'))
  rw [hD.pl_self, c0, c1] at e
  have hS := dPl_ev (w := w) t k (c (L t' k'))
  have hy := hD.pl_le t' (L t k)
  rcases hD.conv t (L t' k') hk' with hlt | ⟨heq, k0, hk0, hpos⟩
  · by_contra hμ
    rw [not_lt] at hμ
    nlinarith [mul_nonneg hμ (sub_nonneg.2 hy)]
  · have hcop : ∀ j, dPl w t (c (L t' j)) = 1 := fun j => by
      by_cases hj : j = k'
      · rw [hj]; exact heq
      · obtain ⟨i, -, ei⟩ := hp2 j hj
        rw [← ei]; exact hD.pl_self t i
    obtain ⟨k1, hk1⟩ := hD.flat t t' hne hcop
    have hkk : k1 = k := by
      by_contra hne'
      obtain ⟨j, -, ej⟩ := hp1 k1 hne'
      have := hk1 j
      rw [ej, hD.dual] at this
      norm_num at this
    have hle := hk1 k'
    rw [hkk] at hle
    by_cases hk : k = k0
    · rw [hk]; exact hk0
    · exact absurd (hpos k hk) (not_lt.2 hle)

lemma DiagFrame.side_factor_neg (hD : DiagFrame c L w) {t t' : Fin N} {k : Fin 3} (h : Side L t k t') {k' : Fin 3}
    (hk' : ∀ i, L t i ≠ L t' k') : w t' k' (c (L t k)) < 0 := by
  have e := hD.side_factor h hk' (c (L t' k'))
  simp only [hD.dual, ite_true] at e
  have hn := hD.side_neg h hk'
  by_contra hF
  rw [not_lt] at hF
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le hF]

/-- **A side lies on one other triangle only.** -/
lemma DiagFrame.side_unique (hD : DiagFrame c L w) {t p t' : Fin N} {k : Fin 3} (h1 : Side L t k p)
    (h2 : Side L t k t') : p = t' := by
  by_contra hne
  obtain ⟨kp, hkp⟩ := hD.side_third h1
  obtain ⟨kt, hkt⟩ := hD.side_third h2
  obtain ⟨-, p2⟩ := hD.side_pos h1 hkp
  obtain ⟨q1, q2⟩ := hD.side_pos h2 hkt
  have hlab : L p kp ≠ L t' kt := fun e => hne (hD.ne p t' fun i => by
    by_cases hi : i = kp
    · exact ⟨kt, by rw [hi, e]⟩
    · obtain ⟨i', hi', ei⟩ := p2 i hi
      obtain ⟨j, -, ej⟩ := q1 i' hi'
      exact ⟨j, by rw [ej, ei]⟩)
  have hpt : Side L p kp t' := ⟨fun i hi => by
      obtain ⟨i', hi', ei⟩ := p2 i hi
      obtain ⟨j, -, ej⟩ := q1 i' hi'
      exact ⟨j, by rw [ej, ei]⟩, fun j hj => by
      by_cases hjk : j = kt
      · exact hlab (by rw [← hj, hjk])
      · obtain ⟨i, -, ei⟩ := q2 j hjk
        exact hkp i (by rw [ei, hj])⟩
  have hkt' : ∀ i, L p i ≠ L t' kt := fun i hi => by
    by_cases hik : i = kp
    · exact hlab (by rw [← hi, hik])
    · obtain ⟨i', -, ei⟩ := p2 i hik
      exact hkt i' (by rw [ei, hi])
  have a := hD.side_neg hpt hkt'
  have b := hD.side_factor h1 hkp (c (L t' kt))
  have hF := hD.side_factor_neg h1 hkp
  have hμ := hD.side_neg h2 hkt
  nlinarith [mul_pos_of_neg_of_neg hμ hF]

/-- Two triangles are separated by a form that is positive at corner `k` of the first, when the second does not have
both other corners of the first, and the form is strictly negative on the corners of the second that are not corners of
the first whenever it vanishes at both other corners of the first. -/
lemma DiagFrame.sep_core (hD : DiagFrame c L w) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) {t t' : Fin N}
    (F : Pt3 →ₗ[ℝ] ℝ) (k : Fin 3) (h0 : ∀ i, 0 ≤ F (c (L t i))) (hk : 0 < F (c (L t k)))
    (h' : ∀ j, F (c (L t' j)) ≤ 0)
    (hz : (∀ i, i ≠ k → F (c (L t i)) = 0) → ∀ j, (∀ i, L t i ≠ L t' j) → F (c (L t' j)) < 0)
    (hns : ¬ ∀ i, i ≠ k → ∃ j, L t' j = L t i) : SepPair (solidSteps c L r) t t' := by
  obtain ⟨-, -, -, -, s3⟩ := swap_vals k
  have scale : ∀ (G : Pt3 →ₗ[ℝ] ℝ) (n : Fin 3), (∀ i, 0 ≤ G (c (L t i))) → (∀ i, i ≠ n → 0 < G (c (L t i))) →
      (∀ j, G (c (L t' j)) ≤ 0) → SepPair (solidSteps c L r) t t' := fun G n g0 g1 g2 =>
    ⟨G, n, fun i => by
        simp only [solidSteps, map_smul, smul_eq_mul]
        exact mul_nonneg (hr _).le (g0 i),
      fun i hi => by
        simp only [solidSteps, map_smul, smul_eq_mul]
        exact mul_pos (hr _) (g1 i hi),
      fun j => by
        simp only [solidSteps, map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hr _).le (g2 j)⟩
  by_cases hp0 : 0 < F (c (L t (Equiv.swap 2 k 0)))
  · refine scale F (Equiv.swap 2 k 1) h0 (fun i hi => ?_) h'
    by_cases hik : i = k
    · rw [hik]; exact hk
    · rcases s3 i hik with e | e
      · rw [e]; exact hp0
      · exact absurd e hi
  by_cases hp1 : 0 < F (c (L t (Equiv.swap 2 k 1)))
  · refine scale F (Equiv.swap 2 k 0) h0 (fun i hi => ?_) h'
    by_cases hik : i = k
    · rw [hik]; exact hk
    · rcases s3 i hik with e | e
      · exact absurd e hi
      · rw [e]; exact hp1
  have z : ∀ i, i ≠ k → F (c (L t i)) = 0 := fun i hi => by
    rcases s3 i hi with e | e
    · rw [e]; exact le_antisymm (not_lt.1 hp0) (h0 _)
    · rw [e]; exact le_antisymm (not_lt.1 hp1) (h0 _)
  have hz' := hz z
  simp only [not_forall, not_exists, exists_prop] at hns
  obtain ⟨m, hmk, hm⟩ := hns
  obtain ⟨n, -, -, hn⟩ := fin3_other k m hmk
  obtain ⟨ε, hε, hεv⟩ := exists_eps_neg F (w t m) c
  refine scale (F + ε • w t m) n (fun i => ?_) (fun i hi => ?_) (fun j => ?_)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hD.dual]
    have := h0 i
    split_ifs <;> linarith
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hD.dual]
    rcases hn i hi with e | e
    · rw [e]
      split_ifs <;> linarith
    · rw [e]
      simp only [ite_true]
      have := h0 m
      linarith
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hj : ∃ i, L t i = L t' j
    · obtain ⟨i, hi⟩ := hj
      have him : i ≠ m := fun e => hm j (by rw [← hi, e])
      rw [← hi, hD.dual]
      simp only [him, ↓reduceIte, mul_zero, add_zero]
      rw [hi]
      exact h' j
    · exact (hεv _ (hz' j fun i hi => hj ⟨i, hi⟩)).le

/-- **Every convex solid with its faces cut by diagonals is a closed fan**, with the label checks of Theorem 8. -/
theorem DiagFrame.closedFan_aux (hD : DiagFrame c L w) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ (partner : Fin N → Fin 3 → Fin N) (σ σ' : Fin N → Fin 3 → Equiv.Perm (Fin 3)),
      ClosedFan (solidSteps c L r) partner σ σ' ∧ Labels partner σ σ' L := by
  have hex : ∀ t k, ∃ (t' : Fin N) (τ' : Equiv.Perm (Fin 3)), L t' (τ' 0) = L t (Equiv.swap 2 k 0) ∧
      L t' (τ' 1) = L t (Equiv.swap 2 k 1) ∧ (∀ i, L t i ≠ L t' (τ' 2)) ∧ (∀ j, L t' j ≠ L t k) := by
    intro t k
    obtain ⟨s0, s1, s01, -, s3⟩ := swap_vals k
    obtain ⟨t', hsh, hno⟩ := hD.adj t k
    obtain ⟨j0, hj0⟩ := hsh _ s0
    obtain ⟨j1, hj1⟩ := hsh _ s1
    have hj : j0 ≠ j1 := fun e => s01 (hD.inj t (by rw [← hj0, ← hj1, e]))
    obtain ⟨τ', h0, h1⟩ := perm_two j0 j1 hj
    refine ⟨t', τ', by rw [h0]; exact hj0, by rw [h1]; exact hj1, fun i hi => ?_, hno⟩
    by_cases hik : i = k
    · exact hno (τ' 2) (by rw [← hi, hik])
    · rcases s3 i hik with e | e
      · have := hD.inj t' ((hi.symm.trans (congrArg (L t) e)).trans (by rw [h0]; exact hj0.symm) :
          L t' (τ' 2) = L t' (τ' 0))
        exact absurd (τ'.injective this) (by decide)
      · have := hD.inj t' ((hi.symm.trans (congrArg (L t) e)).trans (by rw [h1]; exact hj1.symm) :
          L t' (τ' 2) = L t' (τ' 1))
        exact absurd (τ'.injective this) (by decide)
  choose partner σ' h0 h1 h2 hno using hex
  have hcont : ∀ t k i, i ≠ k → ∃ j, L (partner t k) j = L t i := fun t k i hi => by
    rcases (swap_vals k).2.2.2.2 i hi with h | h
    · exact ⟨σ' t k 0, by rw [h]; exact h0 t k⟩
    · exact ⟨σ' t k 1, by rw [h]; exact h1 t k⟩
  have hside : ∀ t k, Side L t k (partner t k) := fun t k => ⟨hcont t k, hno t k⟩
  have hind : ∀ t, Indep (solidSteps c L r t) := fun t x hx => by
    have e : cmap (solidSteps c L r t) x = cmap (fun i => c (L t i)) (fun i => x i * r (L t i)) := by
      simp only [cmap_eq_sum, solidSteps, smul_smul]
    rw [e] at hx
    have h := hD.indC t _ hx
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with h | h
    · exact h
    · exact absurd h (hr _).ne'
  have hpart : ∀ t t' k, t ≠ t' → (∀ j, j ≠ k → ∃ i, L t j = L t' i) → partner t k = t' :=
    fun t t' k hne hsh => by
      refine hD.side_unique (hside t k) ⟨fun i hi => let ⟨j, hj⟩ := hsh i hi; ⟨j, hj.symm⟩,
        fun j hj => hne (hD.ne t t' fun i => ?_)⟩
      by_cases hi : i = k
      · exact ⟨j, by rw [hi]; exact hj⟩
      · obtain ⟨j', hj'⟩ := hsh i hi
        exact ⟨j', hj'.symm⟩
  have hL : Labels partner (fun _ k => Equiv.swap 2 k) σ' L := by
    refine ⟨hD.inj, fun t k i hi => ?_, fun t k j => (h2 t k j).symm, hpart⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact h0 t k
    · exact h1 t k
    · exact absurd rfl hi
  refine ⟨partner, fun _ k => Equiv.swap 2 k, σ', ⟨hind, fun t k => (swap_vals k).2.2.2.1, ?_, ?_, ?_, ?_⟩, hL⟩
  · intro t k h
    exact h2 t k (σ' t k 2) (by rw [h])
  · intro t k k' h
    by_contra hkk
    obtain ⟨j, hj⟩ := hcont t k k' (fun e => hkk e.symm)
    exact hno t k' j (by rw [← h]; exact hj)
  · intro t k
    obtain ⟨μ, hμ⟩ := ((hD.indC t).perm (Equiv.swap 2 k)).surj (c (L (partner t k) (σ' t k 2)))
    have a1 := lin_cmap (w t k) ((fun i => c (L t i)) ∘ Equiv.swap 2 k) μ
    rw [hμ] at a1
    obtain ⟨s0, s1, -, s2, -⟩ := swap_vals k
    simp only [Function.comp_apply, hD.dual, s0, s1, s2, ↓reduceIte, mul_zero, zero_add,
      mul_one] at a1
    have hμ2 : μ 2 < 0 := by
      rw [← a1]
      exact hD.side_neg (hside t k) (h2 t k)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r (L (partner t k) (σ' t k 2)) := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by rw [hρ]; exact hr _
    have r0 := hr (L t (Equiv.swap 2 k 0))
    have r1 := hr (L t (Equiv.swap 2 k 1))
    have r2 := hr (L t (Equiv.swap 2 k 2))
    refine ⟨ρ * μ 0 / r (L t (Equiv.swap 2 k 0)), ρ * μ 1 / r (L t (Equiv.swap 2 k 1)),
      -(ρ * μ 2) / r (L t (Equiv.swap 2 k 2)), div_pos (by nlinarith) r2, ?_, ?_, ?_⟩
    · simp only [solidSteps]; rw [h0 t k]
    · simp only [solidSteps]; rw [h1 t k]
    · simp only [solidSteps]
      rw [← hρ, ← hμ, cmap_eq_sum, Fin.sum_univ_three]
      simp only [Function.comp_apply, smul_smul, smul_add]
      rw [div_mul_cancel₀ _ r0.ne', div_mul_cancel₀ _ r1.ne', div_mul_cancel₀ _ r2.ne']
      module
  · intro t t' hne hpart'
    have hns : ∀ k, ¬ ∀ i, i ≠ k → ∃ j, L t' j = L t i := fun k hsh => by
      by_cases hk : ∃ j, L t' j = L t k
      · exact hne (hD.ne t t' fun i => by
          by_cases hi : i = k
          · rw [hi]; exact hk
          · exact hsh i hi)
      · exact hpart' k (hD.side_unique (hside t k) ⟨hsh, fun j hj => hk ⟨j, hj⟩⟩)
    by_cases hcop : Cop c L w t t'
    · obtain ⟨k, hk⟩ := hD.flat t t' (Ne.symm hne) hcop
      refine hD.sep_core r hr (w t k) k (fun i => ?_) ?_ hk (fun _ j hj => ?_) (hns k)
      · rw [hD.dual]; split_ifs <;> norm_num
      · rw [hD.dual]; norm_num
      · exact lt_of_le_of_ne (hk j) (hD.conv' t _ hj (hcop j) k)
    · have hk : ∃ k, 0 < (dPl w t - dPl w t') (c (L t k)) := by
        by_contra hall
        simp only [not_exists, not_lt] at hall
        refine hcop (hD.cop_symm fun j => le_antisymm (hD.pl_le t' _) ?_)
        have := hall j
        rw [LinearMap.sub_apply, hD.pl_self] at this
        linarith
      obtain ⟨k, hk⟩ := hk
      refine hD.sep_core r hr (dPl w t - dPl w t') k (fun i => ?_) hk (fun j => ?_) (fun hz j hj => ?_) (hns k)
      · rw [LinearMap.sub_apply, hD.pl_self]
        linarith [hD.pl_le t' (L t i)]
      · rw [LinearMap.sub_apply, hD.pl_self]
        linarith [hD.pl_le t (L t' j)]
      · rw [LinearMap.sub_apply, hD.pl_self]
        have hle := hD.pl_le t (L t' j)
        by_contra hnot
        have h1 : dPl w t (c (L t' j)) = 1 := by linarith
        obtain ⟨s0, s1, -, -, -⟩ := swap_vals k
        have z0 := hz _ s0
        have z1 := hz _ s1
        rw [LinearMap.sub_apply, hD.pl_self] at z0 z1 hk
        have e := hD.ev t k (dPl w t') (c (L t' j))
        rw [hD.pl_self] at e
        have hS := dPl_ev (w := w) t k (c (L t' j))
        have hμ := hD.conv' t _ hj h1 k
        have y0 : dPl w t' (c (L t (Equiv.swap 2 k 0))) = 1 := by linarith
        have y1 : dPl w t' (c (L t (Equiv.swap 2 k 1))) = 1 := by linarith
        rw [y0, y1] at e
        have hprod : w t k (c (L t' j)) * (1 - dPl w t' (c (L t k))) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h | h
        · exact hμ h
        · linarith

/-! ## The cover -/

/-- The height of triangle `t` at `x`: minus the sum, over the other triangles `s` of its face (weight `e s t = 1`), of
the form of the side `m s t` of `s` beyond which `t` lies. -/
def dLift (w : Fin N → Fin 3 → Pt3 →ₗ[ℝ] ℝ) (m : Fin N → Fin N → Fin 3) (e : Fin N → Fin N → ℝ) (t : Fin N)
    (x : Pt3) : ℝ := -∑ s, e s t * w s (m s t) x

/-- Across a diagonal of a face the heights of the two triangles differ by a positive multiple of the form of the
diagonal. -/
lemma DiagFrame.lift_diff (hD : DiagFrame c L w) (m : Fin N → Fin N → Fin 3) (e : Fin N → Fin N → ℝ)
    (hm : ∀ s t, t ≠ s → Cop c L w s t → ∀ j, w s (m s t) (c (L t j)) ≤ 0)
    (he1 : ∀ s t, s ≠ t → Cop c L w s t → e s t = 1) (he0 : ∀ s t, ¬(s ≠ t ∧ Cop c L w s t) → e s t = 0)
    {t p : Fin N} {k : Fin 3} (h : Side L t k p) (hcop : Cop c L w t p) {kp : Fin 3} (hkp : ∀ i, L t i ≠ L p kp)
    (x : Pt3) : dLift w m e t x - dLift w m e p x = (1 - w p kp (c (L t k))) * w t k x := by
  have hpt : p ≠ t := fun e => by
    subst e
    exact h.2 k rfl
  obtain ⟨p1, p2⟩ := hD.side_pos h hkp
  have hcop' := hD.cop_symm hcop
  have mtp : m t p = k := by
    by_contra hne
    obtain ⟨j, -, ej⟩ := p1 _ hne
    have := hm t p hpt hcop j
    rw [ej, hD.dual] at this
    norm_num at this
  have mpt : m p t = kp := by
    by_contra hne
    obtain ⟨i, -, ei⟩ := p2 _ hne
    have := hm p t hpt.symm hcop' i
    rw [ei, hD.dual] at this
    norm_num at this
  have hiff : ∀ s, Cop c L w s t ↔ Cop c L w s p := fun s =>
    ⟨fun hs j => by rw [hD.cop_eq hs]; exact hcop j, fun hs j => by rw [hD.cop_eq hs]; exact hcop' j⟩
  have mst : ∀ s, s ≠ t → s ≠ p → Cop c L w s t → m s t = m s p := fun s hst hsp hs => by
    have hsp' : Cop c L w s p := (hiff s).1 hs
    have hex : ∃ i, i ≠ k ∧ ∀ j, L s j ≠ L t i := by
      by_contra hall
      simp only [not_exists, not_and, not_forall, not_not] at hall
      by_cases hk : ∃ j, L s j = L t k
      · exact hst (hD.ne t s fun i => by
          by_cases hi : i = k
          · rw [hi]; exact hk
          · exact hall i hi).symm
      · exact hsp (hD.side_unique h ⟨hall, fun j hj => hk ⟨j, hj⟩⟩).symm
    obtain ⟨i, hik, hi⟩ := hex
    obtain ⟨j, -, ej⟩ := p1 i hik
    have a1 := hm s t (Ne.symm hst) hs i
    have a2 := hm s p (Ne.symm hsp) hsp' j
    rw [ej] at a2
    exact hD.neg_unique s (L t i) hi (hs i) a1 a2
  have hsum : dLift w m e t x - dLift w m e p x =
      ∑ s, (e s p * w s (m s p) x - e s t * w s (m s t) x) := by
    simp only [dLift, Finset.sum_sub_distrib]; ring
  rw [hsum, Finset.sum_eq_add t p hpt.symm]
  · rw [he1 t p hpt.symm hcop, he0 t t (fun h => h.1 rfl), he0 p p (fun h => h.1 rfl), he1 p t hpt hcop', mtp, mpt,
      hD.side_factor h hkp x]
    ring
  · intro s _ hs
    by_cases hc : Cop c L w s t
    · rw [he1 s t hs.1 hc, he1 s p hs.2 ((hiff s).1 hc), mst s hs.1 hs.2 hc]; ring
    · rw [he0 s t (fun h => hc h.2), he0 s p (fun h => hc ((hiff s).2 h.2))]; ring
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The cones cover space.** For every point there is a triangle in whose frame its three coordinates are not
negative. -/
theorem DiagFrame.cover (hD : DiagFrame c L w) (hN : 0 < N) (x : Pt3) : ∃ t, ∀ k, 0 ≤ w t k x := by
  have hbe : ∀ s t, ∃ k : Fin 3, t ≠ s → Cop c L w s t → ∀ j, w s k (c (L t j)) ≤ 0 := fun s t => by
    by_cases h : t ≠ s ∧ Cop c L w s t
    · obtain ⟨k, hk⟩ := hD.flat s t h.1 h.2
      exact ⟨k, fun _ _ => hk⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose m hm using hbe
  have hee : ∀ s t, ∃ e : ℝ, (s ≠ t → Cop c L w s t → e = 1) ∧ (¬(s ≠ t ∧ Cop c L w s t) → e = 0) := fun s t => by
    by_cases h : s ≠ t ∧ Cop c L w s t
    · exact ⟨1, fun _ _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h, fun _ => rfl⟩
  choose e he1 he0 using hee
  obtain ⟨t0, -, ht0⟩ := Finset.exists_max_image Finset.univ (fun t => dPl w t x)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  classical
  obtain ⟨t, htm, ht⟩ := Finset.exists_max_image (Finset.univ.filter fun t => dPl w t x = dPl w t0 x)
    (fun t => dLift w m e t x) ⟨t0, by simp⟩
  have htx : dPl w t x = dPl w t0 x := (Finset.mem_filter.mp htm).2
  refine ⟨t, fun k => ?_⟩
  obtain ⟨p, hp⟩ := hD.adj t k
  have hside : Side L t k p := hp
  obtain ⟨kp, hkp⟩ := hD.side_third hside
  by_cases hcop : Cop c L w t p
  · have hmem : p ∈ Finset.univ.filter fun t => dPl w t x = dPl w t0 x := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← hD.cop_eq hcop, htx]⟩
    have h1 := ht p hmem
    have h2 := hD.lift_diff m e hm he1 he0 hside hcop hkp x
    have hF := hD.side_factor_neg hside hkp
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 1 - w p kp (c (L t k)) by linarith) hneg]
  · have h1 : dPl w p x ≤ dPl w t x := by
      rw [htx]; exact ht0 p (Finset.mem_univ _)
    obtain ⟨s0, s1, -, -, -⟩ := swap_vals k
    obtain ⟨p1, -⟩ := hD.side_pos hside hkp
    have c0 : dPl w p (c (L t (Equiv.swap 2 k 0))) = 1 := by
      obtain ⟨j, -, ej⟩ := p1 _ s0
      rw [← ej]; exact hD.pl_self p j
    have c1 : dPl w p (c (L t (Equiv.swap 2 k 1))) = 1 := by
      obtain ⟨j, -, ej⟩ := p1 _ s1
      rw [← ej]; exact hD.pl_self p j
    have e' := hD.ev t k (dPl w p) x
    rw [c0, c1] at e'
    have hS := dPl_ev (w := w) t k x
    have hy : dPl w p (c (L t k)) < 1 := by
      refine lt_of_le_of_ne (hD.pl_le p _) fun hy => hcop (hD.cop_symm fun i => ?_)
      by_cases hi : i = k
      · rw [hi]; exact hy
      · obtain ⟨j, -, ej⟩ := p1 i hi
        rw [← ej]; exact hD.pl_self p j
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_pos_of_neg_of_neg hneg (sub_neg.2 hy)]

theorem DiagFrame.cover_steps (hD : DiagFrame c L w) (hN : 0 < N) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) (x : Pt3) :
    ∃ t, ∃ μ : Pt3, (∀ i, 0 ≤ μ i) ∧ cmap (solidSteps c L r t) μ = x := by
  obtain ⟨t, ht⟩ := hD.cover hN x
  refine ⟨t, fun m => w t m x / r (L t m), fun i => div_nonneg (ht i) (hr _).le, ?_⟩
  have e := hD.expand t x
  rw [cmap_eq_sum] at e ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  simp only [solidSteps, smul_smul]
  rw [div_mul_cancel₀ _ (hr _).ne']

/-- **Every convex solid with its faces cut by diagonals is a closed fan** (the cone-adjacency hypothesis of Theorems 7
and 8), for every positive placement of its corners along their rays. -/
theorem DiagSolid.closedFan (hS : DiagSolid c L) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ partner σ σ', ClosedFan (solidSteps c L r) partner σ σ' :=
  let ⟨_, hD⟩ := hS.frame
  let ⟨partner, σ, σ', hF, _⟩ := hD.closedFan_aux r hr
  ⟨partner, σ, σ', hF⟩

/-- **Theorem 8 for every convex solid with its faces cut by diagonals**: the bond network of skin `d` is the dual graph
of the surface cut into `(d + 1)²` small triangles per triangle. -/
theorem DiagSolid.skin_GC (hS : DiagSolid c L) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) (d : ℕ) :
    Nonempty (bondGraph (solidSteps c L r) d ≃g gcGraph L (d + 1)) :=
  let ⟨_, hD⟩ := hS.frame
  let ⟨_, _, _, hF, hL⟩ := hD.closedFan_aux r hr
  bond_iso_gc hF hL d

/-- **The build of every convex solid with its faces cut by diagonals fills space**: every point lies in a piece or a
window piece, and two different members have disjoint interiors. -/
theorem DiagSolid.fills (hS : DiagSolid c L) (hN : 0 < N) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    FillsSpace (solidSteps c L r) := by
  obtain ⟨w, hD⟩ := hS.frame
  obtain ⟨partner, σ, σ', hF, -⟩ := hD.closedFan_aux r hr
  exact ⟨fill_cover _ (hD.cover_steps hN r hr), fun P Q hP hQ hPQ => fan_disjoint hF hP hQ hPQ⟩

end

end DictoHeptahedraProof
