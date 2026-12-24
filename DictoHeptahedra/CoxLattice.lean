module

public import Mathlib
public import DictoHeptahedra.CoxBox

@[expose] public section

/-!
# The class-`(h, k)` lattice in a face: where the corners of a triangle can lie, and how many centres a face has

Lattice coordinates `(a, b)` (the point `a + b τ`), `T = h² + hk + k²`, barycentric coordinates `S = a (h + k) + b k`,
`R = b h - a k`, `U = T - S - R` (scaled by `T`). For a lattice unit triangle whose centre lies in the closed face:
every corner has all three coordinates at most `T` (`vert_le`: it lies in the face or just across one side), and two
corners never lie across two different sides (`cross_one`). The centres of the lattice unit triangles are the points
`(x, y)/3` with `x ≡ y ≢ 0 (mod 3)`; in the half-open parallelogram on two sides of the face there are exactly `2 T` of
them (`centres_box`), from `box_count`.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

def cT (h k : ℤ) : ℤ := h * h + h * k + k * k
def cS (h k a b : ℤ) : ℤ := a * (h + k) + b * k
def cR (h k a b : ℤ) : ℤ := b * h - a * k
/-- The norm of the lattice vector `(a, b)`. -/
def eN (a b : ℤ) : ℤ := a * a + a * b + b * b

lemma eN_ge (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : 1 ≤ eN a b := by
  unfold eN
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by tauto
    have := mul_self_pos.mpr ha
    nlinarith
  · have := mul_self_pos.mpr hb
    nlinarith [sq_nonneg (2 * a + b)]

/-- No point at distance `√3` (times the unit) from a point `(x, y) ≠ 0` behind the corner lies in the corner's angle. -/
lemma geo_a (T x y a b : ℤ) (hT : 0 < T) (hQ : T ≤ x * x + x * y + y * y) (hxy : x + y < 0) (ha : a ≤ 3 * x)
    (hb : b ≤ 3 * y) (hab : a * a + a * b + b * b = 3 * T) : False := by
  rcases le_or_gt x 0 with hx | hx
  · rcases le_or_gt y 0 with hy | hy
    · have h1 : 9 * (x * x) ≤ a * a := by nlinarith
      have h2 : 9 * (x * y) ≤ a * b := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (neg_nonneg.mpr hy),
        mul_nonneg (neg_nonneg.mpr (le_trans ha (by linarith : 3 * x ≤ 0))) (sub_nonneg.mpr hb)]
      have h3 : 9 * (y * y) ≤ b * b := by nlinarith
      nlinarith
    · have h1 : 9 * (x * x) ≤ a * a := by nlinarith
      have h2 : y * y + y * (x + y) < y * y := by nlinarith
      nlinarith [sq_nonneg (2 * b + a)]
  · have hy : y < 0 := by linarith
    have h1 : 9 * (y * y) ≤ b * b := by nlinarith
    have h2 : x * x + x * (x + y) < x * x := by nlinarith
    nlinarith [sq_nonneg (2 * a + b)]

/-- Two lattice points a unit apart do not lie across two different sides at a corner. -/
lemma geo_X (T s1 r1 s2 r2 m : ℤ) (hT : 0 < T) (h1 : s1 < 0) (h1' : 0 ≤ r1 + s1) (h2 : r2 < 0) (h2' : 0 ≤ s2 + r2)
    (hd : (s2 - s1) * (s2 - s1) + (s2 - s1) * (r2 - r1) + (r2 - r1) * (r2 - r1) = T) (hdet : s1 * r2 - s2 * r1 = T * m)
    (hp : T ≤ s1 * s1 + s1 * r1 + r1 * r1) : False := by
  have hdle : s1 * r2 - s2 * r1 ≤ 0 := by
    nlinarith [mul_nonneg h2' h1', mul_nonneg h1' (neg_nonneg.mpr h2.le),
    mul_nonneg h2' (neg_nonneg.mpr h1.le)]
  have hm : m ≤ 0 := by by_contra hm; push_neg at hm; nlinarith
  rcases eq_or_lt_of_le hm with hm0 | hm0
  · subst hm0
    have e1 : (s2 + r2) * r1 = 0 := by
      nlinarith [mul_nonneg h2' h1', mul_nonneg h1' (neg_nonneg.mpr h2.le),
      mul_nonneg h2' (neg_nonneg.mpr h1.le), mul_nonneg h2' (by linarith : (0 : ℤ) ≤ r1)]
    have e2 : (r1 + s1) * r2 = 0 := by
      nlinarith [mul_nonneg h2' h1', mul_nonneg h1' (neg_nonneg.mpr h2.le),
      mul_nonneg h2' (neg_nonneg.mpr h1.le), mul_nonneg h2' (by linarith : (0 : ℤ) ≤ r1)]
    have e3 : s2 + r2 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact h
      · linarith
    have e4 : r1 + s1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact h
      · linarith
    have hr1 : r1 = -s1 := by linarith
    have hr2 : r2 = -s2 := by linarith
    subst hr1 hr2
    nlinarith
  · have hm1 : m ≤ -1 := by omega
    nlinarith [sq_nonneg ((s2 - s1) - (r1 - r2)), mul_pos (neg_pos.mpr h1) (neg_pos.mpr h2),
      mul_nonneg h2' (neg_nonneg.mpr h2.le), mul_nonneg h1' (neg_nonneg.mpr h1.le)]

section Lattice

variable (h k : ℤ)

/-- **The corners of a triangle with centre in the face**: all coordinates at most `T`. `(x, y)` three times the
centre, `(a, b)` a corner. -/
theorem vert_le (hT : 0 < cT h k) (a b x y : ℤ) (hN : eN (3 * a - x) (3 * b - y) = 3) (h0 : 0 ≤ cS h k x y)
    (h1 : 0 ≤ cR h k x y) (h2 : cS h k x y + cR h k x y ≤ 3 * cT h k) :
    0 ≤ cS h k a b + cR h k a b ∧ cS h k a b ≤ cT h k ∧ cR h k a b ≤ cT h k := by
  unfold eN at hN
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hh; push_neg at hh; simp [cS, cR, hh.1, hh.2] at hc
    have := eN_ge a b hne
    refine geo_a (cT h k) (cS h k a b) (cR h k a b) (3 * cS h k a b - cS h k x y) (3 * cR h k a b - cR h k x y) hT ?_ hc
      (by linarith) (by linarith) ?_
    · have e : cS h k a b * cS h k a b + cS h k a b * cR h k a b + cR h k a b * cR h k a b = cT h k * eN a b := by
        unfold cS cR cT eN; ring
      rw [e]; nlinarith
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
  · by_contra hc
    push_neg at hc
    have hne : a - h ≠ 0 ∨ b - k ≠ 0 := by
      by_contra hh; push_neg at hh
      have ha : a = h := by linarith [hh.1]
      have hb : b = k := by linarith [hh.2]
      subst ha hb; unfold cS cT at hc; nlinarith
    have := eN_ge _ _ hne
    refine geo_a (cT h k) (cR h k a b) (cT h k - cS h k a b - cR h k a b) (3 * cR h k a b - cR h k x y)
      (3 * (cT h k - cS h k a b - cR h k a b) - (3 * cT h k - cS h k x y - cR h k x y)) hT ?_ (by linarith)
      (by linarith) (by linarith) ?_
    · have e : cR h k a b * cR h k a b + cR h k a b * (cT h k - cS h k a b - cR h k a b) +
          (cT h k - cS h k a b - cR h k a b) * (cT h k - cS h k a b - cR h k a b) = cT h k * eN (a - h) (b - k) := by
        unfold cS cR cT eN; ring
      rw [e]; nlinarith
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
  · by_contra hc
    push_neg at hc
    have hne : a + k ≠ 0 ∨ b - h - k ≠ 0 := by
      by_contra hh; push_neg at hh
      have ha : a = -k := by linarith [hh.1]
      have hb : b = h + k := by linarith [hh.2]
      subst ha hb; unfold cR cT at hc; nlinarith
    have := eN_ge _ _ hne
    refine geo_a (cT h k) (cT h k - cS h k a b - cR h k a b) (cS h k a b)
      (3 * (cT h k - cS h k a b - cR h k a b) - (3 * cT h k - cS h k x y - cR h k x y)) (3 * cS h k a b - cS h k x y)
      hT ?_ (by linarith) (by linarith) (by linarith) ?_
    · have e : (cT h k - cS h k a b - cR h k a b) * (cT h k - cS h k a b - cR h k a b) +
          (cT h k - cS h k a b - cR h k a b) * cS h k a b + cS h k a b * cS h k a b =
          cT h k * eN (a + k) (b - h - k) := by
        unfold cS cR cT eN; ring
      rw [e]; nlinarith
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN

/-- **Two corners of a triangle are not across two different sides**: if `p` is across the side `S = 0`, a corner `q` a
unit away is not across `R = 0` or `U = 0`; and cyclically. Each point is assumed in the face or across one side. -/
theorem cross_one (hT : 0 < cT h k) (a b a' b' : ℤ) (hN : eN (a' - a) (b' - b) = 1)
    (p1 : 0 ≤ cS h k a b + cR h k a b) (p2 : cS h k a b ≤ cT h k) (p3 : cR h k a b ≤ cT h k)
    (q1 : 0 ≤ cS h k a' b' + cR h k a' b') (q2 : cS h k a' b' ≤ cT h k) (q3 : cR h k a' b' ≤ cT h k) :
    (cS h k a b < 0 → 0 ≤ cR h k a' b' ∧ cS h k a' b' + cR h k a' b' ≤ cT h k) ∧
    (cR h k a b < 0 → 0 ≤ cS h k a' b' ∧ cS h k a' b' + cR h k a' b' ≤ cT h k) ∧
    (cT h k < cS h k a b + cR h k a b → 0 ≤ cS h k a' b' ∧ 0 ≤ cR h k a' b') := by
  unfold eN at hN
  have key : ∀ s1 r1 s2 r2 m n : ℤ, s1 < 0 → 0 ≤ r1 + s1 → r2 < 0 → 0 ≤ s2 + r2 →
      (s2 - s1) * (s2 - s1) + (s2 - s1) * (r2 - r1) + (r2 - r1) * (r2 - r1) = cT h k → s1 * r2 - s2 * r1 = cT h k * m →
      s1 * s1 + s1 * r1 + r1 * r1 = cT h k * n → 1 ≤ n → False := by
    intro s1 r1 s2 r2 m n a1 a2 a3 a4 a5 a6 a7 a8
    exact geo_X (cT h k) s1 r1 s2 r2 m hT a1 a2 a3 a4 a5 a6 (by rw [a7]; nlinarith)
  -- the six cases: corner A0 (S, R), corner A1 (R, U), corner A2 (U, S), each in both orders
  refine ⟨fun hs => ⟨?_, ?_⟩, fun hr => ⟨?_, ?_⟩, fun hu => ⟨?_, ?_⟩⟩
  · by_contra hc; push_neg at hc
    refine key (cS h k a b) (cR h k a b) (cS h k a' b') (cR h k a' b') (a * b' - a' * b) (eN a b) hs (by linarith) hc
      (by linarith) ?_ ?_ ?_ (eN_ge a b ?_)
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
    · unfold cS cR cT; ring
    · unfold cS cR cT eN; ring
    · by_contra hh; push_neg at hh; simp [cS, hh.1, hh.2] at hs
  · -- q across U = 0, p across S = 0: corner A2, coordinates (U, S), q first
    by_contra hc; push_neg at hc
    refine key (cT h k - cS h k a' b' - cR h k a' b') (cS h k a' b') (cT h k - cS h k a b - cR h k a b) (cS h k a b)
      ((a' + k) * (b - h - k) - (a + k) * (b' - h - k)) (eN (a' + k) (b' - h - k)) (by linarith) (by linarith) hs
      (by linarith) ?_ ?_ ?_ (eN_ge _ _ ?_)
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
    · unfold cS cR cT; ring
    · unfold cS cR cT eN; ring
    · by_contra hh; push_neg at hh
      have ha : a' = -k := by linarith [hh.1]
      have hb : b' = h + k := by linarith [hh.2]
      subst ha hb; unfold cS cR cT at hc; nlinarith
  · by_contra hc; push_neg at hc
    refine key (cS h k a' b') (cR h k a' b') (cS h k a b) (cR h k a b) (a' * b - a * b') (eN a' b') hc (by linarith) hr
      (by linarith) ?_ ?_ ?_ (eN_ge a' b' ?_)
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
    · unfold cS cR cT; ring
    · unfold cS cR cT eN; ring
    · by_contra hh; push_neg at hh; simp [cS, hh.1, hh.2] at hc
  · -- p across R = 0, q across U = 0: corner A1, coordinates (R, U)
    by_contra hc; push_neg at hc
    refine key (cR h k a b) (cT h k - cS h k a b - cR h k a b) (cR h k a' b') (cT h k - cS h k a' b' - cR h k a' b')
      ((a - h) * (b' - k) - (a' - h) * (b - k)) (eN (a - h) (b - k)) hr (by linarith) (by linarith) (by linarith)
      ?_ ?_ ?_ (eN_ge _ _ ?_)
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
    · unfold cS cR cT; ring
    · unfold cS cR cT eN; ring
    · by_contra hh; push_neg at hh
      have ha : a = h := by linarith [hh.1]
      have hb : b = k := by linarith [hh.2]
      subst ha hb; unfold cR at hr; nlinarith
  · -- p across U = 0, q across S = 0: corner A2, coordinates (U, S)
    by_contra hc; push_neg at hc
    refine key (cT h k - cS h k a b - cR h k a b) (cS h k a b) (cT h k - cS h k a' b' - cR h k a' b') (cS h k a' b')
      ((a + k) * (b' - h - k) - (a' + k) * (b - h - k)) (eN (a + k) (b - h - k)) (by linarith) (by linarith) hc
      (by linarith) ?_ ?_ ?_ (eN_ge _ _ ?_)
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
    · unfold cS cR cT; ring
    · unfold cS cR cT eN; ring
    · by_contra hh; push_neg at hh
      have ha : a = -k := by linarith [hh.1]
      have hb : b = h + k := by linarith [hh.2]
      subst ha hb; unfold cS cR cT at hu; nlinarith
  · -- p across U = 0, q across R = 0: corner A1, coordinates (R, U), q first
    by_contra hc; push_neg at hc
    refine key (cR h k a' b') (cT h k - cS h k a' b' - cR h k a' b') (cR h k a b) (cT h k - cS h k a b - cR h k a b)
      ((a' - h) * (b - k) - (a - h) * (b' - k)) (eN (a' - h) (b' - k)) hc (by linarith) (by linarith) (by linarith)
      ?_ ?_ ?_ (eN_ge _ _ ?_)
    · unfold cS cR cT; linear_combination (h * h + h * k + k * k) * hN
    · unfold cS cR cT; ring
    · unfold cS cR cT eN; ring
    · by_contra hh; push_neg at hh
      have ha : a' = h := by linarith [hh.1]
      have hb : b' = k := by linarith [hh.2]
      subst ha hb; unfold cR at hc; nlinarith

end Lattice

/-! ## The centres of the lattice unit triangles in a face -/

/-- Three times a centre of a lattice unit triangle: `x ≡ y ≢ 0 (mod 3)`. -/
def cls (c : ℤ × ℤ) : Prop := c.1 % 3 = c.2 % 3 ∧ c.1 % 3 ≠ 0

section Centres

variable (h k : ℤ)

/-- Centres inside the face. -/
def CenI : Set (ℤ × ℤ) :=
  {c | cls c ∧ 0 < cS h k c.1 c.2 ∧ 0 < cR h k c.1 c.2 ∧ cS h k c.1 c.2 + cR h k c.1 c.2 < 3 * cT h k}
/-- Centres on the side `U = 0`. -/
def CenE0 : Set (ℤ × ℤ) :=
  {c | cls c ∧ 0 ≤ cS h k c.1 c.2 ∧ 0 ≤ cR h k c.1 c.2 ∧ cS h k c.1 c.2 + cR h k c.1 c.2 = 3 * cT h k}
/-- Centres on the side `S = 0`. -/
def CenE1 : Set (ℤ × ℤ) := {c | cls c ∧ cS h k c.1 c.2 = 0 ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 ≤ 3 * cT h k}
/-- Centres on the side `R = 0`. -/
def CenE2 : Set (ℤ × ℤ) := {c | cls c ∧ cR h k c.1 c.2 = 0 ∧ 0 ≤ cS h k c.1 c.2 ∧ cS h k c.1 c.2 ≤ 3 * cT h k}
/-- Centres in the half-open parallelogram on the sides `S = 0`, `R = 0`. -/
def CenBox : Set (ℤ × ℤ) :=
  {c | cls c ∧ 0 ≤ cS h k c.1 c.2 ∧ cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k}

/-- A centre is no corner of the face (no lattice point). -/
lemma no_corner (hT : 0 < cT h k) (c : ℤ × ℤ) (hc : cls c) (m n : ℤ) (hs : cS h k c.1 c.2 = 3 * cT h k * m)
    (hr : cR h k c.1 c.2 = 3 * cT h k * n) : False := by
  have e : c.1 * cT h k = cS h k c.1 c.2 * h - cR h k c.1 c.2 * k := by unfold cS cR cT; ring
  rw [hs, hr] at e
  have h3 : c.1 = 3 * (m * h - n * k) := by
    have : c.1 * cT h k = (3 * (m * h - n * k)) * cT h k := by rw [e]; ring
    exact mul_right_cancel₀ hT.ne' this
  obtain ⟨w, hw⟩ : ∃ w, c.1 = 3 * w := ⟨_, h3⟩
  obtain ⟨h1, h2⟩ := hc
  omega

lemma dbox_card (hT : 0 < cT h k) : Nat.card {c : ℤ × ℤ // c.1 % 3 = c.2 % 3 ∧ 0 ≤ cS h k c.1 c.2 ∧
    cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k} = 3 * (cT h k).toNat := by
  have hc : ((3 * (cT h k).toNat : ℕ) : ℤ) = 3 * cT h k := by push_cast; rw [Int.toNat_of_nonneg hT.le]
  have hn : ((3 * (cT h k).toNat : ℕ) : ℤ) = (h + 2 * k) * (h + 2 * k) + (h + 2 * k) * (h - k) + (h - k) * (h - k) := by
    rw [hc]; unfold cT; ring
  have hpos : 0 < 3 * (cT h k).toNat := by have := Int.toNat_of_nonneg hT.le; omega
  have e1 : ∀ d : ℤ × ℤ, cS h k (d.1 - d.2) (d.1 + 2 * d.2) = (emul (h + 2 * k) (h - k) d).1 := fun d => by
    simp only [emul, cS]; ring
  have e2 : ∀ d : ℤ × ℤ, cR h k (d.1 - d.2) (d.1 + 2 * d.2) = (emul (h + 2 * k) (h - k) d).2 := fun d => by
    simp only [emul, cR]; ring
  have hw : ∀ d : {d : ℤ × ℤ // 0 ≤ (emul (h + 2 * k) (h - k) d).1 ∧
      (emul (h + 2 * k) (h - k) d).1 < (3 * (cT h k).toNat : ℕ) ∧ 0 ≤ (emul (h + 2 * k) (h - k) d).2 ∧
      (emul (h + 2 * k) (h - k) d).2 < (3 * (cT h k).toNat : ℕ)}, (d.1.1 - d.1.2) % 3 = (d.1.1 + 2 * d.1.2) % 3 ∧
      0 ≤ cS h k (d.1.1 - d.1.2) (d.1.1 + 2 * d.1.2) ∧ cS h k (d.1.1 - d.1.2) (d.1.1 + 2 * d.1.2) < 3 * cT h k ∧
      0 ≤ cR h k (d.1.1 - d.1.2) (d.1.1 + 2 * d.1.2) ∧ cR h k (d.1.1 - d.1.2) (d.1.1 + 2 * d.1.2) < 3 * cT h k := by
    rintro ⟨d, h1, h2, h3, h4⟩
    rw [hc] at h2 h4
    exact ⟨by simp only; omega, by rw [e1]; exact h1, by rw [e1]; exact h2, by rw [e2]; exact h3, by rw [e2]; exact h4⟩
  refine (Nat.card_eq_of_bijective (fun d => ⟨(d.1.1 - d.1.2, d.1.1 + 2 * d.1.2), hw d⟩) ⟨?_, ?_⟩).symm.trans
    (box_count _ _ _ hn hpos)
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ hh
    have hh' := congrArg Subtype.val hh
    have h1 : d.1 - d.2 = d'.1 - d'.2 := congrArg (fun z : ℤ × ℤ => z.1) hh'
    have h2 : d.1 + 2 * d.2 = d'.1 + 2 * d'.2 := congrArg (fun z : ℤ × ℤ => z.2) hh'
    exact Subtype.ext (Prod.ext (show d.1 = d'.1 by omega) (show d.2 = d'.2 by omega))
  · rintro ⟨c, h0, h1, h2, h3, h4⟩
    obtain ⟨m, n, rfl⟩ : ∃ m n : ℤ, c = (m - n, m + 2 * n) :=
      ⟨c.1 + (c.2 - c.1) / 3, (c.2 - c.1) / 3, Prod.ext (by simp) (by simp only; omega)⟩
    refine ⟨⟨(m, n), ?_⟩, rfl⟩
    have a1 := e1 (m, n)
    have a2 := e2 (m, n)
    simp only at a1 a2 h1 h2 h3 h4
    rw [hc, ← a1, ← a2]
    exact ⟨h1, h2, h3, h4⟩

lemma zbox_card (hT : 0 < cT h k) : Nat.card {c : ℤ × ℤ // (c.1 % 3 = 0 ∧ c.2 % 3 = 0) ∧ 0 ≤ cS h k c.1 c.2 ∧
    cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k} = (cT h k).toNat := by
  have hc : (((cT h k).toNat : ℕ) : ℤ) = cT h k := Int.toNat_of_nonneg hT.le
  have hn : (((cT h k).toNat : ℕ) : ℤ) = (h + k) * (h + k) + (h + k) * (-k) + (-k) * (-k) := by
    rw [hc]; unfold cT; ring
  have hpos : 0 < (cT h k).toNat := by omega
  have e1 : ∀ d : ℤ × ℤ, cS h k (3 * d.1) (3 * d.2) = 3 * (emul (h + k) (-k) d).1 := fun d => by
    simp only [emul, cS]; ring
  have e2 : ∀ d : ℤ × ℤ, cR h k (3 * d.1) (3 * d.2) = 3 * (emul (h + k) (-k) d).2 := fun d => by
    simp only [emul, cR]; ring
  have hw : ∀ d : {d : ℤ × ℤ // 0 ≤ (emul (h + k) (-k) d).1 ∧
      (emul (h + k) (-k) d).1 < ((cT h k).toNat : ℕ) ∧ 0 ≤ (emul (h + k) (-k) d).2 ∧
      (emul (h + k) (-k) d).2 < ((cT h k).toNat : ℕ)}, ((3 * d.1.1) % 3 = 0 ∧ (3 * d.1.2) % 3 = 0) ∧
      0 ≤ cS h k (3 * d.1.1) (3 * d.1.2) ∧ cS h k (3 * d.1.1) (3 * d.1.2) < 3 * cT h k ∧
      0 ≤ cR h k (3 * d.1.1) (3 * d.1.2) ∧ cR h k (3 * d.1.1) (3 * d.1.2) < 3 * cT h k := by
    rintro ⟨d, h1, h2, h3, h4⟩
    rw [hc] at h2 h4
    refine ⟨⟨by simp, by simp⟩, ?_, ?_, ?_, ?_⟩
    · rw [e1]; simp only; linarith
    · rw [e1]; simp only; linarith
    · rw [e2]; simp only; linarith
    · rw [e2]; simp only; linarith
  refine (Nat.card_eq_of_bijective (fun d => ⟨(3 * d.1.1, 3 * d.1.2), hw d⟩) ⟨?_, ?_⟩).symm.trans
    (box_count _ _ _ hn hpos)
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ hh
    have hh' := congrArg Subtype.val hh
    have h1 : 3 * d.1 = 3 * d'.1 := congrArg (fun z : ℤ × ℤ => z.1) hh'
    have h2 : 3 * d.2 = 3 * d'.2 := congrArg (fun z : ℤ × ℤ => z.2) hh'
    exact Subtype.ext (Prod.ext (show d.1 = d'.1 by omega) (show d.2 = d'.2 by omega))
  · rintro ⟨c, ⟨h0, h0'⟩, h1, h2, h3, h4⟩
    obtain ⟨m, n, rfl⟩ : ∃ m n : ℤ, c = (3 * m, 3 * n) :=
      ⟨c.1 / 3, c.2 / 3, Prod.ext (by simp only; omega) (by simp only; omega)⟩
    refine ⟨⟨(m, n), ?_⟩, rfl⟩
    have a1 := e1 (m, n)
    have a2 := e2 (m, n)
    simp only at a1 a2 h1 h2 h3 h4
    rw [hc]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Exactly `2 T` centres in the half-open parallelogram.** -/
theorem centres_box (hT : 0 < cT h k) : (CenBox h k).ncard = 2 * (cT h k).toNat := by
  have hD : {c : ℤ × ℤ | c.1 % 3 = c.2 % 3 ∧ 0 ≤ cS h k c.1 c.2 ∧
      cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k}.ncard = 3 * (cT h k).toNat :=
    (Nat.card_coe_set_eq _).symm.trans (dbox_card h k hT)
  have hZ : {c : ℤ × ℤ | (c.1 % 3 = 0 ∧ c.2 % 3 = 0) ∧ 0 ≤ cS h k c.1 c.2 ∧
      cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k}.ncard = (cT h k).toNat :=
    (Nat.card_coe_set_eq _).symm.trans (zbox_card h k hT)
  have hpos : 0 < (cT h k).toNat := by omega
  have hfin : {c : ℤ × ℤ | (c.1 % 3 = 0 ∧ c.2 % 3 = 0) ∧ 0 ≤ cS h k c.1 c.2 ∧
      cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k}.Finite :=
    Set.finite_of_ncard_pos (by rw [hZ]; exact hpos)
  have hsub : {c : ℤ × ℤ | (c.1 % 3 = 0 ∧ c.2 % 3 = 0) ∧ 0 ≤ cS h k c.1 c.2 ∧
      cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k} ⊆
      {c : ℤ × ℤ | c.1 % 3 = c.2 % 3 ∧ 0 ≤ cS h k c.1 c.2 ∧
      cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k} := by
    rintro c ⟨⟨h0, h0'⟩, h1⟩
    exact ⟨by rw [h0, h0'], h1⟩
  have hdiff := Set.ncard_diff hsub hfin
  rw [hD, hZ] at hdiff
  have : CenBox h k = {c : ℤ × ℤ | c.1 % 3 = c.2 % 3 ∧ 0 ≤ cS h k c.1 c.2 ∧
      cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k} \
      {c : ℤ × ℤ | (c.1 % 3 = 0 ∧ c.2 % 3 = 0) ∧ 0 ≤ cS h k c.1 c.2 ∧
      cS h k c.1 c.2 < 3 * cT h k ∧ 0 ≤ cR h k c.1 c.2 ∧ cR h k c.1 c.2 < 3 * cT h k} := by
    ext c
    simp only [CenBox, cls, Set.mem_setOf_eq, Set.mem_diff]
    constructor
    · rintro ⟨⟨h0, h0'⟩, h1⟩
      exact ⟨⟨h0, h1⟩, fun hh => h0' hh.1.1⟩
    · rintro ⟨⟨h0, h1⟩, hh⟩
      refine ⟨⟨h0, fun h3 => hh ⟨⟨h3, by omega⟩, h1⟩⟩, h1⟩
  rw [this, hdiff]; omega

/-- The point reflection in the midpoint of the side `U = 0`. -/
def crefl (c : ℤ × ℤ) : ℤ × ℤ := (3 * (h - k) - c.1, 3 * (h + 2 * k) - c.2)

/-- **The centres of a face**: twice those inside plus those on the three sides are the `2 T` of the parallelogram. -/
theorem centres_count (hT : 0 < cT h k) : (CenBox h k).Finite ∧ CenI h k ⊆ CenBox h k ∧ CenE0 h k ⊆ CenBox h k ∧
    CenE1 h k ⊆ CenBox h k ∧ CenE2 h k ⊆ CenBox h k ∧
    2 * (CenI h k).ncard + (CenE0 h k).ncard + (CenE1 h k).ncard + (CenE2 h k).ncard = 2 * (cT h k).toNat := by
  have hbox := centres_box h k hT
  have hpos : 0 < (cT h k).toNat := by omega
  have hfin : (CenBox h k).Finite := Set.finite_of_ncard_pos (by rw [hbox]; omega)
  have eS : ∀ c, cS h k (crefl h k c).1 (crefl h k c).2 = 3 * cT h k - cS h k c.1 c.2 := fun c => by
    unfold crefl cS cT; ring
  have eR : ∀ c, cR h k (crefl h k c).1 (crefl h k c).2 = 3 * cT h k - cR h k c.1 c.2 := fun c => by
    unfold crefl cR cT; ring
  have ecls : ∀ c, cls c → cls (crefl h k c) := fun c hc => by
    obtain ⟨h1, h2⟩ := hc
    constructor <;> simp only [crefl] <;> omega
  have einv : ∀ c, crefl h k (crefl h k c) = c := fun c => by unfold crefl; ext <;> simp
  have memF : ∀ x, x ∈ crefl h k '' CenI h k ↔ cls x ∧ cS h k x.1 x.2 < 3 * cT h k ∧ cR h k x.1 x.2 < 3 * cT h k ∧
      3 * cT h k < cS h k x.1 x.2 + cR h k x.1 x.2 := by
    intro x
    constructor
    · rintro ⟨c, ⟨h0, h1, h2, h3⟩, rfl⟩
      rw [eS, eR]
      exact ⟨ecls c h0, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨crefl h k x, ⟨ecls x h0, ?_, ?_, ?_⟩, einv x⟩
      · rw [eS]; linarith
      · rw [eR]; linarith
      · rw [eS, eR]; linarith
  have sI : CenI h k ⊆ CenBox h k := fun c ⟨h0, h1, h2, h3⟩ => ⟨h0, h1.le, by linarith, h2.le, by linarith⟩
  have s0 : CenE0 h k ⊆ CenBox h k := fun c ⟨h0, h1, h2, h3⟩ => by
    refine ⟨h0, h1, ?_, h2, ?_⟩
    · by_contra hc
      exact no_corner h k hT c h0 1 0 (by linarith) (by linarith)
    · by_contra hc
      exact no_corner h k hT c h0 0 1 (by linarith) (by linarith)
  have s1 : CenE1 h k ⊆ CenBox h k := fun c ⟨h0, h1, h2, h3⟩ => by
    refine ⟨h0, by linarith, by linarith, h2, ?_⟩
    by_contra hc
    exact no_corner h k hT c h0 0 1 (by linarith) (by linarith)
  have s2 : CenE2 h k ⊆ CenBox h k := fun c ⟨h0, h1, h2, h3⟩ => by
    refine ⟨h0, h2, ?_, by linarith, by linarith⟩
    by_contra hc
    exact no_corner h k hT c h0 1 0 (by linarith) (by linarith)
  have sF : crefl h k '' CenI h k ⊆ CenBox h k := fun x hx => by
    obtain ⟨h0, h1, h2, h3⟩ := (memF x).mp hx
    exact ⟨h0, by linarith, h1, by linarith, h2⟩
  refine ⟨hfin, sI, s0, s1, s2, ?_⟩
  have hU : CenBox h k = CenI h k ∪ CenE1 h k ∪ CenE2 h k ∪ CenE0 h k ∪ crefl h k '' CenI h k := by
    apply Set.Subset.antisymm
    · rintro x ⟨h0, h1, h2, h3, h4⟩
      rcases lt_trichotomy (cS h k x.1 x.2 + cR h k x.1 x.2) (3 * cT h k) with hlt | heq | hgt
      · by_cases hs : cS h k x.1 x.2 = 0
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0, hs, h3, h4.le⟩)))
        · by_cases hr : cR h k x.1 x.2 = 0
          · exact Or.inl (Or.inl (Or.inr ⟨h0, hr, h1, h2.le⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h0, by omega, by omega, hlt⟩)))
      · exact Or.inl (Or.inr ⟨h0, h1, h3, heq⟩)
      · exact Or.inr ((memF x).mpr ⟨h0, h2, h4, hgt⟩)
    · rintro x ((((hx | hx) | hx) | hx) | hx)
      exacts [sI hx, s1 hx, s2 hx, s0 hx, sF hx]
  have d1 : Disjoint (CenI h k) (CenE1 h k) := Set.disjoint_left.mpr fun x ⟨_, a1, _, _⟩ ⟨_, b1, _, _⟩ => by linarith
  have d2 : Disjoint (CenI h k ∪ CenE1 h k) (CenE2 h k) := Set.disjoint_left.mpr fun x hx ⟨b0, b1, _, _⟩ => by
    rcases hx with ⟨_, _, a2, _⟩ | ⟨_, a1, _, _⟩
    · linarith
    · exact no_corner h k hT x b0 0 0 (by linarith) (by linarith)
  have d3 : Disjoint (CenI h k ∪ CenE1 h k ∪ CenE2 h k) (CenE0 h k) :=
    Set.disjoint_left.mpr fun x hx ⟨b0, _, _, b3⟩ => by
      rcases hx with (⟨_, _, _, a3⟩ | ⟨_, a1, _, _⟩) | ⟨_, a1, _, _⟩
      · linarith
      · exact no_corner h k hT x b0 0 1 (by linarith) (by linarith)
      · exact no_corner h k hT x b0 1 0 (by linarith) (by linarith)
  have d4 : Disjoint (CenI h k ∪ CenE1 h k ∪ CenE2 h k ∪ CenE0 h k) (crefl h k '' CenI h k) :=
    Set.disjoint_left.mpr fun x hx hF => by
      obtain ⟨_, b1, b2, b3⟩ := (memF x).mp hF
      rcases hx with ((⟨_, _, _, a3⟩ | ⟨_, a1, _, a3⟩) | ⟨_, a1, _, a3⟩) | ⟨_, _, _, a3⟩ <;> linarith
  have fI := hfin.subset sI
  have f0 := hfin.subset s0
  have f1 := hfin.subset s1
  have f2 := hfin.subset s2
  have fF := hfin.subset sF
  have hinj : Function.Injective (crefl h k) := fun a b hab => by rw [← einv a, hab, einv]
  rw [hU, Set.ncard_union_eq d4 (((fI.union f1).union f2).union f0) fF, Set.ncard_union_eq d3 ((fI.union f1).union f2) f0,
    Set.ncard_union_eq d2 (fI.union f1) f2, Set.ncard_union_eq d1 fI f1, Set.ncard_image_of_injective _ hinj] at hbox
  omega

end Centres

end DictoHeptahedraProof
