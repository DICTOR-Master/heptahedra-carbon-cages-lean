module

public import Mathlib
public import DictoHeptahedra.CoxNet
public import DictoHeptahedra.CoxLattice

@[expose] public section

/-!
# The points and triangles of Coxeter's net, in one formula

`coxPt` (four cases: the point in the face, or unfolded across one of the three sides) is written as one formula
(`upt`: the barycentric combination plus, for a negative coordinate, a multiple of the fold vector `dl` of that side),
defined exactly when all three coordinates are at most `T` (`bpt_eq`). A lattice unit triangle with its centre in the face
(`tvert`, three corners; `tset`, its three points) is always defined (`coxTri_tset`), is across at most one side
(`tcross`), and its three points add up to the centre plus a multiple of one fold vector (`tsm_eq`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Finset Function

/-- The corner opposite corner `i` across the side of the other two. -/
def opp (A : Fin 3 → Fin 12) (i : Fin 3) : Fin 12 :=
  if i = 0 then oth (A 1) (A 2) (A 0) else if i = 1 then oth (A 0) (A 2) (A 1) else oth (A 0) (A 1) (A 2)

lemma opp_zero (A : Fin 3 → Fin 12) : opp A 0 = oth (A 1) (A 2) (A 0) := rfl
lemma opp_one (A : Fin 3 → Fin 12) : opp A 1 = oth (A 0) (A 2) (A 1) := rfl
lemma opp_two (A : Fin 3 → Fin 12) : opp A 2 = oth (A 0) (A 1) (A 2) := rfl

/-- The indicator of the label `x`. -/
def ind (x l : Fin 12) : ℤ := if x = l then 1 else 0

/-- The fold vector of side `i`: opposite corner plus corner `i` minus the two corners of the side. -/
def dl (A : Fin 3 → Fin 12) (i : Fin 3) (l : Fin 12) : ℤ :=
  ind (opp A i) l + 2 * ind (A i) l - (ind (A 0) l + ind (A 1) l + ind (A 2) l)

/-- The point with barycentric coordinates `(u, s, r)`, folded across the side of a negative coordinate. -/
def upt (A : Fin 3 → Fin 12) (u s r : ℤ) : Fin 12 → ℤ := fun l =>
  lpt A ![u, s, r] l + max 0 (-u) * dl A 0 l + max 0 (-s) * dl A 1 l + max 0 (-r) * dl A 2 l

lemma lptA3 (A : Fin 3 → Fin 12) (u s r : ℤ) (l : Fin 12) :
    lpt A ![u, s, r] l = u * ind (A 0) l + s * ind (A 1) l + r * ind (A 2) l := by
  simp only [lpt, Fin.sum_univ_three, ind]
  split_ifs <;> simp

lemma lptv (x y z : Fin 12) (u s r : ℤ) (l : Fin 12) :
    lpt ![x, y, z] ![u, s, r] l = u * ind x l + s * ind y l + r * ind z l := by
  rw [lpt3]; simp only [ind]
  split_ifs <;> simp

/-- `coxPt` in barycentric coordinates. -/
def bpt (T : ℤ) (A : Fin 3 → Fin 12) (s r : ℤ) : Option (Fin 12 → ℤ) :=
  if 0 ≤ s ∧ 0 ≤ r ∧ 0 ≤ T - s - r then some (lpt A ![T - s - r, s, r])
  else if s < 0 ∧ 0 ≤ r + s ∧ 0 ≤ T - r then
    some (lpt ![A 0, A 2, oth (A 0) (A 2) (A 1)] ![T - r, r + s, -s])
  else if r < 0 ∧ 0 ≤ T - s ∧ 0 ≤ s + r then
    some (lpt ![A 0, A 1, oth (A 0) (A 1) (A 2)] ![T - s, s + r, -r])
  else if T - s - r < 0 ∧ 0 ≤ T - r ∧ 0 ≤ T - s then
    some (lpt ![A 1, A 2, oth (A 1) (A 2) (A 0)] ![T - r, T - s, -(T - s - r)])
  else none

lemma coxPt_bpt (h k : ℤ) (A : Fin 3 → Fin 12) (a b : ℤ) :
    coxPt h k A a b = bpt (cT h k) A (cS h k a b) (cR h k a b) := rfl

/-- **One formula for the four cases**, defined exactly when every coordinate is at most `T`. -/
lemma bpt_eq (T : ℤ) (A : Fin 3 → Fin 12) (s r : ℤ) :
    bpt T A s r = if 0 ≤ s + r ∧ s ≤ T ∧ r ≤ T then some (upt A (T - s - r) s r) else none := by
  unfold bpt
  by_cases h1 : 0 ≤ s ∧ 0 ≤ r ∧ 0 ≤ T - s - r
  · rw [if_pos h1, if_pos (by omega)]
    congr 1; funext l
    simp only [upt, max_eq_left (show -(T - s - r) ≤ 0 by omega), max_eq_left (show -s ≤ 0 by omega),
      max_eq_left (show -r ≤ 0 by omega)]
    ring
  rw [if_neg h1]
  by_cases h2 : s < 0 ∧ 0 ≤ r + s ∧ 0 ≤ T - r
  · rw [if_pos h2, if_pos (by omega)]
    congr 1; funext l
    simp only [upt, lptv]
    simp only [lptA3, dl, opp_one, max_eq_left (show -(T - s - r) ≤ 0 by omega),
      max_eq_right (show 0 ≤ -s by omega), max_eq_left (show -r ≤ 0 by omega)]
    ring
  rw [if_neg h2]
  by_cases h3 : r < 0 ∧ 0 ≤ T - s ∧ 0 ≤ s + r
  · rw [if_pos h3, if_pos (by omega)]
    congr 1; funext l
    simp only [upt, lptv]
    simp only [lptA3, dl, opp_two, max_eq_left (show -(T - s - r) ≤ 0 by omega),
      max_eq_left (show -s ≤ 0 by omega), max_eq_right (show 0 ≤ -r by omega)]
    ring
  rw [if_neg h3]
  by_cases h4 : T - s - r < 0 ∧ 0 ≤ T - r ∧ 0 ≤ T - s
  · rw [if_pos h4, if_pos (by omega)]
    congr 1; funext l
    simp only [upt, lptv]
    simp only [lptA3, dl, opp_zero, max_eq_right (show 0 ≤ -(T - s - r) by omega),
      max_eq_left (show -s ≤ 0 by omega), max_eq_left (show -r ≤ 0 by omega)]
    ring
  rw [if_neg h4, if_neg (by omega)]

lemma lpt_nonneg' (A : Fin 3 → Fin 12) (c : Z3) (hc : ∀ i, 0 ≤ c i) (l : Fin 12) : 0 ≤ lpt A c l := by
  unfold lpt
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hc i]

/-- A defined point has no negative value. -/
lemma upt_nonneg (T : ℤ) (A : Fin 3 → Fin 12) (s r : ℤ) (hd : 0 ≤ s + r ∧ s ≤ T ∧ r ≤ T) (l : Fin 12) :
    0 ≤ upt A (T - s - r) s r l := by
  have h := bpt_eq T A s r
  rw [if_pos hd] at h
  unfold bpt at h
  split_ifs at h with h1 h2 h3 h4
  · rw [← Option.some.inj h]
    exact lpt_nonneg' _ _ (fun i => by rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> omega) l
  · rw [← Option.some.inj h]
    exact lpt_nonneg' _ _ (fun i => by rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> omega) l
  · rw [← Option.some.inj h]
    exact lpt_nonneg' _ _ (fun i => by rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> omega) l
  · rw [← Option.some.inj h]
    exact lpt_nonneg' _ _ (fun i => by rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> omega) l

lemma upt_sum3 (A : Fin 3 → Fin 12) (u0 s0 r0 u1 s1 r1 u2 s2 r2 : ℤ) (l : Fin 12) :
    upt A u0 s0 r0 l + upt A u1 s1 r1 l + upt A u2 s2 r2 l =
      lpt A ![u0 + u1 + u2, s0 + s1 + s2, r0 + r1 + r2] l + (max 0 (-u0) + max 0 (-u1) + max 0 (-u2)) * dl A 0 l +
        (max 0 (-s0) + max 0 (-s1) + max 0 (-s2)) * dl A 1 l + (max 0 (-r0) + max 0 (-r1) + max 0 (-r2)) * dl A 2 l := by
  simp only [upt, lptA3]
  ring

/-! ## Triangles -/

/-- The three corners of the lattice unit triangle `(e, a, b)`: pointing up (`e = false`) or down. -/
def tvert (e : Bool) (a b : ℤ) (j : Fin 3) : ℤ × ℤ :=
  if e then ![(a + 1, b), (a, b + 1), (a + 1, b + 1)] j else ![(a, b), (a + 1, b), (a, b + 1)] j

/-- Three times a coordinate of its centre. -/
def tcx (e : Bool) (a : ℤ) : ℤ := if e then 3 * a + 2 else 3 * a + 1

/-- The centre `(x, y)/3` lies in the closed face. -/
def cenIn (h k x y : ℤ) : Prop := 0 ≤ cS h k x y ∧ 0 ≤ cR h k x y ∧ cS h k x y + cR h k x y ≤ 3 * cT h k

lemma inFace3_iff (h k x y : ℤ) : inFace3 h k x y = true ↔ cenIn h k x y := by
  simp [inFace3, cenIn, cS, cR, cT, and_assoc]

section Tri

variable (h k : ℤ)

/-- The coordinates `S`, `R` of corner `j` of the triangle `(e, a, b)`. -/
def vS (e : Bool) (a b : ℤ) (j : Fin 3) : ℤ := cS h k (tvert e a b j).1 (tvert e a b j).2
def vR (e : Bool) (a b : ℤ) (j : Fin 3) : ℤ := cR h k (tvert e a b j).1 (tvert e a b j).2

/-- Point `j` of the triangle `(e, a, b)` in the chart `A`. -/
def tpt (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) (j : Fin 3) : Fin 12 → ℤ :=
  upt A (cT h k - vS h k e a b j - vR h k e a b j)
    (vS h k e a b j) (vR h k e a b j)

/-- The triangle as its set of three points. -/
def tset (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) : Finset (Fin 12 → ℤ) :=
  {tpt h k A e a b 0, tpt h k A e a b 1, tpt h k A e a b 2}

lemma isCoxTri_iff (S : Finset (Fin 12 → ℤ)) : IsCoxTri h k S ↔ ∃ f : Fin 20, ∃ e : Bool, ∃ a b : ℤ,
    inFace3 h k (tcx e a) (tcx e b) = true ∧
      coxTri h k (icoO f) (tvert e a b 0) (tvert e a b 1) (tvert e a b 2) = some S := by
  constructor
  · rintro ⟨f, a, b, hh | hh⟩
    · exact ⟨f, false, a, b, hh⟩
    · exact ⟨f, true, a, b, hh⟩
  · rintro ⟨f, e, a, b, hh⟩
    cases e
    · exact ⟨f, a, b, Or.inl hh⟩
    · exact ⟨f, a, b, Or.inr hh⟩

lemma tvert_norm (e : Bool) (a b : ℤ) (j : Fin 3) :
    eN (3 * (tvert e a b j).1 - tcx e a) (3 * (tvert e a b j).2 - tcx e b) = 3 := by
  rcases fin3_cases j with rfl | rfl | rfl <;> cases e <;> simp [tvert, tcx, eN] <;> ring

lemma tvert_unit (e : Bool) (a b : ℤ) (j j' : Fin 3) (hj : j ≠ j') :
    eN ((tvert e a b j').1 - (tvert e a b j).1) ((tvert e a b j').2 - (tvert e a b j).2) = 1 := by
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases j' with rfl | rfl | rfl <;>
    first | exact absurd rfl hj | (cases e <;> simp [tvert, eN])

lemma tvert_sumS (e : Bool) (a b : ℤ) : vS h k e a b 0 +
    vS h k e a b 1 + vS h k e a b 2 =
    cS h k (tcx e a) (tcx e b) := by
  cases e <;> simp [vS, tvert, tcx, cS] <;> ring

lemma tvert_sumR (e : Bool) (a b : ℤ) : vR h k e a b 0 +
    vR h k e a b 1 + vR h k e a b 2 =
    cR h k (tcx e a) (tcx e b) := by
  cases e <;> simp [vR, tvert, tcx, cR] <;> ring

/-- Every corner of a triangle with centre in the face is defined. -/
lemma tvert_def (hT : 0 < cT h k) (e : Bool) (a b : ℤ) (hin : cenIn h k (tcx e a) (tcx e b)) (j : Fin 3) :
    0 ≤ vS h k e a b j + vR h k e a b j ∧
      vS h k e a b j ≤ cT h k ∧ vR h k e a b j ≤ cT h k :=
  vert_le h k hT _ _ _ _ (tvert_norm e a b j) hin.1 hin.2.1 hin.2.2

lemma coxTri_tset (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ)
    (hd : ∀ j, 0 ≤ vS h k e a b j + vR h k e a b j ∧
      vS h k e a b j ≤ cT h k ∧ vR h k e a b j ≤ cT h k) :
    coxTri h k A (tvert e a b 0) (tvert e a b 1) (tvert e a b 2) = some (tset h k A e a b) := by
  unfold coxTri
  simp only [vS, vR] at hd
  rw [coxPt_bpt, coxPt_bpt, coxPt_bpt, bpt_eq, bpt_eq, bpt_eq, if_pos (hd 0), if_pos (hd 1), if_pos (hd 2)]
  rfl

/-- **A triangle is across at most one side.** -/
lemma tcross (hT : 0 < cT h k) (e : Bool) (a b : ℤ) (hin : cenIn h k (tcx e a) (tcx e b)) :
    (∀ j, 0 ≤ vS h k e a b j ∧ 0 ≤ vR h k e a b j) ∨
    (∀ j, vS h k e a b j + vR h k e a b j ≤ cT h k ∧
      0 ≤ vR h k e a b j) ∨
    (∀ j, vS h k e a b j + vR h k e a b j ≤ cT h k ∧
      0 ≤ vS h k e a b j) := by
  have hd := tvert_def h k hT e a b hin
  have hx : ∀ j j', j ≠ j' → _ := fun j j' hj =>
    cross_one h k hT _ _ _ _ (tvert_unit e a b j j' hj) (hd j).1 (hd j).2.1 (hd j).2.2 (hd j').1 (hd j').2.1 (hd j').2.2
  by_cases hU : ∃ j, cT h k < vS h k e a b j + vR h k e a b j
  · obtain ⟨j, hj⟩ := hU
    left
    intro j'
    by_cases hjj : j = j'
    · subst hjj; have := hd j; constructor <;> omega
    · exact (hx j j' hjj).2.2 hj
  · push_neg at hU
    by_cases hS : ∃ j, vS h k e a b j < 0
    · obtain ⟨j, hj⟩ := hS
      right; left
      intro j'
      refine ⟨hU j', ?_⟩
      by_cases hjj : j = j'
      · subst hjj; have := hd j; omega
      · exact ((hx j j' hjj).1 hj).1
    · push_neg at hS
      right; right
      exact fun j => ⟨hU j, hS j⟩

/-- The sum of the three points of a triangle. -/
def tsm (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) : Fin 12 → ℤ := fun l =>
  tpt h k A e a b 0 l + tpt h k A e a b 1 l + tpt h k A e a b 2 l

/-- **The three points add up to the centre plus a multiple of one fold vector.** -/
lemma tsm_eq (hT : 0 < cT h k) (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) (hin : cenIn h k (tcx e a) (tcx e b)) :
    ∃ i : Fin 3, ∃ c : ℤ, 0 ≤ c ∧ ∀ l, tsm h k A e a b l =
      lpt A ![3 * cT h k - cS h k (tcx e a) (tcx e b) - cR h k (tcx e a) (tcx e b), cS h k (tcx e a) (tcx e b),
        cR h k (tcx e a) (tcx e b)] l + c * dl A i l := by
  have hS := tvert_sumS h k e a b
  have hR := tvert_sumR h k e a b
  have key : ∀ l, tsm h k A e a b l = _ := fun l => upt_sum3 A _ _ _ _ _ _ _ _ _ l
  have z : ∀ x : ℤ, 0 ≤ x → max 0 (-x) = 0 := fun x hx => max_eq_left (by omega)
  have p : ∀ x : ℤ, 0 ≤ max 0 (-x) := fun x => le_max_left _ _
  rcases tcross h k hT e a b hin with hc | hc | hc
  · refine ⟨0, max 0 (-(cT h k - vS h k e a b 0 - vR h k e a b 0)) + max 0 (-(cT h k - vS h k e a b 1 - vR h k e a b 1)) +
      max 0 (-(cT h k - vS h k e a b 2 - vR h k e a b 2)), add_nonneg (add_nonneg (p _) (p _)) (p _), fun l => ?_⟩
    rw [key l, z _ (hc 0).1, z _ (hc 1).1, z _ (hc 2).1, z _ (hc 0).2, z _ (hc 1).2, z _ (hc 2).2, ← hS, ← hR]
    simp only [lptA3]; ring
  · refine ⟨1, max 0 (-vS h k e a b 0) + max 0 (-vS h k e a b 1) + max 0 (-vS h k e a b 2),
      add_nonneg (add_nonneg (p _) (p _)) (p _), fun l => ?_⟩
    rw [key l, z _ (sub_nonneg.mpr (by linarith [(hc 0).1]) : (0:ℤ) ≤ cT h k - _ - _),
      z _ (sub_nonneg.mpr (by linarith [(hc 1).1]) : (0:ℤ) ≤ cT h k - _ - _),
      z _ (sub_nonneg.mpr (by linarith [(hc 2).1]) : (0:ℤ) ≤ cT h k - _ - _),
      z _ (hc 0).2, z _ (hc 1).2, z _ (hc 2).2, ← hS, ← hR]
    simp only [lptA3]; ring
  · refine ⟨2, max 0 (-vR h k e a b 0) + max 0 (-vR h k e a b 1) + max 0 (-vR h k e a b 2),
      add_nonneg (add_nonneg (p _) (p _)) (p _), fun l => ?_⟩
    rw [key l, z _ (sub_nonneg.mpr (by linarith [(hc 0).1]) : (0:ℤ) ≤ cT h k - _ - _),
      z _ (sub_nonneg.mpr (by linarith [(hc 1).1]) : (0:ℤ) ≤ cT h k - _ - _),
      z _ (sub_nonneg.mpr (by linarith [(hc 2).1]) : (0:ℤ) ≤ cT h k - _ - _),
      z _ (hc 0).2, z _ (hc 1).2, z _ (hc 2).2, ← hS, ← hR]
    simp only [lptA3]; ring

end Tri

end DictoHeptahedraProof
