module

public import Mathlib
public import DictoHeptahedra.CoxCharts

@[expose] public section

/-!
# Coxeter's net: one triangle, one centre

For a face `f` and a lattice unit triangle with centre in the face, the centre as a function on the 12 corner labels is
`kpA`. `psi_tset`: the centre is found from the triangle's three points alone. `partner`: a triangle whose centre lies on
a side of its face is also a triangle of the face across that side, with the same centre, and no third face has this
centre.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Finset Function

set_option maxRecDepth 100000

lemma chart_vals : ∀ f : Fin 20, ∀ i j : Fin 3, ind (icoO f i) (opp (icoO f) j) = 0 ∧
    ind (opp (icoO f) i) (icoO f j) = 0 ∧ ind (opp (icoO f) i) (opp (icoO f) j) = (if i = j then 1 else 0) ∧
    ind (icoO f i) (icoO f j) = (if i = j then 1 else 0) := by
  decide +kernel

/-- The coordinates `S`, `R` of a point from its values on the three corners and the three opposite corners. -/
lemma upt_SR (f : Fin 20) (u s r : ℤ) :
    upt (icoO f) u s r (icoO f 1) - upt (icoO f) u s r (opp (icoO f) 1) + upt (icoO f) u s r (opp (icoO f) 0) +
      upt (icoO f) u s r (opp (icoO f) 2) = s ∧
    upt (icoO f) u s r (icoO f 2) - upt (icoO f) u s r (opp (icoO f) 2) + upt (icoO f) u s r (opp (icoO f) 0) +
      upt (icoO f) u s r (opp (icoO f) 1) = r := by
  have v1 : ∀ i j, ind (icoO f i) (opp (icoO f) j) = 0 := fun i j => (chart_vals f i j).1
  have v2 : ∀ i j, ind (opp (icoO f) i) (icoO f j) = 0 := fun i j => (chart_vals f i j).2.1
  have v3 : ∀ i j, ind (opp (icoO f) i) (opp (icoO f) j) = if i = j then 1 else 0 := fun i j => (chart_vals f i j).2.2.1
  have v4 : ∀ i j, ind (icoO f i) (icoO f j) = if i = j then 1 else 0 := fun i j => (chart_vals f i j).2.2.2
  constructor <;> simp [upt, lptA3, dl, v1, v2, v3, v4] <;> ring

section Pair

variable (h k : ℤ)

/-- The three points of a triangle are different. -/
lemma tpt_ne (hT : 0 < cT h k) (f : Fin 20) (e : Bool) (a b : ℤ) (j j' : Fin 3) (hj : j ≠ j') :
    tpt h k (icoO f) e a b j ≠ tpt h k (icoO f) e a b j' := by
  intro heq
  unfold tpt at heq
  have h1 := upt_SR f (cT h k - vS h k e a b j - vR h k e a b j) (vS h k e a b j) (vR h k e a b j)
  have h2 := upt_SR f (cT h k - vS h k e a b j' - vR h k e a b j') (vS h k e a b j') (vR h k e a b j')
  rw [heq] at h1
  have hs : vS h k e a b j = vS h k e a b j' := h1.1.symm.trans h2.1
  have hr : vR h k e a b j = vR h k e a b j' := h1.2.symm.trans h2.2
  have hu := tvert_unit e a b j j' hj
  have e1 : (vS h k e a b j' - vS h k e a b j) * (vS h k e a b j' - vS h k e a b j) +
      (vS h k e a b j' - vS h k e a b j) * (vR h k e a b j' - vR h k e a b j) +
      (vR h k e a b j' - vR h k e a b j) * (vR h k e a b j' - vR h k e a b j) =
      cT h k * eN ((tvert e a b j').1 - (tvert e a b j).1) ((tvert e a b j').2 - (tvert e a b j).2) := by
    simp only [vS, vR, cS, cR, cT, eN]; ring
  rw [hu, hs, hr] at e1
  simp at e1
  omega

lemma sum_tset (hT : 0 < cT h k) (f : Fin 20) (e : Bool) (a b : ℤ) (l : Fin 12) :
    ∑ P ∈ tset h k (icoO f) e a b, P l = tsm h k (icoO f) e a b l := by
  unfold tset tsm
  rw [Finset.sum_insert (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨tpt_ne h k hT f e a b 0 1 (by decide), tpt_ne h k hT f e a b 0 2 (by decide)⟩),
    Finset.sum_pair (tpt_ne h k hT f e a b 1 2 (by decide))]
  ring

/-- The centre `(x, y)/3` in the chart `A`, as a function on the labels. -/
def kpA (A : Fin 3 → Fin 12) (x y : ℤ) : Fin 12 → ℤ :=
  lpt A ![3 * cT h k - cS h k x y - cR h k x y, cS h k x y, cR h k x y]

/-- **The centre of a triangle from its three points.** -/
lemma psi_tset (hT : 0 < cT h k) (f : Fin 20) (e : Bool) (a b : ℤ) (hin : cenIn h k (tcx e a) (tcx e b)) :
    Flat (fun l => ∑ P ∈ tset h k (icoO f) e a b, P l) = kpA h k (icoO f) (tcx e a) (tcx e b) := by
  obtain ⟨i, c, hc, hsum⟩ := tsm_eq h k hT (icoO f) e a b hin
  have hd := tvert_def h k hT e a b hin
  refine flat_eq f i _ _ _ c _ (fun l => by rw [sum_tset h k hT f e a b l]; exact hsum l) (fun l => ?_) hc ?_
  · rw [sum_tset h k hT f e a b l]
    unfold tsm tpt
    exact add_nonneg (add_nonneg (upt_nonneg _ _ _ _ (hd 0) l) (upt_nonneg _ _ _ _ (hd 1) l))
      (upt_nonneg _ _ _ _ (hd 2) l)
  · obtain ⟨h0, h1, h2⟩ := hin
    rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> linarith

lemma kpA_rot (A : Fin 3 → Fin 12) (x y x' y' : ℤ) (h1 : cS h k x' y' = cR h k x y)
    (h2 : cR h k x' y' = 3 * cT h k - cS h k x y - cR h k x y) :
    kpA h k (fun i => A (i + 1)) x' y' = kpA h k A x y := by
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  funext l
  simp only [kpA, lptA3, h1, h2, h01, h11, h21]
  ring

lemma kpA_tr (A : Fin 3 → Fin 12) (x y x' y' : ℤ) (h0 : cS h k x y = 0) (h1 : cS h k x' y' = cS h k x y + cR h k x y)
    (h2 : cR h k x' y' = -cS h k x y) : kpA h k ![A 0, A 2, opp A 1] x' y' = kpA h k A x y := by
  funext l
  simp only [kpA]
  rw [lptv, lptA3, h1, h2, h0]
  ring

lemma cS_rot1 (x y : ℤ) : cS h k (y - 3 * k) (3 * h + 3 * k - x - y) = cR h k x y := by unfold cS cR; ring
lemma cR_rot1 (x y : ℤ) : cR h k (y - 3 * k) (3 * h + 3 * k - x - y) = 3 * cT h k - cS h k x y - cR h k x y := by
  unfold cS cR cT; ring
lemma cS_rt (x y : ℤ) : cS h k (3 * h - x - y) (x + 3 * k) = 3 * cT h k - cS h k x y - cR h k x y := by
  unfold cS cR cT; ring
lemma cR_rt (x y : ℤ) : cR h k (3 * h - x - y) (x + 3 * k) = cS h k x y := by unfold cS cR; ring
lemma cS_tr (x y : ℤ) : cS h k (x + y) (-x) = cS h k x y + cR h k x y := by unfold cS cR; ring
lemma cR_tr (x y : ℤ) : cR h k (x + y) (-x) = -cS h k x y := by unfold cS cR; ring

lemma cls_tcx (e : Bool) (a b : ℤ) : cls (tcx e a, tcx e b) := by
  cases e <;> simp only [cls, tcx] <;> constructor <;> simp <;> omega

/-- One third of a turn back: the triangle in the chart turned once. -/
lemma step_back (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) :
    tset h k A e a b = tset h k (fun i => A (i + 1)) e (b - k) (h + k - a - b - tep e) ∧
    kpA h k A (tcx e a) (tcx e b) = kpA h k (fun i => A (i + 1)) (tcx e (b - k)) (tcx e (h + k - a - b - tep e)) ∧
    cS h k (tcx e (b - k)) (tcx e (h + k - a - b - tep e)) = cR h k (tcx e a) (tcx e b) ∧
    cR h k (tcx e (b - k)) (tcx e (h + k - a - b - tep e)) =
      3 * cT h k - cS h k (tcx e a) (tcx e b) - cR h k (tcx e a) (tcx e b) := by
  have x1 : tcx e (b - k) = tcx e b - 3 * k := by simp only [tcx_eq]; ring
  have y1 : tcx e (h + k - a - b - tep e) = 3 * h + 3 * k - tcx e a - tcx e b := by simp only [tcx_eq]; ring
  rw [x1, y1]
  exact ⟨tset_rt' h k A e a b, (kpA_rot h k A _ _ _ _ (cS_rot1 h k _ _) (cR_rot1 h k _ _)).symm, cS_rot1 h k _ _,
    cR_rot1 h k _ _⟩

/-- One third of a turn forward. -/
lemma step_fwd (B : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) :
    tset h k (fun i => B (i + 1)) e a b = tset h k B e (h - a - b - tep e) (a + k) ∧
    kpA h k (fun i => B (i + 1)) (tcx e a) (tcx e b) = kpA h k B (tcx e (h - a - b - tep e)) (tcx e (a + k)) ∧
    cS h k (tcx e (h - a - b - tep e)) (tcx e (a + k)) =
      3 * cT h k - cS h k (tcx e a) (tcx e b) - cR h k (tcx e a) (tcx e b) ∧
    cR h k (tcx e (h - a - b - tep e)) (tcx e (a + k)) = cS h k (tcx e a) (tcx e b) := by
  have x1 : tcx e (h - a - b - tep e) = 3 * h - tcx e a - tcx e b := by simp only [tcx_eq]; ring
  have y1 : tcx e (a + k) = tcx e a + 3 * k := by simp only [tcx_eq]; ring
  rw [x1, y1]
  refine ⟨(tset_rt h k B e a b).symm, ?_, cS_rt h k _ _, cR_rt h k _ _⟩
  exact kpA_rot h k B (3 * h - tcx e a - tcx e b) (tcx e a + 3 * k) (tcx e a) (tcx e b) (by rw [cR_rt])
    (by rw [cS_rt, cR_rt]; ring)

lemma fun_add2 (A : Fin 3 → Fin 12) : (fun i => (fun j => A (j + 1)) (i + 1)) = fun i => A (i + 2) := by
  funext i; show A (i + 1 + 1) = A (i + 2); rw [add_assoc]; rfl

lemma fun_add0 (A : Fin 3 → Fin 12) : (fun i => A (i + 0)) = A := by funext i; simp

/-- From a turned chart back to the chart of the face. -/
lemma from_chart (B : Fin 3 → Fin 12) (m' : Fin 3) (e : Bool) (a b : ℤ) : ∃ a1 b1 : ℤ,
    tset h k (fun i => B (i + m')) e a b = tset h k B e a1 b1 ∧
    kpA h k (fun i => B (i + m')) (tcx e a) (tcx e b) = kpA h k B (tcx e a1) (tcx e b1) ∧
    (cenIn h k (tcx e a) (tcx e b) → cenIn h k (tcx e a1) (tcx e b1)) := by
  rcases fin3_cases m' with rfl | rfl | rfl
  · rw [fun_add0]; exact ⟨a, b, rfl, rfl, id⟩
  · obtain ⟨t1, k1, s1, r1⟩ := step_fwd h k B e a b
    refine ⟨_, _, t1, k1, fun hin => ?_⟩
    obtain ⟨i1, i2, i3⟩ := hin
    exact ⟨by rw [s1]; linarith, by rw [r1]; exact i1, by rw [s1, r1]; linarith⟩
  · obtain ⟨t1, k1, s1, r1⟩ := step_fwd h k (fun j => B (j + 1)) e a b
    obtain ⟨t2, k2, s2, r2⟩ := step_fwd h k B e (h - a - b - tep e) (a + k)
    rw [fun_add2] at t1 k1
    refine ⟨_, _, t1.trans t2, k1.trans k2, fun hin => ?_⟩
    obtain ⟨i1, i2, i3⟩ := hin
    exact ⟨by rw [s2, s1, r1]; linarith, by rw [r2, s1]; linarith, by rw [s2, r2, s1, r1]; linarith⟩

/-- A triangle with centre on the side `S = 0` has no corner across another side. -/
lemma tcrossS (hT : 0 < cT h k) (e : Bool) (a b : ℤ) (hin : cenIn h k (tcx e a) (tcx e b))
    (hS : cS h k (tcx e a) (tcx e b) = 0) :
    ∀ j, vS h k e a b j + vR h k e a b j ≤ cT h k ∧ 0 ≤ vR h k e a b j := by
  have hsum := tvert_sumS h k e a b
  rw [hS] at hsum
  have hne : ¬(vS h k e a b 0 = 0 ∧ vS h k e a b 1 = 0 ∧ vS h k e a b 2 = 0) := by
    rintro ⟨z0, z1, z2⟩
    have hk0 : k = 0 := by
      cases e
      · have : vS h k false a b 2 - vS h k false a b 0 = k := by simp [vS, tvert, cS]; ring
        omega
      · have : vS h k true a b 2 - vS h k true a b 0 = k := by simp [vS, tvert, cS]; ring
        omega
    have hh0 : h + k = 0 := by
      cases e
      · have : vS h k false a b 1 - vS h k false a b 0 = h + k := by simp [vS, tvert, cS]; ring
        omega
      · have : vS h k true a b 2 - vS h k true a b 1 = h + k := by simp [vS, tvert, cS]; ring
        omega
    have : h = 0 := by omega
    subst this hk0
    simp [cT] at hT
  rcases tcross h k hT e a b hin with hc | hc | hc
  · exact absurd ⟨by linarith [(hc 0).1, (hc 1).1, (hc 2).1], by linarith [(hc 0).1, (hc 1).1, (hc 2).1],
      by linarith [(hc 0).1, (hc 1).1, (hc 2).1]⟩ hne
  · exact hc
  · exact absurd ⟨by linarith [(hc 0).2, (hc 1).2, (hc 2).2], by linarith [(hc 0).2, (hc 1).2, (hc 2).2],
      by linarith [(hc 0).2, (hc 1).2, (hc 2).2]⟩ hne

end Pair

end DictoHeptahedraProof
