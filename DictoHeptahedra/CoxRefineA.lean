module

public import Mathlib
public import DictoHeptahedra.CoxCount

@[expose] public section

/-!
# Coxeter's net: lattice points in a chart, and weighted unit triangles

Tools for the subdivision of the class-`(h, k)` net. `co` gives the three barycentric coordinates (scaled by `T`) of a
lattice point of a chart, `cpt` its point on the icosahedron; `rotP`, `rotQ` turn the chart, `trP` crosses the side
`S = 0`. `UT`: three lattice points that are the corners of a lattice unit triangle. `wp v n` is the point with weights
`n` at the corners `v`, in the lattice refined by `m = ∑ n` (`fine_co`). `tri_match_v`: a point of the refined lattice
has the same weights at the same corners in every unit triangle that contains it. `flat_gen`: the unfolding `Flat` of a
point of a face plus a multiple of one fold vector.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

namespace CoxRefine

open Finset Function

/-! ## Coordinates and chart moves -/

/-- The barycentric coordinates `(U, S, R)` of a lattice point, scaled by `T`. -/
def co (h k : ℤ) (p : ℤ × ℤ) : Fin 3 → ℤ :=
  ![cT h k - cS h k p.1 p.2 - cR h k p.1 p.2, cS h k p.1 p.2, cR h k p.1 p.2]

/-- The point of the lattice point `p` in the chart `A`. -/
def cpt (h k : ℤ) (A : Fin 3 → Fin 12) (p : ℤ × ℤ) : Fin 12 → ℤ := upt A (co h k p 0) (co h k p 1) (co h k p 2)

def rotP (h k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (h - p.1 - p.2, p.1 + k)
def rotQ (h k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2 - k, h + k - p.1 - p.2)
def trP (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, -p.1)

lemma co_sum (h k : ℤ) (p : ℤ × ℤ) (μ : Fin 3) : co h k p (0 + μ) + co h k p (1 + μ) + co h k p (2 + μ) = cT h k := by
  rcases fin3_cases μ with rfl | rfl | rfl <;> simp [co] <;> ring

lemma fin3_cov : ∀ μ i : Fin 3, i = 0 + μ ∨ i = 1 + μ ∨ i = 2 + μ := by decide

lemma co_inj {h k : ℤ} (hT : 0 < cT h k) {p p' : ℤ × ℤ} (h1 : co h k p 1 = co h k p' 1) (h2 : co h k p 2 = co h k p' 2) :
    p = p' := by
  have e1 : cS h k p.1 p.2 = cS h k p'.1 p'.2 := h1
  have e2 : cR h k p.1 p.2 = cR h k p'.1 p'.2 := h2
  have a1 : ∀ q : ℤ × ℤ, q.1 * cT h k = cS h k q.1 q.2 * h - cR h k q.1 q.2 * k := fun q => by unfold cS cR cT; ring
  have a2 : ∀ q : ℤ × ℤ, q.2 * cT h k = cS h k q.1 q.2 * k + cR h k q.1 q.2 * (h + k) := fun q => by
    unfold cS cR cT; ring
  refine Prod.ext (mul_right_cancel₀ hT.ne' ?_) (mul_right_cancel₀ hT.ne' ?_)
  · rw [a1, a1, e1, e2]
  · rw [a2, a2, e1, e2]

lemma co_rotP (h k : ℤ) (p : ℤ × ℤ) : co h k (rotP h k p) = ![co h k p 2, co h k p 0, co h k p 1] := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [co, rotP, cS, cR, cT] <;> ring

lemma co_rotQ (h k : ℤ) (p : ℤ × ℤ) : co h k (rotQ h k p) = ![co h k p 1, co h k p 2, co h k p 0] := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [co, rotQ, cS, cR, cT] <;> ring

lemma co_trP (h k : ℤ) (p : ℤ × ℤ) :
    co h k (trP p) = ![co h k p 0 + co h k p 1, co h k p 2 + co h k p 1, -co h k p 1] := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [co, trP, cS, cR, cT] <;> ring

lemma cpt_rotP (h k : ℤ) (A : Fin 3 → Fin 12) (p : ℤ × ℤ) :
    cpt h k (fun i => A (i + 1)) p = cpt h k A (rotP h k p) := by
  unfold cpt; rw [upt_rot, co_rotP]; rfl

lemma cpt_rotQ (h k : ℤ) (A : Fin 3 → Fin 12) (p : ℤ × ℤ) :
    cpt h k A p = cpt h k (fun i => A (i + 1)) (rotQ h k p) := by
  unfold cpt; rw [upt_rot, co_rotQ]; rfl

lemma cpt_trP (h k : ℤ) (A : Fin 3 → Fin 12) (hA : oth (A 0) (A 2) (opp A 1) = A 1) (p : ℤ × ℤ)
    (h0 : 0 ≤ co h k p 0) (h2 : 0 ≤ co h k p 2) (h01 : 0 ≤ co h k p 0 + co h k p 1)
    (h21 : 0 ≤ co h k p 2 + co h k p 1) : cpt h k ![A 0, A 2, opp A 1] (trP p) = cpt h k A p := by
  unfold cpt; rw [co_trP]; exact upt_tr A hA _ _ _ h0 h2 h01 h21

/-- A point with at most the coordinate `i` negative: one fold vector. -/
lemma upt_one (A : Fin 3 → Fin 12) (c : Fin 3 → ℤ) (i : Fin 3) (hpos : ∀ i', i' ≠ i → 0 ≤ c i') (l : Fin 12) :
    upt A (c 0) (c 1) (c 2) l = lpt A ![c 0, c 1, c 2] l + max 0 (-(c i)) * dl A i l := by
  rcases fin3_cases i with rfl | rfl | rfl
  · have h1 := hpos 1 (by decide); have h2 := hpos 2 (by decide)
    simp only [upt]; rw [max_eq_left (by omega : -c 1 ≤ 0), max_eq_left (by omega : -c 2 ≤ 0)]; ring
  · have h1 := hpos 0 (by decide); have h2 := hpos 2 (by decide)
    simp only [upt]; rw [max_eq_left (by omega : -c 0 ≤ 0), max_eq_left (by omega : -c 2 ≤ 0)]; ring
  · have h1 := hpos 0 (by decide); have h2 := hpos 1 (by decide)
    simp only [upt]; rw [max_eq_left (by omega : -c 0 ≤ 0), max_eq_left (by omega : -c 1 ≤ 0)]; ring

lemma cpt_nonneg (h k : ℤ) (A : Fin 3 → Fin 12) (p : ℤ × ℤ) (hd : ∀ i, co h k p i ≤ cT h k) (l : Fin 12) :
    0 ≤ cpt h k A p l := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  have e0 : co h k p 0 = cT h k - cS h k p.1 p.2 - cR h k p.1 p.2 := rfl
  have e1 : co h k p 1 = cS h k p.1 p.2 := rfl
  have e2 : co h k p 2 = cR h k p.1 p.2 := rfl
  exact upt_nonneg (cT h k) A _ _ ⟨by omega, by omega, by omega⟩ l

/-- **Unfolding** a point of a face plus a multiple of one fold vector. -/
lemma flat_gen (f : Fin 20) (i : Fin 3) (u s r c : ℤ) (g : Fin 12 → ℤ)
    (hg : ∀ l, g l = lpt (icoO f) ![u, s, r] l + c * dl (icoO f) i l) (hpos : ∀ l, 0 ≤ g l) :
    Flat g = fun l => lpt (icoO f) ![u, s, r] l + max 0 (-((![u, s, r] : Fin 3 → ℤ) i)) * dl (icoO f) i l := by
  obtain ⟨n0, n1, n2, hfar, hfv, hW⟩ := chart_flat f i
  obtain ⟨a01, a02, a12⟩ := icoO_inj f
  have hne : ∀ j, icoO f j ≠ opp (icoO f) i := fun j => by
    rcases fin3_cases j with rfl | rfl | rfl
    exacts [n0.symm, n1.symm, n2.symm]
  have go : g (opp (icoO f) i) = c := by
    rw [hg, lptA3]; simp [dl, ind, hne]
  have gi : g (icoO f i) = (![u, s, r] : Fin 3 → ℤ) i + c := by
    rcases fin3_cases i with rfl | rfl | rfl <;> rw [hg, lptA3] <;>
      simp [dl, ind, a01, a02, a12, a01.symm, a02.symm, a12.symm, n0, n1, n2] <;> ring
  have gz : ∀ z, z ≠ icoO f 0 → z ≠ icoO f 1 → z ≠ icoO f 2 → z ≠ opp (icoO f) i → g z = 0 := by
    intro z z0 z1 z2 zo
    have zi : icoO f i ≠ z := by
      rcases fin3_cases i with rfl | rfl | rfl
      exacts [z0.symm, z1.symm, z2.symm]
    rw [hg, lptA3]; simp [dl, ind, z0.symm, z1.symm, z2.symm, zo.symm, zi]
  have hmm : min ((![u, s, r] : Fin 3 → ℤ) i + c) c = c - max 0 (-((![u, s, r] : Fin 3 → ℤ) i)) := by
    rcases le_total 0 ((![u, s, r] : Fin 3 → ℤ) i) with hx | hx
    · rw [min_eq_right (by omega), max_eq_left (by omega)]; ring
    · rw [min_eq_left (by omega), max_eq_right (by omega)]; ring
  have hmin : min (g (min (icoO f i) (opp (icoO f) i))) (g (max (icoO f i) (opp (icoO f) i))) =
      c - max 0 (-((![u, s, r] : Fin 3 → ℤ) i)) := by
    rcases le_total (icoO f i) (opp (icoO f) i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, gi, go]; exact hmm
    · rw [min_eq_right hle, max_eq_left hle, gi, go, min_comm]; exact hmm
  funext l
  have hF : ∀ x y, ¬(x = min (icoO f i) (opp (icoO f) i) ∧ y = max (icoO f i) (opp (icoO f) i)) →
      (if far2 x y then min (g x) (g y) * fv x y l else 0) = 0 := by
    intro x y hxy
    split_ifs with hf
    · have h0 : min (g x) (g y) = 0 := by
        by_contra hne0
        have hx : g x ≠ 0 := fun h0 => hne0 (by rw [h0]; exact min_eq_left (hpos y))
        have hy : g y ≠ 0 := fun h0 => hne0 (by rw [h0]; exact min_eq_right (hpos x))
        have hx' : x = icoO f 0 ∨ x = icoO f 1 ∨ x = icoO f 2 ∨ x = opp (icoO f) i := by
          by_contra hh; push_neg at hh; exact hx (gz x hh.1 hh.2.1 hh.2.2.1 hh.2.2.2)
        have hy' : y = icoO f 0 ∨ y = icoO f 1 ∨ y = icoO f 2 ∨ y = opp (icoO f) i := by
          by_contra hh; push_neg at hh; exact hy (gz y hh.1 hh.2.1 hh.2.2.1 hh.2.2.2)
        exact hxy (hW x y hf hx' hy')
      rw [h0, zero_mul]
    · rfl
  unfold Flat
  rw [Finset.sum_eq_single (min (icoO f i) (opp (icoO f) i))
      (fun x _ hx => Finset.sum_eq_zero fun y _ => hF x y (fun hh => hx hh.1)) (fun hh => absurd (mem_univ _) hh),
    Finset.sum_eq_single (max (icoO f i) (opp (icoO f) i)) (fun y _ hy => hF _ y (fun hh => hy hh.2))
      (fun hh => absurd (mem_univ _) hh), if_pos hfar, hmin, hfv, hg]
  ring

/-! ## Unit triangles -/

/-- Three lattice points that are the corners of a lattice unit triangle. -/
def UT (v : Fin 3 → ℤ × ℤ) : Prop := Injective v ∧ ∃ e a b, ∀ j, ∃ j', v j = tvert e a b j'

lemma tvert_injective (e : Bool) (a b : ℤ) : Injective (tvert e a b) := by
  intro i j hij
  by_contra hne
  have := tvert_unit e a b i j hne
  rw [hij] at this
  simp [eN] at this

lemma UT_tvert (e : Bool) (a b : ℤ) : UT (tvert e a b) := ⟨tvert_injective e a b, e, a, b, fun j => ⟨j, rfl⟩⟩

lemma UT.equiv {v : Fin 3 → ℤ × ℤ} (hv : UT v) :
    ∃ e a b, ∃ σ : Equiv.Perm (Fin 3), ∀ j, v j = tvert e a b (σ j) := by
  obtain ⟨hinj, e, a, b, hj⟩ := hv
  choose σ hσ using hj
  have hσi : Injective σ := fun i j hij => hinj (by rw [hσ i, hσ j, hij])
  exact ⟨e, a, b, Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi), hσ⟩

lemma UT.unit {v : Fin 3 → ℤ × ℤ} (hv : UT v) {j j' : Fin 3} (hne : j ≠ j') :
    eN ((v j').1 - (v j).1) ((v j').2 - (v j).2) = 1 := by
  obtain ⟨e, a, b, σ, hσ⟩ := hv.equiv
  rw [hσ j, hσ j']; exact tvert_unit e a b _ _ (σ.injective.ne hne)

lemma UT_map {ψ : ℤ × ℤ → ℤ × ℤ} (hinj : Injective ψ)
    (hψ : ∀ e a b, ∃ e' a' b', ∀ j, ∃ j', ψ (tvert e a b j) = tvert e' a' b' j') {v : Fin 3 → ℤ × ℤ} (hv : UT v) :
    UT (ψ ∘ v) := by
  obtain ⟨hi, e, a, b, hj⟩ := hv
  obtain ⟨e', a', b', h'⟩ := hψ e a b
  refine ⟨hinj.comp hi, e', a', b', fun j => ?_⟩
  obtain ⟨j1, h1⟩ := hj j
  obtain ⟨j2, h2⟩ := h' j1
  exact ⟨j2, by simp only [comp_apply, h1, h2]⟩

lemma UT_rotP (h k : ℤ) {v : Fin 3 → ℤ × ℤ} (hv : UT v) : UT (rotP h k ∘ v) := by
  refine UT_map (fun p q hpq => ?_) (fun e a b => ⟨e, h - a - b - tep e, a + k, fun j => ?_⟩) hv
  · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
    dsimp only [rotP] at h1 h2; rw [Prod.mk.injEq]; omega
  · cases e <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first
      | (refine ⟨0, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨1, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨2, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)

lemma UT_rotQ (h k : ℤ) {v : Fin 3 → ℤ × ℤ} (hv : UT v) : UT (rotQ h k ∘ v) := by
  refine UT_map (fun p q hpq => ?_) (fun e a b => ⟨e, b - k, h + k - a - b - tep e, fun j => ?_⟩) hv
  · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
    dsimp only [rotQ] at h1 h2; rw [Prod.mk.injEq]; omega
  · cases e <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first
      | (refine ⟨0, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨1, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨2, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)

lemma UT_trP {v : Fin 3 → ℤ × ℤ} (hv : UT v) : UT (trP ∘ v) := by
  refine UT_map (fun p q hpq => ?_) (fun e a b => ⟨!e, a + b + (tep e - 1), -a - 1, fun j => ?_⟩) hv
  · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
    dsimp only [trP] at h1 h2; rw [Prod.mk.injEq]; omega
  · cases e <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first
      | (refine ⟨0, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨1, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨2, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)

lemma UT_add (c : ℤ × ℤ) {v : Fin 3 → ℤ × ℤ} (hv : UT v) : UT (fun j => (c.1 + (v j).1, c.2 + (v j).2)) := by
  refine UT_map (ψ := fun p => (c.1 + p.1, c.2 + p.2)) (fun p q hpq => ?_)
    (fun e a b => ⟨e, c.1 + a, c.2 + b, fun j => ?_⟩) hv
  · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
    dsimp only at h1 h2; rw [Prod.mk.injEq]; omega
  · cases e <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first
      | (refine ⟨0, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨1, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨2, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)

lemma UT_sub (c : ℤ × ℤ) {v : Fin 3 → ℤ × ℤ} (hv : UT v) : UT (fun j => (c.1 - (v j).1, c.2 - (v j).2)) := by
  refine UT_map (ψ := fun p => (c.1 - p.1, c.2 - p.2)) (fun p q hpq => ?_)
    (fun e a b => ⟨!e, c.1 - a - 1, c.2 - b - 1, fun j => ?_⟩) hv
  · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
    dsimp only at h1 h2; rw [Prod.mk.injEq]; omega
  · cases e <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first
      | (refine ⟨0, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨1, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)
      | (refine ⟨2, ?_⟩; simp [tvert, rotP, rotQ, trP, tep, Prod.ext_iff] <;> omega)

/-! ## Weighted points -/

/-- The point with weights `n` at the corners `v` (in the lattice refined by `∑ n`). -/
def wp (v : Fin 3 → ℤ × ℤ) (n : Fin 3 → ℤ) : ℤ × ℤ := (∑ j, n j * (v j).1, ∑ j, n j * (v j).2)

lemma fine_co (h k m : ℤ) (v : Fin 3 → ℤ × ℤ) (n : Fin 3 → ℤ) (hs : ∑ j, n j = m) (i : Fin 3) :
    co (m * h) (m * k) (wp v n) i = m * ∑ j, n j * co h k (v j) i := by
  have hs' : n 0 + n 1 + n 2 = m := by rw [← hs, Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [co, wp, cS, cR, cT, Fin.sum_univ_three]
  · linear_combination (-(m * (h * h + h * k + k * k))) * hs'
  · ring
  · ring

lemma wp_rotP (h k m : ℤ) (v : Fin 3 → ℤ × ℤ) (n : Fin 3 → ℤ) (hs : ∑ j, n j = m) :
    wp (rotP h k ∘ v) n = rotP (m * h) (m * k) (wp v n) := by
  have hs' : n 0 + n 1 + n 2 = m := by rw [← hs, Fin.sum_univ_three]
  refine Prod.ext ?_ ?_ <;> simp [wp, rotP, Fin.sum_univ_three]
  · linear_combination h * hs'
  · linear_combination k * hs'

lemma wp_rotQ (h k m : ℤ) (v : Fin 3 → ℤ × ℤ) (n : Fin 3 → ℤ) (hs : ∑ j, n j = m) :
    wp (rotQ h k ∘ v) n = rotQ (m * h) (m * k) (wp v n) := by
  have hs' : n 0 + n 1 + n 2 = m := by rw [← hs, Fin.sum_univ_three]
  refine Prod.ext ?_ ?_ <;> simp [wp, rotQ, Fin.sum_univ_three]
  · linear_combination (-k) * hs'
  · linear_combination (h + k) * hs'

lemma wp_trP (v : Fin 3 → ℤ × ℤ) (n : Fin 3 → ℤ) : wp (trP ∘ v) n = trP (wp v n) := by
  refine Prod.ext ?_ ?_ <;> simp [wp, trP, Fin.sum_univ_three] <;> ring

/-! ## One point, one set of weights -/

lemma small_mul {m D r : ℤ} (hm : 0 < m) (h : m * D = r) (h1 : -m ≤ r) (h2 : r ≤ m) : D = -1 ∨ D = 0 ∨ D = 1 := by
  have a : -1 ≤ D := by
    by_contra hc; rw [not_le] at hc
    nlinarith [mul_nonneg hm.le (by omega : (0 : ℤ) ≤ -2 - D)]
  have b : D ≤ 1 := by
    by_contra hc; rw [not_le] at hc
    nlinarith [mul_nonneg hm.le (by omega : (0 : ℤ) ≤ D - 2)]
  omega

lemma tvert_off (e : Bool) (a b : ℤ) (j : Fin 3) :
    (tvert e a b j).1 = a + (tvert e 0 0 j).1 ∧ (tvert e a b j).2 = b + (tvert e 0 0 j).2 := by
  cases e <;> rcases fin3_cases j with rfl | rfl | rfl <;> simp [tvert]

set_option maxHeartbeats 1600000 in
lemma tri_match {m : ℤ} (hm : 0 < m) (e e' : Bool) (a b a' b' : ℤ) (n n' : Fin 3 → ℤ) (hn : ∀ j, 0 ≤ n j)
    (hn' : ∀ j, 0 ≤ n' j) (sn : n 0 + n 1 + n 2 = m) (sn' : n' 0 + n' 1 + n' 2 = m)
    (hw : wp (tvert e a b) n = wp (tvert e' a' b') n') :
    ∀ j, 0 < n j → ∃ j', tvert e a b j = tvert e' a' b' j' ∧ n j = n' j' := by
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp only [wp, Fin.sum_univ_three] at h1 h2
  rw [(tvert_off e a b 0).1, (tvert_off e a b 1).1, (tvert_off e a b 2).1, (tvert_off e' a' b' 0).1,
    (tvert_off e' a' b' 1).1, (tvert_off e' a' b' 2).1] at h1
  rw [(tvert_off e a b 0).2, (tvert_off e a b 1).2, (tvert_off e a b 2).2, (tvert_off e' a' b' 0).2,
    (tvert_off e' a' b' 1).2, (tvert_off e' a' b' 2).2] at h2
  have k1 : m * (a' - a) = (n 0 * (tvert e 0 0 0).1 + n 1 * (tvert e 0 0 1).1 + n 2 * (tvert e 0 0 2).1) -
      (n' 0 * (tvert e' 0 0 0).1 + n' 1 * (tvert e' 0 0 1).1 + n' 2 * (tvert e' 0 0 2).1) := by
    linear_combination (-1 : ℤ) * h1 + a * sn - a' * sn'
  have k2 : m * (b' - b) = (n 0 * (tvert e 0 0 0).2 + n 1 * (tvert e 0 0 1).2 + n 2 * (tvert e 0 0 2).2) -
      (n' 0 * (tvert e' 0 0 0).2 + n' 1 * (tvert e' 0 0 1).2 + n' 2 * (tvert e' 0 0 2).2) := by
    linear_combination (-1 : ℤ) * h2 + b * sn - b' * sn'
  have p0 := hn 0; have p1 := hn 1; have p2 := hn 2
  have q0 := hn' 0; have q1 := hn' 1; have q2 := hn' 2
  clear h1 h2 hw hn hn'
  intro j hj
  cases e <;> cases e' <;> simp [tvert] at k1 k2 <;>
    rcases small_mul hm k1 (by omega) (by omega) with d1 | d1 | d1 <;>
    rcases small_mul hm k2 (by omega) (by omega) with d2 | d2 | d2 <;>
    rw [d1] at k1 <;> rw [d2] at k2 <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    first
    | exact ⟨0, by simp [tvert, Prod.ext_iff] <;> omega, by omega⟩
    | exact ⟨1, by simp [tvert, Prod.ext_iff] <;> omega, by omega⟩
    | exact ⟨2, by simp [tvert, Prod.ext_iff] <;> omega, by omega⟩

/-- **A point of the refined lattice has the same weights at the same corners in every unit triangle that contains
it.** -/
lemma tri_match_v {m : ℤ} (hm : 0 < m) {v v' : Fin 3 → ℤ × ℤ} (hv : UT v) (hv' : UT v') {n n' : Fin 3 → ℤ}
    (hn : ∀ j, 0 ≤ n j) (hn' : ∀ j, 0 ≤ n' j) (sn : ∑ j, n j = m) (sn' : ∑ j, n' j = m) (hw : wp v n = wp v' n') :
    ∀ j, 0 < n j → ∃ j', v j = v' j' ∧ n j = n' j' := by
  obtain ⟨e, a, b, σ, hσ⟩ := hv.equiv
  obtain ⟨e', a', b', σ', hσ'⟩ := hv'.equiv
  have key : ∀ (w : Fin 3 → ℤ × ℤ) (e : Bool) (a b : ℤ) (σ : Equiv.Perm (Fin 3)) (n : Fin 3 → ℤ),
      (∀ j, w j = tvert e a b (σ j)) → wp (tvert e a b) (n ∘ σ.symm) = wp w n := by
    intro w e a b σ n hw
    refine Prod.ext ?_ ?_
    · show ∑ j, (n ∘ σ.symm) j * (tvert e a b j).1 = ∑ j, n j * (w j).1
      rw [← Equiv.sum_comp σ]; exact Finset.sum_congr rfl fun j _ => by simp [hw j]
    · show ∑ j, (n ∘ σ.symm) j * (tvert e a b j).2 = ∑ j, n j * (w j).2
      rw [← Equiv.sum_comp σ]; exact Finset.sum_congr rfl fun j _ => by simp [hw j]
  have s1 : (n ∘ σ.symm) 0 + (n ∘ σ.symm) 1 + (n ∘ σ.symm) 2 = m := by
    rw [← sn, ← Fin.sum_univ_three (n ∘ σ.symm)]; exact Equiv.sum_comp σ.symm n
  have s2 : (n' ∘ σ'.symm) 0 + (n' ∘ σ'.symm) 1 + (n' ∘ σ'.symm) 2 = m := by
    rw [← sn', ← Fin.sum_univ_three (n' ∘ σ'.symm)]; exact Equiv.sum_comp σ'.symm n'
  have hm' := tri_match hm e e' a b a' b' (n ∘ σ.symm) (n' ∘ σ'.symm) (fun j => hn _) (fun j => hn' _) s1 s2
    ((key v e a b σ n hσ).trans (hw.trans (key v' e' a' b' σ' n' hσ').symm))
  intro j hj
  obtain ⟨j2, h1, h2⟩ := hm' (σ j) (by simpa using hj)
  refine ⟨σ'.symm j2, ?_, ?_⟩
  · rw [hσ j, hσ' (σ'.symm j2), Equiv.apply_symm_apply, h1]
  · simpa using h2

lemma lpt_nonneg_gen {nV : ℕ} (A : Fin 3 → Fin nV) (c : Z3) (hc : ∀ i, 0 ≤ c i) (l : Fin nV) : 0 ≤ lpt A c l := by
  unfold lpt; exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hc i; exact le_rfl]

lemma lpt_le_of_match {nV : ℕ} {lab lab' : Fin 3 → Fin nV} (hl : Injective lab) (hl' : Injective lab') {n n' : Z3}
    (hn' : ∀ j, 0 ≤ n' j) (hn : ∀ j, 0 ≤ n j) (M : ∀ j, 0 < n j → ∃ j', lab j = lab' j' ∧ n j = n' j') (w : Fin nV) :
    lpt lab n w ≤ lpt lab' n' w := by
  by_cases hw : ∃ j, lab j = w
  · obtain ⟨j, rfl⟩ := hw
    rw [lpt_self hl]
    rcases (hn j).eq_or_lt with h0 | hpos
    · rw [← h0]; exact lpt_nonneg_gen _ _ hn' _
    · obtain ⟨j', e1, e2⟩ := M j hpos
      rw [e1, lpt_self hl', e2]
  · rw [not_exists] at hw
    rw [lpt_out hw]; exact lpt_nonneg_gen _ _ hn' _

/-- Equal weights at equal labels: equal points. -/
lemma lpt_match {nV : ℕ} {lab lab' : Fin 3 → Fin nV} (hl : Injective lab) (hl' : Injective lab') {n n' : Z3}
    (hn : ∀ j, 0 ≤ n j) (hn' : ∀ j, 0 ≤ n' j) (M : ∀ j, 0 < n j → ∃ j', lab j = lab' j' ∧ n j = n' j')
    (M' : ∀ j, 0 < n' j → ∃ j', lab' j = lab j' ∧ n' j = n j') : lpt lab n = lpt lab' n' :=
  funext fun w => le_antisymm (lpt_le_of_match hl hl' hn' hn M w) (lpt_le_of_match hl' hl hn hn' M' w)

end CoxRefine

end DictoHeptahedraProof
