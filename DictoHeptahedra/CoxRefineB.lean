module

public import Mathlib
public import DictoHeptahedra.CoxRefineA

@[expose] public section

/-!
# Coxeter's net: a point of a subdivided triangle in the charts of the faces

A triangulation `L` with a point map `P` onto the class-`(h, k)` net is subdivided `m`-fold. `Psi` sends a point of the
subdivision (weights on corner labels) to its point of the class-`(mh, mk)` net: the weighted sum of the corner points,
unfolded. `RepD` records such a point in the chart of a face: the corners of its triangle as lattice points, and the
point itself in the refined lattice. `cross` carries the record to the face across a side, `psi_home` computes `Psi` in
the face of the triangle's centre, `inface` moves to the face that contains the point, and `compare` shows that two
records of one point of the net have the same weights at the same labels. `psi_inj`: `Psi` is injective on the points
of the subdivision.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

namespace CoxRefine

open Finset Function

lemma cT_mul (h k m : ℤ) : cT (m * h) (m * k) = m * m * cT h k := by unfold cT; ring

lemma cT_mul_pos {h k m : ℤ} (hT : 0 < cT h k) (hm : 0 < m) : 0 < cT (m * h) (m * k) := by
  rw [cT_mul]; exact mul_pos (mul_pos hm hm) hT

lemma co_sum0 (h k : ℤ) (p : ℤ × ℤ) : co h k p 0 + co h k p 1 + co h k p 2 = cT h k := by
  simpa using co_sum h k p 0

lemma vec3_eta (c : Fin 3 → ℤ) : ![c 0, c 1, c 2] = c := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

lemma wsum_nonneg {n c : Fin 3 → ℤ} (hn : ∀ j, 0 ≤ n j) (hc : ∀ j, 0 < n j → 0 ≤ c j) : 0 ≤ ∑ j, n j * c j :=
  Finset.sum_nonneg fun j _ => by
    rcases (hn j).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · exact mul_nonneg hp.le (hc j hp)

lemma fine_nonneg {h k m : ℤ} (hm : 0 < m) {v : Fin 3 → ℤ × ℤ} {n : Fin 3 → ℤ} (hn : ∀ j, 0 ≤ n j)
    (hs : ∑ j, n j = m) (i : Fin 3) (hc : ∀ j, 0 < n j → 0 ≤ co h k (v j) i) :
    0 ≤ co (m * h) (m * k) (wp v n) i := by
  rw [fine_co h k m v n hs]; exact mul_nonneg hm.le (wsum_nonneg hn hc)

lemma fine_le {h k m : ℤ} (hm : 0 < m) {v : Fin 3 → ℤ × ℤ} {n : Fin 3 → ℤ} (hn : ∀ j, 0 ≤ n j)
    (hs : ∑ j, n j = m) (i : Fin 3) (hc : ∀ j, 0 < n j → co h k (v j) i ≤ cT h k) :
    co (m * h) (m * k) (wp v n) i ≤ cT (m * h) (m * k) := by
  rw [fine_co h k m v n hs, cT_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  have h1 : 0 ≤ ∑ j, n j * (cT h k - co h k (v j) i) := wsum_nonneg hn fun j hj => by linarith [hc j hj]
  have h2 : ∑ j, n j * (cT h k - co h k (v j) i) = m * cT h k - ∑ j, n j * co h k (v j) i := by
    rw [← hs, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- A corner across a side has its neighbours on the near side of the other two. -/
lemma cross_co {h k : ℤ} (hT : 0 < cT h k) (p p' : ℤ × ℤ) (hN : eN (p'.1 - p.1) (p'.2 - p.2) = 1)
    (hd : ∀ i, co h k p i ≤ cT h k) (hd' : ∀ i, co h k p' i ≤ cT h k) (μ : Fin 3) (hneg : co h k p (1 + μ) < 0) :
    0 ≤ co h k p' (0 + μ) ∧ 0 ≤ co h k p' (2 + μ) := by
  have a0 := hd 0; have a1 := hd 1; have a2 := hd 2
  have b0 := hd' 0; have b1 := hd' 1; have b2 := hd' 2
  have E0 : ∀ q : ℤ × ℤ, co h k q 0 = cT h k - cS h k q.1 q.2 - cR h k q.1 q.2 := fun _ => rfl
  have E1 : ∀ q : ℤ × ℤ, co h k q 1 = cS h k q.1 q.2 := fun _ => rfl
  have E2 : ∀ q : ℤ × ℤ, co h k q 2 = cR h k q.1 q.2 := fun _ => rfl
  rw [E0] at a0 b0; rw [E1] at a1 b1; rw [E2] at a2 b2
  obtain ⟨c1, c2, c3⟩ := cross_one h k hT p.1 p.2 p'.1 p'.2 hN (by omega) a1 a2 (by omega) b1 b2
  rcases fin3_cases μ with rfl | rfl | rfl
  · have hneg' : co h k p 1 < 0 := hneg
    rw [E1] at hneg'
    have := c1 hneg'
    show 0 ≤ co h k p' 0 ∧ 0 ≤ co h k p' 2
    rw [E0, E2]; omega
  · have hneg' : co h k p 2 < 0 := hneg
    rw [E2] at hneg'
    have := c2 hneg'
    show 0 ≤ co h k p' 1 ∧ 0 ≤ co h k p' 0
    rw [E0, E1]; omega
  · have hneg' : co h k p 0 < 0 := hneg
    rw [E0] at hneg'
    have := c3 (by omega)
    show 0 ≤ co h k p' 2 ∧ 0 ≤ co h k p' 1
    rw [E1, E2]; omega

/-- A point on a side: its corners of positive weight lie in the two faces of that side. -/
lemma side_dia {h k : ℤ} (hT : 0 < cT h k) {v : Fin 3 → ℤ × ℤ} (hv : UT v) (hd : ∀ j i, co h k (v j) i ≤ cT h k)
    (μ : Fin 3) {n : Fin 3 → ℤ} (hn : ∀ j, 0 ≤ n j) (hz : ∑ j, n j * co h k (v j) (1 + μ) = 0) :
    ∀ j, 0 < n j → 0 ≤ co h k (v j) (0 + μ) ∧ 0 ≤ co h k (v j) (2 + μ) := by
  intro j hj
  have hsum := co_sum h k (v j) μ
  by_cases hall : ∀ j', 0 ≤ co h k (v j') (1 + μ)
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => mul_nonneg (hn j') (hall j')).1 hz j (mem_univ _)
    have h1 : co h k (v j) (1 + μ) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · omega
      · exact h
    have := hd j (0 + μ); have := hd j (2 + μ)
    constructor <;> omega
  · rw [not_forall] at hall
    obtain ⟨j1, hj1⟩ := hall
    rw [not_le] at hj1
    by_cases hjj : j = j1
    · subst hjj
      have := hd j (0 + μ); have := hd j (2 + μ)
      constructor <;> omega
    · exact cross_co hT (v j1) (v j) (hv.unit (Ne.symm hjj)) (hd j1) (hd j) μ hj1

section Rep

variable {nV : ℕ} (h k m : ℤ) (P : Fin nV → Fin 12 → ℤ)

/-- A point of the subdivision, recorded in the chart `A`: weights `n` at the labels `lab`, whose points are the lattice
points `v` of the chart (for the positive weights, or all when `full`); `q` its point of the refined net. -/
structure RepD (A : Fin 3 → Fin 12) (q : Fin 12 → ℤ) (lab : Fin 3 → Fin nV) (n : Fin 3 → ℤ) (v : Fin 3 → ℤ × ℤ)
    (full : Prop) : Prop where
  nn : ∀ j, 0 ≤ n j
  sm : ∑ j, n j = m
  ut : UT v
  hP : ∀ j, (0 < n j ∨ full) → P (lab j) = cpt h k A (v j)
  hq : q = cpt (m * h) (m * k) A (wp v n)

variable {h k m P}

lemma RepD.weaken {A : Fin 3 → Fin 12} {q : Fin 12 → ℤ} {lab : Fin 3 → Fin nV} {n : Fin 3 → ℤ} {v : Fin 3 → ℤ × ℤ}
    {full : Prop} (H : RepD h k m P A q lab n v full) : RepD h k m P A q lab n v False :=
  ⟨H.nn, H.sm, H.ut, fun j hj => H.hP j (Or.inl (hj.resolve_right id)), H.hq⟩

lemma RepD.rotP {A : Fin 3 → Fin 12} {q : Fin 12 → ℤ} {lab : Fin 3 → Fin nV} {n : Fin 3 → ℤ} {v : Fin 3 → ℤ × ℤ}
    {full : Prop} (H : RepD h k m P (fun i => A (i + 1)) q lab n v full) :
    RepD h k m P A q lab n (rotP h k ∘ v) full :=
  ⟨H.nn, H.sm, UT_rotP h k H.ut, fun j hj => by rw [H.hP j hj, cpt_rotP]; rfl,
    by rw [H.hq, cpt_rotP, wp_rotP h k m v n H.sm]⟩

lemma RepD.rotQ {A : Fin 3 → Fin 12} {q : Fin 12 → ℤ} {lab : Fin 3 → Fin nV} {n : Fin 3 → ℤ} {v : Fin 3 → ℤ × ℤ}
    {full : Prop} (H : RepD h k m P A q lab n v full) :
    RepD h k m P (fun i => A (i + 1)) q lab n (rotQ h k ∘ v) full :=
  ⟨H.nn, H.sm, UT_rotQ h k H.ut, fun j hj => by rw [H.hP j hj, cpt_rotQ]; rfl,
    by rw [H.hq, cpt_rotQ, wp_rotQ h k m v n H.sm]⟩

lemma RepD.tr (hm : 0 < m) {A : Fin 3 → Fin 12} (hA : oth (A 0) (A 2) (opp A 1) = A 1) {q : Fin 12 → ℤ}
    {lab : Fin 3 → Fin nV} {n : Fin 3 → ℤ} {v : Fin 3 → ℤ × ℤ} {full : Prop} (H : RepD h k m P A q lab n v full)
    (hd : ∀ j, (0 < n j ∨ full) → 0 ≤ co h k (v j) 0 ∧ 0 ≤ co h k (v j) 2 ∧ ∀ i, co h k (v j) i ≤ cT h k) :
    RepD h k m P ![A 0, A 2, opp A 1] q lab n (trP ∘ v) full := by
  refine ⟨H.nn, H.sm, UT_trP H.ut, fun j hj => ?_, ?_⟩
  · obtain ⟨h0, h2, hle⟩ := hd j hj
    have hs := co_sum0 h k (v j)
    have := hle 0; have := hle 2
    rw [H.hP j hj]
    exact (cpt_trP h k A hA (v j) h0 h2 (by omega) (by omega)).symm
  · have hd' : ∀ j, 0 < n j → 0 ≤ co h k (v j) 0 ∧ 0 ≤ co h k (v j) 2 ∧ ∀ i, co h k (v j) i ≤ cT h k :=
      fun j hj => hd j (Or.inl hj)
    have f0 := fine_nonneg hm H.nn H.sm 0 fun j hj => (hd' j hj).1
    have f2 := fine_nonneg hm H.nn H.sm 2 fun j hj => (hd' j hj).2.1
    have g0 := fine_le hm H.nn H.sm 0 fun j hj => (hd' j hj).2.2 0
    have g2 := fine_le hm H.nn H.sm 2 fun j hj => (hd' j hj).2.2 2
    have hs := co_sum0 (m * h) (m * k) (wp v n)
    rw [H.hq, wp_trP]
    exact (cpt_trP (m * h) (m * k) A hA (wp v n) f0 f2 (by omega) (by omega)).symm

variable (h k m P)

lemma fin3_add_two (A : Fin 3 → Fin 12) : (fun i => (fun j => A (j + 1)) (i + 1)) = fun i => A (i + 2) := fun_add2 A

/-- Turning to the chart that starts at the corner `μ`. -/
lemma rotTo (A : Fin 3 → Fin 12) (μ : Fin 3) : ∃ ψ : ℤ × ℤ → ℤ × ℤ, (∀ p i, co h k (ψ p) i = co h k p (i + μ)) ∧
    ∀ q (lab : Fin 3 → Fin nV) n v full, RepD h k m P A q lab n v full →
      RepD h k m P (fun i => A (i + μ)) q lab n (ψ ∘ v) full := by
  rcases fin3_cases μ with rfl | rfl | rfl
  · exact ⟨id, fun p i => by simp, fun q lab n v full H => by rw [fun_add0]; exact H⟩
  · refine ⟨rotQ h k, fun p i => ?_, fun q lab n v full H => H.rotQ⟩
    rw [co_rotQ]; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  · refine ⟨rotQ h k ∘ rotQ h k, fun p i => ?_, fun q lab n v full H => ?_⟩
    · simp only [comp_apply]; rw [co_rotQ, co_rotQ]; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
    · have := H.rotQ.rotQ; rw [fun_add2] at this; exact this

/-- Turning back from the chart that starts at the corner `μ`. -/
lemma rotFrom (A : Fin 3 → Fin 12) (μ : Fin 3) : ∃ ψ : ℤ × ℤ → ℤ × ℤ, (∀ p i, co h k (ψ p) (i + μ) = co h k p i) ∧
    ∀ q (lab : Fin 3 → Fin nV) n v full, RepD h k m P (fun i => A (i + μ)) q lab n v full →
      RepD h k m P A q lab n (ψ ∘ v) full := by
  rcases fin3_cases μ with rfl | rfl | rfl
  · exact ⟨id, fun p i => by simp, fun q lab n v full H => by rw [fun_add0] at H; exact H⟩
  · refine ⟨rotP h k, fun p i => ?_, fun q lab n v full H => H.rotP⟩
    rw [co_rotP]; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  · refine ⟨rotP h k ∘ rotP h k, fun p i => ?_, fun q lab n v full H => ?_⟩
    · simp only [comp_apply]; rw [co_rotP, co_rotP]; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
    · rw [← fun_add2] at H; exact H.rotP.rotP

/-- **Crossing a side**: the record of a point in the chart of the face `f` becomes a record in the chart of the face
across the side opposite the corner `1 + μ`, when the corners that count lie in these two faces. -/
lemma cross (hm : 0 < m) (f : Fin 20) (μ : Fin 3) : ∃ f1 : Fin 20, ∃ m' : Fin 3, ∃ ψ : ℤ × ℤ → ℤ × ℤ, f1 ≠ f ∧
    (∀ g : Fin 20, (∃ i, icoO g i = icoO f (0 + μ)) → (∃ i, icoO g i = icoO f (2 + μ)) → g = f ∨ g = f1) ∧
    (∀ p, co h k (ψ p) (0 + m') = co h k p (0 + μ) + co h k p (1 + μ) ∧
      co h k (ψ p) (1 + m') = co h k p (2 + μ) + co h k p (1 + μ) ∧ co h k (ψ p) (2 + m') = -co h k p (1 + μ)) ∧
    ∀ q (lab : Fin 3 → Fin nV) n v full, RepD h k m P (icoO f) q lab n v full →
      (∀ j, (0 < n j ∨ full) → 0 ≤ co h k (v j) (0 + μ) ∧ 0 ≤ co h k (v j) (2 + μ) ∧ ∀ i, co h k (v j) i ≤ cT h k) →
      RepD h k m P (icoO f1) q lab n (ψ ∘ v) full := by
  obtain ⟨f1, m', hne, hch, hoth, huniq⟩ := chart_nb f μ
  obtain ⟨ψ1, c1, r1⟩ := rotTo h k m P (icoO f) μ
  obtain ⟨ψ2, c2, r2⟩ := rotFrom h k m P (icoO f1) m'
  refine ⟨f1, m', ψ2 ∘ trP ∘ ψ1, hne, huniq, fun p => ?_, fun q lab n v full H hd => ?_⟩
  · simp only [comp_apply]
    rw [c2, c2, c2, co_trP, c1, c1, c1]
    exact ⟨rfl, rfl, rfl⟩
  · have H1 := r1 q lab n v full H
    have H2 := H1.tr hm (A := fun i => icoO f (i + μ)) hoth fun j hj => by
      obtain ⟨a, b, c⟩ := hd j hj
      simp only [comp_apply]
      exact ⟨by rw [c1]; exact a, by rw [c1]; exact b, fun i => by rw [c1]; exact c _⟩
    have hfun : (![icoO f (0 + μ), icoO f (2 + μ), opp (fun i => icoO f (i + μ)) 1] : Fin 3 → Fin 12) =
        fun i => icoO f1 (i + m') := funext hch
    have H3 : RepD h k m P (fun i => icoO f1 (i + m')) q lab n (trP ∘ ψ1 ∘ v) full := by rw [← hfun]; exact H2
    exact r2 q lab n _ full H3

variable {h k m P}

/-- **One chart, one point**: two records of the same point of the net in the chart of one face have the same weights at
the same labels. -/
lemma same_chart (hT : 0 < cT h k) (hm : 0 < m) (hPinj : Injective P) (g : Fin 20) {q : Fin 12 → ℤ}
    {lab lab' : Fin 3 → Fin nV} {n n' : Fin 3 → ℤ} {v v' : Fin 3 → ℤ × ℤ} {full full' : Prop}
    (H : RepD h k m P (icoO g) q lab n v full) (H' : RepD h k m P (icoO g) q lab' n' v' full')
    (hl : Injective lab) (hl' : Injective lab') : lpt lab n = lpt lab' n' := by
  have e := H.hq.symm.trans H'.hq
  unfold cpt at e
  obtain ⟨a1, a2⟩ := upt_SR g (co (m * h) (m * k) (wp v n) 0) (co (m * h) (m * k) (wp v n) 1)
    (co (m * h) (m * k) (wp v n) 2)
  obtain ⟨b1, b2⟩ := upt_SR g (co (m * h) (m * k) (wp v' n') 0) (co (m * h) (m * k) (wp v' n') 1)
    (co (m * h) (m * k) (wp v' n') 2)
  rw [e] at a1 a2
  have hw : wp v n = wp v' n' := co_inj (cT_mul_pos hT hm) (a1.symm.trans b1) (a2.symm.trans b2)
  have M := tri_match_v hm H.ut H'.ut H.nn H'.nn H.sm H'.sm hw
  have M' := tri_match_v hm H'.ut H.ut H'.nn H.nn H'.sm H.sm hw.symm
  refine lpt_match hl hl' H.nn H'.nn (fun j hj => ?_) (fun j hj => ?_)
  · obtain ⟨j', e1, e2⟩ := M j hj
    exact ⟨j', hPinj (by rw [H.hP j (Or.inl hj), H'.hP j' (Or.inl (e2 ▸ hj)), e1]), e2⟩
  · obtain ⟨j', e1, e2⟩ := M' j hj
    exact ⟨j', hPinj (by rw [H'.hP j (Or.inl hj), H.hP j' (Or.inl (e2 ▸ hj)), e1]), e2⟩

lemma cpt_origin {h k : ℤ} (hT : 0 < cT h k) (A : Fin 3 → Fin 12) :
    cpt h k A (0, 0) = fun l => cT h k * ind (A 0) l := by
  have e0 : co h k (0, 0) = ![cT h k, 0, 0] := by
    funext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [co, cS, cR]
  funext l
  have := upt_one A ![cT h k, 0, 0] 0 (fun i' hi' => by
    rcases fin3_cases i' with rfl | rfl | rfl
    · exact absurd rfl hi'
    · exact le_rfl
    · exact le_rfl) l
  unfold cpt; rw [e0]
  have hmx : max 0 (-((![cT h k, 0, 0] : Fin 3 → ℤ) 0)) = 0 := max_eq_left (by show -cT h k ≤ 0; omega)
  rw [this, vec3_eta, lptA3, hmx]; ring

/-- A point at the first corner of the chart is one label with the whole weight. -/
lemma at_corner (hT : 0 < cT h k) (hm : 0 < m) {A : Fin 3 → Fin 12} {q : Fin 12 → ℤ} {lab : Fin 3 → Fin nV}
    {n : Fin 3 → ℤ} {v : Fin 3 → ℤ × ℤ} {full : Prop} (H : RepD h k m P A q lab n v full)
    (h1 : co (m * h) (m * k) (wp v n) 1 = 0) (h2 : co (m * h) (m * k) (wp v n) 2 = 0) :
    ∃ j, P (lab j) = (fun l => cT h k * ind (A 0) l) ∧ n j = m ∧ ∀ j', j' ≠ j → n j' = 0 := by
  have hw0 : wp v n = (0, 0) := co_inj (cT_mul_pos hT hm) (h1.trans (by simp [co, cS])) (h2.trans (by simp [co, cR]))
  have hw : wp v n = wp (tvert false 0 0) ![m, 0, 0] := by
    rw [hw0]; refine Prod.ext ?_ ?_ <;> simp [wp, tvert, Fin.sum_univ_three]
  have hnn : ∀ j, 0 ≤ (![m, 0, 0] : Fin 3 → ℤ) j := fun j => by
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [hm.le]
  have M := tri_match_v hm H.ut (UT_tvert false 0 0) H.nn hnn H.sm (by simp [Fin.sum_univ_three]) hw
  have hsm := H.sm
  rw [Fin.sum_univ_three] at hsm
  have p0 := H.nn 0; have p1 := H.nn 1; have p2 := H.nn 2
  obtain ⟨j, hj⟩ : ∃ j, 0 < n j := by
    by_contra hno
    rw [not_exists] at hno
    have := hno 0; have := hno 1; have := hno 2
    omega
  obtain ⟨j', e1, e2⟩ := M j hj
  have hj' : j' = 0 := by
    rcases fin3_cases j' with rfl | rfl | rfl
    · rfl
    · simp at e2; omega
    · simp at e2; omega
  subst hj'
  have e2' : n j = m := by simpa using e2
  refine ⟨j, ?_, e2', fun j'' hne => ?_⟩
  · rw [H.hP j (Or.inl hj), e1, ← cpt_origin hT A]; rfl
  · rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases j'' with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | omega

lemma fin3_idx : ∀ μ : Fin 3, 0 + (1 + μ) = 1 + μ ∧ 2 + (1 + μ) = 0 + μ ∧ 1 + (μ + 2) = μ ∧ 0 + (μ + 2) ≠ μ ∧
    2 + (μ + 2) ≠ μ ∧ 0 + μ = μ := by decide

/-- **Two faces, one point**: records of the same point of the net in the charts of two faces that contain it have the
same weights at the same labels. -/
lemma compare (hT : 0 < cT h k) (hm : 0 < m) (hPinj : Injective P) {g g' : Fin 20} {q : Fin 12 → ℤ}
    {lab lab' : Fin 3 → Fin nV} {n n' : Fin 3 → ℤ} {v v' : Fin 3 → ℤ × ℤ}
    (H : RepD h k m P (icoO g) q lab n v True) (H' : RepD h k m P (icoO g') q lab' n' v' True)
    (hd : ∀ j i, co h k (v j) i ≤ cT h k) (hin : ∀ i, 0 ≤ co (m * h) (m * k) (wp v n) i)
    (hin' : ∀ i, 0 ≤ co (m * h) (m * k) (wp v' n') i) (hl : Injective lab) (hl' : Injective lab') :
    lpt lab n = lpt lab' n' := by
  by_cases hgg : g = g'
  · subst hgg; exact same_chart hT hm hPinj g H H' hl hl'
  have hT' := cT_mul_pos hT hm
  -- the point as a combination of the corners of each face
  have key : ∀ (g : Fin 20) (lab : Fin 3 → Fin nV) (n : Fin 3 → ℤ) (v : Fin 3 → ℤ × ℤ),
      RepD h k m P (icoO g) q lab n v True → (∀ i, 0 ≤ co (m * h) (m * k) (wp v n) i) →
      q = lpt (icoO g) (co (m * h) (m * k) (wp v n)) := by
    intro g lab n v H hin
    funext l
    rw [H.hq]; unfold cpt
    rw [upt_one _ _ 0 (fun i' _ => hin i') l, max_eq_left (by linarith [hin 0]), zero_mul, add_zero, vec3_eta]
  have hq1 := key g lab n v H hin
  have hq2 := key g' lab' n' v' H' hin'
  set c := co (m * h) (m * k) (wp v n) with hc
  set c' := co (m * h) (m * k) (wp v' n') with hc'
  have val : ∀ i, q (icoO g i) = c i := fun i => by rw [hq1, lpt_self (icoO_injective g)]
  have val' : ∀ i, q (icoO g' i) = c' i := fun i => by rw [hq2, lpt_self (icoO_injective g')]
  have shared : ∀ i, 0 < c i → ∃ j, icoO g' j = icoO g i ∧ c' j = c i := fun i hi => by
    by_contra hno
    rw [not_exists] at hno
    by_cases hx : ∃ j, icoO g' j = icoO g i
    · obtain ⟨j, hj⟩ := hx
      exact hno j ⟨hj, by rw [← val', hj, val]⟩
    · rw [not_exists] at hx
      have := val i
      rw [hq2, lpt_out hx] at this
      omega
  have shared' : ∀ i, 0 < c' i → ∃ j, icoO g j = icoO g' i ∧ c j = c' i := fun i hi => by
    by_contra hno
    rw [not_exists] at hno
    by_cases hx : ∃ j, icoO g j = icoO g' i
    · obtain ⟨j, hj⟩ := hx
      exact hno j ⟨hj, by rw [← val, hj, val']⟩
    · rw [not_exists] at hx
      have := val' i
      rw [hq1, lpt_out hx] at this
      omega
  by_cases two : ∃ μ, 0 < c (0 + μ) ∧ 0 < c (2 + μ)
  · obtain ⟨μ, p0, p2⟩ := two
    obtain ⟨f1, m', ψ, hne, huniq, hco, hmove⟩ := cross h k m P hm g μ
    obtain ⟨j0, hj0, -⟩ := shared _ p0
    obtain ⟨j2, hj2, -⟩ := shared _ p2
    have hg' : g' = f1 := (huniq g' ⟨j0, hj0⟩ ⟨j2, hj2⟩).resolve_left (Ne.symm hgg)
    subst hg'
    have hz : c (1 + μ) = 0 := by
      by_contra hne0
      have hp : 0 < c (1 + μ) := lt_of_le_of_ne (hin _) (Ne.symm hne0)
      obtain ⟨j1, hj1, -⟩ := shared _ hp
      refine hgg (face_of_corners g g' fun i => ?_)
      rcases fin3_cov μ i with rfl | rfl | rfl
      exacts [⟨j0, hj0⟩, ⟨j1, hj1⟩, ⟨j2, hj2⟩]
    have hz' : ∑ j, n j * co h k (v j) (1 + μ) = 0 := by
      have := fine_co h k m v n H.sm (1 + μ)
      rw [← hc, hz] at this
      rcases mul_eq_zero.1 this.symm with h0 | h0
      · omega
      · exact h0
    have dia := side_dia hT H.ut hd μ H.nn hz'
    have H1 := hmove q lab n v False H.weaken fun j hj =>
      ⟨(dia j (hj.resolve_right id)).1, (dia j (hj.resolve_right id)).2, hd j⟩
    exact same_chart hT hm hPinj g' H1 H' hl hl'
  · rw [not_exists] at two
    have csum : ∀ μ, c (0 + μ) + c (1 + μ) + c (2 + μ) = cT (m * h) (m * k) := co_sum _ _ _
    have csum' : ∀ μ, c' (0 + μ) + c' (1 + μ) + c' (2 + μ) = cT (m * h) (m * k) := co_sum _ _ _
    -- a corner of positive value
    obtain ⟨μ, hμ⟩ : ∃ μ, 0 < c (0 + μ) := by
      by_contra hno
      rw [not_exists] at hno
      have := hno 0; have := hno 1; have := hno 2
      have := csum 0; have := hin (0 + 0); have := hin (0 + 1); have := hin (0 + 2)
      have e1 : c (1 + 0) = c (0 + 1) := rfl
      have e2 : c (2 + 0) = c (0 + 2) := rfl
      omega
    obtain ⟨i1, i2, -, -, -, -⟩ := fin3_idx μ
    have z2 : c (2 + μ) = 0 := by
      have := two μ; have := hin (2 + μ)
      by_contra hne0
      exact two μ ⟨hμ, by omega⟩
    have z1 : c (1 + μ) = 0 := by
      have := hin (1 + μ)
      by_contra hne0
      refine two (1 + μ) ⟨?_, ?_⟩
      · rw [i1]; omega
      · rw [i2]; exact hμ
    have cμ : c (0 + μ) = cT (m * h) (m * k) := by have := csum μ; omega
    obtain ⟨μ', hμ'1, hμ'2⟩ := shared _ hμ
    have hμ'0 : c' (0 + μ') = cT (m * h) (m * k) := by
      have e : (0 : Fin 3) + μ' = μ' := zero_add _
      rw [e]; omega
    have z1' : c' (1 + μ') = 0 := by have := csum' μ'; have := hin' (1 + μ'); have := hin' (2 + μ'); omega
    have z2' : c' (2 + μ') = 0 := by have := csum' μ'; have := hin' (1 + μ'); have := hin' (2 + μ'); omega
    -- both points are a corner of the icosahedron
    have corner : ∀ (g : Fin 20) (lab : Fin 3 → Fin nV) (n : Fin 3 → ℤ) (v : Fin 3 → ℤ × ℤ) (μ : Fin 3),
        RepD h k m P (icoO g) q lab n v True → co (m * h) (m * k) (wp v n) (1 + μ) = 0 →
        co (m * h) (m * k) (wp v n) (2 + μ) = 0 →
        ∃ j, P (lab j) = (fun l => cT h k * ind (icoO g (0 + μ)) l) ∧ n j = m ∧ ∀ j', j' ≠ j → n j' = 0 := by
      intro g lab n v μ H a1 a2
      obtain ⟨ψ1, cc1, r1⟩ := rotTo h k m P (icoO g) μ
      have H1 := r1 q lab n v True H
      have t1 : co (m * h) (m * k) (wp (ψ1 ∘ v) n) 1 = 0 := by
        rw [fine_co h k m _ n H.sm]; simp only [comp_apply, cc1]
        rw [← fine_co h k m v n H.sm]; exact a1
      have t2 : co (m * h) (m * k) (wp (ψ1 ∘ v) n) 2 = 0 := by
        rw [fine_co h k m _ n H.sm]; simp only [comp_apply, cc1]
        rw [← fine_co h k m v n H.sm]; exact a2
      exact at_corner hT hm H1 t1 t2
    obtain ⟨j, e1, e2, e3⟩ := corner g lab n v μ H z1 z2
    obtain ⟨j', e1', e2', e3'⟩ := corner g' lab' n' v' μ' H' z1' z2'
    have hz : icoO g' (0 + μ') = icoO g (0 + μ) := by rw [zero_add]; exact hμ'1
    have hlab : lab j = lab' j' := hPinj (by rw [e1, e1', hz])
    refine lpt_match hl hl' H.nn H'.nn (fun i hi => ?_) (fun i hi => ?_)
    · have : i = j := by by_contra hne; have := e3 i hne; omega
      subst this; exact ⟨j', hlab, e2.trans e2'.symm⟩
    · have : i = j' := by by_contra hne; have := e3' i hne; omega
      subst this; exact ⟨j, hlab.symm, e2'.trans e2.symm⟩

end Rep

end CoxRefine

end DictoHeptahedraProof
