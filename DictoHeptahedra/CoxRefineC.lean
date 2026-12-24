module

public import Mathlib
public import DictoHeptahedra.CoxRefineB

@[expose] public section

/-!
# Theorem 8 for every class: the subdivided class-`(h, k)` net is the class-`((d+1)h, (d+1)k)` net

`gc_GP_class`: let the triangles `L` (corner labels `Fin nV`) be the class-`(h, k)` triangulation: a point map `P` of
the labels, injective, and a bijection `E` of the triangles of `L` with the geodesic triangles of Coxeter's net of class
`(h, k)` under which every triangle goes to the set of its three corner points. Then the dual graph of the `(d + 1)`-fold
subdivision of `L` is the dual graph of Coxeter's net of class `((d + 1) h, (d + 1) k)`, for all integers
`(h, k) ≠ (0, 0)` and every `d`. `class_net_exists`: such `L`, `P`, `E` exist for every class.

Proof: `Psi` sends a point of the subdivision to its point of the finer net. It is injective on the points (`psi_inj`:
two records of one point have the same weights at the same labels); it sends every small triangle to a geodesic
triangle of the finer net (`tri_image`: in the face of the coarse triangle's centre, or in the face across the one side
that the coarse triangle crosses); and it reaches every geodesic triangle, because both sides have `20 (d + 1)² T`
triangles (`cox_card`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

namespace CoxRefine

open Finset Function

/-- The point of the class-`(mh, mk)` net of a point of the `m`-fold subdivision: `m` times the weighted sum of the
corner points, unfolded. -/
def Psi {nV : ℕ} (m : ℤ) (P : Fin nV → Fin 12 → ℤ) (x : Fin nV → ℤ) : Fin 12 → ℤ :=
  Flat fun l => m * ∑ w, x w * P w l

lemma fine_neg (h k m : ℤ) (v v' : Fin 3 → ℤ × ℤ) (n : Fin 3 → ℤ) (hs : ∑ j, n j = m) (i i' : Fin 3)
    (hrel : ∀ j, co h k (v' j) i' = -co h k (v j) i) :
    co (m * h) (m * k) (wp v' n) i' = -co (m * h) (m * k) (wp v n) i := by
  rw [fine_co h k m v' n hs, fine_co h k m v n hs]
  simp only [hrel, mul_neg, Finset.sum_neg_distrib]

lemma UT_corners {v : Fin 3 → ℤ × ℤ} (hv : UT v) (X : Tile) : UT (fun i => wp v (tcorner X i)) := by
  rcases X with c | c
  · have : (fun i => wp v (tcorner (Sum.inl c) i)) = fun i => ((wp v c).1 + (v i).1, (wp v c).2 + (v i).2) := by
      funext i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        (refine Prod.ext ?_ ?_ <;> simp [wp, tcorner, eIdx, Fin.sum_univ_three] <;> ring)
    rw [this]; exact UT_add (wp v c) hv
  · have : (fun i => wp v (tcorner (Sum.inr c) i)) = fun i =>
        (((wp v c).1 + ((v 0).1 + (v 1).1 + (v 2).1), (wp v c).2 + ((v 0).2 + (v 1).2 + (v 2).2)).1 - (v i).1,
          ((wp v c).1 + ((v 0).1 + (v 1).1 + (v 2).1), (wp v c).2 + ((v 0).2 + (v 1).2 + (v 2).2)).2 - (v i).2) := by
      funext i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        (refine Prod.ext ?_ ?_ <;> simp [wp, tcorner, eIdx, ones3, Fin.sum_univ_three] <;> ring)
    rw [this]; exact UT_sub _ hv

/-- A unit triangle of a chart whose centre lies in the face is a geodesic triangle. -/
lemma tri_of_centre {H K : ℤ} (hT : 0 < cT H K) (g : Fin 20) {w : Fin 3 → ℤ × ℤ} (hw : UT w)
    (hc : ∀ i, 0 ≤ ∑ j, co H K (w j) i) : IsCoxTri H K (univ.image fun j => cpt H K (icoO g) (w j)) := by
  obtain ⟨e, a, b, σ, hσ⟩ := hw.equiv
  have key : ∀ i, ∑ j, co H K (w j) i = ∑ j, co H K (tvert e a b j) i := fun i => by
    rw [← Equiv.sum_comp σ fun j => co H K (tvert e a b j) i]
    exact Finset.sum_congr rfl fun j _ => by rw [hσ j]
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  rw [key, Fin.sum_univ_three] at h0 h1 h2
  have sS := tvert_sumS H K e a b
  have sR := tvert_sumR H K e a b
  have e0 : ∀ j, co H K (tvert e a b j) 0 = cT H K - vS H K e a b j - vR H K e a b j := fun _ => rfl
  have e1 : ∀ j, co H K (tvert e a b j) 1 = vS H K e a b j := fun _ => rfl
  have e2 : ∀ j, co H K (tvert e a b j) 2 = vR H K e a b j := fun _ => rfl
  rw [e0, e0, e0] at h0; rw [e1, e1, e1] at h1; rw [e2, e2, e2] at h2
  rw [isCoxTri_iff' H K hT]
  refine ⟨g, e, a, b, ⟨by omega, by omega, by omega⟩, ?_⟩
  have himg : (univ.image fun j => cpt H K (icoO g) (w j)) =
      (univ.image σ).image fun j => tpt H K (icoO g) e a b j := by
    rw [image_image]; congr 1; funext j; simp only [comp_apply, hσ j]; rfl
  rw [himg, image_univ_of_surjective σ.surjective, image_fin3]; rfl

section Class

variable {N nV : ℕ} {h k m : ℤ} {L : Fin N → Fin 3 → Fin nV} {P : Fin nV → Fin 12 → ℤ}

/-- **The chart of a triangle**: the face of its centre, its corners as lattice points of that face, and the one side
that it may cross. -/
lemma home (hT : 0 < cT h k) (hPinj : Injective P) (hL : ∀ t, Injective (L t)) (E : Fin N ≃ {S // IsCoxTri h k S})
    (hE : ∀ t, (E t).1 = univ.image fun i => P (L t i)) (t : Fin N) :
    ∃ f : Fin 20, ∃ v : Fin 3 → ℤ × ℤ, ∃ i0 : Fin 3, UT v ∧ (∀ j, P (L t j) = cpt h k (icoO f) (v j)) ∧
      (∀ j i, co h k (v j) i ≤ cT h k) ∧ ∀ j i, i ≠ i0 → 0 ≤ co h k (v j) i := by
  obtain ⟨f, e, a, b, hin, hS⟩ := (isCoxTri_iff' h k hT _).1 (E t).2
  have hmem : ∀ j, ∃ j', P (L t j) = cpt h k (icoO f) (tvert e a b j') := fun j => by
    have : P (L t j) ∈ tset h k (icoO f) e a b := by
      rw [← hS, hE t]; exact mem_image_of_mem (fun i => P (L t i)) (mem_univ j)
    simp only [tset, mem_insert, mem_singleton] at this
    rcases this with h0 | h1 | h2
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]
  choose σ hσ using hmem
  have hσi : Injective σ := fun i j hij => hL t (hPinj (by rw [hσ i, hσ j, hij]))
  have hdef := tvert_def h k hT e a b hin
  have E0 : ∀ j, co h k (tvert e a b j) 0 = cT h k - vS h k e a b j - vR h k e a b j := fun _ => rfl
  have E1 : ∀ j, co h k (tvert e a b j) 1 = vS h k e a b j := fun _ => rfl
  have E2 : ∀ j, co h k (tvert e a b j) 2 = vR h k e a b j := fun _ => rfl
  have dfd : ∀ j i, co h k (tvert e a b j) i ≤ cT h k := fun j i => by
    obtain ⟨d1, d2, d3⟩ := hdef j
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [E0]; omega
    · rw [E1]; exact d2
    · rw [E2]; exact d3
  have hut : UT fun j => tvert e a b (σ j) := ⟨(tvert_injective e a b).comp hσi, e, a, b, fun j => ⟨σ j, rfl⟩⟩
  rcases tcross h k hT e a b hin with hA | hB | hC
  · refine ⟨f, _, 0, hut, hσ, fun j i => dfd _ i, fun j i hi => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact absurd rfl hi
    · rw [E1]; exact (hA _).1
    · rw [E2]; exact (hA _).2
  · refine ⟨f, _, 1, hut, hσ, fun j i => dfd _ i, fun j i hi => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [E0]; have := (hB (σ j)).1; omega
    · exact absurd rfl hi
    · rw [E2]; exact (hB _).2
  · refine ⟨f, _, 2, hut, hσ, fun j i => dfd _ i, fun j i hi => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [E0]; have := (hC (σ j)).1; omega
    · rw [E1]; exact (hC _).2
    · exact absurd rfl hi

/-- **`Psi` in the chart of the triangle.** -/
lemma psi_home (hm : 0 < m) {t : Fin N} (hLt : Injective (L t)) {f : Fin 20} {v : Fin 3 → ℤ × ℤ} {i0 : Fin 3}
    (hPv : ∀ j, P (L t j) = cpt h k (icoO f) (v j)) (hd : ∀ j i, co h k (v j) i ≤ cT h k)
    (hi0 : ∀ j i, i ≠ i0 → 0 ≤ co h k (v j) i) {n : Fin 3 → ℤ} (hn : ∀ j, 0 ≤ n j) (sn : ∑ j, n j = m) :
    Psi m P (lpt (L t) n) = cpt (m * h) (m * k) (icoO f) (wp v n) := by
  have hsum : ∀ l, ∑ w, lpt (L t) n w * P w l = ∑ j, n j * cpt h k (icoO f) (v j) l := fun l =>
    (sum_lpt hLt n (fun c w => c * P w l) (fun w => zero_mul _)).trans
      (Finset.sum_congr rfl fun j _ => by rw [hPv j])
  set C : Fin 3 → ℤ := co (m * h) (m * k) (wp v n) with hC
  have hCv : ∀ i, C i = m * ∑ j, n j * co h k (v j) i := fun i => fine_co h k m v n sn i
  have hone : ∀ j l, cpt h k (icoO f) (v j) l = lpt (icoO f) ![co h k (v j) 0, co h k (v j) 1, co h k (v j) 2] l +
      max 0 (-(co h k (v j) i0)) * dl (icoO f) i0 l := fun j l => upt_one _ (co h k (v j)) i0 (hi0 j) l
  have hg : ∀ l, m * ∑ w, lpt (L t) n w * P w l = lpt (icoO f) ![C 0, C 1, C 2] l +
      (m * ∑ j, n j * max 0 (-(co h k (v j) i0))) * dl (icoO f) i0 l := fun l => by
    rw [hsum]
    simp only [hone, lptA3, hCv, Fin.sum_univ_three]; ring
  have hpos : ∀ l, 0 ≤ m * ∑ w, lpt (L t) n w * P w l := fun l => by
    rw [hsum]
    exact mul_nonneg hm.le (Finset.sum_nonneg fun j _ => mul_nonneg (hn j) (cpt_nonneg h k _ _ (hd j) l))
  have hCpos : ∀ i', i' ≠ i0 → 0 ≤ C i' := fun i' hi' => fine_nonneg hm hn sn i' fun j _ => hi0 j i' hi'
  unfold Psi
  rw [flat_gen f i0 (C 0) (C 1) (C 2) _ _ hg hpos]
  funext l
  unfold cpt
  rw [upt_one (icoO f) C i0 hCpos l, vec3_eta]

/-- Crossing the one side that a triangle may cross, with all its corners. -/
lemma cross_full (hm : 0 < m) (f : Fin 20) (i0 : Fin 3) {v : Fin 3 → ℤ × ℤ} (hd : ∀ j i, co h k (v j) i ≤ cT h k)
    (hi0 : ∀ j i, i ≠ i0 → 0 ≤ co h k (v j) i) : ∃ f1 : Fin 20, ∃ m' : Fin 3, ∃ ψ : ℤ × ℤ → ℤ × ℤ,
      (∀ q (lab : Fin 3 → Fin nV) n, RepD h k m P (icoO f) q lab n v True →
        RepD h k m P (icoO f1) q lab n (ψ ∘ v) True) ∧
      (∀ j i, co h k (ψ (v j)) i ≤ cT h k) ∧
      (∀ j, 0 ≤ co h k (ψ (v j)) (0 + m') ∧ 0 ≤ co h k (ψ (v j)) (1 + m')) ∧
      ∀ j, co h k (ψ (v j)) (2 + m') = -co h k (v j) i0 := by
  obtain ⟨-, -, i1, i2, i3, -⟩ := fin3_idx i0
  obtain ⟨f1, m', ψ, -, -, hco, hmove⟩ := cross h k m P hm f (i0 + 2)
  have hv0 : ∀ j, 0 ≤ co h k (v j) (0 + (i0 + 2)) := fun j => hi0 j _ i2
  have hv2 : ∀ j, 0 ≤ co h k (v j) (2 + (i0 + 2)) := fun j => hi0 j _ i3
  have hs : ∀ j, co h k (v j) (0 + (i0 + 2)) + co h k (v j) i0 + co h k (v j) (2 + (i0 + 2)) = cT h k := fun j => by
    have := co_sum h k (v j) (i0 + 2); rwa [i1] at this
  have hco' : ∀ j, co h k (ψ (v j)) (0 + m') = co h k (v j) (0 + (i0 + 2)) + co h k (v j) i0 ∧
      co h k (ψ (v j)) (1 + m') = co h k (v j) (2 + (i0 + 2)) + co h k (v j) i0 ∧
      co h k (ψ (v j)) (2 + m') = -co h k (v j) i0 := fun j => by
    have := hco (v j); rwa [i1] at this
  refine ⟨f1, m', ψ, fun q lab n H => hmove q lab n v True H fun j _ => ⟨hv0 j, hv2 j, hd j⟩, fun j i => ?_,
    fun j => ?_, fun j => (hco' j).2.2⟩
  · obtain ⟨a, b, c⟩ := hco' j
    have := hs j; have := hv0 j; have := hv2 j; have := hd j (0 + (i0 + 2)); have := hd j (2 + (i0 + 2))
    rcases fin3_cov m' i with rfl | rfl | rfl <;> omega
  · obtain ⟨a, b, c⟩ := hco' j
    have := hs j; have := hd j (0 + (i0 + 2)); have := hd j (2 + (i0 + 2))
    constructor <;> omega

/-- **Every point of the subdivision has a record in a face that contains its point of the net.** -/
lemma inface (hT : 0 < cT h k) (hm : 0 < m) (hPinj : Injective P) (hL : ∀ t, Injective (L t))
    (E : Fin N ≃ {S // IsCoxTri h k S}) (hE : ∀ t, (E t).1 = univ.image fun i => P (L t i)) (t : Fin N)
    {n : Fin 3 → ℤ} (hn : ∀ j, 0 ≤ n j) (sn : ∑ j, n j = m) : ∃ g : Fin 20, ∃ v : Fin 3 → ℤ × ℤ,
      RepD h k m P (icoO g) (Psi m P (lpt (L t) n)) (L t) n v True ∧ (∀ j i, co h k (v j) i ≤ cT h k) ∧
      ∀ i, 0 ≤ co (m * h) (m * k) (wp v n) i := by
  obtain ⟨f, v, i0, hv, hPv, hd, hi0⟩ := home hT hPinj hL E hE t
  have H : RepD h k m P (icoO f) (Psi m P (lpt (L t) n)) (L t) n v True :=
    ⟨hn, sn, hv, fun j _ => hPv j, psi_home hm (hL t) hPv hd hi0 hn sn⟩
  by_cases hneg : 0 ≤ co (m * h) (m * k) (wp v n) i0
  · refine ⟨f, v, H, hd, fun i => ?_⟩
    by_cases hi : i = i0
    · rw [hi]; exact hneg
    · exact fine_nonneg hm hn sn i fun j _ => hi0 j i hi
  · obtain ⟨f1, m', ψ, hmove, hd1, hpos1, hneg1⟩ := cross_full (P := P) hm f i0 hd hi0
    refine ⟨f1, ψ ∘ v, hmove _ _ _ H, hd1, fun i => ?_⟩
    rcases fin3_cov m' i with rfl | rfl | rfl
    · exact fine_nonneg hm hn sn _ fun j _ => (hpos1 j).1
    · exact fine_nonneg hm hn sn _ fun j _ => (hpos1 j).2
    · rw [fine_neg h k m v (ψ ∘ v) n sn i0 (2 + m') hneg1]; omega

lemma gc_point (L : Fin N → Fin 3 → Fin nV) (d : ℕ) {S : Finset (Fin nV → ℤ)} (hS : S ∈ gcVerts L (d + 1))
    {x : Fin nV → ℤ} (hx : x ∈ S) : ∃ t n, x = lpt (L t) n ∧ (∀ j, 0 ≤ n j) ∧ ∑ j, n j = (d : ℤ) + 1 := by
  obtain ⟨⟨t, X⟩, hQ, rfl⟩ := mem_image.1 hS
  rw [Nat.add_sub_cancel, mem_skinMembers] at hQ
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  exact ⟨t, tcorner X i, rfl, fun j => corner_nonneg hQ i j, by rw [Fin.sum_univ_three]; exact corner_isum hQ i⟩

/-- **`Psi` is injective on the points of the subdivision.** -/
lemma psi_inj (hT : 0 < cT h k) (hPinj : Injective P) (hL : ∀ t, Injective (L t))
    (E : Fin N ≃ {S // IsCoxTri h k S}) (hE : ∀ t, (E t).1 = univ.image fun i => P (L t i)) (d : ℕ)
    (S : Finset (Fin nV → ℤ)) (hS : S ∈ gcVerts L (d + 1)) (T : Finset (Fin nV → ℤ)) (hT' : T ∈ gcVerts L (d + 1))
    (x : Fin nV → ℤ) (hx : x ∈ S) (y : Fin nV → ℤ) (hy : y ∈ T)
    (hxy : Psi ((d : ℤ) + 1) P x = Psi ((d : ℤ) + 1) P y) : x = y := by
  have hm : (0 : ℤ) < (d : ℤ) + 1 := by omega
  obtain ⟨t, n, rfl, hn, sn⟩ := gc_point L d hS hx
  obtain ⟨t', n', rfl, hn', sn'⟩ := gc_point L d hT' hy
  obtain ⟨g, v, H, hdv, hinv⟩ := inface hT hm hPinj hL E hE t hn sn
  obtain ⟨g', v', H', -, hinv'⟩ := inface hT hm hPinj hL E hE t' hn' sn'
  rw [hxy] at H
  exact compare hT hm hPinj H H' hdv hinv hinv' (hL t) (hL t')

/-- **`Psi` sends every small triangle to a geodesic triangle of the finer net.** -/
lemma tri_image (hT : 0 < cT h k) (hPinj : Injective P) (hL : ∀ t, Injective (L t))
    (E : Fin N ≃ {S // IsCoxTri h k S}) (hE : ∀ t, (E t).1 = univ.image fun i => P (L t i)) (d : ℕ)
    (S : Finset (Fin nV → ℤ)) (hS : S ∈ gcVerts L (d + 1)) :
    IsCoxTri (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) (S.image (Psi ((d : ℤ) + 1) P)) := by
  have hm : (0 : ℤ) < (d : ℤ) + 1 := by omega
  have hTf := cT_mul_pos hT hm
  obtain ⟨⟨t, X⟩, hQ, rfl⟩ := mem_image.1 hS
  rw [Nat.add_sub_cancel, mem_skinMembers] at hQ
  obtain ⟨f, v, i0, hv, hPv, hd, hi0⟩ := home hT hPinj hL E hE t
  have nn : ∀ i j, 0 ≤ tcorner X i j := fun i j => corner_nonneg hQ i j
  have ss : ∀ i, ∑ j, tcorner X i j = (d : ℤ) + 1 := fun i => by
    rw [Fin.sum_univ_three]; exact corner_isum hQ i
  have simg : (smallTri (L t) X).image (Psi ((d : ℤ) + 1) P) =
      univ.image fun i => Psi ((d : ℤ) + 1) P (lpt (L t) (tcorner X i)) := by
    rw [smallTri, image_image]; rfl
  have H : ∀ i, RepD h k ((d : ℤ) + 1) P (icoO f) (Psi ((d : ℤ) + 1) P (lpt (L t) (tcorner X i))) (L t)
      (tcorner X i) v True := fun i =>
    ⟨nn i, ss i, hv, fun j _ => hPv j, psi_home hm (hL t) hPv hd hi0 (nn i) (ss i)⟩
  show IsCoxTri _ _ ((smallTri (L t) X).image (Psi ((d : ℤ) + 1) P))
  rw [simg]
  by_cases hc : 0 ≤ ∑ i, co (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) (wp v (tcorner X i)) i0
  · rw [funext fun i => (H i).hq]
    refine tri_of_centre hTf f (UT_corners hv X) fun i => ?_
    by_cases hi : i = i0
    · rw [hi]; exact hc
    · exact Finset.sum_nonneg fun i' _ => fine_nonneg hm (nn i') (ss i') i fun j _ => hi0 j i hi
  · obtain ⟨f1, m', ψ, hmove, hd1, hpos1, hneg1⟩ := cross_full (P := P) hm f i0 hd hi0
    have H1 := fun i => hmove _ _ _ (H i)
    rw [funext fun i => (H1 i).hq]
    refine tri_of_centre hTf f1 (UT_corners (H1 0).ut X) fun i => ?_
    rcases fin3_cov m' i with rfl | rfl | rfl
    · exact Finset.sum_nonneg fun i' _ => fine_nonneg hm (nn i') (ss i') _ fun j _ => (hpos1 j).1
    · exact Finset.sum_nonneg fun i' _ => fine_nonneg hm (nn i') (ss i') _ fun j _ => (hpos1 j).2
    · have : ∀ i', co (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) (wp (ψ ∘ v) (tcorner X i')) (2 + m') =
          -co (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) (wp v (tcorner X i')) i0 := fun i' =>
        fine_neg h k _ v (ψ ∘ v) _ (ss i') i0 (2 + m') hneg1
      simp only [this, Finset.sum_neg_distrib]; omega

end Class

/-! ## The count and the isomorphism -/

lemma corner_sum (X : Tile) (j : Fin 3) :
    ∑ i, tcorner X i j = Sum.elim (fun c => 3 * c j + 1) (fun c => 3 * c j + 2) X := by
  rcases X with c | c <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [tcorner, eIdx, ones3, Fin.sum_univ_three] <;> ring

lemma corner_pos {d : ℕ} {X : Tile} (hX : inSkin d X) (j : Fin 3) : ∃ i, 0 < tcorner X i j := by
  have h0 := corner_nonneg hX 0 j; have h1 := corner_nonneg hX 1 j; have h2 := corner_nonneg hX 2 j
  have hs := corner_sum X j
  rw [Fin.sum_univ_three] at hs
  by_contra hno
  rw [not_exists] at hno
  have := hno 0; have := hno 1; have := hno 2
  rcases X with c | c <;> simp only [Sum.elim_inl, Sum.elim_inr] at hs <;> omega

/-- A small triangle of the subdivision determines its triangle and its place in it. -/
lemma smallTri_inj' {N nV : ℕ} {L : Fin N → Fin 3 → Fin nV} (hL : ∀ t, Injective (L t))
    (hdist : ∀ t t', (∀ j, ∃ j', L t' j' = L t j) → t = t') {d : ℕ} {Q Q' : Fin N × Tile} (hQ : inSkin d Q.2)
    (hQ' : inSkin d Q'.2) (heq : smallTri (L Q.1) Q.2 = smallTri (L Q'.1) Q'.2) : Q = Q' := by
  obtain ⟨t, X⟩ := Q
  obtain ⟨t', X'⟩ := Q'
  dsimp only at hQ hQ' heq
  have htt : t = t' := hdist t t' fun j => by
    obtain ⟨i, hi⟩ := corner_pos hQ j
    have hmem : lpt (L t) (tcorner X i) ∈ smallTri (L t') X' := by
      rw [← heq]; exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨i', -, e⟩ := mem_image.1 hmem
    by_contra hno
    rw [not_exists] at hno
    have h1 := congrFun e (L t j)
    rw [lpt_out hno, lpt_self (hL t)] at h1
    omega
  subst htt
  have hsum : ∀ Y : Tile, ∀ j, ∑ p ∈ smallTri (L t) Y, p (L t j) = ∑ i, tcorner Y i j := fun Y j => by
    rw [smallTri, Finset.sum_image fun i _ i' _ hii => by
      by_contra hne; exact tcorner_ne Y hne (lpt_inj (hL t) hii)]
    exact Finset.sum_congr rfl fun i _ => lpt_self (hL t) _ j
  have hc : ∀ j, ∑ i, tcorner X i j = ∑ i, tcorner X' i j := fun j => by rw [← hsum, ← hsum, heq]
  simp only [corner_sum] at hc
  rcases X with c | c <;> rcases X' with c' | c' <;> simp only [Sum.elim_inl, Sum.elim_inr] at hc
  · have : c = c' := funext fun j => by have := hc j; omega
    rw [this]
  · have := hc 0; omega
  · have := hc 0; omega
  · have : c = c' := funext fun j => by have := hc j; omega
    rw [this]

end CoxRefine

open CoxRefine Finset Function

/-- **Theorem 8 for every class.** If `L` is the class-`(h, k)` triangulation (its triangles in bijection `E` with the
geodesic triangles of Coxeter's net of class `(h, k)`, each sent to the set of its three corner points under the
injective point map `P`), then the dual graph of its `(d + 1)`-fold subdivision is the dual graph of Coxeter's net of
class `((d + 1) h, (d + 1) k)`: GP of that class. -/
theorem gc_GP_class (h k : ℤ) (hk : h ≠ 0 ∨ k ≠ 0) {N nV : ℕ} (L : Fin N → Fin 3 → Fin nV)
    (P : Fin nV → Fin 12 → ℤ) (hP : Injective P) (hL : ∀ t, Injective (L t)) (E : Fin N ≃ {S // IsCoxTri h k S})
    (hE : ∀ t, (E t).1 = univ.image fun i => P (L t i)) (d : ℕ) :
    Nonempty (gcGraph L (d + 1) ≃g coxGraph (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k)) := by
  have hT : 0 < cT h k := by have := eN_ge h k hk; unfold eN at this; unfold cT; linarith
  have hm : (0 : ℤ) < (d : ℤ) + 1 := by omega
  have hinj := psi_inj hT hP hL E hE d
  have h1 := tri_image hT hP hL E hE d
  have hdist : ∀ t t', (∀ j, ∃ j', L t' j' = L t j) → t = t' := fun t t' hsub => by
    have i1 : Injective fun i => P (L t i) := fun a b hab => hL t (hP hab)
    have i2 : Injective fun i => P (L t' i) := fun a b hab => hL t' (hP hab)
    apply E.injective; apply Subtype.ext; rw [hE, hE]
    refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
      obtain ⟨j', e⟩ := hsub j
      rw [← e]; exact mem_image_of_mem (fun i => P (L t' i)) (mem_univ j')
    · rw [card_image_of_injective _ i1, card_image_of_injective _ i2]
  set G : Fin N × Tile → Finset (Fin 12 → ℤ) := fun Q => (smallTri (L Q.1) Q.2).image (Psi ((d : ℤ) + 1) P) with hG
  have hmemV : ∀ Q ∈ skinMembers (N := N) d, smallTri (L Q.1) Q.2 ∈ gcVerts L (d + 1) := fun Q hQ => by
    rw [gcVerts, Nat.add_sub_cancel]; exact mem_image_of_mem (fun Q : Fin N × Tile => smallTri (L Q.1) Q.2) hQ
  have hGinj : Set.InjOn G ↑(skinMembers (N := N) d) := by
    intro Q hQ Q' hQ' hGG
    have key : ∀ (R R' : Fin N × Tile), R ∈ skinMembers (N := N) d → R' ∈ skinMembers (N := N) d → G R = G R' →
        smallTri (L R.1) R.2 ⊆ smallTri (L R'.1) R'.2 := by
      intro R R' hR hR' hRR x hx
      have : Psi ((d : ℤ) + 1) P x ∈ G R' := by rw [← hRR]; exact mem_image_of_mem _ hx
      obtain ⟨y, hy, e⟩ := mem_image.1 this
      rw [hinj _ (hmemV R hR) _ (hmemV R' hR') x hx y hy e.symm]; exact hy
    exact smallTri_inj' hL hdist (mem_skinMembers.1 hQ) (mem_skinMembers.1 hQ')
      (Finset.Subset.antisymm (key Q Q' hQ hQ' hGG) (key Q' Q hQ' hQ hGG.symm))
  have hcardG : ((skinMembers (N := N) d).image G).card = N * (d + 1) ^ 2 := by
    rw [card_image_of_injOn hGinj, card_skinMembers]
  have c0 := cox_card h k hk
  have hN : Nat.card {S // IsCoxTri h k S} = N := by rw [← Nat.card_congr E, Nat.card_fin]
  rw [hN] at c0
  have hk' : ((d : ℤ) + 1) * h ≠ 0 ∨ ((d : ℤ) + 1) * k ≠ 0 :=
    hk.imp (fun h0 => mul_ne_zero hm.ne' h0) (fun h0 => mul_ne_zero hm.ne' h0)
  have c1 := cox_card (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) hk'
  have hcard : Nat.card {S // IsCoxTri (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) S} = N * (d + 1) ^ 2 := by
    have : (Nat.card {S // IsCoxTri (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) S} : ℤ) = ((N * (d + 1) ^ 2 : ℕ) : ℤ) := by
      rw [c1]; push_cast; rw [c0]; ring
    exact_mod_cast this
  have hNpos : 0 < N := by
    have : (0 : ℤ) < N := by rw [c0]; unfold cT at hT; linarith
    exact_mod_cast this
  have hfin : Finite {S // IsCoxTri (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) S} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hsub : (↑((skinMembers (N := N) d).image G) : Set (Finset (Fin 12 → ℤ))) ⊆
      {S | IsCoxTri (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) S} := by
    intro S' hS'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 (Finset.mem_coe.1 hS')
    exact h1 _ (hmemV Q hQ)
  have hall : (↑((skinMembers (N := N) d).image G) : Set (Finset (Fin 12 → ℤ))) =
      {S | IsCoxTri (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) S} := by
    have : Finite ↑{S | IsCoxTri (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k) S} := hfin
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [Set.ncard_coe_finset, hcardG, ← hcard]
    exact le_of_eq rfl
  refine iso_of_map L (d + 1) (coxGraph (((d : ℤ) + 1) * h) (((d : ℤ) + 1) * k)) (fun _ _ => Iff.rfl)
    (Psi ((d : ℤ) + 1) P) hinj h1 fun S' hS' => ?_
  have : S' ∈ (↑((skinMembers (N := N) d).image G) : Set (Finset (Fin 12 → ℤ))) := by rw [hall]; exact hS'
  obtain ⟨Q, hQ, rfl⟩ := mem_image.1 (Finset.mem_coe.1 this)
  exact ⟨_, hmemV Q hQ, rfl⟩

/-- **The class-`(h, k)` triangulation exists for every class**: labels, triangles, point map and bijection as in
`gc_GP_class`. -/
theorem class_net_exists (h k : ℤ) (hk : h ≠ 0 ∨ k ≠ 0) : ∃ (N nV : ℕ) (L : Fin N → Fin 3 → Fin nV)
    (P : Fin nV → Fin 12 → ℤ) (E : Fin N ≃ {S // IsCoxTri h k S}), Injective P ∧ (∀ t, Injective (L t)) ∧
      ∀ t, (E t).1 = univ.image fun i => P (L t i) := by
  have hT : 0 < cT h k := by have := eN_ge h k hk; unfold eN at this; unfold cT; linarith
  have c0 := cox_card h k hk
  have hfin : Finite {S // IsCoxTri h k S} := Nat.finite_of_card_ne_zero fun h0 => by
    rw [h0] at c0; unfold cT at hT; push_cast at c0; linarith
  have hpf : Finite {p : Fin 12 → ℤ // ∃ S, IsCoxTri h k S ∧ p ∈ S} := by
    have hU : {p : Fin 12 → ℤ | ∃ S, IsCoxTri h k S ∧ p ∈ S} = ⋃ S ∈ {S | IsCoxTri h k S}, (↑S : Set (Fin 12 → ℤ)) := by
      ext p; simp
    have : Finite ↑{S | IsCoxTri h k S} := hfin
    have hf : ({p : Fin 12 → ℤ | ∃ S, IsCoxTri h k S ∧ p ∈ S}).Finite := by
      rw [hU]; exact Set.Finite.biUnion (Set.toFinite _) fun S _ => S.finite_toSet
    exact Set.finite_coe_iff.2 hf
  let E := (Finite.equivFin {S // IsCoxTri h k S}).symm
  let e2 := Finite.equivFin {p : Fin 12 → ℤ // ∃ S, IsCoxTri h k S ∧ p ∈ S}
  have hch : ∀ t, ∃ f : Fin 20, ∃ e : Bool, ∃ a b : ℤ, (E t).1 = tset h k (icoO f) e a b := fun t => by
    obtain ⟨f, e, a, b, -, hS⟩ := (isCoxTri_iff' h k hT _).1 (E t).2
    exact ⟨f, e, a, b, hS⟩
  choose cf ce ca cb hc using hch
  have hmem : ∀ t i, ∃ S, IsCoxTri h k S ∧ tpt h k (icoO (cf t)) (ce t) (ca t) (cb t) i ∈ S := fun t i =>
    ⟨(E t).1, (E t).2, by
      rw [hc t]; simp only [tset, mem_insert, mem_singleton]
      rcases fin3_cases i with rfl | rfl | rfl <;> simp⟩
  refine ⟨_, _, fun t i => e2 ⟨_, hmem t i⟩, fun v => (e2.symm v).1, E,
    fun a b hab => e2.symm.injective (Subtype.ext hab), fun t i j hij => ?_, fun t => ?_⟩
  · by_contra hne
    exact tpt_ne h k hT (cf t) (ce t) (ca t) (cb t) i j hne (congrArg Subtype.val (e2.injective hij))
  · simp only [Equiv.symm_apply_apply]
    rw [hc t, image_fin3]; rfl

end DictoHeptahedraProof
