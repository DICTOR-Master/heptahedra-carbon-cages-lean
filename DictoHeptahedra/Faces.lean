module

public import Mathlib
public import DictoHeptahedra.AllSkins

@[expose] public section

/-!
# The faces of the bond network at every skin

The bond network of skin `d` of a closed fan is the dual graph `gcGraph L (d + 1)` of the `(d + 1)`-fold subdivision of
the build surface (`bond_iso_gc`); the faces of a dual graph are the rings of triangles round the points of the
triangulation. `faceSize L m p` is the number of small triangles at the point `p`. For any closed fan whose labels pass
the checks, and every `d`: at a corner of the surface (the point `(d + 1) v` of a label `v`) the face has as many
triangles as the surface has at `v` (`faceSize_corner`); at every other point of the subdivision it has six, and a
function that is no point of the subdivision lies in no triangle (`faceSize_other`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function Finset

section Faces

variable {N nV : ℕ}

/-- The number of small triangles of the `m`-fold subdivision at the point `p`: the size of the face of the dual graph
`gcGraph L m` round `p`. -/
def faceSize (L : Fin N → Fin 3 → Fin nV) (m : ℕ) (p : Fin nV → ℤ) : ℕ := ((gcVerts L m).filter fun S => p ∈ S).card

/-- The number of triangles of the surface at the label `v`. -/
def labDeg (L : Fin N → Fin 3 → Fin nV) (v : Fin nV) : ℕ := (univ.filter fun t : Fin N => ∃ i, L t i = v).card

/-- The corner point `m v` of the subdivision. -/
def cpt (m : ℤ) (v : Fin nV) : Fin nV → ℤ := fun w => if w = v then m else 0

/-- The number of small triangles of one triangle at its point with coordinates `c`. -/
def cnt (c : Z3) : ℕ :=
  (univ.filter fun i : Fin 3 => 1 ≤ c i).card + (univ.filter fun i : Fin 3 => ∀ j, j ≠ i → 1 ≤ c j).card

lemma cnt_eq (c : Z3) : cnt c = (if 1 ≤ c 0 then 1 else 0) + (if 1 ≤ c 1 then 1 else 0) + (if 1 ≤ c 2 then 1 else 0) +
    ((if 1 ≤ c 1 ∧ 1 ≤ c 2 then 1 else 0) + (if 1 ≤ c 0 ∧ 1 ≤ c 2 then 1 else 0) +
      (if 1 ≤ c 0 ∧ 1 ≤ c 1 then 1 else 0)) := by
  have f0 : (∀ j : Fin 3, j ≠ 0 → 1 ≤ c j) ↔ (1 ≤ c 1 ∧ 1 ≤ c 2) :=
    ⟨fun h => ⟨h 1 (by decide), h 2 (by decide)⟩, fun h j hj => by rcases fin3_cases j with rfl | rfl | rfl <;> simp_all⟩
  have f1 : (∀ j : Fin 3, j ≠ 1 → 1 ≤ c j) ↔ (1 ≤ c 0 ∧ 1 ≤ c 2) :=
    ⟨fun h => ⟨h 0 (by decide), h 2 (by decide)⟩, fun h j hj => by rcases fin3_cases j with rfl | rfl | rfl <;> simp_all⟩
  have f2 : (∀ j : Fin 3, j ≠ 2 → 1 ≤ c j) ↔ (1 ≤ c 0 ∧ 1 ≤ c 1) :=
    ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun h j hj => by rcases fin3_cases j with rfl | rfl | rfl <;> simp_all⟩
  simp only [cnt, card_filter, Fin.sum_univ_three, f0, f1, f2]

lemma cnt_mem {d : ℕ} {c : Z3} (hc0 : ∀ j, 0 ≤ c j) (hs : isum c = d + 1) (X : Tile) :
    (inSkin d X ∧ ∃ i, tcorner X i = c) ↔
      (∃ i, 1 ≤ c i ∧ X = Sum.inl (c - eIdx i)) ∨
        (∃ i, (∀ j, j ≠ i → 1 ≤ c j) ∧ X = Sum.inr (c - ones3 + eIdx i)) := by
  constructor
  · rintro ⟨hX, i, rfl⟩
    rcases X with n | m
    · left
      refine ⟨i, ?_, ?_⟩
      · have := (nonneg_iff n).mp hX.1 i
        simp only [tcorner, Sum.elim_inl, Pi.add_apply, eIdx, if_true]; omega
      · simp [tcorner]
    · right
      refine ⟨i, fun j hj => ?_, ?_⟩
      · have := (nonneg_iff m).mp hX.1 j
        simp only [tcorner, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, ones3, eIdx, if_neg hj]; omega
      · simp only [tcorner, Sum.elim_inr]; congr 1; abel
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨⟨(nonneg_iff _).mpr fun j => ?_, ?_⟩, i, by simp [tcorner]⟩
      · have := hc0 j
        simp only [Pi.sub_apply, eIdx]
        split_ifs with h
        · subst h; omega
        · omega
      · simp only [isum] at hs ⊢
        rcases fin3_cases i with rfl | rfl | rfl <;> simp [eIdx] <;> omega
    · refine ⟨⟨(nonneg_iff _).mpr fun j => ?_, ?_⟩, i, by simp only [tcorner, Sum.elim_inr]; abel⟩
      · have := hc0 j
        simp only [Pi.sub_apply, Pi.add_apply, ones3, eIdx]
        split_ifs with h
        · omega
        · have := hi j h; omega
      · simp only [isum] at hs ⊢
        rcases fin3_cases i with rfl | rfl | rfl <;> simp [eIdx, ones3] <;> omega

lemma card_at {d : ℕ} {c : Z3} (hc0 : ∀ j, 0 ≤ c j) (hs : isum c = d + 1) :
    ((skinFinset d).filter fun X => ∃ i, tcorner X i = c).card = cnt c := by
  have hset : (skinFinset d).filter (fun X => ∃ i, tcorner X i = c) =
      (univ.filter fun i : Fin 3 => 1 ≤ c i).image (fun i => (Sum.inl (c - eIdx i) : Tile)) ∪
      (univ.filter fun i : Fin 3 => ∀ j, j ≠ i → 1 ≤ c j).image (fun i => (Sum.inr (c - ones3 + eIdx i) : Tile)) := by
    ext X
    simp only [mem_filter, mem_skinFinset, mem_union, mem_image, mem_univ, true_and]
    rw [cnt_mem hc0 hs]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
  have h1 : Injective fun i : Fin 3 => (Sum.inl (c - eIdx i) : Tile) := fun i j h =>
    e_inj i j (by have := Sum.inl_injective h; linear_combination -this)
  have h2 : Injective fun i : Fin 3 => (Sum.inr (c - ones3 + eIdx i) : Tile) := fun i j h =>
    e_inj i j (by have := Sum.inr_injective h; linear_combination this)
  have hd : Disjoint ((univ.filter fun i : Fin 3 => 1 ≤ c i).image (fun i => (Sum.inl (c - eIdx i) : Tile)))
      ((univ.filter fun i : Fin 3 => ∀ j, j ≠ i → 1 ≤ c j).image (fun i => (Sum.inr (c - ones3 + eIdx i) : Tile))) := by
    rw [disjoint_left]
    intro X hX hY
    obtain ⟨i, -, rfl⟩ := mem_image.mp hX
    obtain ⟨j, -, h⟩ := mem_image.mp hY
    exact Sum.inr_ne_inl h
  rw [hset, card_union_of_disjoint hd, card_image_of_injective _ h1, card_image_of_injective _ h2, cnt]

variable {L : Fin N → Fin 3 → Fin nV}

lemma cone_count {t : Fin N} (hA : Injective (L t)) {d : ℕ} {c : Z3} (hc0 : ∀ j, 0 ≤ c j) (hs : isum c = d + 1) :
    ((skinFinset d).filter fun X => lpt (L t) c ∈ smallTri (L t) X).card = cnt c := by
  rw [← card_at hc0 hs]
  congr 1
  ext X
  simp only [mem_filter, smallTri, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hX, i, hi⟩; exact ⟨hX, i, lpt_inj hA hi⟩
  · rintro ⟨hX, i, hi⟩; exact ⟨hX, i, by rw [hi]⟩

lemma cone_zero {t : Fin N} {d : ℕ} {p : Fin nV → ℤ}
    (h : ∀ c : Z3, (∀ j, 0 ≤ c j) → isum c = d + 1 → lpt (L t) c ≠ p) :
    ((skinFinset d).filter fun X => p ∈ smallTri (L t) X).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro X hX hp
  simp only [smallTri, mem_image, mem_univ, true_and] at hp
  obtain ⟨i, hi⟩ := hp
  have hX' := (mem_skinFinset d X).mp hX
  exact h _ (corner_nonneg hX' i) (corner_isum hX' i) hi

lemma lpt_corner {A : Fin 3 → Fin nV} (hA : Injective A) (m : ℤ) (i : Fin 3) : lpt A (m • eIdx i) = cpt m (A i) := by
  funext w
  by_cases hw : ∃ j, A j = w
  · obtain ⟨j, rfl⟩ := hw
    rw [lpt_self hA]
    simp [cpt, eIdx, hA.eq_iff]
  · push_neg at hw
    rw [lpt_out hw]
    simp only [cpt]
    rw [if_neg fun h => hw i h.symm]

lemma corner_of_two_zero {c : Z3} {m : ℤ} (hs : isum c = m) {j k : Fin 3} (hjk : j ≠ k) (hj : c j = 0)
    (hk : c k = 0) : ∃ i, c = m • eIdx i := by
  simp only [isum] at hs
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hjk
    | (refine ⟨0, funext fun l => ?_⟩; rcases fin3_cases l with rfl | rfl | rfl <;> simp [eIdx] <;> omega)
    | (refine ⟨1, funext fun l => ?_⟩; rcases fin3_cases l with rfl | rfl | rfl <;> simp [eIdx] <;> omega)
    | (refine ⟨2, funext fun l => ?_⟩; rcases fin3_cases l with rfl | rfl | rfl <;> simp [eIdx] <;> omega)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {s : Fin N → Fin 3 → V} {partner : Fin N → Fin 3 → Fin N}
  {σ σ' : Fin N → Fin 3 → Equiv.Perm (Fin 3)}

lemma faceSize_sum (hF : ClosedFan s partner σ σ') (hL : Labels partner σ σ' L) (d : ℕ) (p : Fin nV → ℤ) :
    faceSize L (d + 1) p = ∑ t : Fin N, ((skinFinset d).filter fun X => p ∈ smallTri (L t) X).card := by
  unfold faceSize gcVerts
  rw [Nat.add_sub_cancel, filter_image, card_image_of_injOn, skinMembers, card_filter, sum_product]
  · refine sum_congr rfl fun t _ => ?_
    rw [card_filter]
  · intro P hP Q hQ h
    exact smallTri_inj hF hL (mem_skinMembers.mp (mem_filter.mp hP).1) (mem_skinMembers.mp (mem_filter.mp hQ).1) h

/-- **The face at a corner of the surface**: as many small triangles as the surface has triangles at that label, at
every skin. -/
theorem faceSize_corner (hF : ClosedFan s partner σ σ') (hL : Labels partner σ σ' L) (d : ℕ) (v : Fin nV) :
    faceSize L (d + 1) (cpt ((d : ℤ) + 1) v) = labDeg L v := by
  rw [faceSize_sum hF hL, labDeg, card_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    have hc0 : ∀ j, 0 ≤ (((d : ℤ) + 1) • eIdx i) j := fun j => by
      simp only [Pi.smul_apply, eIdx, smul_eq_mul]; split_ifs <;> omega
    have hs : isum (((d : ℤ) + 1) • eIdx i) = d + 1 := by
      simp only [isum]; rcases fin3_cases i with rfl | rfl | rfl <;> simp [eIdx]
    rw [← lpt_corner (hL.inj t), cone_count (hL.inj t) hc0 hs, cnt_eq]
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [eIdx]
  · apply cone_zero
    intro c hc0 hs he
    push_neg at h
    have h0 : ∀ j, c j = 0 := fun j => by
      have := congrFun he (L t j)
      rw [lpt_self (hL.inj t)] at this
      rw [this, cpt, if_neg (h j)]
    simp only [isum, h0] at hs
    omega

/-- **The faces elsewhere are hexagons**: a function that is no corner point lies in exactly six small triangles, or
in none (when it is no point of the subdivision). -/
theorem faceSize_other (hF : ClosedFan s partner σ σ') (hL : Labels partner σ σ' L) (d : ℕ) (p : Fin nV → ℤ)
    (hp : ∀ v, p ≠ cpt ((d : ℤ) + 1) v) : faceSize L (d + 1) p = 0 ∨ faceSize L (d + 1) p = 6 := by
  rw [faceSize_sum hF hL]
  by_cases hrep : ∃ t c, (∀ j, 0 ≤ c j) ∧ isum c = (d : ℤ) + 1 ∧ lpt (L t) c = p
  · obtain ⟨t, c, hc0, hs, rfl⟩ := hrep
    right
    have hshare : ∀ (t' : Fin N) (c' : Z3) (j : Fin 3), lpt (L t') c' = lpt (L t) c → 1 ≤ c j → ∃ i, L t j = L t' i := by
      intro t' c' j he hj
      by_contra hne
      push_neg at hne
      have := congrFun he (L t j)
      rw [lpt_out (fun i => (hne i).symm), lpt_self (hL.inj t)] at this
      omega
    by_cases hz : ∃ k, c k = 0
    · obtain ⟨k, hk⟩ := hz
      have hpos : ∀ j, j ≠ k → 1 ≤ c j := by
        intro j hj
        by_contra h
        have hj0 : c j = 0 := by have := hc0 j; omega
        obtain ⟨i, hi⟩ := corner_of_two_zero hs hj hj0 hk
        exact hp (L t i) (by rw [hi, lpt_corner (hL.inj t)])
      have hk' : ((c ∘ σ t k) ∘ (σ' t k).symm) (σ' t k 2) = 0 := by simp [hF.opp t k, hk]
      have hpos' : ∀ j, j ≠ σ' t k 2 → 1 ≤ ((c ∘ σ t k) ∘ (σ' t k).symm) j := by
        intro j hj
        apply hpos
        intro h
        apply hj
        have : σ t k ((σ' t k).symm j) = σ t k 2 := by rw [hF.opp t k]; exact h
        have := (σ t k).injective this
        rw [← this]; simp
      have hc0' : ∀ j, 0 ≤ ((c ∘ σ t k) ∘ (σ' t k).symm) j := fun j => hc0 _
      have hs' : isum ((c ∘ σ t k) ∘ (σ' t k).symm) = (d : ℤ) + 1 := by rw [isum_perm, isum_perm, hs]
      have e3 : ∀ (c : Z3) (k : Fin 3), (∀ j, 0 ≤ c j) → c k = 0 → (∀ j, j ≠ k → 1 ≤ c j) → cnt c = 3 := by
        intro c k h0 hk hpos
        rw [cnt_eq]
        have a0 := hpos 0; have a1 := hpos 1; have a2 := hpos 2
        rcases fin3_cases k with rfl | rfl | rfl <;> simp_all
      rw [sum_eq_add_of_mem t (partner t k) (mem_univ _) (mem_univ _) (hF.ne t k).symm]
      · rw [cone_count (hL.inj t) hc0 hs, e3 c k hc0 hk hpos, lpt_wall hF hL t k c hk,
          cone_count (hL.inj _) hc0' hs', e3 _ _ hc0' hk' hpos']
      · rintro t' - ⟨h1, h2⟩
        apply cone_zero
        intro c' _ _ he
        exact h2 (hL.part t t' k (Ne.symm h1) fun j hj => hshare t' c' j he (hpos j hj)).symm
    · push_neg at hz
      have hpos : ∀ j, 1 ≤ c j := fun j => by have := hc0 j; have := hz j; omega
      rw [sum_eq_single t]
      · rw [cone_count (hL.inj t) hc0 hs, cnt_eq]
        have a0 := hpos 0; have a1 := hpos 1; have a2 := hpos 2
        simp [a0, a1, a2]
      · rintro t' - h1
        apply cone_zero
        intro c' _ _ he
        have hpart := hL.part t t' 0 (Ne.symm h1) fun j _ => hshare t' c' j he (hpos j)
        obtain ⟨i, hi⟩ := hshare t' c' 0 he (hpos 0)
        exact notin hF hL t 0 i (by rw [hpart]; exact hi.symm)
      · intro h; exact absurd (mem_univ t) h
  · left
    apply sum_eq_zero
    intro t _
    apply cone_zero
    intro c hc0 hs he
    exact hrep ⟨t, c, hc0, hs, he⟩

end Faces

end DictoHeptahedraProof
