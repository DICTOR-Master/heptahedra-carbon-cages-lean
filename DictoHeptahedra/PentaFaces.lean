module

public import Mathlib
public import DictoHeptahedra.PentaBuild
public import DictoHeptahedra.Faces

@[expose] public section

/-!
# The Penta-die build: 72 pentagons, 30 octagons and hexagons at every skin

The faces of the bond network of skin `d` (the dual graph of the `(d + 1)`-fold subdivision of the fanned surface,
`pd_skin_GC`) are the rings of small triangles round the points of the subdivision. `pd_faces`: for every `d`, exactly 30
points lie in eight small triangles (the 30 corners of the solid where four faces meet), exactly 72 in five (the face
centres), and every other point in six: 30 octagons, 72 pentagons, hexagons elsewhere, at every skin.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The incidence lists are exact: no cone twice, and every listed cone is a cone with that label. -/
def pdIncOk : Bool :=
  (List.range 182).all fun v => decide (pdInc.getD v []).Nodup &&
    (pdInc.getD v []).all fun t => decide (t < 360) && decide (v ∈ pdDataL.labs t)

theorem pd_incOk : pdIncOk = true := by decide +kernel

/-- The number of cones at a label is the length of its incidence list. -/
theorem pd_labDeg (v : Fin 182) : labDeg pdLL v = (pdInc.getD v []).length := by
  have hb : ∀ (s : Fin 360) (i : Fin 3), pdDataL.toB.triN s i < 182 := fun s i => by
    have h := pd_labBound
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h s s.2 i i.2
  have hval : ∀ (s : Fin 360) (i : Fin 3), (pdLL s i : ℕ) = pdDataL.toB.triN s i := fun s i =>
    Nat.mod_eq_of_lt (hb s i)
  have hT := pd_incT_all
  have hO := pd_incOk
  simp only [pdIncOk, List.all_eq_true, List.mem_range, chkIncT, decide_eq_true_eq, Bool.and_eq_true] at hT hO
  obtain ⟨hnd, hall⟩ := hO v v.2
  rw [labDeg, ← List.toFinset_card_of_nodup hnd, ← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  congr 1
  ext n
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, List.mem_toFinset]
  constructor
  · rintro ⟨t, ⟨i, hi⟩, rfl⟩
    have h := hT t t.2 i i.2
    rw [← hval t i, hi] at h
    exact h
  · intro hn
    obtain ⟨hlt, hmem⟩ := hall n hn
    refine ⟨⟨n, hlt⟩, ?_, rfl⟩
    simp only [CData.labs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact ⟨0, Fin.ext (by rw [hval]; exact h.symm)⟩
    · exact ⟨1, Fin.ext (by rw [hval]; exact h.symm)⟩
    · exact ⟨2, Fin.ext (by rw [hval]; exact h.symm)⟩

/-- At every label there are five, six or eight cones; eight at exactly 30 labels, five at exactly 72. -/
theorem pd_degs : (∀ v : Fin 182, (pdInc.getD v []).length = 5 ∨ (pdInc.getD v []).length = 6 ∨
      (pdInc.getD v []).length = 8) ∧
    (univ.filter fun v : Fin 182 => (pdInc.getD v []).length = 8).card = 30 ∧
    (univ.filter fun v : Fin 182 => (pdInc.getD v []).length = 5).card = 72 := by
  decide +kernel

/-- **Penta-die build, every skin `d`: 30 octagons, 72 pentagons, hexagons elsewhere.** In the `(d + 1)`-fold
subdivision of the fanned surface exactly 30 points lie in eight small triangles, exactly 72 in five, and every other
function in six or (when it is no point of the subdivision) in none. -/
theorem pd_faces (d : ℕ) : {p : Fin 182 → ℤ | faceSize pdL (d + 1) p = 8}.ncard = 30 ∧
    {p : Fin 182 → ℤ | faceSize pdL (d + 1) p = 5}.ncard = 72 ∧
    ∀ p : Fin 182 → ℤ, faceSize pdL (d + 1) p = 0 ∨ faceSize pdL (d + 1) p = 5 ∨ faceSize pdL (d + 1) p = 6 ∨
      faceSize pdL (d + 1) p = 8 := by
  have hF := pd_closedFan (fun _ => 1) (fun _ => one_pos)
  have hL := pd_labels
  have hdeg : ∀ v, labDeg pdL v = (pdInc.getD v []).length := fun v => by rw [pdL_eq]; exact pd_labDeg v
  obtain ⟨h1, h8, h5⟩ := pd_degs
  have hinj : Injective (cpt ((d : ℤ) + 1) : Fin 182 → Fin 182 → ℤ) := fun v w h => by
    have := congrFun h v
    simp only [cpt, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    omega
  have key : ∀ n : ℕ, n ≠ 0 → n ≠ 6 → {p : Fin 182 → ℤ | faceSize pdL (d + 1) p = n} =
      ↑((univ.filter fun v : Fin 182 => (pdInc.getD v []).length = n).image (cpt ((d : ℤ) + 1))) := by
    intro n n0 n6
    ext p
    simp only [Set.mem_setOf_eq, coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · intro hp
      by_cases hc : ∃ v, p = cpt ((d : ℤ) + 1) v
      · obtain ⟨v, rfl⟩ := hc
        rw [faceSize_corner hF hL, hdeg] at hp
        exact ⟨v, hp, rfl⟩
      · push_neg at hc
        rcases faceSize_other hF hL d p hc with h | h <;> omega
    · rintro ⟨v, hv, rfl⟩
      rw [faceSize_corner hF hL, hdeg]; exact hv
  refine ⟨?_, ?_, fun p => ?_⟩
  · rw [key 8 (by norm_num) (by norm_num), Set.ncard_coe_finset, card_image_of_injective _ hinj, h8]
  · rw [key 5 (by norm_num) (by norm_num), Set.ncard_coe_finset, card_image_of_injective _ hinj, h5]
  · by_cases hc : ∃ v, p = cpt ((d : ℤ) + 1) v
    · obtain ⟨v, rfl⟩ := hc
      rw [faceSize_corner hF hL, hdeg]
      rcases h1 v with h | h | h <;> omega
    · push_neg at hc
      rcases faceSize_other hF hL d p hc with h | h <;> omega

end DictoHeptahedraProof
