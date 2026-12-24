module

public import Mathlib
public import EulersGem.PlatonicOfEuler
public import DictoHeptahedra.PolyMask

@[expose] public section
/-!
# The face lattice of a polytope from a certificate

Let `pts : Fin n → E` be the corners of the polytope `P = convexHull (range pts)`. A set of corners is a number (bit `i`
set: corner `i` in the set), and `hullM pts S` is the convex hull of the corners of `S`. The certificate is a list `FLp` of
pairs (set, dimension), with for each set a supporting plane (`Supp`: a linear form equal to a constant on the corners of
the set and smaller at all others), and a list of crossing rules, each valid for every face of `P` (two segments between
corners that cross: a face containing the ends of one contains the ends of the other). If the closure checks of
`mask_classify` hold, then the faces of `P` are exactly the empty set, `P`, and the `hullM pts G` of the list
(`face_cases`), and when the list has the chains of the dimension check the dimensions are those listed
(`affDim_listed`, `affDim_whole`). The numbers of faces and of incidences are then numbers of the list
(`ncard_faces`, `ncard_edges_in`, `ncard_edges_at`).

The method is that of the Penta-die build: explicit lists and a kernel check, for these polytopes only; there is no
decision procedure for general face lattices here.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Set EulersGem EulersGem.Platonic
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The convex hull of the corners of the set `S`. -/
def hullM (pts : Fin n → E) (S : ℕ) : Set E := convexHull ℝ (pts '' {i : Fin n | S.testBit i = true})

/-- A supporting plane of the set `G` of corners: a linear form equal to `c` on `G` and less than `c` at the others. -/
def Supp (pts : Fin n → E) (G : ℕ) : Prop :=
  ∃ a : E, ∃ c : ℝ, ∀ i : Fin n, (G.testBit i = true → ⟪a, pts i⟫ = c) ∧ (G.testBit i = false → ⟪a, pts i⟫ < c)

/-- `G'` is a subset of `G` (corners below `n`). -/
def MLe (n G' G : ℕ) : Prop := ∀ i ∈ List.range n, G'.testBit i = true → G.testBit i = true

instance (n G' G : ℕ) : Decidable (MLe n G' G) := by unfold MLe; infer_instance

/-- `G'` is a proper subset of `G` (corners below `n`). -/
def MLt (n G' G : ℕ) : Prop := MLe n G' G ∧ ∃ w ∈ List.range n, G.testBit w = true ∧ G'.testBit w = false

instance (n G' G : ℕ) : Decidable (MLt n G' G) := by unfold MLt; infer_instance

lemma mem_hullM (pts : Fin n → E) {S : ℕ} {i : Fin n} (hi : S.testBit i = true) : pts i ∈ hullM pts S :=
  subset_convexHull ℝ _ ⟨i, hi, rfl⟩

lemma hullM_zero (pts : Fin n → E) : hullM pts 0 = ∅ := by
  simp [hullM]

lemma hullM_full (pts : Fin n → E) : hullM pts (2 ^ n - 1) = convexHull ℝ (range pts) := by
  unfold hullM
  congr 1
  ext v
  constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, by simp, rfl⟩

lemma hullM_mono (pts : Fin n → E) {G' G : ℕ} (h : MLe n G' G) : hullM pts G' ⊆ hullM pts G := by
  apply convexHull_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, h i (List.mem_range.mpr i.2) hi, rfl⟩

lemma supp_face {pts : Fin n → E} {G : ℕ} (h : Supp pts G) :
    IsFaceOf (convexHull ℝ (range pts)) (hullM pts G) := by
  obtain ⟨a, c, h⟩ := h
  have hle : ∀ v ∈ range pts, ⟪a, v⟫ ≤ c := by
    rintro _ ⟨i, rfl⟩
    rcases Bool.eq_false_or_eq_true (G.testBit i) with hi | hi
    · exact ((h i).1 hi).le
    · exact ((h i).2 hi).le
  have hset : pts '' {i : Fin n | G.testBit i = true} = {v ∈ range pts | ⟪a, v⟫ = c} := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, (h i).1 hi⟩
    · rintro ⟨⟨i, rfl⟩, hv⟩
      refine ⟨i, ?_, rfl⟩
      rcases Bool.eq_false_or_eq_true (G.testBit i) with hi | hi
      · exact hi
      · exact absurd hv ((h i).2 hi).ne
  unfold hullM
  rw [hset]
  exact isFaceOf_convexHull_argmax hle

lemma supp_mem {pts : Fin n → E} {G : ℕ} (h : Supp pts G) {i : Fin n} (hi : pts i ∈ hullM pts G) :
    G.testBit i = true := by
  obtain ⟨a, c, h⟩ := h
  have heq := inner_eq_of_mem_convexHull (V := pts '' {i : Fin n | G.testBit i = true}) (a := a) (c := c)
    (by rintro _ ⟨j, hj, rfl⟩; exact (h j).1 hj) _ hi
  rcases Bool.eq_false_or_eq_true (G.testBit i) with hi' | hi'
  · exact hi'
  · exact absurd heq ((h i).2 hi').ne

lemma supp_le_iff {pts : Fin n → E} {G H : ℕ} (h : Supp pts G) : hullM pts H ⊆ hullM pts G ↔ MLe n H G := by
  constructor
  · intro hsub i hi hH
    exact supp_mem h (i := ⟨i, List.mem_range.mp hi⟩) (hsub (mem_hullM pts (i := ⟨i, List.mem_range.mp hi⟩) hH))
  · exact hullM_mono pts

lemma mask_eq_of_bits {G H : ℕ} (hG : G < 2 ^ n) (hH : H < 2 ^ n) (h : ∀ i, i < n → G.testBit i = H.testBit i) :
    G = H := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hG hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le hH hp)]

lemma supp_inj {pts : Fin n → E} {G H : ℕ} (hG : Supp pts G) (hH : Supp pts H) (hGn : G < 2 ^ n) (hHn : H < 2 ^ n)
    (h : hullM pts G = hullM pts H) : G = H := by
  have h1 := (supp_le_iff hH).mp h.subset
  have h2 := (supp_le_iff hG).mp h.symm.subset
  refine mask_eq_of_bits hGn hHn fun i hi => ?_
  have hi' := List.mem_range.mpr hi
  rcases Bool.eq_false_or_eq_true (G.testBit i) with hg | hg
  · rw [hg, h1 i hi' hg]
  · rcases Bool.eq_false_or_eq_true (H.testBit i) with hh | hh
    · rw [hh, h2 i hi' hh]
    · rw [hg, hh]

lemma face_eq_hullM {pts : Fin n → E} {F : Set E} (hF : IsFaceOf (convexHull ℝ (range pts)) F) {G : ℕ}
    (hG : ∀ i : Fin n, G.testBit i = true ↔ pts i ∈ F) : F = hullM pts G := by
  have h := face_eq_convexHull_inter hF
  have hset : range pts ∩ F = pts '' {i : Fin n | G.testBit i = true} := by
    ext v
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩; exact ⟨i, (hG i).mpr hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, (hG i).mp hi⟩
  rw [hset] at h
  exact h

/-- A crossing rule: if `α pa + β pb = γ pc + δ pd` with positive weights of equal sums, a face that contains `pa, pb`
contains `pc, pd`. -/
lemma cross_rule {P F : Set E} (hF : IsFaceOf P F) {pa pb pc pd : E} (ha : pa ∈ F) (hb : pb ∈ F) (hc : pc ∈ P)
    (hd : pd ∈ P) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hs : α + β = γ + δ)
    (h : α • pa + β • pb = γ • pc + δ • pd) : pc ∈ F ∧ pd ∈ F := by
  have hT : 0 < α + β := by linarith
  have hx : (α / (α + β)) • pa + (β / (α + β)) • pb ∈ F :=
    hF.convex ha hb (by positivity) (by positivity) (by field_simp)
  have hseg : (α / (α + β)) • pa + (β / (α + β)) • pb ∈ openSegment ℝ pc pd := by
    refine ⟨γ / (α + β), δ / (α + β), by positivity, by positivity, by rw [hs]; field_simp, ?_⟩
    simp only [div_eq_inv_mul, ← smul_smul, ← smul_add]
    rw [h]
  exact ⟨hF.isExtreme.left_mem_of_mem_openSegment hc hd hx hseg,
    hF.isExtreme.right_mem_of_mem_openSegment hc hd hx hseg⟩

/-- A subset lying in a plane that misses a point of the larger set has smaller affine dimension. -/
lemma affDim_lt_of_inner [FiniteDimensional ℝ E] {s t : Set E} (hst : s ⊆ t) (hs : s.Nonempty) {a : E} {c : ℝ}
    (hsa : ∀ x ∈ s, ⟪a, x⟫ = c) {w : E} (hw : w ∈ t) (hwa : ⟪a, w⟫ ≠ c) : affDim s < affDim t := by
  let Q : AffineSubspace ℝ E :=
    { carrier := {x | ⟪a, x⟫ = c}
      smul_vsub_vadd_mem' := by
        intro r p1 p2 p3 h1 h2 h3
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at h1 h2 h3 ⊢
        rw [inner_add_right, inner_smul_right, inner_sub_right, h1, h2, h3]; ring }
  have hsQ : affineSpan ℝ s ≤ Q := affineSpan_le.mpr fun x hx => hsa x hx
  have hle : affineSpan ℝ s ≤ affineSpan ℝ t := affineSpan_mono ℝ hst
  have hne : affineSpan ℝ s ≠ affineSpan ℝ t := by
    intro heq
    have hw' : w ∈ affineSpan ℝ s := by rw [heq]; exact subset_affineSpan ℝ t hw
    exact hwa (hsQ hw')
  have hlt : affineSpan ℝ s < affineSpan ℝ t := lt_of_le_of_ne hle hne
  have hne' : ((affineSpan ℝ s : AffineSubspace ℝ E) : Set E).Nonempty := (affineSpan_nonempty (k := ℝ) (V := E) (P := E)).mpr hs
  have hdir := AffineSubspace.direction_lt_of_nonempty hlt hne'
  have hfr := Submodule.finrank_lt_finrank_of_lt hdir
  rw [affDim_eq_finrank_direction hs, affDim_eq_finrank_direction (hs.mono hst)]
  exact_mod_cast hfr

section Cert

variable (pts : Fin n → E) (FLp : List (ℕ × ℤ))

/-- The checks on the list of proper faces: supporting planes, sizes, and the chains that fix the dimensions. -/
structure FaceList : Prop where
  supp : ∀ X ∈ FLp, Supp pts X.1
  lt : ∀ X ∈ FLp, X.1 < 2 ^ n
  nonempty : ∀ X ∈ FLp, ∃ i ∈ List.range n, X.1.testBit i = true
  proper : ∀ X ∈ FLp, ∃ w ∈ List.range n, X.1.testBit w = false
  dims : ∀ X ∈ FLp, X.2 = 0 ∨ X.2 = 1 ∨ X.2 = 2
  down : ∀ X ∈ FLp, X.2 ≠ 0 → ∃ Y ∈ FLp, Y.2 = X.2 - 1 ∧ MLt n Y.1 X.1
  up : ∀ X ∈ FLp, X.2 ≠ 2 → ∃ Y ∈ FLp, Y.2 = X.2 + 1 ∧ MLt n X.1 Y.1
  facet : ∃ X ∈ FLp, X.2 = 2

variable {pts FLp}

lemma FaceList.hull_nonempty (h : FaceList pts FLp) {X : ℕ × ℤ} (hX : X ∈ FLp) : (hullM pts X.1).Nonempty := by
  obtain ⟨i, hi, hb⟩ := h.nonempty X hX
  exact ⟨_, mem_hullM pts (i := ⟨i, List.mem_range.mp hi⟩) hb⟩

lemma FaceList.lt_of_MLt [FiniteDimensional ℝ E] (h : FaceList pts FLp) {Y : ℕ × ℤ} (hY : Y ∈ FLp) {G : ℕ} (hlt : MLt n Y.1 G) :
    affDim (hullM pts Y.1) < affDim (hullM pts G) := by
  obtain ⟨hle, w, hw, hwG, hwY⟩ := hlt
  obtain ⟨a, c, hac⟩ := h.supp Y hY
  refine affDim_lt_of_inner (hullM_mono pts hle) (h.hull_nonempty hY) (a := a) (c := c) ?_
    (mem_hullM pts (i := ⟨w, List.mem_range.mp hw⟩) hwG) ((hac ⟨w, List.mem_range.mp hw⟩).2 hwY).ne
  exact inner_eq_of_mem_convexHull (by rintro _ ⟨j, hj, rfl⟩; exact (hac j).1 hj)

lemma FaceList.lt_whole [FiniteDimensional ℝ E] (h : FaceList pts FLp) {Y : ℕ × ℤ} (hY : Y ∈ FLp) :
    affDim (hullM pts Y.1) < affDim (convexHull ℝ (range pts)) := by
  rw [← hullM_full pts]
  obtain ⟨w, hw, hwY⟩ := h.proper Y hY
  exact h.lt_of_MLt hY ⟨fun i hi _ => by simpa using List.mem_range.mp hi, w, hw,
    by simpa using List.mem_range.mp hw, hwY⟩

lemma FaceList.le_affDim [FiniteDimensional ℝ E] (h : FaceList pts FLp) : ∀ (d : ℕ) (X : ℕ × ℤ), X ∈ FLp → X.2 = d →
    (d : ℤ) ≤ affDim (hullM pts X.1) := by
  intro d
  induction d with
  | zero => intro X hX _; exact_mod_cast affDim_nonneg_of_nonempty (h.hull_nonempty hX)
  | succ d ih =>
    intro X hX hd
    obtain ⟨Y, hY, hYd, hlt⟩ := h.down X hX (by rw [hd]; push_cast; omega)
    have h1 := ih Y hY (by rw [hYd, hd]; push_cast; ring)
    have h2 := h.lt_of_MLt hY hlt
    push_cast; omega

/-- The polytope has affine dimension 3. -/
theorem FaceList.affDim_whole [FiniteDimensional ℝ E] (h : FaceList pts FLp) (h3 : Module.finrank ℝ E = 3) :
    affDim (convexHull ℝ (range pts)) = 3 := by
  obtain ⟨X, hX, hX2⟩ := h.facet
  have h1 := h.le_affDim 2 X hX (by rw [hX2]; rfl)
  have h2 := h.lt_whole hX
  have hne : (convexHull ℝ (range pts)).Nonempty := by
    rw [← hullM_full pts]
    obtain ⟨i, hi, -⟩ := h.nonempty X hX
    exact ⟨_, mem_hullM pts (i := ⟨i, List.mem_range.mp hi⟩) (by simpa using List.mem_range.mp hi)⟩
  have h4 : affDim (convexHull ℝ (range pts)) ≤ 3 := by
    have hle := Submodule.finrank_le (affineSpan ℝ (convexHull ℝ (range pts))).direction
    rw [h3] at hle
    rw [affDim_eq_finrank_direction hne]
    exact_mod_cast hle
  push_cast at h1; omega

lemma FaceList.affDim_le [FiniteDimensional ℝ E] (h : FaceList pts FLp) (h3 : Module.finrank ℝ E = 3) : ∀ (k : ℕ) (X : ℕ × ℤ), X ∈ FLp →
    X.2 = 2 - (k : ℤ) → affDim (hullM pts X.1) ≤ X.2 := by
  intro k
  induction k with
  | zero =>
    intro X hX hd
    have h1 := h.lt_whole hX
    rw [h.affDim_whole h3] at h1
    rw [hd]; push_cast; omega
  | succ k ih =>
    intro X hX hd
    obtain ⟨Y, hY, hYd, hlt⟩ := h.up X hX (by rw [hd]; push_cast; omega)
    have h1 := ih Y hY (by rw [hYd, hd]; push_cast; ring)
    have h2 := h.lt_of_MLt hX hlt
    omega

/-- The listed sets have the listed dimensions. -/
theorem FaceList.affDim_listed [FiniteDimensional ℝ E] (h : FaceList pts FLp) (h3 : Module.finrank ℝ E = 3) {X : ℕ × ℤ} (hX : X ∈ FLp) :
    affDim (hullM pts X.1) = X.2 := by
  have hk : X.2 = 2 - ((2 - X.2).toNat : ℤ) := by
    rcases h.dims X hX with h0 | h0 | h0 <;> rw [h0] <;> rfl
  have h1 := h.affDim_le h3 _ X hX hk
  have h2 : X.2 = ((X.2).toNat : ℤ) := by
    rcases h.dims X hX with h0 | h0 | h0 <;> rw [h0] <;> rfl
  have h3' := h.le_affDim _ X hX h2
  omega

/-- The list of all the sets: empty, whole, proper faces. -/
def allMasks (n : ℕ) (FLp : List (ℕ × ℤ)) : List ℕ := 0 :: (2 ^ n - 1) :: FLp.map Prod.fst

/-- The closure checks. -/
def CloseChk (n : ℕ) (R : List MRule) (k : ℕ) (FLp : List (ℕ × ℤ)) : Prop :=
  ∀ G ∈ allMasks n FLp, ∀ w ∈ List.range n, G.testBit w = false → closeN R k (G ||| 2 ^ w) ∈ allMasks n FLp

instance (n : ℕ) (R : List MRule) (k : ℕ) (FLp : List (ℕ × ℤ)) : Decidable (CloseChk n R k FLp) := by
  unfold CloseChk; infer_instance

/-- The rules hold for every face. -/
def RulesSound (pts : Fin n → E) (R : List MRule) : Prop :=
  ∀ r ∈ R, ∀ F : Set E, IsFaceOf (convexHull ℝ (range pts)) F → RuleOK (fun i => ∃ h : i < n, pts ⟨i, h⟩ ∈ F) r

/-- **The faces.** Every face is empty, the polytope, or the hull of a listed set. -/
theorem face_cases {R : List MRule} {k : ℕ} (hR : RulesSound pts R) (hC : CloseChk n R k FLp) {F : Set E}
    (hF : IsFaceOf (convexHull ℝ (range pts)) F) :
    F = ∅ ∨ F = convexHull ℝ (range pts) ∨ ∃ X ∈ FLp, F = hullM pts X.1 := by
  obtain ⟨G, hG, hbits⟩ := mask_classify n R k (allMasks n FLp) (fun i => ∃ h : i < n, pts ⟨i, h⟩ ∈ F)
    (fun r hr => hR r hr F hF) (fun i hi => hi.1) List.mem_cons_self hC
  have hFG : F = hullM pts G := face_eq_hullM hF fun i => by
    rw [hbits i i.2]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩
  simp only [allMasks, List.mem_cons, List.mem_map] at hG
  rcases hG with rfl | rfl | ⟨X, hX, rfl⟩
  · left; rw [hFG, hullM_zero]
  · right; left; rw [hFG, hullM_full]
  · right; right; exact ⟨X, hX, hFG⟩

/-- The listed sets of dimension `d`. -/
def dimSet (FLp : List (ℕ × ℤ)) (d : ℤ) : Finset ℕ := ((FLp.filter fun X => X.2 = d).map Prod.fst).toFinset

lemma mem_dimSet {d : ℤ} {G : ℕ} : G ∈ dimSet FLp d ↔ (G, d) ∈ FLp := by
  simp only [dimSet, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨X, ⟨hX, rfl⟩, rfl⟩; exact hX
  · intro h; exact ⟨(G, d), ⟨h, rfl⟩, rfl⟩

/-- **The faces of each dimension** `0, 1, 2` are the hulls of the listed sets of that dimension. -/
theorem facesOfDim_eq_image [FiniteDimensional ℝ E] {R : List MRule} {k : ℕ} (h : FaceList pts FLp) (h3 : Module.finrank ℝ E = 3)
    (hR : RulesSound pts R) (hC : CloseChk n R k FLp) {d : ℤ} (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    facesOfDim (convexHull ℝ (range pts)) d = hullM pts '' (dimSet FLp d : Set ℕ) := by
  ext F
  constructor
  · intro hFd
    obtain ⟨hF, hdim⟩ := mem_facesOfDim.mp hFd
    rcases face_cases hR hC hF with rfl | rfl | ⟨X, hX, rfl⟩
    · rw [affDim_empty] at hdim; omega
    · rw [h.affDim_whole h3] at hdim; omega
    · rw [h.affDim_listed h3 hX] at hdim
      exact ⟨X.1, Finset.mem_coe.mpr (mem_dimSet.mpr (by rw [← hdim]; exact hX)), rfl⟩
  · rintro ⟨G, hG, rfl⟩
    have hX := mem_dimSet.mp (Finset.mem_coe.mp hG)
    refine mem_facesOfDim.mpr ⟨?_, ?_⟩
    · exact supp_face (h.supp (G, d) hX)
    · exact h.affDim_listed h3 (X := (G, d)) hX

lemma FaceList.injOn (h : FaceList pts FLp) (d : ℤ) : Set.InjOn (hullM pts) (dimSet FLp d : Set ℕ) := by
  intro G hG H hH hGH
  have hG' := mem_dimSet.mp (Finset.mem_coe.mp hG)
  have hH' := mem_dimSet.mp (Finset.mem_coe.mp hH)
  exact supp_inj (h.supp _ hG') (h.supp _ hH') (h.lt _ hG') (h.lt _ hH') hGH

/-- **The number of faces** of dimension `d`. -/
theorem ncard_faces [FiniteDimensional ℝ E] {R : List MRule} {k : ℕ} (h : FaceList pts FLp) (h3 : Module.finrank ℝ E = 3)
    (hR : RulesSound pts R) (hC : CloseChk n R k FLp) {d : ℤ} (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    (facesOfDim (convexHull ℝ (range pts)) d).ncard = (dimSet FLp d).card := by
  rw [facesOfDim_eq_image h h3 hR hC hd hd2, (h.injOn d).ncard_image, Set.ncard_coe_finset]

/-- **Edges in a face.** If every listed set of dimension 2 contains `a` listed sets of dimension 1, every 2-face has
`a` edges. -/
theorem ncard_edges_in [FiniteDimensional ℝ E] {R : List MRule} {k : ℕ} (h : FaceList pts FLp) (h3 : Module.finrank ℝ E = 3)
    (hR : RulesSound pts R) (hC : CloseChk n R k FLp) {a : ℕ}
    (ha : ∀ G ∈ dimSet FLp 2, ((dimSet FLp 1).filter fun H => MLe n H G).card = a) :
    ∀ f ∈ facesOfDim (convexHull ℝ (range pts)) 2,
      {e ∈ facesOfDim (convexHull ℝ (range pts)) 1 | e ⊆ f}.ncard = a := by
  intro f hf
  rw [facesOfDim_eq_image h h3 hR hC (by norm_num) (by norm_num)] at hf
  obtain ⟨G, hG, rfl⟩ := hf
  have hG' := mem_dimSet.mp (Finset.mem_coe.mp hG)
  have hset : {e ∈ facesOfDim (convexHull ℝ (range pts)) 1 | e ⊆ hullM pts G} =
      hullM pts '' (((dimSet FLp 1).filter fun H => MLe n H G : Finset ℕ) : Set ℕ) := by
    rw [facesOfDim_eq_image h h3 hR hC (by norm_num) (by norm_num)]
    ext e
    constructor
    · rintro ⟨⟨H, hH, rfl⟩, hsub⟩
      exact ⟨H, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hH,
        (supp_le_iff (h.supp _ hG')).mp hsub⟩), rfl⟩
    · rintro ⟨H, hH, rfl⟩
      have hH' := Finset.mem_filter.mp (Finset.mem_coe.mp hH)
      exact ⟨⟨H, Finset.mem_coe.mpr hH'.1, rfl⟩, hullM_mono pts hH'.2⟩
  rw [hset, ((h.injOn 1).mono (by
    intro H hH; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hH)).1)).ncard_image, Set.ncard_coe_finset]
  exact ha G (Finset.mem_coe.mp hG)

/-- **Edges at a vertex.** If every listed set of dimension 0 lies in `b` listed sets of dimension 1, every vertex lies
in `b` edges. -/
theorem ncard_edges_at [FiniteDimensional ℝ E] {R : List MRule} {k : ℕ} (h : FaceList pts FLp) (h3 : Module.finrank ℝ E = 3)
    (hR : RulesSound pts R) (hC : CloseChk n R k FLp) {b : ℕ}
    (hb : ∀ G ∈ dimSet FLp 0, ((dimSet FLp 1).filter fun H => MLe n G H).card = b) :
    ∀ v ∈ facesOfDim (convexHull ℝ (range pts)) 0,
      {e ∈ facesOfDim (convexHull ℝ (range pts)) 1 | v ⊆ e}.ncard = b := by
  intro v hv
  rw [facesOfDim_eq_image h h3 hR hC (by norm_num) (by norm_num)] at hv
  obtain ⟨G, hG, rfl⟩ := hv
  have hset : {e ∈ facesOfDim (convexHull ℝ (range pts)) 1 | hullM pts G ⊆ e} =
      hullM pts '' (((dimSet FLp 1).filter fun H => MLe n G H : Finset ℕ) : Set ℕ) := by
    rw [facesOfDim_eq_image h h3 hR hC (by norm_num) (by norm_num)]
    ext e
    constructor
    · rintro ⟨⟨H, hH, rfl⟩, hsub⟩
      exact ⟨H, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hH,
        (supp_le_iff (h.supp _ (mem_dimSet.mp (Finset.mem_coe.mp hH)))).mp hsub⟩), rfl⟩
    · rintro ⟨H, hH, rfl⟩
      have hH' := Finset.mem_filter.mp (Finset.mem_coe.mp hH)
      exact ⟨⟨H, Finset.mem_coe.mpr hH'.1, rfl⟩, hullM_mono pts hH'.2⟩
  rw [hset, ((h.injOn 1).mono (by
    intro H hH; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hH)).1)).ncard_image, Set.ncard_coe_finset]
  exact hb G (Finset.mem_coe.mp hG)

end Cert

end DictoHeptahedraProof
