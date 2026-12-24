module

public import Mathlib
public import DictoHeptahedra.ZPhi
public import DictoHeptahedra.PolyFaces

@[expose] public section
/-!
# Certificates of convex polytopes with corners in `ℤ[φ]`

A certificate `PCert` lists the corners of a polytope in `ℝ³` with coordinates in `ℤ[φ]` (`ZPhi`), its proper faces, each
as a set of corners with its dimension and a supporting plane `f · x = c`, and crossing rules
`wa Va + wb Vb = wc Vc + wd Vd` with positive weights of equal sums (`mr`: the same rules as pairs of sets). All the checks are decidable statements about the
lists (`SuppChk`, `RuleChk`, `ListChk`, `CloseChk`, `CountChk`), evaluated by the kernel. `PCert.type_of_checks`: when
they hold, the convex hull of the corners is a polytope of affine dimension 3 whose 2-faces have `a` edges each, whose
vertices lie in `b` edges each, with `V`, `E`, `F` faces of dimensions 0, 1, 2, in the definitions of Wallace's eulers-gem
(extreme convex subsets, affine dimension).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Set EulersGem EulersGem.Platonic
open scoped RealInnerProductSpace

/-- A proper face: its set of corners, its dimension, and its supporting plane `f · x = c`. -/
structure PFace where
  mask : ℕ
  dim : ℤ
  f : ZV
  c : ZP

/-- A crossing rule `wa Va + wb Vb = wc Vc + wd Vd`. -/
structure WRule where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  wa : ZP
  wb : ZP
  wc : ZP
  wd : ZP

/-- A certificate of a polytope. -/
structure PCert where
  n : ℕ
  verts : List ZV
  faces : List PFace
  rules : List WRule
  mr : List MRule
  fuel : ℕ

namespace PCert

variable (C : PCert)

/-- Corner `i` in `ℤ[φ]`. -/
def vert (i : ℕ) : ZV := C.verts.getD i ((0, 0), (0, 0), (0, 0))

/-- Corner `i` in real three-space. -/
noncomputable def pt (i : Fin C.n) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (evV (C.vert i))

/-- The polytope: the convex hull of the corners. -/
noncomputable def body : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (range C.pt)

/-- The proper faces as (set, dimension). -/
def FLp : List (ℕ × ℤ) := C.faces.map fun X => (X.mask, X.dim)

/-- The rules as pairs of sets. -/
def mrules : List MRule := C.rules.map fun r => (2 ^ r.a ||| 2 ^ r.b, 2 ^ r.c ||| 2 ^ r.d)

/-- Each face has its supporting plane. -/
def SuppChk : Prop := ∀ X ∈ C.faces, ∀ i ∈ List.range C.n,
  if X.mask.testBit i = true then zvDot X.f (C.vert i) = X.c else zpPos (zpSub X.c (zvDot X.f (C.vert i))) = true

instance : Decidable C.SuppChk := by unfold SuppChk; infer_instance

/-- Each rule is an identity with positive weights. -/
def RuleChk : Prop := C.mr = C.mrules ∧ ∀ r ∈ C.rules, r.a < C.n ∧ r.b < C.n ∧ r.c < C.n ∧ r.d < C.n ∧
  zpPos r.wa = true ∧ zpPos r.wb = true ∧ zpPos r.wc = true ∧ zpPos r.wd = true ∧ zpAdd r.wa r.wb = zpAdd r.wc r.wd ∧
  zvAdd (zvSmul r.wa (C.vert r.a)) (zvSmul r.wb (C.vert r.b)) =
    zvAdd (zvSmul r.wc (C.vert r.c)) (zvSmul r.wd (C.vert r.d))

instance : Decidable C.RuleChk := by unfold RuleChk; infer_instance

/-- The list of faces has the sizes and the chains that fix the dimensions. -/
def ListChk : Prop :=
  (∀ X ∈ C.FLp, X.1 < 2 ^ C.n) ∧ (∀ X ∈ C.FLp, ∃ i ∈ List.range C.n, X.1.testBit i = true) ∧
  (∀ X ∈ C.FLp, ∃ w ∈ List.range C.n, X.1.testBit w = false) ∧ (∀ X ∈ C.FLp, X.2 = 0 ∨ X.2 = 1 ∨ X.2 = 2) ∧
  (∀ X ∈ C.FLp, X.2 ≠ 0 → ∃ Y ∈ C.FLp, Y.2 = X.2 - 1 ∧ MLt C.n Y.1 X.1) ∧
  (∀ X ∈ C.FLp, X.2 ≠ 2 → ∃ Y ∈ C.FLp, Y.2 = X.2 + 1 ∧ MLt C.n X.1 Y.1) ∧ ∃ X ∈ C.FLp, X.2 = 2

instance : Decidable C.ListChk := by unfold ListChk; infer_instance

/-- The counts: `a` edges in each 2-face, `b` edges at each vertex, `V`, `E`, `F` faces of dimensions 0, 1, 2. -/
def CountChk (a b V E F : ℕ) : Prop :=
  (∀ G ∈ dimSet C.FLp 2, ((dimSet C.FLp 1).filter fun H => MLe C.n H G).card = a) ∧
  (∀ G ∈ dimSet C.FLp 0, ((dimSet C.FLp 1).filter fun H => MLe C.n G H).card = b) ∧
  (dimSet C.FLp 0).card = V ∧ (dimSet C.FLp 1).card = E ∧ (dimSet C.FLp 2).card = F

instance (a b V E F : ℕ) : Decidable (C.CountChk a b V E F) := by unfold CountChk; infer_instance

lemma inner_pt (f u : ZV) :
    ⟪(WithLp.toLp 2 (evV f) : EuclideanSpace ℝ (Fin 3)), (WithLp.toLp 2 (evV u) : EuclideanSpace ℝ (Fin 3))⟫ =
      ev (zvDot f u) := by
  simp [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_three, evV, zvDot]
  ring

variable {C}

/-- The polytope is the convex hull of the listed corners. -/
lemma body_eq (h : C.verts.length = C.n) : C.body =
    convexHull ℝ {x : EuclideanSpace ℝ (Fin 3) | ∃ v ∈ C.verts, x = WithLp.toLp 2 (evV v)} := by
  unfold body
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨C.vert i, ?_, rfl⟩
    have hi : (i : ℕ) < C.verts.length := by rw [h]; exact i.2
    simp only [vert, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    refine ⟨⟨k, by rw [← h]; exact hk⟩, ?_⟩
    simp only [pt, vert, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

lemma supp_of_chk (h : C.SuppChk) {X : ℕ × ℤ} (hX : X ∈ C.FLp) : Supp C.pt X.1 := by
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
  refine ⟨WithLp.toLp 2 (evV Y.f), ev Y.c, fun i => ?_⟩
  have hi := h Y hY i (List.mem_range.mpr i.2)
  constructor
  · intro hb
    simp only [hb, ↓reduceIte] at hi
    simp only [pt]; rw [inner_pt, hi]
  · intro hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi
    have hp := ev_pos hi
    rw [ev_sub] at hp
    simp only [pt]; rw [inner_pt]; linarith

lemma faceList_of_chk (h : C.SuppChk) (hL : C.ListChk) : FaceList C.pt C.FLp := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL
  exact ⟨fun X hX => supp_of_chk h hX, h1, h2, h3, h4, h5, h6, h7⟩

lemma rulesSound_of_chk (h : C.RuleChk) : RulesSound C.pt C.mr := by
  intro r hr F hF
  rw [h.1] at hr
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
  obtain ⟨ha, hb, hc, hd, pa, pb, pc, pd, hs, hv⟩ := h.2 r hr'
  intro hsrc
  obtain ⟨ha', hFa⟩ := hsrc r.a (by simp [Nat.testBit_two_pow])
  obtain ⟨hb', hFb⟩ := hsrc r.b (by simp [Nat.testBit_two_pow])
  have hmem : ∀ i : Fin C.n, C.pt i ∈ convexHull ℝ (range C.pt) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hs' : ev r.wa + ev r.wb = ev r.wc + ev r.wd := by rw [← ev_add, ← ev_add, hs]
  have hv' : ev r.wa • C.pt ⟨r.a, ha⟩ + ev r.wb • C.pt ⟨r.b, hb⟩ = ev r.wc • C.pt ⟨r.c, hc⟩ + ev r.wd • C.pt ⟨r.d, hd⟩ := by
    have := congrArg (fun v => (WithLp.toLp 2 (evV v) : EuclideanSpace ℝ (Fin 3))) hv
    simp only [evV_add, evV_smul, WithLp.toLp_add, WithLp.toLp_smul] at this
    exact this
  obtain ⟨h1, h2⟩ := cross_rule hF hFa hFb (hmem ⟨r.c, hc⟩) (hmem ⟨r.d, hd⟩) (ev_pos pa) (ev_pos pb) (ev_pos pc)
    (ev_pos pd) hs' hv'
  intro i hi
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with rfl | rfl
  · exact ⟨hc, h1⟩
  · exact ⟨hd, h2⟩

/-- **A certified polytope has its type.** -/
theorem type_of_checks {a b V E F : ℕ} (h1 : C.SuppChk) (h2 : C.RuleChk) (h3 : C.ListChk)
    (h4 : CloseChk C.n C.mr C.fuel C.FLp) (h5 : C.CountChk a b V E F) :
    IsPolytope C.body ∧ affDim C.body = 3 ∧
      (∀ f ∈ facesOfDim C.body 2, {e ∈ facesOfDim C.body 1 | e ⊆ f}.ncard = a) ∧
      (∀ v ∈ facesOfDim C.body 0, {e ∈ facesOfDim C.body 1 | v ⊆ e}.ncard = b) ∧
      (facesOfDim C.body 0).ncard = V ∧ (facesOfDim C.body 1).ncard = E ∧ (facesOfDim C.body 2).ncard = F := by
  have hF := faceList_of_chk h1 h3
  have hR := rulesSound_of_chk h2
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨c1, c2, c3, c4, c5⟩ := h5
  refine ⟨⟨range C.pt, finite_range _, rfl⟩, hF.affDim_whole hfr, ncard_edges_in hF hfr hR h4 c1,
    ncard_edges_at hF hfr hR h4 c2, ?_, ?_, ?_⟩
  · rw [← c3]; exact ncard_faces hF hfr hR h4 (by norm_num) (by norm_num)
  · rw [← c4]; exact ncard_faces hF hfr hR h4 (by norm_num) (by norm_num)
  · rw [← c5]; exact ncard_faces hF hfr hR h4 (by norm_num) (by norm_num)

end PCert

end DictoHeptahedraProof
