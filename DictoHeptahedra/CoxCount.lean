module

public import Mathlib
public import DictoHeptahedra.CoxPair

@[expose] public section

/-!
# Coxeter's net of class (h, k) has 20 (h² + hk + k²) triangles

For all integers `(h, k) ≠ (0, 0)` the geodesic triangles `IsCoxTri h k` (the vertices of `coxGraph h k`) number exactly
`20 T`, `T = h² + hk + k²` (`cox_card`). Proof: a triangle is fixed by its centre (`tset_inj`), a centre inside a face
belongs to that face alone, a centre on a side to exactly two faces (`partner`), and a face has `2 I + E = 2 T` centres,
`I` inside and `E` on its sides (`centres_count`). No theorem of Goldberg or Coxeter is used.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Finset Function

set_option maxRecDepth 100000

lemma card_two_to_one {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (F : α → β)
    (hF : ∀ x ∈ s, ∃ y ∈ s, y ≠ x ∧ F y = F x ∧ ∀ z ∈ s, F z = F x → z = x ∨ z = y) :
    s.card = 2 * (s.image F).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := s.image F) (fun x hx => mem_image_of_mem F hx),
    Finset.sum_const_nat (m := 2), mul_comm]
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  obtain ⟨y, hy, hne, hFy, huniq⟩ := hF x hx
  have : s.filter (fun z => F z = F x) = {x, y} := by
    ext z
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, hFz⟩; exact huniq z hz hFz
    · rintro (rfl | rfl)
      exacts [⟨hx, rfl⟩, ⟨hy, hFy⟩]
  rw [this, card_pair hne.symm]

section Count

variable (h k : ℤ)

/-- The three coordinates of a centre, on the corners of its face; they add to `3 T`. -/
def cz (x y : ℤ) : Fin 3 → ℤ := ![3 * cT h k - cS h k x y - cR h k x y, cS h k x y, cR h k x y]

lemma cz0 (x y : ℤ) : cz h k x y 0 = 3 * cT h k - cS h k x y - cR h k x y := rfl
lemma cz1 (x y : ℤ) : cz h k x y 1 = cS h k x y := rfl
lemma cz2 (x y : ℤ) : cz h k x y 2 = cR h k x y := rfl

lemma kpA_at (f : Fin 20) (x y : ℤ) (i : Fin 3) : kpA h k (icoO f) x y (icoO f i) = cz h k x y i := by
  have v4 : ∀ i j, ind (icoO f i) (icoO f j) = if i = j then 1 else 0 := fun i j => (chart_vals f i j).2.2.2
  unfold kpA
  rw [lptA3]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [v4, cz]

lemma kpA_off (f : Fin 20) (x y : ℤ) (l : Fin 12) (hl : ∀ j, icoO f j ≠ l) : kpA h k (icoO f) x y l = 0 := by
  unfold kpA
  rw [lptA3]
  simp [ind, hl]

lemma same_face (hT : 0 < cT h k) (f : Fin 20) (x y x' y' : ℤ)
    (heq : kpA h k (icoO f) x y = kpA h k (icoO f) x' y') : x = x' ∧ y = y' := by
  have h1 : cS h k x y = cS h k x' y' := by
    have := congrFun heq (icoO f 1); rwa [kpA_at, kpA_at, cz1, cz1] at this
  have h2 : cR h k x y = cR h k x' y' := by
    have := congrFun heq (icoO f 2); rwa [kpA_at, kpA_at, cz2, cz2] at this
  have ex : ∀ x y : ℤ, x * cT h k = cS h k x y * h - cR h k x y * k := fun x y => by unfold cS cR cT; ring
  have ey : ∀ x y : ℤ, y * cT h k = cS h k x y * k + cR h k x y * (h + k) := fun x y => by unfold cS cR cT; ring
  exact ⟨mul_right_cancel₀ hT.ne' (by rw [ex x y, ex x' y', h1, h2]),
    mul_right_cancel₀ hT.ne' (by rw [ey x y, ey x' y', h1, h2])⟩

lemma cz_nonneg {x y : ℤ} (hin : cenIn h k x y) (i : Fin 3) : 0 ≤ cz h k x y i ∧ cz h k x y i ≤ 3 * cT h k := by
  obtain ⟨h0, h1, h2⟩ := hin
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [cz0]; constructor <;> linarith
  · rw [cz1]; constructor <;> linarith
  · rw [cz2]; constructor <;> linarith

/-- A centre is at no corner: no two of its coordinates vanish. -/
lemma not_two (hT : 0 < cT h k) (c : ℤ × ℤ) (hc : cls c) :
    ¬(cS h k c.1 c.2 = 0 ∧ cR h k c.1 c.2 = 0) ∧ ¬(cS h k c.1 c.2 = 0 ∧ cR h k c.1 c.2 = 3 * cT h k) ∧
    ¬(cS h k c.1 c.2 = 3 * cT h k ∧ cR h k c.1 c.2 = 0) := by
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · exact no_corner h k hT c hc 0 0 (by rw [hh.1]; ring) (by rw [hh.2]; ring)
  · exact no_corner h k hT c hc 0 1 (by rw [hh.1]; ring) (by rw [hh.2]; ring)
  · exact no_corner h k hT c hc 1 0 (by rw [hh.1]; ring) (by rw [hh.2]; ring)

lemma others_pos (hT : 0 < cT h k) (c : ℤ × ℤ) (hc : cls c) (hin : cenIn h k c.1 c.2) (m : Fin 3)
    (hz : cz h k c.1 c.2 (1 + m) = 0) : 0 < cz h k c.1 c.2 (0 + m) ∧ 0 < cz h k c.1 c.2 (2 + m) := by
  obtain ⟨n1, n2, n3⟩ := not_two h k hT c hc
  obtain ⟨h0, h1, h2⟩ := hin
  rcases fin3_cases m with rfl | rfl | rfl
  · change cz h k c.1 c.2 1 = 0 at hz
    change 0 < cz h k c.1 c.2 0 ∧ 0 < cz h k c.1 c.2 2
    rw [cz1] at hz
    rw [cz0, cz2]
    constructor
    · by_contra hh; exact n2 ⟨hz, by omega⟩
    · by_contra hh; exact n1 ⟨hz, by omega⟩
  · change cz h k c.1 c.2 2 = 0 at hz
    change 0 < cz h k c.1 c.2 1 ∧ 0 < cz h k c.1 c.2 0
    rw [cz2] at hz
    rw [cz0, cz1]
    constructor
    · by_contra hh; exact n1 ⟨by omega, hz⟩
    · by_contra hh; exact n3 ⟨by omega, hz⟩
  · change cz h k c.1 c.2 0 = 0 at hz
    change 0 < cz h k c.1 c.2 2 ∧ 0 < cz h k c.1 c.2 1
    rw [cz0] at hz
    rw [cz1, cz2]
    constructor
    · by_contra hh; exact n3 ⟨by omega, by omega⟩
    · by_contra hh; exact n2 ⟨by omega, by omega⟩

lemma shared (f f' : Fin 20) (x y x' y' : ℤ) (heq : kpA h k (icoO f) x y = kpA h k (icoO f') x' y') (i : Fin 3)
    (hi : 0 < cz h k x y i) : ∃ j, icoO f' j = icoO f i := by
  by_contra hh
  push_neg at hh
  have h1 := kpA_off h k f' x' y' (icoO f i) hh
  rw [← heq, kpA_at] at h1
  omega

/-- A centre shared by two faces has a vanishing coordinate. -/
lemma zero_coord (f f' : Fin 20) (hne : f ≠ f') (x y x' y' : ℤ) (hin : cenIn h k x y)
    (heq : kpA h k (icoO f) x y = kpA h k (icoO f') x' y') : ∃ m : Fin 3, cz h k x y (1 + m) = 0 := by
  by_contra hh
  push_neg at hh
  refine hne (face_of_corners f f' fun i => shared h k f f' x y x' y' heq i ?_)
  have hi : cz h k x y i ≠ 0 := by
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [hh 2, hh 0, hh 1]
  exact lt_of_le_of_ne (cz_nonneg h k hin i).1 (Ne.symm hi)

/-- From the chart of a face to the chart turned `m` times. -/
lemma to_chart (B : Fin 3 → Fin 12) (m : Fin 3) (e : Bool) (a b : ℤ) : ∃ a1 b1 : ℤ,
    tset h k B e a b = tset h k (fun i => B (i + m)) e a1 b1 ∧
    kpA h k B (tcx e a) (tcx e b) = kpA h k (fun i => B (i + m)) (tcx e a1) (tcx e b1) ∧
    cS h k (tcx e a1) (tcx e b1) = cz h k (tcx e a) (tcx e b) (1 + m) ∧
    cR h k (tcx e a1) (tcx e b1) = cz h k (tcx e a) (tcx e b) (2 + m) := by
  rcases fin3_cases m with rfl | rfl | rfl
  · exact ⟨a, b, by rw [fun_add0], by rw [fun_add0], rfl, rfl⟩
  · obtain ⟨t1, k1, s1, r1⟩ := step_back h k B e a b
    exact ⟨_, _, t1, k1, s1, r1⟩
  · obtain ⟨t1, k1, s1, r1⟩ := step_back h k B e a b
    obtain ⟨t2, k2, s2, r2⟩ := step_back h k (fun i => B (i + 1)) e (b - k) (h + k - a - b - tep e)
    rw [fun_add2] at t2 k2
    refine ⟨_, _, t1.trans t2, k1.trans k2, ?_, ?_⟩
    · rw [s2, r1]; rfl
    · rw [r2, s1, r1]
      change _ = cz h k (tcx e a) (tcx e b) 1
      rw [cz1]; ring

lemma tcx_tr (e : Bool) (a b : ℤ) : tcx (!e) (a + b + (tep e - 1)) = tcx e a + tcx e b ∧ tcx (!e) (-a - 1) = -tcx e a := by
  cases e <;> simp [tcx, tep] <;> constructor <;> ring

/-- **A centre on a side belongs to the face across it too**, with the same triangle; no third face has both corners of
that side. -/
lemma partner (hT : 0 < cT h k) (f : Fin 20) (m : Fin 3) (e : Bool) (a b : ℤ) (hin : cenIn h k (tcx e a) (tcx e b))
    (hz : cz h k (tcx e a) (tcx e b) (1 + m) = 0) :
    ∃ f' : Fin 20, ∃ e' : Bool, ∃ a' b' : ℤ, f' ≠ f ∧ cenIn h k (tcx e' a') (tcx e' b') ∧
      tset h k (icoO f) e a b = tset h k (icoO f') e' a' b' ∧
      kpA h k (icoO f) (tcx e a) (tcx e b) = kpA h k (icoO f') (tcx e' a') (tcx e' b') ∧
      ∀ g : Fin 20, (∃ i, icoO g i = icoO f (0 + m)) → (∃ i, icoO g i = icoO f (2 + m)) → g = f ∨ g = f' := by
  obtain ⟨a1, b1, t1, k1, s1, r1⟩ := to_chart h k (icoO f) m e a b
  obtain ⟨f', m', hne, hch, hoth, huniq⟩ := chart_nb f m
  have hS1 : cS h k (tcx e a1) (tcx e b1) = 0 := s1.trans hz
  have hR1 := cz_nonneg h k hin (2 + m)
  rw [← r1] at hR1
  have hin1 : cenIn h k (tcx e a1) (tcx e b1) := ⟨by rw [hS1], hR1.1, by rw [hS1]; linarith [hR1.2]⟩
  have hd := tvert_def h k hT e a1 b1 hin1
  have hc := tcrossS h k hT e a1 b1 hin1 hS1
  have htr := tset_tr h k (fun i => icoO f (i + m)) hoth e a1 b1 hd hc
  obtain ⟨ex, ey⟩ := tcx_tr e a1 b1
  have hk2 := kpA_tr h k (fun i => icoO f (i + m)) (tcx e a1) (tcx e b1) (tcx (!e) (a1 + b1 + (tep e - 1)))
    (tcx (!e) (-a1 - 1)) hS1 (by rw [ex, ey]; exact cS_tr h k _ _) (by rw [ex, ey]; exact cR_tr h k _ _)
  have hfun : (![icoO f (0 + m), icoO f (2 + m), opp (fun i => icoO f (i + m)) 1] : Fin 3 → Fin 12) =
      fun i => icoO f' (i + m') := funext hch
  have htr' : tset h k (fun i => icoO f' (i + m')) (!e) (a1 + b1 + (tep e - 1)) (-a1 - 1) =
      tset h k (fun i => icoO f (i + m)) e a1 b1 := by rw [← hfun]; exact htr
  have hk2' : kpA h k (fun i => icoO f' (i + m')) (tcx (!e) (a1 + b1 + (tep e - 1))) (tcx (!e) (-a1 - 1)) =
      kpA h k (fun i => icoO f (i + m)) (tcx e a1) (tcx e b1) := by rw [← hfun]; exact hk2
  have hin2 : cenIn h k (tcx (!e) (a1 + b1 + (tep e - 1))) (tcx (!e) (-a1 - 1)) := by
    obtain ⟨i1, i2, i3⟩ := hin1
    rw [ex, ey]
    exact ⟨by rw [cS_tr]; linarith, by rw [cR_tr]; linarith, by rw [cS_tr, cR_tr]; linarith⟩
  obtain ⟨a3, b3, t3, k3, in3⟩ := from_chart h k (icoO f') m' (!e) (a1 + b1 + (tep e - 1)) (-a1 - 1)
  exact ⟨f', !e, a3, b3, hne, in3 hin2, t1.trans (htr'.symm.trans t3), k1.trans (hk2'.symm.trans k3), huniq⟩

lemma tcx_inj {e e' : Bool} {a a' : ℤ} (hx : tcx e a = tcx e' a') : e = e' ∧ a = a' := by
  cases e <;> cases e'
  · have h1 : 3 * a + 1 = 3 * a' + 1 := hx
    exact ⟨rfl, by omega⟩
  · have h1 : 3 * a + 1 = 3 * a' + 2 := hx
    omega
  · have h1 : 3 * a + 2 = 3 * a' + 1 := hx
    omega
  · have h1 : 3 * a + 2 = 3 * a' + 2 := hx
    exact ⟨rfl, by omega⟩

/-- **One centre, one triangle**: two faces' triangles with the same centre are the same triangle. -/
lemma tset_inj (hT : 0 < cT h k) (f f' : Fin 20) (e e' : Bool) (a b a' b' : ℤ) (hin : cenIn h k (tcx e a) (tcx e b))
    (heq : kpA h k (icoO f) (tcx e a) (tcx e b) = kpA h k (icoO f') (tcx e' a') (tcx e' b')) :
    tset h k (icoO f) e a b = tset h k (icoO f') e' a' b' := by
  have same : ∀ (g : Fin 20) (e e' : Bool) (a b a' b' : ℤ),
      kpA h k (icoO g) (tcx e a) (tcx e b) = kpA h k (icoO g) (tcx e' a') (tcx e' b') →
      tset h k (icoO g) e a b = tset h k (icoO g) e' a' b' := by
    intro g e e' a b a' b' hh
    obtain ⟨hx, hy⟩ := same_face h k hT g _ _ _ _ hh
    obtain ⟨rfl, rfl⟩ := tcx_inj hx
    obtain ⟨-, rfl⟩ := tcx_inj hy
    rfl
  by_cases hff : f = f'
  · subst hff; exact same f e e' a b a' b' heq
  · obtain ⟨m, hz⟩ := zero_coord h k f f' hff _ _ _ _ hin heq
    obtain ⟨p0, p2⟩ := others_pos h k hT (tcx e a, tcx e b) (cls_tcx e a b) hin m hz
    obtain ⟨f'', e1, a1, b1, hne, hin1, t1, k1, huniq⟩ := partner h k hT f m e a b hin hz
    rcases huniq f' (shared h k f f' _ _ _ _ heq _ p0) (shared h k f f' _ _ _ _ heq _ p2) with hh | hh
    · exact absurd hh.symm hff
    · subst hh; exact t1.trans (same f' e1 e' a1 b1 a' b' (k1.symm.trans heq))

end Count

/-! ## The count -/

section Final

variable (h k : ℤ)

/-- The centre of a triangle, from its three points. -/
def cPhi (S : Finset (Fin 12 → ℤ)) : Fin 12 → ℤ := Flat fun l => ∑ P ∈ S, P l

/-- The centre `c` of face `f`, as a function on the labels. -/
def cF (p : Fin 20 × (ℤ × ℤ)) : Fin 12 → ℤ := kpA h k (icoO p.1) p.2.1 p.2.2

/-- Centres on the sides of the face. -/
def CenE : Set (ℤ × ℤ) := CenE0 h k ∪ CenE1 h k ∪ CenE2 h k

lemma cls_iff (c : ℤ × ℤ) : cls c ↔ ∃ e : Bool, ∃ a b : ℤ, c = (tcx e a, tcx e b) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases (show c.1 % 3 = 1 ∨ c.1 % 3 = 2 by omega) with h3 | h3
    · exact ⟨false, c.1 / 3, c.2 / 3, Prod.ext (show c.1 = 3 * (c.1 / 3) + 1 by omega)
        (show c.2 = 3 * (c.2 / 3) + 1 by omega)⟩
    · exact ⟨true, c.1 / 3, c.2 / 3, Prod.ext (show c.1 = 3 * (c.1 / 3) + 2 by omega)
        (show c.2 = 3 * (c.2 / 3) + 2 by omega)⟩
  · rintro ⟨e, a, b, rfl⟩; exact cls_tcx e a b

lemma isCoxTri_iff' (hT : 0 < cT h k) (S : Finset (Fin 12 → ℤ)) : IsCoxTri h k S ↔
    ∃ f : Fin 20, ∃ e : Bool, ∃ a b : ℤ, cenIn h k (tcx e a) (tcx e b) ∧ S = tset h k (icoO f) e a b := by
  rw [isCoxTri_iff]
  constructor
  · rintro ⟨f, e, a, b, h1, h2⟩
    have hin := (inFace3_iff h k _ _).1 h1
    rw [coxTri_tset h k (icoO f) e a b (tvert_def h k hT e a b hin)] at h2
    exact ⟨f, e, a, b, hin, (Option.some.inj h2).symm⟩
  · rintro ⟨f, e, a, b, hin, rfl⟩
    exact ⟨f, e, a, b, (inFace3_iff h k _ _).2 hin, coxTri_tset h k (icoO f) e a b (tvert_def h k hT e a b hin)⟩

lemma memI {c : ℤ × ℤ} (hc : c ∈ CenI h k) : cls c ∧ cenIn h k c.1 c.2 ∧ ∀ m : Fin 3, cz h k c.1 c.2 (1 + m) ≠ 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := hc
  refine ⟨h0, ⟨h1.le, h2.le, h3.le⟩, fun m => ?_⟩
  rcases fin3_cases m with rfl | rfl | rfl
  · change cz h k c.1 c.2 1 ≠ 0; rw [cz1]; omega
  · change cz h k c.1 c.2 2 ≠ 0; rw [cz2]; omega
  · change cz h k c.1 c.2 0 ≠ 0; rw [cz0]; omega

lemma memE {c : ℤ × ℤ} (hc : c ∈ CenE h k) : cls c ∧ cenIn h k c.1 c.2 ∧ ∃ m : Fin 3, cz h k c.1 c.2 (1 + m) = 0 := by
  rcases hc with (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) | ⟨h0, h1, h2, h3⟩
  · exact ⟨h0, ⟨h1, h2, h3.le⟩, 2, by change cz h k c.1 c.2 0 = 0; rw [cz0]; omega⟩
  · exact ⟨h0, ⟨h1.ge, h2, by omega⟩, 0, by change cz h k c.1 c.2 1 = 0; rw [cz1]; exact h1⟩
  · exact ⟨h0, ⟨h2, h1.ge, by omega⟩, 1, by change cz h k c.1 c.2 2 = 0; rw [cz2]; exact h1⟩

lemma mem_IE {c : ℤ × ℤ} (hc : cls c) (hin : cenIn h k c.1 c.2) : c ∈ CenI h k ∨ c ∈ CenE h k := by
  obtain ⟨h1, h2, h3⟩ := hin
  by_cases hI : 0 < cS h k c.1 c.2 ∧ 0 < cR h k c.1 c.2 ∧ cS h k c.1 c.2 + cR h k c.1 c.2 < 3 * cT h k
  · exact Or.inl ⟨hc, hI⟩
  · right
    rcases (show cS h k c.1 c.2 = 0 ∨ cR h k c.1 c.2 = 0 ∨ cS h k c.1 c.2 + cR h k c.1 c.2 = 3 * cT h k by omega)
      with h0 | h0 | h0
    · exact Or.inl (Or.inr ⟨hc, h0, h2, by omega⟩)
    · exact Or.inr ⟨hc, h0, h1, by omega⟩
    · exact Or.inl (Or.inl ⟨hc, h1, h2, h0⟩)

lemma cF_cross {f f' : Fin 20} {c c' : ℤ × ℤ} (hne : f ≠ f') (hin : cenIn h k c.1 c.2)
    (heq : cF h k (f, c) = cF h k (f', c')) : ∃ m : Fin 3, cz h k c.1 c.2 (1 + m) = 0 :=
  zero_coord h k f f' hne _ _ _ _ hin heq

lemma cF_same (hT : 0 < cT h k) {f : Fin 20} {c c' : ℤ × ℤ} (heq : cF h k (f, c) = cF h k (f, c')) : c = c' := by
  obtain ⟨h1, h2⟩ := same_face h k hT f _ _ _ _ heq
  exact Prod.ext h1 h2

/-- **The number of geodesic triangles of class `(h, k)` is `20 (h² + hk + k²)`.** -/
theorem cox_card (hk : h ≠ 0 ∨ k ≠ 0) : (Nat.card {S // IsCoxTri h k S} : ℤ) = 20 * (h * h + h * k + k * k) := by
  classical
  have hT : 0 < cT h k := by
    unfold cT
    rcases hk with h0 | h0
    · nlinarith [sq_nonneg (h + 2 * k), sq_nonneg h, mul_self_pos.2 h0]
    · nlinarith [sq_nonneg (2 * h + k), sq_nonneg k, mul_self_pos.2 h0]
  obtain ⟨hfin, sI, s0, s1, s2, hcount⟩ := centres_count h k hT
  have hfI : (CenI h k).Finite := hfin.subset sI
  have hf0 : (CenE0 h k).Finite := hfin.subset s0
  have hf1 : (CenE1 h k).Finite := hfin.subset s1
  have hf2 : (CenE2 h k).Finite := hfin.subset s2
  have hfE : (CenE h k).Finite := (hf0.union hf1).union hf2
  have d01 : Disjoint (CenE0 h k) (CenE1 h k) := Set.disjoint_left.2 fun c ⟨c0, _, _, c3⟩ ⟨_, e1, _, _⟩ =>
    (not_two h k hT c c0).2.1 ⟨e1, by omega⟩
  have d2 : Disjoint (CenE0 h k ∪ CenE1 h k) (CenE2 h k) := Set.disjoint_left.2 fun c hc ⟨c0, e1, _, _⟩ => by
    rcases hc with ⟨_, _, _, c3⟩ | ⟨_, e2, _, _⟩
    · exact (not_two h k hT c c0).2.2 ⟨by omega, e1⟩
    · exact (not_two h k hT c c0).1 ⟨e2, e1⟩
  have hE : (CenE h k).ncard = (CenE0 h k).ncard + (CenE1 h k).ncard + (CenE2 h k).ncard := by
    unfold CenE
    rw [Set.ncard_union_eq d2 (hf0.union hf1) hf2, Set.ncard_union_eq d01 hf0 hf1]
  -- the finite sets of (face, centre) pairs
  let AI : Finset (Fin 20 × (ℤ × ℤ)) := univ ×ˢ hfI.toFinset
  let AE : Finset (Fin 20 × (ℤ × ℤ)) := univ ×ˢ hfE.toFinset
  have mAI : ∀ p, p ∈ AI ↔ p.2 ∈ CenI h k := fun p => by simp [AI]
  have mAE : ∀ p, p ∈ AE ↔ p.2 ∈ CenE h k := fun p => by simp [AE]
  have cAI : AI.card = 20 * (CenI h k).ncard := by
    rw [Finset.card_product, Set.ncard_eq_toFinset_card _ hfI]; simp
  have cAE : AE.card = 20 * (CenE h k).ncard := by
    rw [Finset.card_product, Set.ncard_eq_toFinset_card _ hfE]; simp
  -- inside: one face each
  have injI : Set.InjOn (cF h k) (AI : Set (Fin 20 × (ℤ × ℤ))) := by
    rintro ⟨f, c⟩ hp ⟨f', c'⟩ hp' heq
    have hc := memI h k ((mAI _).1 (mem_coe.1 hp))
    by_cases hff : f = f'
    · subst hff; rw [cF_same h k hT heq]
    · obtain ⟨m, hm⟩ := cF_cross h k hff hc.2.1 heq
      exact absurd hm (hc.2.2 m)
  -- sides: exactly two faces each
  have twoE : AE.card = 2 * (AE.image (cF h k)).card := by
    refine card_two_to_one AE (cF h k) ?_
    rintro ⟨f, c⟩ hp
    obtain ⟨hcls, hin, m, hz⟩ := memE h k ((mAE _).1 hp)
    obtain ⟨e, a, b, rfl⟩ := (cls_iff c).1 hcls
    obtain ⟨p0, p2⟩ := others_pos h k hT _ hcls hin m hz
    obtain ⟨f', e', a', b', hne, hin', -, k1, huniq⟩ := partner h k hT f m e a b hin hz
    have hE' : (tcx e' a', tcx e' b') ∈ CenE h k := by
      rcases mem_IE h k (cls_tcx e' a' b') hin' with hI | hE'
      · obtain ⟨m', hm'⟩ := cF_cross h k (f := f') (f' := f) (c := (tcx e' a', tcx e' b')) (c' := (tcx e a, tcx e b))
          hne hin' k1.symm
        exact absurd hm' ((memI h k hI).2.2 m')
      · exact hE'
    refine ⟨(f', (tcx e' a', tcx e' b')), (mAE _).2 hE', fun hh => hne (congrArg Prod.fst hh), k1.symm, ?_⟩
    rintro ⟨g, c''⟩ hz' heq
    by_cases hg : g = f
    · subst hg; left; rw [cF_same h k hT heq]
    · right
      have heq' : kpA h k (icoO f) (tcx e a) (tcx e b) = kpA h k (icoO g) c''.1 c''.2 := heq.symm
      rcases huniq g (shared h k f g _ _ _ _ heq' _ p0) (shared h k f g _ _ _ _ heq' _ p2) with hh | hh
      · exact absurd hh hg
      · subst hh
        have : cF h k (g, c'') = cF h k (g, (tcx e' a', tcx e' b')) := heq.trans k1
        rw [cF_same h k hT this]
  -- inside and sides do not meet
  have disj : Disjoint (AI.image (cF h k)) (AE.image (cF h k)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨⟨f, c⟩, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨⟨f', c'⟩, hp', heq⟩ := mem_image.1 hx'
    have hc := memI h k ((mAI _).1 hp)
    have hc' := memE h k ((mAE _).1 hp')
    by_cases hff : f = f'
    · subst hff
      have := cF_same h k hT heq
      subst this
      obtain ⟨m, hm⟩ := hc'.2.2
      exact hc.2.2 m hm
    · obtain ⟨m, hm⟩ := cF_cross h k hff hc.2.1 heq.symm
      exact hc.2.2 m hm
  -- the triangles and their centres
  have himg : cPhi '' {S | IsCoxTri h k S} = ((AI.image (cF h k) ∪ AE.image (cF h k) : Finset (Fin 12 → ℤ)) : Set _) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, coe_union, coe_image, Set.mem_union]
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨f, e, a, b, hin, rfl⟩ := (isCoxTri_iff' h k hT S).1 hS
      have hphi : cPhi (tset h k (icoO f) e a b) = cF h k (f, (tcx e a, tcx e b)) := psi_tset h k hT f e a b hin
      rcases mem_IE h k (cls_tcx e a b) hin with hI | hE'
      · exact Or.inl ⟨(f, (tcx e a, tcx e b)), mem_coe.2 ((mAI _).2 hI), hphi.symm⟩
      · exact Or.inr ⟨(f, (tcx e a, tcx e b)), mem_coe.2 ((mAE _).2 hE'), hphi.symm⟩
    · have key : ∀ f : Fin 20, ∀ c : ℤ × ℤ, cls c → cenIn h k c.1 c.2 → ∃ S, IsCoxTri h k S ∧ cPhi S = cF h k (f, c) := by
        intro f c hcls hin
        obtain ⟨e, a, b, rfl⟩ := (cls_iff c).1 hcls
        exact ⟨_, (isCoxTri_iff' h k hT _).2 ⟨f, e, a, b, hin, rfl⟩, psi_tset h k hT f e a b hin⟩
      rintro (⟨⟨f, c⟩, hp, rfl⟩ | ⟨⟨f, c⟩, hp, rfl⟩)
      · have hc := memI h k ((mAI _).1 (mem_coe.1 hp))
        exact key f c hc.1 hc.2.1
      · have hc := memE h k ((mAE _).1 (mem_coe.1 hp))
        exact key f c hc.1 hc.2.1
  have hinj : Set.InjOn cPhi {S | IsCoxTri h k S} := by
    intro S hS S' hS' heq
    obtain ⟨f, e, a, b, hin, rfl⟩ := (isCoxTri_iff' h k hT S).1 hS
    obtain ⟨f', e', a', b', hin', rfl⟩ := (isCoxTri_iff' h k hT S').1 hS'
    have h1 : cPhi (tset h k (icoO f) e a b) = kpA h k (icoO f) (tcx e a) (tcx e b) := psi_tset h k hT f e a b hin
    have h2 : cPhi (tset h k (icoO f') e' a' b') = kpA h k (icoO f') (tcx e' a') (tcx e' b') :=
      psi_tset h k hT f' e' a' b' hin'
    exact tset_inj h k hT f f' e e' a b a' b' hin (h1.symm.trans (heq.trans h2))
  have hV : Nat.card {S // IsCoxTri h k S} = (AI.image (cF h k)).card + (AE.image (cF h k)).card := by
    have e1 : Nat.card {S // IsCoxTri h k S} = {S | IsCoxTri h k S}.ncard := Nat.card_coe_set_eq _
    rw [e1, ← hinj.ncard_image, himg, Set.ncard_coe_finset, Finset.card_union_of_disjoint disj]
  have cI : (AI.image (cF h k)).card = AI.card := Finset.card_image_of_injOn injI
  have hTn : ((cT h k).toNat : ℤ) = cT h k := Int.toNat_of_nonneg hT.le
  have hfinal : Nat.card {S // IsCoxTri h k S} = 20 * (cT h k).toNat := by omega
  rw [hfinal]
  push_cast
  rw [hTn]
  rfl

end Final

end DictoHeptahedraProof
