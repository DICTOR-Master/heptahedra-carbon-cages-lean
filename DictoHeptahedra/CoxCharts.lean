module

public import Mathlib
public import DictoHeptahedra.CoxPoints

@[expose] public section

/-!
# Coxeter's net: turning a chart, crossing a side, and the centre of a triangle from its three points

A chart is a face with its three corners in order. Turning the chart by a third of a turn (`tset_rt`) and passing to the
face across a side through a triangle's centre (`tset_tr`) give the same three points. The centre of a triangle is found
from the sum of its three points alone (`flat_eq`: take off, for the two corners opposite each other across a side, the
fold vector as often as the smaller of the two values), so two faces give the same triangle only with the same centre.
The facts on the 20 faces used (`chart_nb`, `chart_flat`) are checked by `decide +kernel`.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Finset Function

set_option maxRecDepth 100000

lemma oth_comm : ∀ x z y : Fin 12, oth x z y = oth z x y := by decide +kernel

lemma ins3 {α : Type*} [DecidableEq α] (x y z x' y' z' : α)
    (h : ∀ w : α, (w = x ∨ w = y ∨ w = z) ↔ (w = x' ∨ w = y' ∨ w = z')) : ({x, y, z} : Finset α) = {x', y', z'} := by
  ext w; simp only [mem_insert, mem_singleton]; exact h w

lemma ins3_a {α : Type*} [DecidableEq α] (x y z : α) : ({x, y, z} : Finset α) = {y, z, x} :=
  ins3 _ _ _ _ _ _ (by intro w; tauto)
lemma ins3_b {α : Type*} [DecidableEq α] (x y z : α) : ({x, y, z} : Finset α) = {z, x, y} :=
  ins3 _ _ _ _ _ _ (by intro w; tauto)
lemma ins3_c {α : Type*} [DecidableEq α] (x y z : α) : ({y, x, z} : Finset α) = {x, y, z} :=
  ins3 _ _ _ _ _ _ (by intro w; tauto)
lemma ins3_d {α : Type*} [DecidableEq α] (x y z : α) : ({x, z, y} : Finset α) = {x, y, z} :=
  ins3 _ _ _ _ _ _ (by intro w; tauto)

lemma upt_congr (A : Fin 3 → Fin 12) {u u' s s' r r' : ℤ} (hu : u = u') (hs : s = s') (hr : r = r') :
    upt A u s r = upt A u' s' r' := by subst hu hs hr; rfl

/-- Turning the chart: the corners `(A 1, A 2, A 0)` with coordinates `(u, s, r)` are `A` with `(r, u, s)`. -/
lemma upt_rot (A : Fin 3 → Fin 12) (u s r : ℤ) : upt (fun i => A (i + 1)) u s r = upt A r u s := by
  have o0 : opp (fun i => A (i + 1)) 0 = opp A 1 := oth_comm _ _ _
  have o1 : opp (fun i => A (i + 1)) 1 = opp A 2 := oth_comm _ _ _
  have o2 : opp (fun i => A (i + 1)) 2 = opp A 0 := rfl
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  funext l
  simp only [upt, lptA3, dl, o0, o1, o2, h01, h11, h21]
  ring

/-- Crossing the side `S = 0`: the chart `(A 0, A 2, opposite corner)` with coordinates `(u + s, r + s, -s)`. -/
lemma upt_tr (A : Fin 3 → Fin 12) (hA : oth (A 0) (A 2) (opp A 1) = A 1) (u s r : ℤ) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hus : 0 ≤ u + s) (hrs : 0 ≤ r + s) : upt ![A 0, A 2, opp A 1] (u + s) (r + s) (-s) = upt A u s r := by
  have d2 : ∀ l, dl ![A 0, A 2, opp A 1] 2 l =
      ind (A 1) l + 2 * ind (opp A 1) l - (ind (A 0) l + ind (A 2) l + ind (opp A 1) l) := fun l => by
    rw [← hA]; rfl
  funext l
  simp only [upt]
  rw [lptv, d2, max_eq_left (show -(u + s) ≤ 0 by omega), max_eq_left (show -(r + s) ≤ 0 by omega),
    max_eq_left (show -u ≤ 0 by omega), max_eq_left (show -r ≤ 0 by omega)]
  simp only [lptA3, dl]
  rcases le_or_gt 0 s with hs | hs
  · rw [max_eq_right (show (0 : ℤ) ≤ - -s by omega), max_eq_left (show -s ≤ 0 by omega)]; ring
  · rw [max_eq_left (show - -s ≤ (0 : ℤ) by omega), max_eq_right (show 0 ≤ -s by omega)]; ring

/-- The number 1 (triangle pointing up) or 2 (down). -/
def tep (e : Bool) : ℤ := if e then 2 else 1

lemma tcx_eq (e : Bool) (a : ℤ) : tcx e a = 3 * a + tep e := by cases e <;> rfl

section Moves

variable (h k : ℤ)

/-- **Turning the chart** gives the same triangle, at the turned lattice position. -/
lemma tset_rt (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) :
    tset h k A e (h - a - b - tep e) (a + k) = tset h k (fun i => A (i + 1)) e a b := by
  have key : ∀ j j' : Fin 3, vS h k e (h - a - b - tep e) (a + k) j' = cT h k - vS h k e a b j - vR h k e a b j →
      vR h k e (h - a - b - tep e) (a + k) j' = vS h k e a b j →
      tpt h k (fun i => A (i + 1)) e a b j = tpt h k A e (h - a - b - tep e) (a + k) j' := by
    intro j j' h1 h2
    unfold tpt
    rw [upt_rot, h1, h2]
    exact upt_congr A (by ring) rfl rfl
  unfold tset
  cases e
  · rw [key 0 1 (by simp [vS, vR, tvert, tep, cS, cR, cT]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 1 2 (by simp [vS, vR, tvert, tep, cS, cR, cT]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 2 0 (by simp [vS, vR, tvert, tep, cS, cR, cT]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring)]
    exact ins3_a _ _ _
  · rw [key 0 2 (by simp [vS, vR, tvert, tep, cS, cR, cT]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 1 0 (by simp [vS, vR, tvert, tep, cS, cR, cT]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 2 1 (by simp [vS, vR, tvert, tep, cS, cR, cT]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring)]
    exact ins3_b _ _ _

/-- The same, read backwards. -/
lemma tset_rt' (A : Fin 3 → Fin 12) (e : Bool) (a b : ℤ) :
    tset h k A e a b = tset h k (fun i => A (i + 1)) e (b - k) (h + k - a - b - tep e) := by
  have := tset_rt h k A e (b - k) (h + k - a - b - tep e)
  have e1 : h - (b - k) - (h + k - a - b - tep e) - tep e = a := by ring
  have e2 : b - k + k = b := by ring
  rw [e1, e2] at this
  exact this

/-- **Crossing the side `S = 0`** gives the same triangle in the chart of the face across, when no corner is across
another side. -/
lemma tset_tr (A : Fin 3 → Fin 12) (hA : oth (A 0) (A 2) (opp A 1) = A 1) (e : Bool) (a b : ℤ)
    (hd : ∀ j, 0 ≤ vS h k e a b j + vR h k e a b j ∧ vS h k e a b j ≤ cT h k ∧ vR h k e a b j ≤ cT h k)
    (hc : ∀ j, vS h k e a b j + vR h k e a b j ≤ cT h k ∧ 0 ≤ vR h k e a b j) :
    tset h k ![A 0, A 2, opp A 1] (!e) (a + b + (tep e - 1)) (-a - 1) = tset h k A e a b := by
  have key : ∀ j j' : Fin 3, vS h k (!e) (a + b + (tep e - 1)) (-a - 1) j' = vS h k e a b j + vR h k e a b j →
      vR h k (!e) (a + b + (tep e - 1)) (-a - 1) j' = -vS h k e a b j →
      tpt h k ![A 0, A 2, opp A 1] (!e) (a + b + (tep e - 1)) (-a - 1) j' = tpt h k A e a b j := by
    intro j j' h1 h2
    unfold tpt
    rw [h1, h2, ← upt_tr A hA _ _ _ (by linarith [(hc j).1]) (hc j).2 (by linarith [(hd j).2.2]) (by linarith [(hd j).1])]
    exact upt_congr _ (by ring) (by ring) rfl
  unfold tset
  cases e
  · rw [key 0 1 (by simp [vS, vR, tvert, tep, cS, cR]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 1 0 (by simp [vS, vR, tvert, tep, cS, cR]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 2 2 (by simp [vS, vR, tvert, tep, cS, cR]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring)]
    exact ins3_c _ _ _
  · rw [key 0 0 (by simp [vS, vR, tvert, tep, cS, cR]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 1 2 (by simp [vS, vR, tvert, tep, cS, cR]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring),
      key 2 1 (by simp [vS, vR, tvert, tep, cS, cR]; ring) (by simp [vS, vR, tvert, tep, cS, cR]; ring)]
    exact ins3_d _ _ _

end Moves

/-! ## The faces: neighbours across a side, and the labels round a side -/

/-- For every face `f` and turn `m` of its chart: the chart across the side `S = 0` is a turned chart of another face
`f'`; the opposite corner of the opposite corner is the corner itself; `f` and `f'` are the only faces with the two
corners of that side. -/
lemma chart_nb : ∀ f : Fin 20, ∀ m : Fin 3, ∃ f' : Fin 20, ∃ m' : Fin 3, f' ≠ f ∧
    (∀ i : Fin 3, (![icoO f (0 + m), icoO f (2 + m), opp (fun i => icoO f (i + m)) 1] : Fin 3 → Fin 12) i =
      icoO f' (i + m')) ∧
    oth (icoO f (0 + m)) (icoO f (2 + m)) (opp (fun i => icoO f (i + m)) 1) = icoO f (1 + m) ∧
    ∀ g : Fin 20, (∃ i, icoO g i = icoO f (0 + m)) → (∃ i, icoO g i = icoO f (2 + m)) → g = f ∨ g = f' := by
  decide +kernel

/-- A face is fixed by its three corners. -/
lemma face_of_corners : ∀ f f' : Fin 20, (∀ i : Fin 3, ∃ j : Fin 3, icoO f' j = icoO f i) → f = f' := by
  decide +kernel

lemma icoO_inj : ∀ f : Fin 20, icoO f 0 ≠ icoO f 1 ∧ icoO f 0 ≠ icoO f 2 ∧ icoO f 1 ≠ icoO f 2 := by decide +kernel

lemma icoO_injective (f : Fin 20) : Injective (icoO f) := by
  obtain ⟨h1, h2, h3⟩ := icoO_inj f
  intro i j hij
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    first | rfl | exact absurd hij h1 | exact absurd hij h2 | exact absurd hij h3 | exact absurd hij.symm h1 |
      exact absurd hij.symm h2 | exact absurd hij.symm h3

/-! ## The centre from the sum of the three points -/

/-- Two different labels on one face. -/
def adjL (x y : Fin 12) : Bool :=
  decide (x ≠ y) && (List.finRange 20).any fun f => decide (∃ i, icoO f i = x) && decide (∃ j, icoO f j = y)

/-- An ordered pair of labels not on one face. -/
def far2 (x y : Fin 12) : Bool := decide (x < y) && !adjL x y

/-- The fold vector of two labels: the two, minus the labels next to both. -/
def fv (x y l : Fin 12) : ℤ := ind x l + ind y l - (if adjL l x && adjL l y then 1 else 0)

/-- Unfold: for every pair of labels not on one face take off its fold vector, as often as the smaller of the two
values. -/
def Flat (g : Fin 12 → ℤ) : Fin 12 → ℤ := fun l =>
  g l - ∑ x : Fin 12, ∑ y : Fin 12, if far2 x y then min (g x) (g y) * fv x y l else 0

lemma chart_flat : ∀ f : Fin 20, ∀ i : Fin 3,
    opp (icoO f) i ≠ icoO f 0 ∧ opp (icoO f) i ≠ icoO f 1 ∧ opp (icoO f) i ≠ icoO f 2 ∧
    far2 (min (icoO f i) (opp (icoO f) i)) (max (icoO f i) (opp (icoO f) i)) = true ∧
    (∀ l : Fin 12, fv (min (icoO f i) (opp (icoO f) i)) (max (icoO f i) (opp (icoO f) i)) l = dl (icoO f) i l) ∧
    ∀ x y : Fin 12, far2 x y = true → (x = icoO f 0 ∨ x = icoO f 1 ∨ x = icoO f 2 ∨ x = opp (icoO f) i) →
      (y = icoO f 0 ∨ y = icoO f 1 ∨ y = icoO f 2 ∨ y = opp (icoO f) i) →
      x = min (icoO f i) (opp (icoO f) i) ∧ y = max (icoO f i) (opp (icoO f) i) := by
  decide +kernel

/-- **The centre from the sum**: a centre in the face plus a multiple of one fold vector unfolds to the centre. -/
lemma flat_eq (f : Fin 20) (i : Fin 3) (u s r c : ℤ) (g : Fin 12 → ℤ)
    (hg : ∀ l, g l = lpt (icoO f) ![u, s, r] l + c * dl (icoO f) i l) (hpos : ∀ l, 0 ≤ g l) (hc : 0 ≤ c)
    (hi : 0 ≤ (![u, s, r] : Fin 3 → ℤ) i) : Flat g = lpt (icoO f) ![u, s, r] := by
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
  have hmin : min (g (min (icoO f i) (opp (icoO f) i))) (g (max (icoO f i) (opp (icoO f) i))) = c := by
    rcases le_total (icoO f i) (opp (icoO f) i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, gi, go]; exact min_eq_right (by omega)
    · rw [min_eq_right hle, max_eq_left hle, gi, go]; exact min_eq_left (by omega)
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

end DictoHeptahedraProof
