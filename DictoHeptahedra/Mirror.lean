module

public import Mathlib
public import DictoHeptahedra.Tiling

@[expose] public section

/-!
# The congruence clause of Corollary 2 of #126

The point reflection of the piece `H(T)` is directly congruent to it (by a rotation and a translation) exactly when the
piece has a mirror plane.

In the cone coordinates the piece is the half cube `K`: `0 ≤ xᵢ ≤ 1`, `x₀ + x₁ + x₂ ≤ 3/2`. Its corners (points that are
not the midpoint of two different points of `K`) are ten points, `0`, the three `eᵢ` and the six corners of the hexagon
(`corner_iff`). An affine map that carries `K` onto itself permutes the corners and keeps sums; `0` is the only corner in
no parallelogram of corners, and the `eᵢ` are the only other corners that are not a corner plus half a corner, so the map
fixes `0` and permutes `e₀, e₁, e₂` (`coord_sym`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

namespace Mirror

open Function

/-- The piece in cone coordinates: the half cube. -/
def K : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 + x 2 ≤ 3 / 2}

/-- A corner of `K`: a point of `K` that is not the midpoint of two different points of `K`. -/
def IsC (x : Fin 3 → ℝ) : Prop := x ∈ K ∧ ∀ y ∈ K, ∀ z ∈ K, (∀ k, y k + z k = 2 * x k) → ∀ k, y k = z k

/-- The ten corners, doubled. -/
def L10 : List (Fin 3 → ℤ) :=
  [![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![0, 2, 1], ![1, 0, 2], ![0, 1, 2]]

/-- The point with doubled coordinates `n`. -/
noncomputable def cpt (n : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => (n i : ℝ) / 2

lemma mk_mem {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hs : a + b + c ≤ 3 / 2) : ![a, b, c] ∈ K :=
  ⟨fun i => by fin_cases i <;> simp [*], by simpa using hs⟩

lemma IsC.no {x y z : Fin 3 → ℝ} (hx : IsC x) (hy : y ∈ K) (hz : z ∈ K) (h : ∀ k, y k + z k = 2 * x k) :
    ∀ k, y k = z k := hx.2 y hy z hz h

private lemma wit {x : Fin 3 → ℝ} (a b c : ℤ) (h : ![a, b, c] ∈ L10) (h0 : 2 * x 0 = a) (h1 : 2 * x 1 = b)
    (h2 : 2 * x 2 = c) : ∃ n ∈ L10, x = cpt n := by
  refine ⟨_, h, ?_⟩
  funext k
  fin_cases k <;> simp [cpt] <;> linarith

lemma corner_of_mem {n : Fin 3 → ℤ} (hn : n ∈ L10) : IsC (cpt n) := by
  simp only [L10, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨⟨fun i => by fin_cases i <;> simp [cpt] <;> norm_num, by simp [cpt] <;> norm_num⟩,
      fun y hy z hz hyz => ?_⟩
    have e0 := hyz 0
    have e1 := hyz 1
    have e2 := hyz 2
    simp [cpt] at e0 e1 e2
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    have y0 := hy1 0
    have y1 := hy1 1
    have y2 := hy1 2
    have z0 := hz1 0
    have z1 := hz1 1
    have z2 := hz1 2
    intro k
    fin_cases k <;> simp <;> linarith

set_option maxHeartbeats 4000000 in
lemma mem_of_corner {x : Fin 3 → ℝ} (hx : IsC x) : ∃ n ∈ L10, x = cpt n := by
  have b0 := hx.1.1 0
  have b1 := hx.1.1 1
  have b2 := hx.1.1 2
  have bs := hx.1.2
  have h01 : 0 < x 0 → x 0 < 1 → 0 < x 1 → x 1 < 1 → False := by
    intro a b a' b'
    obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 0 ∧ ε ≤ 1 - x 0 ∧ ε ≤ x 1 ∧ ε ≤ 1 - x 1 :=
      ⟨min (min (x 0) (1 - x 0)) (min (x 1) (1 - x 1)), lt_min (lt_min a (by linarith)) (lt_min a' (by linarith)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have h := hx.no (y := ![x 0 + ε, x 1 - ε, x 2]) (z := ![x 0 - ε, x 1 + ε, x 2])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 0
    simp at h
    linarith
  have h02 : 0 < x 0 → x 0 < 1 → 0 < x 2 → x 2 < 1 → False := by
    intro a b a' b'
    obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 0 ∧ ε ≤ 1 - x 0 ∧ ε ≤ x 2 ∧ ε ≤ 1 - x 2 :=
      ⟨min (min (x 0) (1 - x 0)) (min (x 2) (1 - x 2)), lt_min (lt_min a (by linarith)) (lt_min a' (by linarith)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have h := hx.no (y := ![x 0 + ε, x 1, x 2 - ε]) (z := ![x 0 - ε, x 1, x 2 + ε])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 0
    simp at h
    linarith
  have h10 : 0 < x 1 → x 1 < 1 → 0 < x 0 → x 0 < 1 → False := by
    intro a b a' b'
    obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 1 ∧ ε ≤ 1 - x 1 ∧ ε ≤ x 0 ∧ ε ≤ 1 - x 0 :=
      ⟨min (min (x 1) (1 - x 1)) (min (x 0) (1 - x 0)), lt_min (lt_min a (by linarith)) (lt_min a' (by linarith)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have h := hx.no (y := ![x 0 - ε, x 1 + ε, x 2]) (z := ![x 0 + ε, x 1 - ε, x 2])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 1
    simp at h
    linarith
  have h12 : 0 < x 1 → x 1 < 1 → 0 < x 2 → x 2 < 1 → False := by
    intro a b a' b'
    obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 1 ∧ ε ≤ 1 - x 1 ∧ ε ≤ x 2 ∧ ε ≤ 1 - x 2 :=
      ⟨min (min (x 1) (1 - x 1)) (min (x 2) (1 - x 2)), lt_min (lt_min a (by linarith)) (lt_min a' (by linarith)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have h := hx.no (y := ![x 0, x 1 + ε, x 2 - ε]) (z := ![x 0, x 1 - ε, x 2 + ε])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 1
    simp at h
    linarith
  have h20 : 0 < x 2 → x 2 < 1 → 0 < x 0 → x 0 < 1 → False := by
    intro a b a' b'
    obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 2 ∧ ε ≤ 1 - x 2 ∧ ε ≤ x 0 ∧ ε ≤ 1 - x 0 :=
      ⟨min (min (x 2) (1 - x 2)) (min (x 0) (1 - x 0)), lt_min (lt_min a (by linarith)) (lt_min a' (by linarith)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have h := hx.no (y := ![x 0 - ε, x 1, x 2 + ε]) (z := ![x 0 + ε, x 1, x 2 - ε])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 2
    simp at h
    linarith
  have h21 : 0 < x 2 → x 2 < 1 → 0 < x 1 → x 1 < 1 → False := by
    intro a b a' b'
    obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 2 ∧ ε ≤ 1 - x 2 ∧ ε ≤ x 1 ∧ ε ≤ 1 - x 1 :=
      ⟨min (min (x 2) (1 - x 2)) (min (x 1) (1 - x 1)), lt_min (lt_min a (by linarith)) (lt_min a' (by linarith)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have h := hx.no (y := ![x 0, x 1 - ε, x 2 + ε]) (z := ![x 0, x 1 + ε, x 2 - ε])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 2
    simp at h
    linarith
  have g0 : 0 < x 0 → x 0 < 1 → 3 / 2 ≤ x 0 + x 1 + x 2 := by
    intro a b
    by_contra hs
    rw [not_le] at hs
    obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 0 ∧ ε ≤ 1 - x 0 ∧ ε ≤ 3 / 2 - (x 0 + x 1 + x 2) :=
      ⟨min (min (x 0) (1 - x 0)) (3 / 2 - (x 0 + x 1 + x 2)), lt_min (lt_min a (by linarith)) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    have h := hx.no (y := ![x 0 + ε, x 1, x 2]) (z := ![x 0 - ε, x 1, x 2])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 0
    simp at h
    linarith
  have g1 : 0 < x 1 → x 1 < 1 → 3 / 2 ≤ x 0 + x 1 + x 2 := by
    intro a b
    by_contra hs
    rw [not_le] at hs
    obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 1 ∧ ε ≤ 1 - x 1 ∧ ε ≤ 3 / 2 - (x 0 + x 1 + x 2) :=
      ⟨min (min (x 1) (1 - x 1)) (3 / 2 - (x 0 + x 1 + x 2)), lt_min (lt_min a (by linarith)) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    have h := hx.no (y := ![x 0, x 1 + ε, x 2]) (z := ![x 0, x 1 - ε, x 2])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 1
    simp at h
    linarith
  have g2 : 0 < x 2 → x 2 < 1 → 3 / 2 ≤ x 0 + x 1 + x 2 := by
    intro a b
    by_contra hs
    rw [not_le] at hs
    obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x 2 ∧ ε ≤ 1 - x 2 ∧ ε ≤ 3 / 2 - (x 0 + x 1 + x 2) :=
      ⟨min (min (x 2) (1 - x 2)) (3 / 2 - (x 0 + x 1 + x 2)), lt_min (lt_min a (by linarith)) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    have h := hx.no (y := ![x 0, x 1, x 2 + ε]) (z := ![x 0, x 1, x 2 - ε])
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (mk_mem (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (fun k => by fin_cases k <;> simp <;> ring) 2
    simp at h
    linarith
  have T : ∀ k, x k = 0 ∨ x k = 1 ∨ (0 < x k ∧ x k < 1) := fun k => by
    rcases (hx.1.1 k).1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases (hx.1.1 k).2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have m0 : ![(0 : ℤ), 0, 0] ∈ L10 := by decide
  have m1 : ![(2 : ℤ), 0, 0] ∈ L10 := by decide
  have m2 : ![(0 : ℤ), 2, 0] ∈ L10 := by decide
  have m3 : ![(0 : ℤ), 0, 2] ∈ L10 := by decide
  have m4 : ![(2 : ℤ), 1, 0] ∈ L10 := by decide
  have m5 : ![(2 : ℤ), 0, 1] ∈ L10 := by decide
  have m6 : ![(1 : ℤ), 2, 0] ∈ L10 := by decide
  have m7 : ![(0 : ℤ), 2, 1] ∈ L10 := by decide
  have m8 : ![(1 : ℤ), 0, 2] ∈ L10 := by decide
  have m9 : ![(0 : ℤ), 1, 2] ∈ L10 := by decide
  rcases T 0 with a0 | a0 | ⟨a0, c0⟩ <;> rcases T 1 with a1 | a1 | ⟨a1, c1⟩ <;> rcases T 2 with a2 | a2 | ⟨a2, c2⟩ <;>
    (try have q0 := g0 a0 c0) <;> (try have q1 := g1 a1 c1) <;> (try have q2 := g2 a2 c2) <;>
      first
      | exact (h01 a0 c0 a1 c1).elim
      | exact (h02 a0 c0 a2 c2).elim
      | exact (h12 a1 c1 a2 c2).elim
      | (exfalso; linarith)
      | exact wit 0 0 0 m0 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 2 0 0 m1 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 0 2 0 m2 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 0 0 2 m3 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 2 1 0 m4 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 2 0 1 m5 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 1 2 0 m6 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 0 2 1 m7 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 1 0 2 m8 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      | exact wit 0 1 2 m9 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

/-- **The corners of the half cube** are the ten points `0`, `eᵢ` and the six corners of its hexagon. -/
theorem corner_iff (x : Fin 3 → ℝ) : IsC x ↔ ∃ n ∈ L10, x = cpt n :=
  ⟨mem_of_corner, fun ⟨_, hn, hx⟩ => hx ▸ corner_of_mem hn⟩

/-! ## Affine maps of the half cube onto itself -/

lemma cpt_inj {m n : Fin 3 → ℤ} (h : cpt m = cpt n) : m = n := by
  funext k
  have := congrFun h k
  simp only [cpt] at this
  have h2 : (m k : ℝ) = n k := by linarith
  exact_mod_cast h2

lemma cpt0 : cpt ![0, 0, 0] = 0 := by
  funext k; fin_cases k <;> simp [cpt]

lemma cpt_single (i : Fin 3) : cpt (fun k => if k = i then 2 else 0) = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst h; simp [cpt]
  · simp [cpt, h]

set_option maxRecDepth 100000 in
private lemma parL : ∀ n ∈ L10, n ≠ ![0, 0, 0] → ∃ p ∈ L10, ∃ q ∈ L10, ∃ q' ∈ L10, q ≠ n ∧ q' ≠ n ∧
    ∀ k, n k + p k = q k + q' k := by decide +kernel

set_option maxRecDepth 100000 in
private lemma nopar0 : ∀ p ∈ L10, ∀ q ∈ L10, ∀ q' ∈ L10, q ≠ ![0, 0, 0] → q' ≠ ![0, 0, 0] →
    ¬ ∀ k, p k = q k + q' k := by decide +kernel

set_option maxRecDepth 100000 in
private lemma QL : ∀ m ∈ L10, m = ![0, 0, 0] ∨ (∃ j : Fin 3, m = fun k => if k = j then 2 else 0) ∨
    ∃ q ∈ L10, ∃ r ∈ L10, r ≠ ![0, 0, 0] ∧ ∀ k, 2 * m k = 2 * q k + r k := by decide +kernel

set_option maxRecDepth 100000 in
private lemma noQ : ∀ i : Fin 3, ∀ q ∈ L10, ∀ r ∈ L10, r ≠ ![0, 0, 0] →
    ¬ ∀ k : Fin 3, 2 * (if k = i then (2 : ℤ) else 0) = 2 * q k + r k := by decide +kernel

set_option maxRecDepth 100000 in
private lemma single_mem : ∀ i : Fin 3, (fun k => if k = i then (2 : ℤ) else 0) ∈ L10 := by decide +kernel

/-- **An affine map that carries the half cube onto itself fixes `0` and permutes `e₀, e₁, e₂`.** -/
theorem coord_sym (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (hM : Injective M) (w : Fin 3 → ℝ)
    (hK : (fun x => M x + w) '' K = K) :
    w = 0 ∧ ∃ π : Equiv.Perm (Fin 3), ∀ i, M (Pi.single i 1) = Pi.single (π i) 1 := by
  have τinj : Injective fun x => M x + w := fun a b h => hM (add_right_cancel h)
  have τK : ∀ x, x ∈ K → M x + w ∈ K := fun x hx => by
    rw [← hK]; exact ⟨x, hx, rfl⟩
  have τsurj : ∀ y ∈ K, ∃ x ∈ K, M x + w = y := fun y hy => by
    rw [← hK] at hy; exact hy
  have sum_iff : ∀ x y z : Fin 3 → ℝ, (∀ k, (M y + w) k + (M z + w) k = 2 * (M x + w) k) ↔
      (∀ k, y k + z k = 2 * x k) := by
    intro x y z
    have e : (∀ k, (M y + w) k + (M z + w) k = 2 * (M x + w) k) ↔ M (y + z) = M ((2 : ℝ) • x) := by
      constructor
      · intro h
        funext k
        have := h k
        simp only [Pi.add_apply] at this
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · intro h k
        have := congrFun h k
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        simp only [Pi.add_apply]
        linarith
    rw [e, hM.eq_iff]
    constructor
    · intro h k
      have := congrFun h k
      simpa using this
    · intro h
      funext k
      simpa using h k
  have fwd : ∀ x, IsC x → IsC (M x + w) := by
    rintro x ⟨hx, hx2⟩
    refine ⟨τK x hx, fun y' hy' z' hz' h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := τsurj y' hy'
    obtain ⟨z, hz, rfl⟩ := τsurj z' hz'
    have e : y = z := funext (hx2 y hy z hz ((sum_iff x y z).mp h))
    rw [e]; intro k; rfl
  have bwd : ∀ q, IsC q → ∃ x, IsC x ∧ M x + w = q := by
    rintro q ⟨hq, hq2⟩
    obtain ⟨x, hx, rfl⟩ := τsurj q hq
    refine ⟨x, ⟨hx, fun y hy z hz h => ?_⟩, rfl⟩
    have e : y = z := τinj (funext (hq2 _ (τK y hy) _ (τK z hz) ((sum_iff x y z).mpr h)))
    rw [e]; intro k; rfl
  have hc0 : IsC (0 : Fin 3 → ℝ) := cpt0 ▸ corner_of_mem (n := ![0, 0, 0]) (by decide)
  have hw : w = 0 := by
    obtain ⟨n, hn, hτ0⟩ := (corner_iff _).mp (fwd 0 hc0)
    have hn0 : n = ![0, 0, 0] := by
      by_contra hne
      obtain ⟨p, hp, q, hq, q', hq', hqn, hq'n, hsum⟩ := parL n hn hne
      obtain ⟨P, hP, hPe⟩ := bwd _ (corner_of_mem hp)
      obtain ⟨Q, hQ, hQe⟩ := bwd _ (corner_of_mem hq)
      obtain ⟨Q', hQ', hQ'e⟩ := bwd _ (corner_of_mem hq')
      have h1 : M (0 + P) = M (Q + Q') := by
        funext k
        have a0 := congrFun hτ0 k
        have a1 := congrFun hPe k
        have a2 := congrFun hQe k
        have a3 := congrFun hQ'e k
        have a4 : (n k : ℝ) + p k = q k + q' k := by exact_mod_cast hsum k
        simp only [Pi.add_apply, cpt, map_add] at a0 a1 a2 a3 ⊢
        linarith
      have h2 := hM h1
      obtain ⟨p2, hp2, rfl⟩ := (corner_iff P).mp hP
      obtain ⟨q2, hq2, rfl⟩ := (corner_iff Q).mp hQ
      obtain ⟨q2', hq2', rfl⟩ := (corner_iff Q').mp hQ'
      have hq2ne : q2 ≠ ![0, 0, 0] := fun h => hqn (cpt_inj (by rw [← hQe, ← hτ0, h, cpt0]))
      have hq2'ne : q2' ≠ ![0, 0, 0] := fun h => hq'n (cpt_inj (by rw [← hQ'e, ← hτ0, h, cpt0]))
      refine nopar0 p2 hp2 q2 hq2 q2' hq2' hq2ne hq2'ne fun k => ?_
      have := congrFun h2 k
      simp only [Pi.add_apply, cpt, Pi.zero_apply] at this
      have h3 : (p2 k : ℝ) = q2 k + q2' k := by linarith
      exact_mod_cast h3
    rw [hn0, cpt0, map_zero, zero_add] at hτ0
    exact hτ0
  subst hw
  simp only [add_zero] at fwd bwd
  refine ⟨rfl, ?_⟩
  have hex : ∀ i : Fin 3, ∃ j : Fin 3, M (Pi.single i 1) = Pi.single j 1 := by
    intro i
    have hci : IsC (Pi.single i (1 : ℝ)) := cpt_single i ▸ corner_of_mem (single_mem i)
    obtain ⟨m, hm, hMe⟩ := (corner_iff _).mp (fwd _ hci)
    rcases QL m hm with h | ⟨j, h⟩ | ⟨q, hq, r, hr, hr0, hqr⟩
    · exfalso
      rw [h, cpt0, ← map_zero M] at hMe
      have := congrFun (hM hMe) i
      simp at this
    · exact ⟨j, by rw [hMe, h, cpt_single]⟩
    · exfalso
      obtain ⟨Qc, hQc, hQe⟩ := bwd _ (corner_of_mem hq)
      obtain ⟨Rc, hRc, hRe⟩ := bwd _ (corner_of_mem hr)
      have h1 : M (Pi.single i 1) = M (Qc + (1 / 2 : ℝ) • Rc) := by
        funext k
        have a0 := congrFun hMe k
        have a1 := congrFun hQe k
        have a2 := congrFun hRe k
        have a4 : 2 * (m k : ℝ) = 2 * q k + r k := by exact_mod_cast hqr k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cpt, map_add, map_smul] at a0 a1 a2 ⊢
        linarith
      have h2 := hM h1
      obtain ⟨q2, hq2, rfl⟩ := (corner_iff Qc).mp hQc
      obtain ⟨r2, hr2, rfl⟩ := (corner_iff Rc).mp hRc
      have hr2ne : r2 ≠ ![0, 0, 0] := fun h => hr0 (cpt_inj (by rw [← hRe, h, cpt0, map_zero]))
      refine noQ i q2 hq2 r2 hr2 hr2ne fun k => ?_
      have := congrFun h2 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cpt, Pi.single_apply] at this
      have h3 : 2 * (if k = i then (2 : ℝ) else 0) = 2 * q2 k + r2 k := by
        split_ifs at this ⊢ <;> linarith
      split_ifs at h3 ⊢ <;> exact_mod_cast h3
  choose f hf using hex
  have finj : Injective f := fun i i' h => by
    have h1 : M (Pi.single i 1) = M (Pi.single i' 1) := by rw [hf, hf, h]
    have := congrFun (hM h1) i
    by_contra hne
    simp [Pi.single_apply, hne] at this
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), fun i => hf i⟩

end Mirror

end DictoHeptahedraProof
