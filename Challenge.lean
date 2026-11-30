module

public import Mathlib

@[expose] public section

/-!
# The DICTO Heptahedra (DICTO, paper #126): statements

Statement surface: definitions and theorem statements only, every proof `sorry`; the proofs are in `Solution.lean`.

Source: DICTO, *The DICTO Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space*, paper #126,
Zenodo 2026, DOI 10.5281/zenodo.24698638: Corollary 2, Proposition 3 and the cone part of Theorem 7.

The piece: keep the corner `O` of a tetrahedron `O, X₁, X₂, X₃` and cut each other corner off by the plane parallel to the
opposite face, a third of the way along its edges (`cutTet`). Corollary 2: it tiles space with its point reflection, by the
lattice spanned by `(2/3)(Xᵢ - O)`. For the regular tetrahedron this is the tiling of Conway and Torquato (PNAS 2006).

With Claude (Anthropic).
-/

namespace DictoHeptahedra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The point with parameters `s, t, r` of the parallelepiped with corner `o` and edges `a, b, c`. -/
def pt (o a b c : V) (s t r : ℝ) : V := o + s • a + t • b + r • c

/-- The parallelepiped `o + s a + t b + r c`, `s, t, r ∈ [0, 1]`. -/
def par (o a b c : V) : Set V := {x | ∃ s t r : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧ x = pt o a b c s t r}

/-- Its first half, `s + t + r ≤ 3/2`. -/
def half1 (o a b c : V) : Set V :=
  {x | ∃ s t r : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧ s + t + r ≤ 3 / 2 ∧ s ≤ 1 ∧ t ≤ 1 ∧ r ≤ 1 ∧ x = pt o a b c s t r}

/-- Its second half, `s + t + r ≥ 3/2`. -/
def half2 (o a b c : V) : Set V :=
  {x | ∃ s t r : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 3 / 2 ≤ s + t + r ∧ x = pt o a b c s t r}

/-- The point reflection through the centre of the parallelepiped. -/
noncomputable def refl (o a b c : V) (x : V) : V := (2 : ℝ) • (o + (1 / 2 : ℝ) • (a + b + c)) - x

/-- The tetrahedron `O, X₁, X₂, X₃` with its three outer corners cut at a third (kept corner `O`): barycentric coordinate at each
`Xᵢ` at most `2/3`. -/
def cutTet (O X₁ X₂ X₃ : V) : Set V :=
  {x | ∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ ≤ 1 ∧ l₁ ≤ 2 / 3 ∧ l₂ ≤ 2 / 3 ∧ l₃ ≤ 2 / 3 ∧
    x = O + l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O)}

/-- The lattice vector with integer coordinates `i, j, k`. -/
def latv (a b c : V) (i j k : ℤ) : V := (i : ℝ) • a + (j : ℝ) • b + (k : ℝ) • c

/-- The step along an edge: two thirds of it. -/
noncomputable def stp (O X : V) : V := (2 / 3 : ℝ) • (X - O)

/-- A translate of a set. -/
def tshift (v : V) (S : Set V) : Set V := (fun z => z + v) '' S

/-- The cone from `o` over the edges `a, b, c`. -/
def cone (o a b c : V) : Set V := {y | ∃ s t r : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧ y = pt o a b c s t r}

/-- **Proposition 3 (a).** The parallelepiped is the union of its two halves. -/
theorem par_eq_union (o a b c : V) : par o a b c = half1 o a b c ∪ half2 o a b c := by
  sorry

/-- **Proposition 3 (b).** The second half is the point reflection of the first. -/
theorem half2_eq_refl (o a b c : V) : half2 o a b c = refl o a b c '' half1 o a b c := by
  sorry

/-- **Proposition 3 (c).** The cut tetrahedron is the first half of the parallelepiped with edges `(2/3)(Xᵢ - O)`. -/
theorem cutTet_eq_half1 (O X₁ X₂ X₃ : V) :
    cutTet O X₁ X₂ X₃ = half1 O ((2 / 3 : ℝ) • (X₁ - O)) ((2 / 3 : ℝ) • (X₂ - O)) ((2 / 3 : ℝ) • (X₃ - O)) := by
  sorry

/-- **Theorem 7 (cone).** Build pieces (first halves moved by whole-number steps) stay in the cone. -/
theorem half1_shift_cone (o a b c : V) (i j k : ℕ) {x : V} (hx : x ∈ half1 o a b c) :
    x + latv a b c i j k ∈ cone o a b c := by
  sorry

/-- **Theorem 7 (cone).** Window pieces (second halves moved by whole-number steps) stay in the cone. -/
theorem half2_shift_cone (o a b c : V) (i j k : ℕ) {x : V} (hx : x ∈ half2 o a b c) :
    x + latv a b c i j k ∈ cone o a b c := by
  sorry

/-- **Theorem 7 (windows filled).** A cone point with `s + t + r < d + 1` lies in a build piece of depth at most `d` or a window piece of depth at most `d - 1`. -/
theorem window_cover (o a b c : V) (d : ℕ) {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hsum : s + t + r < d + 1) :
    (∃ i j k : ℕ, i + j + k ≤ d ∧ pt o a b c s t r - latv a b c i j k ∈ half1 o a b c) ∨
    (∃ i j k : ℕ, i + j + k + 1 ≤ d ∧ pt o a b c s t r - latv a b c i j k ∈ half2 o a b c) := by
  sorry

section Topology

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- **Corollary 2 (every tetrahedron cut at three corners by a third tiles space).** For a tetrahedron `O, X₁, X₂, X₃` (edges from `O` independent and spanning), the lattice translates of the cut tetrahedron and of its point reflection cover space, and two different tiles have disjoint interiors. -/
theorem corollary2 (O X₁ X₂ X₃ : V)
    (hspan : ∀ x : V, ∃ l₁ l₂ l₃ : ℝ, x = O + l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O))
    (hind : ∀ l₁ l₂ l₃ : ℝ, l₁ • (X₁ - O) + l₂ • (X₂ - O) + l₃ • (X₃ - O) = 0 → l₁ = 0 ∧ l₂ = 0 ∧ l₃ = 0) :
    (∀ x : V, ∃ i j k : ℤ,
        x ∈ tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k) (cutTet O X₁ X₂ X₃) ∨
        x ∈ tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k)
          (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)) ∧
    (∀ i j k i' j' k' : ℤ, (i, j, k) ≠ (i', j', k') →
      Disjoint (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k) (cutTet O X₁ X₂ X₃)))
        (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i' j' k') (cutTet O X₁ X₂ X₃)))) ∧
    (∀ i j k i' j' k' : ℤ, (i, j, k) ≠ (i', j', k') →
      Disjoint (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k)
          (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)))
        (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i' j' k')
          (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)))) ∧
    (∀ i j k i' j' k' : ℤ,
      Disjoint (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i j k) (cutTet O X₁ X₂ X₃)))
        (interior (tshift (latv (stp O X₁) (stp O X₂) (stp O X₃) i' j' k')
          (refl O (stp O X₁) (stp O X₂) (stp O X₃) '' cutTet O X₁ X₂ X₃)))) := by
  sorry

end Topology

end DictoHeptahedra
