module

public import Mathlib
public import DictoHeptahedra.CoxCount
public import DictoHeptahedra.PentaBuild
public import DictoHeptahedra.PentaDie

@[expose] public section

/-!
# The Penta-die build is no Goldberg polyhedron at any skin

The skin-`d` network of the Penta-die build has `360 (d + 1)²` members; Coxeter's net of class `(h, k)` has
`20 (h² + hk + k²)` triangles (`cox_card`), and `h² + hk + k² = 18 (d + 1)²` has no solution. So no skin's network is
isomorphic to `coxGraph h k`, for any integers `h`, `k` (`pd_not_GP`); the same for every build of 360 cones
(`cones360_not_GP`), whatever its coordinates.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Finset Function

lemma eis_nat (h k : ℤ) : ∃ x y : ℕ, ((x : ℤ) ^ 2 + x * y + (y : ℤ) ^ 2) = h * h + h * k + k * k := by
  have key : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → p * p + p * q + q * q = h * h + h * k + k * k →
      ∃ x y : ℕ, ((x : ℤ) ^ 2 + x * y + (y : ℤ) ^ 2) = h * h + h * k + k * k := by
    intro p q hp hq he
    obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    exact ⟨x, y, by rw [← he]; ring⟩
  rcases le_total 0 h with h0 | h0 <;> rcases le_total 0 k with k0 | k0
  · exact key h k h0 k0 rfl
  · rcases le_total 0 (h + k) with s0 | s0
    · exact key (h + k) (-k) s0 (by omega) (by ring)
    · exact key h (-h - k) h0 (by omega) (by ring)
  · rcases le_total 0 (h + k) with s0 | s0
    · exact key (-h) (h + k) (by omega) s0 (by ring)
    · exact key (-h - k) k (by omega) k0 (by ring)
  · exact key (-h) (-k) (by omega) (by omega) (by ring)

lemma coxPt_zero (A : Fin 3 → Fin 12) (a b : ℤ) : coxPt 0 0 A a b = some fun _ => 0 := by
  have e1 : cT 0 0 = 0 := by simp [cT]
  have e2 : cS 0 0 a b = 0 := by simp [cS]
  have e3 : cR 0 0 a b = 0 := by simp [cR]
  rw [coxPt_bpt, bpt_eq, e1, e2, e3, if_pos ⟨by norm_num, le_refl _, le_refl _⟩]
  congr 1
  funext l
  simp [upt, lptA3]

lemma cox_zero_sub : Subsingleton {S // IsCoxTri 0 0 S} := by
  refine ⟨fun ⟨S, hS⟩ ⟨S', hS'⟩ => Subtype.ext ?_⟩
  have key : ∀ S, IsCoxTri 0 0 S → S = {fun _ => 0} := by
    intro S hS
    obtain ⟨f, e, a, b, -, h2⟩ := (isCoxTri_iff 0 0 S).1 hS
    simp only [coxTri, coxPt_zero] at h2
    rw [← Option.some.inj h2]
    simp
  show S = S'
  rw [key S hS, key S' hS']

/-- **No build of 360 cones is a Goldberg polyhedron at any skin**: for any steps `s` of 360 cones the skin-`d` bond
network is isomorphic to Coxeter's net of no class `(h, k)`. -/
theorem cones360_not_GP {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Fin 360 → Fin 3 → V) (d : ℕ) (h k : ℤ) :
    IsEmpty (bondGraph s d ≃g coxGraph h k) :=
  ⟨fun e => by
    have hc := Nat.card_congr e.toEquiv
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_skinMembers] at hc
    by_cases hk : h ≠ 0 ∨ k ≠ 0
    · have h1 := cox_card h k hk
      obtain ⟨x, y, hxy⟩ := eis_nat h k
      rw [← hc, ← hxy] at h1
      exact pentaDie_not_20T d x y (by exact_mod_cast h1)
    · push_neg at hk
      obtain ⟨rfl, rfl⟩ := hk
      have := cox_zero_sub
      have h1 : Nat.card {S // IsCoxTri 0 0 S} ≤ 1 := Finite.card_le_one_iff_subsingleton.2 this
      have h2 : 0 < (d + 1) ^ 2 := by positivity
      omega⟩

/-- **The Penta-die build is no Goldberg polyhedron at any skin**: its skin-`d` bond network is isomorphic to Coxeter's
net of no class `(h, k)`. -/
theorem pd_not_GP (lam : ℕ → ℝ) (d : ℕ) (h k : ℤ) :
    IsEmpty (bondGraph (bSteps pdData.toB 360 lam) d ≃g coxGraph h k) := cones360_not_GP _ d h k

end DictoHeptahedraProof
