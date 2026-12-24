module

public import Mathlib
public import DictoHeptahedra.Glue
public import DictoHeptahedra.Stars

@[expose] public section

/-!
# The counts of Theorem 7 and Proposition 6 (pits are covered)

`skin_counts`: in one cone, shell `d` has `(d + 1)(d + 2)/2` pieces, `d(d + 1)/2` window pieces come in with it, and the
filled build of depth `d` has `(d + 1)(d + 2)(2d + 3)/6` members (the square pyramidal numbers 1, 5, 14, 30, 55). The
window pieces of skin `d + 1` are the cells of the pieces of skin `d`, and a filled skin has `(d + 1)²` members.

`pit_covered`: the corner cut from a tetrahedron at an outer corner `X` lies in the piece of the same tetrahedron moved by
the step `(2/3)(X - O)`: its points have outer coordinates summing to at most `1/3` after the move.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

private lemma piece_add_window (d : ℕ) :
    ((skinFinset d).filter fun X => X.isLeft = true).card + ((skinFinset d).filter fun X => X.isRight = true).card =
      (d + 1) ^ 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := skinFinset d) (fun X => X.isLeft = true)
  rw [card_skinFinset] at h
  rw [← h]
  congr 2
  refine Finset.filter_congr fun X _ => ?_
  cases X <;> simp

private lemma window_succ (d : ℕ) :
    ((skinFinset (d + 1)).filter fun X => X.isRight = true).card =
      ((skinFinset d).filter fun X => X.isLeft = true).card := by
  refine Finset.card_nbij' Sum.swap Sum.swap ?_ ?_ (fun X _ => Sum.swap_swap X) (fun X _ => Sum.swap_swap X)
  · intro X hX
    rw [Finset.mem_coe, Finset.mem_filter, mem_skinFinset] at hX
    rw [Finset.mem_coe, Finset.mem_filter, mem_skinFinset]
    rcases X with n | m
    · simp at hX
    · obtain ⟨⟨hn, hs⟩, -⟩ := hX
      refine ⟨⟨hn, ?_⟩, rfl⟩
      push_cast at hs
      show isum m = d
      linarith
  · intro X hX
    rw [Finset.mem_coe, Finset.mem_filter, mem_skinFinset] at hX
    rw [Finset.mem_coe, Finset.mem_filter, mem_skinFinset]
    rcases X with n | m
    · obtain ⟨⟨hn, hs⟩, -⟩ := hX
      refine ⟨⟨hn, ?_⟩, rfl⟩
      show isum n + 1 = ((d + 1 : ℕ) : ℤ)
      push_cast
      linarith
    · simp at hX

private lemma window_zero : ((skinFinset 0).filter fun X => X.isRight = true).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro X hX
  rw [mem_skinFinset] at hX
  rcases X with n | m
  · simp
  · obtain ⟨⟨h0, h1, h2⟩, hs⟩ := hX
    simp only [isum] at hs
    push_cast at hs
    linarith

/-- **The counts of Theorem 7**, in one cone: twice the pieces of shell `d` is `(d + 1)(d + 2)`, twice the window pieces
that come in with it `d (d + 1)`, and six times the members of the filled build of depth `d` is `(d + 1)(d + 2)(2d + 3)`. -/
theorem skin_counts (d : ℕ) :
    2 * ((skinFinset d).filter fun X => X.isLeft = true).card = (d + 1) * (d + 2) ∧
    2 * ((skinFinset d).filter fun X => X.isRight = true).card = d * (d + 1) ∧
    6 * ∑ e ∈ Finset.range (d + 1), (skinFinset e).card = (d + 1) * (d + 2) * (2 * d + 3) := by
  have hP : ∀ e, 2 * ((skinFinset e).filter fun X => X.isLeft = true).card = (e + 1) * (e + 2) := by
    intro e
    induction e with
    | zero =>
      have := piece_add_window 0
      rw [window_zero] at this
      omega
    | succ e ih =>
      have h := piece_add_window (e + 1)
      rw [window_succ] at h
      nlinarith
  refine ⟨hP d, ?_, ?_⟩
  · cases d with
    | zero => rw [window_zero]
    | succ e => rw [window_succ, hP e]
  · induction d with
    | zero => simp [card_skinFinset]
    | succ e ih =>
      rw [Finset.sum_range_succ, mul_add, ih, card_skinFinset]
      ring

section Pits

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Proposition 6 (pits are covered).** The corner cut from a tetrahedron at an outer corner lies in the piece of that
tetrahedron moved by the step to that corner. -/
theorem pit_covered (O X₁ X₂ X₃ : V) :
    cornerAt X₁ O X₂ X₃ ⊆ tshift (stp O X₁) (cutTet O X₁ X₂ X₃) ∧
    cornerAt X₂ O X₁ X₃ ⊆ tshift (stp O X₂) (cutTet O X₁ X₂ X₃) ∧
    cornerAt X₃ O X₁ X₂ ⊆ tshift (stp O X₃) (cutTet O X₁ X₂ X₃) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨O + (1 / 3 - a - b - c) • (X₁ - O) + b • (X₂ - O) + c • (X₃ - O),
      ⟨1 / 3 - a - b - c, b, c, by linarith, hb, hc, by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
    simp only [stp]
    module
  · rintro x ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨O + b • (X₁ - O) + (1 / 3 - a - b - c) • (X₂ - O) + c • (X₃ - O),
      ⟨b, 1 / 3 - a - b - c, c, hb, by linarith, hc, by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
    simp only [stp]
    module
  · rintro x ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨O + b • (X₁ - O) + c • (X₂ - O) + (1 / 3 - a - b - c) • (X₃ - O),
      ⟨b, c, 1 / 3 - a - b - c, hb, hc, by linarith, by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
    simp only [stp]
    module

end Pits

end DictoHeptahedraProof
