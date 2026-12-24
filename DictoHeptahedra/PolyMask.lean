module

public import Mathlib

@[expose] public section
/-!
# Closure of vertex sets under crossing rules

A set of corners of a polytope is written as a number: corner `i` is in the set `S` when bit `i` of `S` is set. A rule
`(s, t)` says: a set that contains the set `s` contains the set `t`. `closeN R k S` applies the rules of the list `R`
to `S`, `k` passes. If a list `FL` of sets contains the empty set, and for every `G` in `FL` and every corner `w` not in
`G` the closure of `G ∪ {w}` is again in `FL`, then every set closed under the rules is in `FL` (`mask_classify`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

/-- A rule: a set that contains the set `r.1` contains the set `r.2`. -/
abbrev MRule := ℕ × ℕ

/-- One rule applied to the set `S`. -/
def ruleStep (S : ℕ) (r : MRule) : ℕ := if (S &&& r.1) = r.1 then S ||| r.2 else S

/-- One pass of all the rules. -/
def rulePass (R : List MRule) (S : ℕ) : ℕ := R.foldl ruleStep S

/-- `k` passes of all the rules. -/
def closeN (R : List MRule) : ℕ → ℕ → ℕ
  | 0, S => S
  | k + 1, S => closeN R k (rulePass R S)

/-- Every corner of the set `S` has `A`. -/
def MSub (S : ℕ) (A : ℕ → Prop) : Prop := ∀ i, S.testBit i = true → A i

/-- The predicate `A` obeys the rule. -/
def RuleOK (A : ℕ → Prop) (r : MRule) : Prop := MSub r.1 A → MSub r.2 A

lemma testBit_lor_pow (S w i : ℕ) : (S ||| 2 ^ w).testBit i = (S.testBit i || decide (w = i)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

lemma ruleStep_sub {A : ℕ → Prop} {r : MRule} (hr : RuleOK A r) {S : ℕ} (hS : MSub S A) : MSub (ruleStep S r) A := by
  unfold ruleStep
  split_ifs with h
  · have h1 : MSub r.1 A := fun i hi => hS i (by
      have := congrArg (fun m => m.testBit i) h
      simp only [Nat.testBit_and, hi, Bool.and_true] at this
      exact this)
    have h2 := hr h1
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hS i hi
    · exact h2 i hi
  · exact hS

lemma ruleStep_ext (S : ℕ) (r : MRule) {i : ℕ} (hi : S.testBit i = true) : (ruleStep S r).testBit i = true := by
  unfold ruleStep
  split_ifs with h
  · rw [Nat.testBit_or, hi]; rfl
  · exact hi

lemma rulePass_sub {A : ℕ → Prop} {R : List MRule} (hR : ∀ r ∈ R, RuleOK A r) {S : ℕ} (hS : MSub S A) :
    MSub (rulePass R S) A := by
  unfold rulePass
  induction R generalizing S with
  | nil => exact hS
  | cons r R ih =>
    exact ih (fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')) (ruleStep_sub (hR r List.mem_cons_self) hS)

lemma rulePass_ext (R : List MRule) (S : ℕ) {i : ℕ} (hi : S.testBit i = true) : (rulePass R S).testBit i = true := by
  unfold rulePass
  induction R generalizing S with
  | nil => exact hi
  | cons r R ih => exact ih _ (ruleStep_ext S r hi)

lemma closeN_sub {A : ℕ → Prop} {R : List MRule} (hR : ∀ r ∈ R, RuleOK A r) (k : ℕ) {S : ℕ} (hS : MSub S A) :
    MSub (closeN R k S) A := by
  induction k generalizing S with
  | zero => exact hS
  | succ k ih => exact ih (rulePass_sub hR hS)

lemma closeN_ext (R : List MRule) (k : ℕ) (S : ℕ) {i : ℕ} (hi : S.testBit i = true) :
    (closeN R k S).testBit i = true := by
  induction k generalizing S with
  | zero => exact hi
  | succ k ih => exact ih _ (rulePass_ext R S hi)

/-- The number of corners below `n` not in `S`. -/
def mzeros (n S : ℕ) : ℕ := ((Finset.range n).filter fun i => S.testBit i = false).card

/-- **Classification of the closed sets.** -/
theorem mask_classify (n : ℕ) (R : List MRule) (k : ℕ) (FL : List ℕ) (A : ℕ → Prop)
    (hA : ∀ r ∈ R, RuleOK A r) (hAn : ∀ i, A i → i < n) (h0 : 0 ∈ FL)
    (hchk : ∀ G ∈ FL, ∀ w ∈ List.range n, G.testBit w = false → closeN R k (G ||| 2 ^ w) ∈ FL) :
    ∃ G ∈ FL, ∀ i, i < n → (G.testBit i = true ↔ A i) := by
  have key : ∀ m, ∀ G ∈ FL, MSub G A → mzeros n G = m → ∃ G ∈ FL, ∀ i, i < n → (G.testBit i = true ↔ A i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro G hG hsub hm
      by_cases hall : ∀ i, A i → G.testBit i = true
      · exact ⟨G, hG, fun i _ => ⟨hsub i, hall i⟩⟩
      · push Not at hall
        obtain ⟨w, hAw, hw⟩ := hall
        have hw' : G.testBit w = false := by simpa using hw
        have hwn := hAn w hAw
        set G' := closeN R k (G ||| 2 ^ w) with hG'
        have hG'm : G' ∈ FL := hchk G hG w (List.mem_range.mpr hwn) hw'
        have hsub0 : MSub (G ||| 2 ^ w) A := by
          intro i hi
          rw [testBit_lor_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
          rcases hi with hi | hi
          · exact hsub i hi
          · exact hi ▸ hAw
        have hsub' : MSub G' A := closeN_sub hA k hsub0
        have hext : ∀ i, (G ||| 2 ^ w).testBit i = true → G'.testBit i = true := fun i hi => closeN_ext R k _ hi
        have hlt : mzeros n G' < m := by
          rw [← hm]
          unfold mzeros
          apply Finset.card_lt_card
          refine ⟨fun i hi => ?_, fun hcon => ?_⟩
          · rw [Finset.mem_filter] at hi ⊢
            refine ⟨hi.1, ?_⟩
            by_contra hne
            have h1 : G.testBit i = true := by simpa using hne
            have h2 := hext i (by rw [testBit_lor_pow, h1]; rfl)
            rw [hi.2] at h2; exact Bool.false_ne_true h2
          · have hwin : w ∈ (Finset.range n).filter fun i => G.testBit i = false :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwn, hw'⟩
            have h1 := (Finset.mem_filter.mp (hcon hwin)).2
            have h2 := hext w (by rw [testBit_lor_pow]; simp)
            rw [h1] at h2; exact Bool.false_ne_true h2
        exact ih _ hlt G' hG'm hsub' rfl
  exact key _ 0 h0 (fun i hi => by simp at hi) rfl

end DictoHeptahedraProof
