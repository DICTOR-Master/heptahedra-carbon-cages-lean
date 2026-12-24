module

public import Mathlib

@[expose] public section

/-!
# Lattice points of an ideal of the triangular lattice in a square box

The triangular lattice as `ℤ × ℤ` (`(x, y)` the point `x + y τ`, `τ² = τ - 1`), with the product `emul`. For `β = p + q τ`
of norm `n = p² + pq + q² > 0` exactly `n` multiples `β δ` have both coordinates in `[0, n)` (`box_count`): the multiples
of `β` modulo `n` are the kernel of the multiplication by the conjugate, which has as many multiples, and kernel times
image is `n²`.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

/-- The product `(p + q τ)(x + y τ)`, `τ² = τ - 1`. -/
def emul (p q : ℤ) (d : ℤ × ℤ) : ℤ × ℤ := (p * d.1 - q * d.2, p * d.2 + q * d.1 + q * d.2)

/-- Multiplication by `p + q τ` modulo `n`. -/
def mulZ (n : ℕ) (p q : ℤ) : ZMod n × ZMod n →+ ZMod n × ZMod n where
  toFun d := ((p : ZMod n) * d.1 - q * d.2, (p : ZMod n) * d.2 + q * d.1 + q * d.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

lemma card_range_mul_card_ker {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H) :
    Nat.card φ.range * Nat.card φ.ker = Nat.card G := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm

lemma ker_le_range (n : ℕ) (p q : ℤ) (hn : (n : ℤ) = p * p + p * q + q * q) (hpos : 0 < n) :
    (mulZ n p q).ker ≤ (mulZ n (p + q) (-q)).range := by
  haveI : NeZero n := ⟨hpos.ne'⟩
  rintro ⟨x, y⟩ hxy
  obtain ⟨x0, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y0, rfl⟩ := ZMod.intCast_surjective y
  rw [AddMonoidHom.mem_ker] at hxy
  have h1 : ((p * x0 - q * y0 : ℤ) : ZMod n) = 0 := by
    have := congrArg Prod.fst hxy; simpa [mulZ] using this
  have h2 : ((p * y0 + q * x0 + q * y0 : ℤ) : ZMod n) = 0 := by
    have := congrArg Prod.snd hxy; simpa [mulZ] using this
  obtain ⟨e1, he1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h1
  obtain ⟨e2, he2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h2
  have hn0 : (n : ℤ) ≠ 0 := by positivity
  have hx : x0 = (p + q) * e1 + q * e2 := by
    have h : (n : ℤ) * x0 = (n : ℤ) * ((p + q) * e1 + q * e2) := by
      have : (n : ℤ) * x0 = (p + q) * (p * x0 - q * y0) + q * (p * y0 + q * x0 + q * y0) := by rw [hn]; ring
      rw [this, he1, he2]; ring
    exact mul_left_cancel₀ hn0 h
  have hy : y0 = p * e2 - q * e1 := by
    have h : (n : ℤ) * y0 = (n : ℤ) * (p * e2 - q * e1) := by
      have : (n : ℤ) * y0 = p * (p * y0 + q * x0 + q * y0) - q * (p * x0 - q * y0) := by rw [hn]; ring
      rw [this, he1, he2]; ring
    exact mul_left_cancel₀ hn0 h
  refine ⟨((e1 : ZMod n), (e2 : ZMod n)), ?_⟩
  ext <;> simp [mulZ, hx, hy] <;> ring

lemma range_le_ker (n : ℕ) (p q : ℤ) (hn : (n : ℤ) = p * p + p * q + q * q) :
    (mulZ n (p + q) (-q)).range ≤ (mulZ n p q).ker := by
  rintro _ ⟨⟨e1, e2⟩, rfl⟩
  rw [AddMonoidHom.mem_ker]
  have hN : ((p * p + p * q + q * q : ℤ) : ZMod n) = 0 := by rw [← hn]; simp
  push_cast at hN
  ext
  · simp only [mulZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_zero]; push_cast; linear_combination e1 * hN
  · simp only [mulZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_zero]; push_cast; linear_combination e2 * hN

lemma card_range_conj (n : ℕ) (p q : ℤ) :
    Nat.card (mulZ n (p + q) (-q)).range = Nat.card (mulZ n p q).range := by
  let c : ZMod n × ZMod n ≃ ZMod n × ZMod n :=
    ⟨fun d => (d.1 + d.2, -d.2), fun d => (d.1 + d.2, -d.2), fun d => by ext <;> simp, fun d => by ext <;> simp⟩
  refine (Nat.card_congr (Equiv.subtypeEquiv c ?_)).symm
  intro d
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨c e, by ext <;> simp [mulZ, c] <;> ring⟩
  · rintro ⟨e, he⟩
    refine ⟨c e, ?_⟩
    have : d = c (c d) := by ext <;> simp [c]
    rw [this, ← he]
    ext <;> simp [mulZ, c] <;> ring

/-- **Exactly `n` multiples of `β = p + q τ` lie in the box `[0, n)²`, `n` the norm of `β`.** -/
theorem box_count (p q : ℤ) (n : ℕ) (hn : (n : ℤ) = p * p + p * q + q * q) (hpos : 0 < n) :
    Nat.card {d : ℤ × ℤ // 0 ≤ (emul p q d).1 ∧ (emul p q d).1 < n ∧ 0 ≤ (emul p q d).2 ∧ (emul p q d).2 < n} = n := by
  haveI : NeZero n := ⟨hpos.ne'⟩
  have hn0 : (n : ℤ) ≠ 0 := by positivity
  have hnpos : (0 : ℤ) < n := by positivity
  have hr : Nat.card (mulZ n p q).range = n := by
    have h1 := card_range_mul_card_ker (mulZ n p q)
    have h2 : (mulZ n p q).ker = (mulZ n (p + q) (-q)).range :=
      le_antisymm (ker_le_range n p q hn hpos) (range_le_ker n p q hn)
    rw [h2, card_range_conj] at h1
    have h3 : Nat.card (ZMod n × ZMod n) = n * n := by simp [Nat.card_prod]
    rw [h3] at h1
    exact Nat.mul_self_inj.mp h1
  refine (Nat.card_eq_of_bijective (β := (mulZ n p q).range) (fun d => ⟨(((emul p q d.1).1 : ℤ), ((emul p q d.1).2 : ℤ)),
    ⟨((d.1.1 : ZMod n), (d.1.2 : ZMod n)), by ext <;> simp [mulZ, emul]⟩⟩) ⟨?_, ?_⟩).trans hr
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ hh
    have h1 : (((emul p q d).1 : ℤ) : ZMod n) = ((emul p q d').1 : ℤ) := congrArg (fun z => z.1.1) hh
    have h2 : (((emul p q d).2 : ℤ) : ZMod n) = ((emul p q d').2 : ℤ) := congrArg (fun z => z.1.2) hh
    rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hd.1 hd.2.1, Int.emod_eq_of_lt hd'.1 hd'.2.1] at h1
    rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hd.2.2.1 hd.2.2.2, Int.emod_eq_of_lt hd'.2.2.1 hd'.2.2.2] at h2
    simp only [emul] at h1 h2
    have hx : (n : ℤ) * d.1 = (n : ℤ) * d'.1 := by rw [hn]; linear_combination (p + q) * h1 + q * h2
    have hy : (n : ℤ) * d.2 = (n : ℤ) * d'.2 := by rw [hn]; linear_combination p * h2 - q * h1
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ hn0 hx) (mul_left_cancel₀ hn0 hy))
  · rintro ⟨_, ⟨⟨x, y⟩, rfl⟩⟩
    obtain ⟨x0, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨y0, rfl⟩ := ZMod.intCast_surjective y
    have e1 : (emul p q (x0 - ((p + q) * ((p * x0 - q * y0) / n) + q * ((p * y0 + q * x0 + q * y0) / n)),
        y0 - (p * ((p * y0 + q * x0 + q * y0) / n) - q * ((p * x0 - q * y0) / n)))).1 = (p * x0 - q * y0) % n := by
      rw [Int.emod_def]; simp only [emul]; rw [hn]; ring
    have e2 : (emul p q (x0 - ((p + q) * ((p * x0 - q * y0) / n) + q * ((p * y0 + q * x0 + q * y0) / n)),
        y0 - (p * ((p * y0 + q * x0 + q * y0) / n) - q * ((p * x0 - q * y0) / n)))).2 =
        (p * y0 + q * x0 + q * y0) % n := by
      rw [Int.emod_def]; simp only [emul]; rw [hn]; ring
    refine ⟨⟨(x0 - ((p + q) * ((p * x0 - q * y0) / n) + q * ((p * y0 + q * x0 + q * y0) / n)),
        y0 - (p * ((p * y0 + q * x0 + q * y0) / n) - q * ((p * x0 - q * y0) / n))), ?_⟩, ?_⟩
    · rw [e1, e2]
      exact ⟨Int.emod_nonneg _ hn0, Int.emod_lt_of_pos _ hnpos, Int.emod_nonneg _ hn0, Int.emod_lt_of_pos _ hnpos⟩
    · apply Subtype.ext
      simp only
      rw [e1, e2]
      ext <;> simp [mulZ]

end DictoHeptahedraProof
