module

public import Mathlib
public import DictoHeptahedra.ConvexFanDiag

@[expose] public section

/-!
# Convex solids cut from the centre, the faces cut either way (Theorems 7 and 8 of #126)

Theorem 7 of the paper is one statement, for a convex solid cut from its centre into tetrahedra over triangles; a face
that is not a triangle may be cut by diagonals or from a point inside it, and one solid may have faces of both kinds.
`CutSolid` is that hypothesis: the corners marked by `ctr` are the points inside faces, the others are corners of the
solid. With no marked corner it is `DiagSolid` (`DiagSolid.cut`).

`CutSolid.diag`: with the marked points moved out a little along their rays, the solid is a `DiagSolid`: every marked
point becomes a corner, every plane keeps the solid on one side, and two triangles in one plane afterwards were in one
plane before. The cones are the same, so `CutSolid.closedFan`, `CutSolid.fills` and `CutSolid.skin_GC` follow from
`ConvexFanDiag.lean`.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function

/-- **A convex solid cut from its centre `0`, each face that is not a triangle cut by diagonals or from a point inside
it**: corners `c`, the points inside faces marked by `ctr`; triangles `L` with three different corners, no two with the
same corners. Every unmarked corner is a corner of the solid (`ext`: a plane touches the solid there only); every marked
point is a corner of a triangle (`cen`), and no triangle has two (`one`). Triangle `t` has coordinate forms `w k` (`1`
on its corner `k`, `0` on its other two corners), and `w 0 + w 1 + w 2 = 1` is a plane with every corner on the side of
the centre (`sup`: the plane of its face); a marked point in that plane is a corner of the triangle (the whole face is
cut from that point), and the side of the triangle opposite a marked corner has every corner of the face on the side of
the marked point (it is a side of the face). Two triangles in one plane have no common interior point (`disj`, stated
for the cones over them). Every side of a triangle (opposite its corner `k`) lies on another triangle that does not have
corner `k` (`adj`). -/
structure CutSolid {N nV : ℕ} (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) (ctr : Fin nV → Bool) : Prop where
  inj : ∀ t, Injective (L t)
  ne : ∀ t t', (∀ i, ∃ j, L t' j = L t i) → t = t'
  ext : ∀ v, ctr v = false → ∃ g : Pt3 →ₗ[ℝ] ℝ, g (c v) = 1 ∧ ∀ u, u ≠ v → g (c u) < 1
  cen : ∀ v, ctr v = true → ∃ t i, L t i = v
  one : ∀ t i j, ctr (L t i) = true → ctr (L t j) = true → i = j
  sup : ∀ t, ∃ w : Fin 3 → Pt3 →ₗ[ℝ] ℝ, (∀ i k, w k (c (L t i)) = if i = k then 1 else 0) ∧
    ∀ v, (w 0 + w 1 + w 2) (c v) ≤ 1 ∧ ((w 0 + w 1 + w 2) (c v) = 1 →
      (ctr v = true → ∃ i, L t i = v) ∧ ∀ k, ctr (L t k) = true → 0 ≤ w k (c v))
  disj : ∀ t t' (f : Pt3 →ₗ[ℝ] ℝ), t ≠ t' → (∀ i, f (c (L t i)) = 1) → (∀ j, f (c (L t' j)) = 1) →
    ∀ μ ν : Pt3, (∀ i, 0 < μ i) → (∀ i, 0 < ν i) → cmap (fun i => c (L t i)) μ ≠ cmap (fun i => c (L t' i)) ν
  adj : ∀ t (k : Fin 3), ∃ t', (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k

/-- The factor by which a corner is moved along its ray: `(1 - ε)⁻¹` for a marked point, `1` otherwise. -/
noncomputable def cutS {nV : ℕ} (ctr : Fin nV → Bool) (ε : ℝ) (v : Fin nV) : ℝ := if ctr v then (1 - ε)⁻¹ else 1

/-- `1` for a marked point, `0` otherwise. -/
noncomputable def cutT {nV : ℕ} (ctr : Fin nV → Bool) (v : Fin nV) : ℝ := if ctr v then 1 else 0

private lemma exists_eps_fin {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ p, a p < 1 → ε * b p < 1 - a p := by
  classical
  let δ : ι → ℝ := fun p => if a p < 1 then (1 - a p) / (2 * (|b p| + 1)) else 1
  have hδ : ∀ p, 0 < δ p := fun p => by
    by_cases hp : a p < 1
    · simp only [δ, hp, ↓reduceIte]
      exact div_pos (by linarith) (by positivity)
    · simp only [δ, hp, ↓reduceIte]; exact one_pos
  let S : Finset ℝ := insert (1 / 2) (Finset.univ.image δ)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ x ∈ S, 0 < x := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact hδ p
  refine ⟨S.min' hS, hpos _ (S.min'_mem hS), ?_, fun p hlt => ?_⟩
  · have := S.min'_le (1 / 2) (Finset.mem_insert_self _ _)
    linarith
  · have h1 : S.min' hS ≤ δ p :=
      S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ _)))
    have h2 : δ p = (1 - a p) / (2 * (|b p| + 1)) := by simp only [δ, hlt, ↓reduceIte]
    have hA : 0 ≤ |b p| := abs_nonneg _
    have h3 : δ p * (2 * (|b p| + 1)) = 1 - a p := by
      rw [h2]; exact div_mul_cancel₀ _ (by positivity)
    have h4 : S.min' hS * b p ≤ S.min' hS * |b p| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (hpos _ (S.min'_mem hS)).le
    have h5 : S.min' hS * |b p| ≤ δ p * |b p| := mul_le_mul_of_nonneg_right h1 hA
    have h6 := hδ p
    nlinarith

section

variable {N nV : ℕ} {c : Fin nV → Pt3} {L : Fin N → Fin 3 → Fin nV} {ctr : Fin nV → Bool}

lemma cutS_true {ε : ℝ} {v : Fin nV} (h : ctr v = true) : cutS ctr ε v = (1 - ε)⁻¹ := by simp [cutS, h]

lemma cutS_false {ε : ℝ} {v : Fin nV} (h : ctr v = false) : cutS ctr ε v = 1 := by simp [cutS, h]

lemma cutT_true {v : Fin nV} (h : ctr v = true) : cutT ctr v = 1 := by simp [cutT, h]

lemma cutT_false {v : Fin nV} (h : ctr v = false) : cutT ctr v = 0 := by simp [cutT, h]

lemma cutS_pos {ε : ℝ} (h1ε : 0 < 1 - ε) (v : Fin nV) : 0 < cutS ctr ε v := by
  cases h : ctr v
  · rw [cutS_false h]; exact one_pos
  · rw [cutS_true h]; exact inv_pos.2 h1ε

lemma cutS_mul {ε : ℝ} (h1ε : 0 < 1 - ε) (v : Fin nV) : cutS ctr ε v * (1 - ε * cutT ctr v) = 1 := by
  cases h : ctr v
  · rw [cutS_false h, cutT_false h]; ring
  · rw [cutS_true h, cutT_true h, mul_one]; exact inv_mul_cancel₀ h1ε.ne'

/-- A solid with its faces cut by diagonals is a `CutSolid` with no marked point. -/
theorem DiagSolid.cut (hS : DiagSolid c L) : CutSolid c L fun _ => false :=
  ⟨hS.inj, hS.ne, fun v _ => hS.ext v, fun _ h => (Bool.false_ne_true h).elim,
    fun _ _ _ h => (Bool.false_ne_true h).elim,
    fun t => let ⟨w, hd, hle⟩ := hS.sup t
      ⟨w, hd, fun v => ⟨hle v, fun _ => ⟨fun h => (Bool.false_ne_true h).elim, fun _ h => (Bool.false_ne_true h).elim⟩⟩⟩,
    hS.disj, hS.adj⟩

/-- A solid given with its coordinate forms, every triangle of a plane beyond one side of each other triangle of that
plane, is a `CutSolid`. -/
theorem cutSolid_of_sides {w : Fin N → Fin 3 → Pt3 →ₗ[ℝ] ℝ} (hinj : ∀ t, Injective (L t))
    (hne : ∀ t t', (∀ i, ∃ j, L t' j = L t i) → t = t')
    (hext : ∀ v, ctr v = false → ∃ g : Pt3 →ₗ[ℝ] ℝ, g (c v) = 1 ∧ ∀ u, u ≠ v → g (c u) < 1)
    (hcen : ∀ v, ctr v = true → ∃ t i, L t i = v) (hone : ∀ t i j, ctr (L t i) = true → ctr (L t j) = true → i = j)
    (hd : ∀ t i k, w t k (c (L t i)) = if i = k then 1 else 0)
    (hsup : ∀ t v, (w t 0 + w t 1 + w t 2) (c v) ≤ 1 ∧ ((w t 0 + w t 1 + w t 2) (c v) = 1 →
      (ctr v = true → ∃ i, L t i = v) ∧ ∀ k, ctr (L t k) = true → 0 ≤ w t k (c v)))
    (hflat : ∀ t t', t' ≠ t → (∀ j, (w t 0 + w t 1 + w t 2) (c (L t' j)) = 1) → ∃ k, ∀ j, w t k (c (L t' j)) ≤ 0)
    (hadj : ∀ t (k : Fin 3), ∃ t', (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k) : CutSolid c L ctr :=
  ⟨hinj, hne, hext, hcen, hone, fun t => ⟨w t, hd t, hsup t⟩, disj_of_sides hd hflat, hadj⟩

/-- **With the marked points moved out a little along their rays, the solid has its faces cut by diagonals.** -/
theorem CutSolid.diag (hS : CutSolid c L ctr) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ DiagSolid (fun v => cutS ctr ε v • c v) L := by
  choose w hd hsup using hS.sup
  have hle : ∀ t v, dPl w t (c v) ≤ 1 := fun t v => (hsup t v).1
  have hapex : ∀ t v, dPl w t (c v) = 1 → ctr v = true → ∃ i, L t i = v := fun t v h => ((hsup t v).2 h).1
  have hedge : ∀ t v, dPl w t (c v) = 1 → ∀ k, ctr (L t k) = true → 0 ≤ w t k (c v) := fun t v h =>
    ((hsup t v).2 h).2
  have hext' : ∀ v, ∃ g : Pt3 →ₗ[ℝ] ℝ, ctr v = false → g (c v) = 1 ∧ ∀ u, u ≠ v → g (c u) < 1 := fun v => by
    by_cases h : ctr v = false
    · obtain ⟨g, hg⟩ := hS.ext v h
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hext'
  obtain ⟨Hf, hHf⟩ : ∃ Hf : Fin N → Fin nV → ℝ, ∀ t v, Hf t v = cutT ctr (L t 0) * w t 0 (c v) +
      cutT ctr (L t 1) * w t 1 (c v) + cutT ctr (L t 2) * w t 2 (c v) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_eps_fin
    (Sum.elim (fun p : Fin N × Fin nV => dPl w p.1 (c p.2)) (fun p : Fin nV × Fin nV => G p.1 (c p.2)))
    (Sum.elim (fun p : Fin N × Fin nV => 1 - Hf p.1 p.2) (fun _ : Fin nV × Fin nV => 1))
  have E1 : ∀ t v, dPl w t (c v) < 1 → ε * (1 - Hf t v) < 1 - dPl w t (c v) := fun t v h => hε (Sum.inl (t, v)) h
  have E2 : ∀ v u, G v (c u) < 1 → ε * 1 < 1 - G v (c u) := fun v u h => hε (Sum.inr (v, u)) h
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨c', hc'⟩ : ∃ c' : Fin nV → Pt3, ∀ v, c' v = cutS ctr ε v • c v := ⟨_, fun _ => rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Fin N → Fin 3 → Pt3 →ₗ[ℝ] ℝ, ∀ t k, w' t k = (1 - ε * cutT ctr (L t k)) • w t k :=
    ⟨_, fun _ _ => rfl⟩
  have hd' : ∀ t i k, w' t k (c' (L t i)) = if i = k then 1 else 0 := fun t i k => by
    rw [hw', hc', LinearMap.smul_apply, map_smul, hd, smul_eq_mul, smul_eq_mul]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, mul_one]
      rw [mul_comm]
      exact cutS_mul h1ε _
    · simp only [hik, ↓reduceIte, mul_zero]
  have hpl : ∀ t v, dPl w' t (c' v) = cutS ctr ε v * (dPl w t (c v) - ε * Hf t v) := fun t v => by
    rw [dPl_apply, dPl_apply, hw', hw', hw', hc', hHf]
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring
  have hHnn : ∀ t v, dPl w t (c v) = 1 → 0 ≤ Hf t v := fun t v h => by
    rw [hHf]
    have key : ∀ k, 0 ≤ cutT ctr (L t k) * w t k (c v) := fun k => by
      cases hk : ctr (L t k)
      · rw [cutT_false hk, zero_mul]
      · rw [cutT_true hk, one_mul]; exact hedge t v h k hk
    linarith [key 0, key 1, key 2]
  have P1 : ∀ t v, dPl w t (c v) < 1 → dPl w' t (c' v) < 1 := fun t v h => by
    rw [hpl]
    have e := E1 t v h
    cases hc : ctr v
    · rw [cutS_false hc, one_mul]; linarith
    · rw [cutS_true hc, inv_mul_lt_iff₀ h1ε]; linarith
  have sup' : ∀ t v, dPl w' t (c' v) ≤ 1 := fun t v => by
    by_cases hv : ∃ i, L t i = v
    · obtain ⟨i, rfl⟩ := hv
      exact (dual_pl hd' t i).le
    · rcases (hle t v).lt_or_eq with h | h
      · exact (P1 t v h).le
      · have hc : ctr v = false := by
          cases hcv : ctr v
          · rfl
          · exact absurd (hapex t v h hcv) hv
        rw [hpl, cutS_false hc, one_mul, h]
        have := mul_nonneg hε0.le (hHnn t v h)
        linarith
  refine ⟨ε, hε0, hε1, ?_⟩
  rw [show (fun v => cutS ctr ε v • c v) = c' from funext fun v => (hc' v).symm]
  refine ⟨hS.inj, hS.ne, fun v => ?_, fun t => ⟨w' t, hd' t, sup' t⟩,
    fun t t' F hne h1 h2 μ ν hμ hν heq => ?_, hS.adj⟩
  · cases hc : ctr v
    · obtain ⟨g1, g2⟩ := hG v hc
      refine ⟨G v, ?_, fun u hu => ?_⟩
      · rw [hc', cutS_false hc, one_smul]; exact g1
      · rw [hc', map_smul, smul_eq_mul]
        have a := g2 u hu
        cases hu' : ctr u
        · rw [cutS_false hu', one_mul]; exact a
        · rw [cutS_true hu', inv_mul_lt_iff₀ h1ε]
          have := E2 v u a
          linarith
    · obtain ⟨t, i, rfl⟩ := hS.cen v hc
      refine ⟨(1 - ε) • dPl w t, ?_, fun u hu => ?_⟩
      · rw [hc', LinearMap.smul_apply, map_smul, dual_pl hd t i, cutS_true hc, smul_eq_mul, smul_eq_mul, mul_one]
        exact mul_inv_cancel₀ h1ε.ne'
      · rw [hc', LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
        cases hu' : ctr u
        · rw [cutS_false hu', one_mul]
          nlinarith [mul_nonneg h1ε.le (sub_nonneg.2 (hle t u))]
        · rw [cutS_true hu', ← mul_assoc, mul_inv_cancel₀ h1ε.ne', one_mul]
          rcases (hle t u).lt_or_eq with h | h
          · exact h
          · obtain ⟨j, hj⟩ := hapex t u h hu'
            have hij := hS.one t i j hc (by rw [hj]; exact hu')
            exact absurd (by rw [hij]; exact hj.symm) hu
  · have hF : ∀ x, F x = dPl w' t x := fun x => by
      rw [dual_ev hd' t F x, h1, h1, h1, dPl_apply]; ring
    have hcop : ∀ j, dPl w t (c (L t' j)) = 1 := fun j => by
      by_contra hne1
      have := P1 t _ (lt_of_le_of_ne (hle t _) hne1)
      have h2j := h2 j
      rw [hF] at h2j
      linarith
    have e : ∀ (s : Fin N) (x : Pt3), cmap (fun i => c (L s i)) (fun i => x i * cutS ctr ε (L s i)) =
        cmap (fun i => c' (L s i)) x := fun s x => by
      simp only [cmap_eq_sum, hc', smul_smul]
    refine hS.disj t t' (dPl w t) hne (dual_pl hd t) hcop (fun i => μ i * cutS ctr ε (L t i))
      (fun i => ν i * cutS ctr ε (L t' i)) (fun i => mul_pos (hμ i) (cutS_pos h1ε _))
      (fun i => mul_pos (hν i) (cutS_pos h1ε _)) ?_
    rw [e, e]; exact heq

private lemma cut_steps (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) (ctr : Fin nV → Bool) (r : Fin nV → ℝ) {ε : ℝ}
    (h1ε : 0 < 1 - ε) :
    solidSteps (fun v => cutS ctr ε v • c v) L (fun v => r v / cutS ctr ε v) = solidSteps c L r := by
  funext t i
  simp only [solidSteps, smul_smul]
  rw [div_mul_cancel₀ _ (cutS_pos h1ε _).ne']

/-- **Every convex solid cut from its centre, its faces cut either way, is a closed fan** (the cone-adjacency hypothesis
of Theorems 7 and 8), for every positive placement of its corners along their rays. -/
theorem CutSolid.closedFan (hS : CutSolid c L ctr) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ partner σ σ', ClosedFan (solidSteps c L r) partner σ σ' := by
  obtain ⟨ε, -, hε1, hD⟩ := hS.diag
  have h1ε : 0 < 1 - ε := by linarith
  rw [← cut_steps c L ctr r h1ε]
  exact hD.closedFan _ fun v => div_pos (hr v) (cutS_pos h1ε v)

/-- **Theorem 8 for every convex solid cut from its centre, its faces cut either way**: the bond network of skin `d` is
the dual graph of the surface cut into `(d + 1)²` small triangles per triangle. -/
theorem CutSolid.skin_GC (hS : CutSolid c L ctr) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) (d : ℕ) :
    Nonempty (bondGraph (solidSteps c L r) d ≃g gcGraph L (d + 1)) := by
  obtain ⟨ε, -, hε1, hD⟩ := hS.diag
  have h1ε : 0 < 1 - ε := by linarith
  rw [← cut_steps c L ctr r h1ε]
  exact hD.skin_GC _ (fun v => div_pos (hr v) (cutS_pos h1ε v)) d

/-- **The build of every convex solid cut from its centre, its faces cut either way, fills space**: every point lies in
a piece or a window piece, and two different members have disjoint interiors. -/
theorem CutSolid.fills (hS : CutSolid c L ctr) (hN : 0 < N) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    FillsSpace (solidSteps c L r) := by
  obtain ⟨ε, -, hε1, hD⟩ := hS.diag
  have h1ε : 0 < 1 - ε := by linarith
  rw [← cut_steps c L ctr r h1ε]
  exact hD.fills hN _ fun v => div_pos (hr v) (cutS_pos h1ε v)

end

end DictoHeptahedraProof
