module

public import Mathlib
public import DictoHeptahedra.Fill
public import DictoHeptahedra.AllSkins

@[expose] public section

/-!
# Every convex solid with triangular faces is a closed fan and fills space (Theorems 7 and 8 of #126)

A convex solid round the centre `0` is given by its corners `c v` and its triangles `L t` (three corner labels each):
every triangle lies in a plane `f = 1` with every other corner strictly on the side of the centre (`sup`), and every side
of a triangle is a side of another triangle (`adj`). `StrictSolid.closedFan`: the cones over the triangles then form a
closed fan, for every placement of the corners along their rays. The partner across a wall has its third corner strictly
on the other side, because that corner lies below the plane of the triangle and the triangle's third corner lies below the
plane of the partner; two triangles that are not partners share at most one corner (a third triangle on a side would have
its corner below both planes, and the partner's corner below its plane, which is impossible), so the difference of their
two plane forms separates their cones. `StrictSolid.fills`: the build fills space, the plane forms being a convex
lifting (`cover_of_heights`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function

/-- A convex solid with triangular faces, the centre `0` inside (every plane with three corners only): corners `c`, triangles `L` with three different
corners, no two triangles with the same corners; every triangle in a plane `f = 1` with every other corner strictly on the
side of the centre; every side of a triangle (opposite its corner `k`) on another triangle that does not have corner `k`. -/
structure StrictSolid {N nV : ℕ} (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) : Prop where
  inj : ∀ t, Injective (L t)
  ne : ∀ t t', (∀ i, ∃ j, L t' j = L t i) → t = t'
  sup : ∀ t, ∃ f : Pt3 →ₗ[ℝ] ℝ, (∀ i, f (c (L t i)) = 1) ∧ ∀ v, (∀ i, L t i ≠ v) → f (c v) < 1
  adj : ∀ t (k : Fin 3), ∃ t', (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k

/-- The steps of the build of a solid: corner `v` placed at `r v` times `c v`. -/
def solidSteps {N nV : ℕ} (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) (r : Fin nV → ℝ) (t : Fin N) (i : Fin 3) :
    Pt3 := r (L t i) • c (L t i)

lemma lin_cmap (g : Pt3 →ₗ[ℝ] ℝ) (st : Fin 3 → Pt3) (μ : Pt3) :
    g (cmap st μ) = μ 0 * g (st 0) + μ 1 * g (st 1) + μ 2 * g (st 2) := by
  rw [cmap_eq_sum, map_sum]; simp [map_smul, Fin.sum_univ_three]

private lemma core_contra {m1 m2 mk n1 n2 nk y y' : ℝ} (hy : y < 1) (hy' : y' < 1)
    (wt : m1 + m2 + mk < 1) (wp : m1 + m2 + mk * y = 1) (wt' : m1 + m2 + mk * y' < 1)
    (ut : n1 + n2 + nk < 1) (ut' : n1 + n2 + nk * y' = 1) (up : n1 + n2 + nk * y < 1) : False := by
  have hmk : mk < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.mp h) (sub_nonneg.2 hy.le)
    nlinarith
  have hnk : nk < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.mp h) (sub_nonneg.2 hy'.le)
    nlinarith
  have h1 : 0 < mk * (y - y') := by nlinarith
  have h2 : 0 < nk * (y' - y) := by nlinarith
  rcases le_total y y' with h | h
  · have := mul_nonneg_of_nonpos_of_nonpos hnk.le (sub_nonpos.2 h)
    have := mul_nonneg_of_nonpos_of_nonpos hmk.le (sub_nonpos.2 h)
    nlinarith
  · have := mul_nonneg_of_nonpos_of_nonpos hmk.le (sub_nonpos.2 h)
    have := mul_nonneg_of_nonpos_of_nonpos hnk.le (sub_nonpos.2 h)
    nlinarith

private lemma perm_of_two : ∀ j0 j1 : Fin 3, j0 ≠ j1 → ∃ τ : Equiv.Perm (Fin 3), τ 0 = j0 ∧ τ 1 = j1 := by decide

private lemma swap_facts : ∀ k : Fin 3, Equiv.swap 2 k 0 ≠ k ∧ Equiv.swap 2 k 1 ≠ k ∧ Equiv.swap 2 k 2 = k ∧
    ∀ i, i ≠ k → i = Equiv.swap 2 k 0 ∨ i = Equiv.swap 2 k 1 := by decide

private lemma third_idx : ∀ i i' : Fin 3, i ≠ i' → ∃ k, k ≠ i ∧ k ≠ i' ∧ ∀ m, m ≠ k → m = i ∨ m = i' := by decide

section

variable {N nV : ℕ} {c : Fin nV → Pt3} {L : Fin N → Fin 3 → Fin nV}

/-- The three corners of a triangle of a convex solid are independent. -/
lemma StrictSolid.indC (hS : StrictSolid c L) (t : Fin N) : Indep fun i => c (L t i) := by
  intro x hx
  have key : ∀ k, x k = 0 := by
    intro k
    obtain ⟨f, hf1, -⟩ := hS.sup t
    obtain ⟨t', hsh, hno⟩ := hS.adj t k
    obtain ⟨f', hf1', hf2'⟩ := hS.sup t'
    have e1 : ∀ i, i ≠ k → f' (c (L t i)) = 1 := fun i hi => by
      obtain ⟨j, hj⟩ := hsh i hi
      rw [← hj]; exact hf1' j
    have e2 : f' (c (L t k)) < 1 := hf2' _ hno
    have h0 := lin_cmap f (fun i => c (L t i)) x
    have h0' := lin_cmap f' (fun i => c (L t i)) x
    rw [hx, map_zero] at h0 h0'
    simp only [hf1] at h0
    rcases fin3_cases k with rfl | rfl | rfl
    · rw [e1 1 (by decide), e1 2 (by decide)] at h0'
      have h3 : x 0 * (f' (c (L t 0)) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · linarith
    · rw [e1 0 (by decide), e1 2 (by decide)] at h0'
      have h3 : x 1 * (f' (c (L t 1)) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · linarith
    · rw [e1 0 (by decide), e1 1 (by decide)] at h0'
      have h3 : x 2 * (f' (c (L t 2)) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · linarith
  funext i
  exact key i

/-- Two triangles of a convex solid that share two corners: the second is the first, or the triangle `p` across that side. -/
private lemma two_shared (hS : StrictSolid c L) {t t' p : Fin N} {k : Fin 3}
    (hp : ∀ i, i ≠ k → ∃ j, L p j = L t i) (hpk : ∀ j, L p j ≠ L t k)
    (hsh : ∀ i, i ≠ k → ∃ j, L t' j = L t i) (hne : t ≠ t') (hpt : p ≠ t') : False := by
  by_cases hk : ∃ j, L t' j = L t k
  · exact hne (hS.ne t t' fun i => by
      by_cases hi : i = k
      · rw [hi]; exact hk
      · exact hsh i hi)
  have hk' : ∀ j, L t' j ≠ L t k := fun j hj => hk ⟨j, hj⟩
  obtain ⟨f, hf1, hf2⟩ := hS.sup t
  obtain ⟨fp, hp1, hp2⟩ := hS.sup p
  obtain ⟨f', hf1', hf2'⟩ := hS.sup t'
  -- a corner of `p` that is not a corner of `t'`, and a corner of `t'` that is not a corner of `p`
  have hw : ∃ jw, ∀ j, L t' j ≠ L p jw := by
    by_contra h
    push_neg at h
    exact hpt (hS.ne p t' fun i => h i)
  have hu : ∃ ju, ∀ j, L p j ≠ L t' ju := by
    by_contra h
    push_neg at h
    exact hpt (hS.ne t' p fun i => h i).symm
  obtain ⟨jw, hjw⟩ := hw
  obtain ⟨ju, hju⟩ := hu
  -- neither is a corner of `t`
  have hwt : ∀ i, L t i ≠ L p jw := fun i hi => by
    by_cases hik : i = k
    · exact hpk jw (by rw [← hi, hik])
    · obtain ⟨j, hj⟩ := hsh i hik
      exact hjw j (by rw [hj, hi])
  have hut : ∀ i, L t i ≠ L t' ju := fun i hi => by
    by_cases hik : i = k
    · exact hk' ju (by rw [← hi, hik])
    · obtain ⟨j, hj⟩ := hp i hik
      exact hju j (by rw [hj, hi])
  obtain ⟨μ, hμ⟩ := (hS.indC t).surj (c (L p jw))
  obtain ⟨ν, hν⟩ := (hS.indC t).surj (c (L t' ju))
  have ep : ∀ i, i ≠ k → fp (c (L t i)) = 1 := fun i hi => by
    obtain ⟨j, hj⟩ := hp i hi
    rw [← hj]; exact hp1 j
  have et : ∀ i, i ≠ k → f' (c (L t i)) = 1 := fun i hi => by
    obtain ⟨j, hj⟩ := hsh i hi
    rw [← hj]; exact hf1' j
  have yp : fp (c (L t k)) < 1 := hp2 _ hpk
  have yt : f' (c (L t k)) < 1 := hf2' _ hk'
  have a1 := lin_cmap f (fun i => c (L t i)) μ
  have a2 := lin_cmap fp (fun i => c (L t i)) μ
  have a3 := lin_cmap f' (fun i => c (L t i)) μ
  have b1 := lin_cmap f (fun i => c (L t i)) ν
  have b2 := lin_cmap fp (fun i => c (L t i)) ν
  have b3 := lin_cmap f' (fun i => c (L t i)) ν
  rw [hμ] at a1 a2 a3
  rw [hν] at b1 b2 b3
  simp only [hf1] at a1 b1
  have c1 : f (c (L p jw)) < 1 := hf2 _ hwt
  have c2 : fp (c (L p jw)) = 1 := hp1 jw
  have c3 : f' (c (L p jw)) < 1 := hf2' _ hjw
  have d1 : f (c (L t' ju)) < 1 := hf2 _ hut
  have d2 : fp (c (L t' ju)) < 1 := hp2 _ hju
  have d3 : f' (c (L t' ju)) = 1 := hf1' ju
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [ep 1 (by decide), ep 2 (by decide)] at a2 b2
    rw [et 1 (by decide), et 2 (by decide)] at a3 b3
    exact core_contra (m1 := μ 1) (m2 := μ 2) (mk := μ 0) (n1 := ν 1) (n2 := ν 2) (nk := ν 0) yp yt
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ep 0 (by decide), ep 2 (by decide)] at a2 b2
    rw [et 0 (by decide), et 2 (by decide)] at a3 b3
    exact core_contra (m1 := μ 0) (m2 := μ 2) (mk := μ 1) (n1 := ν 0) (n2 := ν 2) (nk := ν 1) yp yt
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ep 0 (by decide), ep 1 (by decide)] at a2 b2
    rw [et 0 (by decide), et 1 (by decide)] at a3 b3
    exact core_contra (m1 := μ 0) (m2 := μ 1) (mk := μ 2) (n1 := ν 0) (n2 := ν 1) (nk := ν 2) yp yt
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Every convex solid with triangular faces is a closed fan**, for every positive placement `r` of its corners along
their rays; with the plane forms `f` of its triangles and the partner of each triangle across each side. -/
theorem StrictSolid.closedFan_aux (hS : StrictSolid c L) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ (partner : Fin N → Fin 3 → Fin N) (σ σ' : Fin N → Fin 3 → Equiv.Perm (Fin 3)) (f : Fin N → Pt3 →ₗ[ℝ] ℝ),
      ClosedFan (solidSteps c L r) partner σ σ' ∧ Labels partner σ σ' L ∧ (∀ t i, f t (c (L t i)) = 1) ∧
      (∀ t v, (∀ i, L t i ≠ v) → f t (c v) < 1) ∧ (∀ t k i, i ≠ k → ∃ j, L (partner t k) j = L t i) ∧
      ∀ t k j, L (partner t k) j ≠ L t k := by
  have hsup := hS.sup
  choose f hf1 hf2 using hsup
  have hex : ∀ t k, ∃ (t' : Fin N) (τ' : Equiv.Perm (Fin 3)), L t' (τ' 0) = L t (Equiv.swap 2 k 0) ∧
      L t' (τ' 1) = L t (Equiv.swap 2 k 1) ∧ (∀ i, L t i ≠ L t' (τ' 2)) ∧ (∀ j, L t' j ≠ L t k) := by
    intro t k
    obtain ⟨s0, s1, s2, s3⟩ := swap_facts k
    obtain ⟨t', hsh, hno⟩ := hS.adj t k
    obtain ⟨j0, hj0⟩ := hsh _ s0
    obtain ⟨j1, hj1⟩ := hsh _ s1
    have hj : j0 ≠ j1 := fun h => by
      have := hS.inj t (hj0.symm.trans ((congrArg (L t') h).trans hj1))
      exact absurd ((Equiv.swap 2 k).injective this) (by decide)
    obtain ⟨τ', h0, h1⟩ := perm_of_two j0 j1 hj
    refine ⟨t', τ', by rw [h0]; exact hj0, by rw [h1]; exact hj1, fun i hi => ?_, hno⟩
    by_cases hik : i = k
    · exact hno (τ' 2) (by rw [← hi, hik])
    · rcases s3 i hik with h | h
      · have := hS.inj t' ((hi.symm.trans (congrArg (L t) h)).trans (by rw [h0]; exact hj0.symm) :
          L t' (τ' 2) = L t' (τ' 0))
        exact absurd (τ'.injective this) (by decide)
      · have := hS.inj t' ((hi.symm.trans (congrArg (L t) h)).trans (by rw [h1]; exact hj1.symm) :
          L t' (τ' 2) = L t' (τ' 1))
        exact absurd (τ'.injective this) (by decide)
  choose partner σ' h0 h1 h2 hno using hex
  have hcont : ∀ t k i, i ≠ k → ∃ j, L (partner t k) j = L t i := fun t k i hi => by
    rcases (swap_facts k).2.2.2 i hi with h | h
    · exact ⟨σ' t k 0, by rw [h]; exact h0 t k⟩
    · exact ⟨σ' t k 1, by rw [h]; exact h1 t k⟩
  have fle : ∀ t v, f t (c v) ≤ 1 := fun t v => by
    by_cases h : ∃ i, L t i = v
    · obtain ⟨i, rfl⟩ := h; exact (hf1 t i).le
    · exact (hf2 t v fun i hi => h ⟨i, hi⟩).le
  have hind : ∀ t, Indep (solidSteps c L r t) := fun t x hx => by
    have e : cmap (solidSteps c L r t) x = cmap (fun i => c (L t i)) (fun i => x i * r (L t i)) := by
      simp only [cmap_eq_sum, solidSteps, smul_smul]
    rw [e] at hx
    have h := hS.indC t _ hx
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with h | h
    · exact h
    · exact absurd h (hr _).ne'
  have hL : Labels partner (fun _ k => Equiv.swap 2 k) σ' L := by
    refine ⟨hS.inj, fun t k i hi => ?_, fun t k j => (h2 t k j).symm, fun t t' k hne hsh => ?_⟩
    · rcases fin3_cases i with rfl | rfl | rfl
      · exact h0 t k
      · exact h1 t k
      · exact absurd rfl hi
    · by_contra hpt
      exact two_shared hS (hcont t k) (hno t k) (fun m hm => let ⟨i, hi⟩ := hsh m hm; ⟨i, hi.symm⟩) hne hpt
  refine ⟨partner, fun _ k => Equiv.swap 2 k, σ', f, ⟨hind, fun t k => (swap_facts k).2.2.1, ?_, ?_, ?_, ?_⟩, hL, hf1,
    hf2, hcont, hno⟩
  · intro t k h
    exact h2 t k (σ' t k 2) (by rw [h])
  · intro t k k' h
    by_contra hkk
    obtain ⟨j, hj⟩ := hcont t k k' (fun e => hkk e.symm)
    exact hno t k' j (by rw [← h]; exact hj)
  · intro t k
    obtain ⟨μ, hμ⟩ := ((hS.indC t).perm (Equiv.swap 2 k)).surj (c (L (partner t k) (σ' t k 2)))
    have a1 := lin_cmap (f t) ((fun i => c (L t i)) ∘ Equiv.swap 2 k) μ
    have a2 := lin_cmap (f (partner t k)) ((fun i => c (L t i)) ∘ Equiv.swap 2 k) μ
    rw [hμ] at a1 a2
    simp only [Function.comp_apply, hf1] at a1 a2
    rw [← h0 t k, ← h1 t k, hf1, hf1, (swap_facts k).2.2.1] at a2
    have c1 : f t (c (L (partner t k) (σ' t k 2))) < 1 := hf2 t _ (h2 t k)
    have yp : f (partner t k) (c (L t k)) < 1 := hf2 _ _ (hno t k)
    have hμ2 : μ 2 < 0 := by
      by_contra h
      have := mul_nonneg (not_lt.mp h) (sub_nonneg.2 yp.le)
      nlinarith
    set rw := r (L (partner t k) (σ' t k 2)) with hrw
    have hrw0 : 0 < rw := hr _
    have r0 := hr (L t (Equiv.swap 2 k 0))
    have r1 := hr (L t (Equiv.swap 2 k 1))
    have r2 := hr (L t (Equiv.swap 2 k 2))
    refine ⟨rw * μ 0 / r (L t (Equiv.swap 2 k 0)), rw * μ 1 / r (L t (Equiv.swap 2 k 1)),
      -(rw * μ 2) / r (L t (Equiv.swap 2 k 2)), div_pos (by nlinarith) r2, ?_, ?_, ?_⟩
    · simp only [solidSteps]; rw [h0 t k]
    · simp only [solidSteps]; rw [h1 t k]
    · simp only [solidSteps]
      rw [← hrw, ← hμ, cmap_eq_sum, Fin.sum_univ_three]
      simp only [Function.comp_apply, smul_smul, smul_add]
      rw [div_mul_cancel₀ _ r0.ne', div_mul_cancel₀ _ r1.ne', div_mul_cancel₀ _ r2.ne']
      module
  · intro t t' hne hpart
    have hone : ∃ k0, ∀ i, i ≠ k0 → ∀ j, L t' j ≠ L t i := by
      by_contra h
      push_neg at h
      obtain ⟨i, -, j, hj⟩ := h 0
      obtain ⟨i', hi', j', hj'⟩ := h i
      obtain ⟨k, hk1, hk2, hk3⟩ := third_idx i i' (Ne.symm hi')
      refine two_shared hS (hcont t k) (hno t k) (fun m hm => ?_) hne (hpart k)
      rcases hk3 m hm with rfl | rfl
      · exact ⟨j, hj⟩
      · exact ⟨j', hj'⟩
    obtain ⟨k0, hk0⟩ := hone
    refine ⟨f t - f t', k0, fun i => ?_, fun i hi => ?_, fun j => ?_⟩
    · simp only [solidSteps, LinearMap.sub_apply, map_smul, smul_eq_mul, hf1]
      have := fle t' (L t i)
      nlinarith [hr (L t i)]
    · simp only [solidSteps, LinearMap.sub_apply, map_smul, smul_eq_mul, hf1]
      have := hf2 t' (L t i) (hk0 i hi)
      nlinarith [hr (L t i)]
    · simp only [solidSteps, LinearMap.sub_apply, map_smul, smul_eq_mul, hf1]
      have := fle t (L t' j)
      nlinarith [hr (L t' j)]

/-- **Every convex solid with triangular faces is a closed fan** (the cone-adjacency hypothesis of Theorems 7 and 8), for
every positive placement of its corners along their rays. -/
theorem StrictSolid.closedFan (hS : StrictSolid c L) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ partner σ σ', ClosedFan (solidSteps c L r) partner σ σ' :=
  let ⟨partner, σ, σ', _, hF, _⟩ := hS.closedFan_aux r hr
  ⟨partner, σ, σ', hF⟩

/-- **Theorem 8 for every convex solid with triangular faces**: the bond network of skin `d` is the dual graph of the
surface cut into `(d + 1)²` small triangles per face. -/
theorem StrictSolid.skin_GC (hS : StrictSolid c L) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) (d : ℕ) :
    Nonempty (bondGraph (solidSteps c L r) d ≃g gcGraph L (d + 1)) :=
  let ⟨_, _, _, _, hF, hL, _⟩ := hS.closedFan_aux r hr
  bond_iso_gc hF hL d

/-- **The build of every convex solid with triangular faces fills space**: every point lies in a piece or a window piece,
and two different members have disjoint interiors. -/
theorem StrictSolid.fills (hS : StrictSolid c L) (hN : 0 < N) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    FillsSpace (solidSteps c L r) := by
  obtain ⟨partner, σ, σ', f, hF, -, hf1, hf2, hcont, hno⟩ := hS.closedFan_aux r hr
  refine ⟨fill_cover _ (cover_of_heights hN _ hF.ind f fun t i => ⟨partner t i, fun j hj => ?_, ?_⟩),
    fun P Q hP hQ hPQ => fan_disjoint hF hP hQ hPQ⟩
  · obtain ⟨j', hj'⟩ := hcont t i j hj
    simp only [solidSteps, map_smul, hf1]
    rw [← hj', hf1]
  · simp only [solidSteps, map_smul, hf1, smul_eq_mul]
    have := hf2 (partner t i) _ (hno t i)
    nlinarith [hr (L t i)]

end

/-! ## Faces cut from a face centre -/

/-- **A convex solid cut from its centre `0`**: corners `c` (the corners of the solid, and a face centre for each face
that is cut from one, marked by `ctr`), triangles `L` with three different corners, no two with the same corners. Every
triangle lies in the plane `f = 1` of its face, with every corner on the side of the centre (`f ≤ 1`; the corners with
`f = 1` are the corners of that face). The form `h` is `0` on the corners of the triangle that are corners of the solid
and `-1` on its face centre, and negative on the other corners of the face: it vanishes on the plane through `0` and the
side of the face under the triangle, with the rest of the face on one side (`h = 0` for a triangular face left whole).
Every side of a triangle (opposite its corner `k`) lies on another triangle that does not have corner `k`. -/
structure ConvexSolid {N nV : ℕ} (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) (ctr : Fin nV → Bool) : Prop where
  inj : ∀ t, Injective (L t)
  ne : ∀ t t', (∀ i, ∃ j, L t' j = L t i) → t = t'
  sup : ∀ t, ∃ f h : Pt3 →ₗ[ℝ] ℝ, (∀ i, f (c (L t i)) = 1 ∧ h (c (L t i)) = if ctr (L t i) then -1 else 0) ∧
    ∀ v, (∀ i, L t i ≠ v) → f (c v) < 1 ∨ (f (c v) = 1 ∧ h (c v) < 0 ∧ ctr v = false)
  adj : ∀ t (k : Fin 3), ∃ t', (∀ i, i ≠ k → ∃ j, L t' j = L t i) ∧ ∀ j, L t' j ≠ L t k

private lemma exists_eps {N nV : ℕ} (c : Fin nV → Pt3) (f h : Fin N → Pt3 →ₗ[ℝ] ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ t v, f t (c v) < 1 → ε * (h t (c v) + 1) < 1 - f t (c v) := by
  classical
  let δ : Fin N × Fin nV → ℝ := fun p =>
    if f p.1 (c p.2) < 1 then (1 - f p.1 (c p.2)) / (2 * (|h p.1 (c p.2) + 1| + 1)) else 1
  have hδ : ∀ p, 0 < δ p := fun p => by
    by_cases hp : f p.1 (c p.2) < 1
    · simp only [δ, if_pos hp]
      exact div_pos (by linarith) (by positivity)
    · simp only [δ, if_neg hp]; exact one_pos
  let S : Finset ℝ := insert (1 / 2) (Finset.univ.image δ)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ x ∈ S, 0 < x := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact hδ p
  refine ⟨S.min' hS, hpos _ (S.min'_mem hS), ?_, fun t v hlt => ?_⟩
  · have := S.min'_le (1 / 2) (Finset.mem_insert_self _ _)
    linarith
  · have h1 : S.min' hS ≤ δ (t, v) :=
      S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ _)))
    have h2 : δ (t, v) = (1 - f t (c v)) / (2 * (|h t (c v) + 1| + 1)) := by simp only [δ, if_pos hlt]
    have hA : 0 ≤ |h t (c v) + 1| := abs_nonneg _
    have h3 : δ (t, v) * (2 * (|h t (c v) + 1| + 1)) = 1 - f t (c v) := by
      rw [h2]; exact div_mul_cancel₀ _ (by positivity)
    have h4 : S.min' hS * (h t (c v) + 1) ≤ S.min' hS * |h t (c v) + 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (hpos _ (S.min'_mem hS)).le
    have h5 : S.min' hS * |h t (c v) + 1| ≤ δ (t, v) * |h t (c v) + 1| := mul_le_mul_of_nonneg_right h1 hA
    have h6 := hδ (t, v)
    nlinarith

section

variable {N nV : ℕ} {c : Fin nV → Pt3} {L : Fin N → Fin 3 → Fin nV} {ctr : Fin nV → Bool}

/-- With the face centres moved out a little along their rays, every plane has three corners only. -/
lemma ConvexSolid.strict (hS : ConvexSolid c L ctr) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ StrictSolid (fun v => (if ctr v then (1 - ε)⁻¹ else 1 : ℝ) • c v) L := by
  have hsup := hS.sup
  choose f h hfh hout using hsup
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_eps c f h
  have h1ε : 0 < 1 - ε := by linarith
  refine ⟨ε, hε0, hε1, hS.inj, hS.ne, fun t => ⟨f t + ε • h t, fun i => ?_, fun v hv => ?_⟩, hS.adj⟩
  · simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, (hfh t i).1, (hfh t i).2]
    by_cases hc : ctr (L t i) = true
    · simp only [hc, if_true]
      rw [inv_mul_eq_div, div_eq_one_iff_eq h1ε.ne']; ring
    · simp only [hc]; simp
  · simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases hout t v hv with hlt | ⟨he, hneg, hc⟩
    · have := hε t v hlt
      by_cases hc : ctr v = true
      · simp only [hc, if_true]
        rw [inv_mul_lt_iff₀ h1ε]; nlinarith
      · simp only [hc]; simp only [Bool.false_eq_true, if_false, one_mul]; nlinarith
    · simp only [hc, Bool.false_eq_true, if_false, one_mul, he]
      nlinarith

private lemma steps_eq (c : Fin nV → Pt3) (L : Fin N → Fin 3 → Fin nV) (ctr : Fin nV → Bool) (r : Fin nV → ℝ) {ε : ℝ}
    (h1ε : 0 < 1 - ε) : solidSteps (fun v => (if ctr v then (1 - ε)⁻¹ else 1 : ℝ) • c v) L
      (fun v => r v * (if ctr v then 1 - ε else 1)) = solidSteps c L r := by
  funext t i
  simp only [solidSteps, smul_smul]
  by_cases hc : ctr (L t i) = true
  · simp only [hc, if_true]; rw [mul_assoc, mul_inv_cancel₀ h1ε.ne', mul_one]
  · simp only [hc]; simp

/-- **Theorem 8 for every convex solid cut from its centre**: for every positive placement of the corners, the bond
network of skin `d` is the dual graph of the surface cut into `(d + 1)²` small triangles per triangle. -/
theorem ConvexSolid.skin_GC (hS : ConvexSolid c L ctr) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) (d : ℕ) :
    Nonempty (bondGraph (solidSteps c L r) d ≃g gcGraph L (d + 1)) := by
  obtain ⟨ε, hε0, hε1, hS'⟩ := hS.strict
  have h1ε : 0 < 1 - ε := by linarith
  rw [← steps_eq c L ctr r h1ε]
  exact hS'.skin_GC _ (fun v => mul_pos (hr v) (by split_ifs <;> linarith)) d

/-- **Every convex solid cut from its centre is a closed fan** (the cone-adjacency hypothesis of Theorems 7 and 8), for
every positive placement of its corners along their rays. -/
theorem ConvexSolid.closedFan (hS : ConvexSolid c L ctr) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ partner σ σ', ClosedFan (solidSteps c L r) partner σ σ' := by
  obtain ⟨ε, hε0, hε1, hS'⟩ := hS.strict
  have h1ε : 0 < 1 - ε := by linarith
  have e : solidSteps (fun v => (if ctr v then (1 - ε)⁻¹ else 1 : ℝ) • c v) L
      (fun v => r v * (if ctr v then 1 - ε else 1)) = solidSteps c L r := by
    funext t i
    simp only [solidSteps, smul_smul]
    by_cases hc : ctr (L t i) = true
    · simp only [hc, if_true]; rw [mul_assoc, mul_inv_cancel₀ h1ε.ne', mul_one]
    · simp only [hc]; simp
  rw [← e]
  exact hS'.closedFan _ fun v => mul_pos (hr v) (by split_ifs <;> linarith)

/-- **The build of every convex solid cut from its centre fills space**: every point lies in a piece or a window piece,
and two different members have disjoint interiors. -/
theorem ConvexSolid.fills (hS : ConvexSolid c L ctr) (hN : 0 < N) (r : Fin nV → ℝ) (hr : ∀ v, 0 < r v) :
    FillsSpace (solidSteps c L r) := by
  obtain ⟨ε, hε0, hε1, hS'⟩ := hS.strict
  have h1ε : 0 < 1 - ε := by linarith
  have e : solidSteps (fun v => (if ctr v then (1 - ε)⁻¹ else 1 : ℝ) • c v) L
      (fun v => r v * (if ctr v then 1 - ε else 1)) = solidSteps c L r := by
    funext t i
    simp only [solidSteps, smul_smul]
    by_cases hc : ctr (L t i) = true
    · simp only [hc, if_true]; rw [mul_assoc, mul_inv_cancel₀ h1ε.ne', mul_one]
    · simp only [hc]; simp
  rw [← e]
  exact hS'.fills hN _ fun v => mul_pos (hr v) (by split_ifs <;> linarith)

end

/-! ## The regular tetrahedron: the hypothesis holds, and its build fills space -/

/-- The corners of a regular tetrahedron round the centre `0`. -/
def tetC : Fin 4 → Pt3 := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Its four faces: face `t` has the three corners other than corner `t`. -/
def tetL : Fin 4 → Fin 3 → Fin 4 := ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

/-- **The regular tetrahedron is a convex solid cut from its centre** (faces left whole). -/
theorem tet_convex : ConvexSolid tetC tetL fun _ => false := by
  refine ⟨by decide, by decide, fun t => ?_, by decide⟩
  refine ⟨-∑ i : Fin 3, tetC t i • (LinearMap.proj i : Pt3 →ₗ[ℝ] ℝ), 0, fun i => ⟨?_, by simp⟩,
    fun v hv => Or.inl ?_⟩
  · fin_cases t <;> fin_cases i <;> simp [tetC, tetL, Fin.sum_univ_three] <;> norm_num
  · fin_cases t <;> fin_cases v <;>
      first
      | exact absurd (by decide) (hv 0)
      | exact absurd (by decide) (hv 1)
      | exact absurd (by decide) (hv 2)
      | (simp [tetC, Fin.sum_univ_three]; norm_num)

end DictoHeptahedraProof
