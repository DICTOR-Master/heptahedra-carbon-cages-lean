module

public import Mathlib
public import DictoHeptahedra.Builds
public import DictoHeptahedra.OcBuilds

@[expose] public section

/-!
# The builds fill space (Theorems 7 and 8 of #126)

A build is given by `N` cones from the centre `0`; its members are the pieces (`Sum.inl n`) and window pieces
(`Sum.inr m`) of every cone, `n, m ≥ 0` (the members of all skins). Two facts make the build a filling of space:

* `fan_disjoint`: in a closed fan (in any real topological vector space) two different members have disjoint interiors.
  In one cone, two different cells or the two halves of one cell cannot share an open set; across a wall, a point of both
  cones has third coordinate `0` (the partner's third step is strictly on the other side), and across a separating form
  two coordinates vanish; pushing a little along that step leaves the common open set, a contradiction.
* `cover_of_heights`: in `ℝ³`, the cones cover space when every cone `t` carries a linear form `f t` such that across each
  wall the neighbour's form agrees on the two shared steps and is smaller on the third (a convex lifting of the fan). For a
  point `x`, take the cone whose form is largest at `x`; each cone coordinate of `x` is then `≥ 0`. Then the member at the
  floor of the coordinates contains `x` (`fill_cover`).

`htOk` checks such forms exactly in `ℤ[φ]`; they pass for the icosahedron, dodecahedron, octahedron and cube builds
(`ico_ht`, `dod_ht`, `oct_ht`, `cub_ht`), for every positive placement of the corners, so these builds fill space
(`ico_fills`, `dod_fills`, `oct_fills`, `cub_fills`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

open Function

section Push

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V]

/-- From a point of an open set one can step a little both ways along any vector and stay in it. -/
lemma exists_push {W : Set V} (hW : IsOpen W) {y : V} (hy : y ∈ W) (v : V) :
    ∃ ε : ℝ, 0 < ε ∧ y + ε • v ∈ W ∧ y + (-ε) • v ∈ W := by
  have hg : Continuous fun ε : ℝ => y + ε • v := continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen ((fun ε : ℝ => y + ε • v) ⁻¹' W) := hW.preimage hg
  have h0 : (0 : ℝ) ∈ (fun ε : ℝ => y + ε • v) ⁻¹' W := by simpa using hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨r / 2, by positivity, hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith

end Push

/-! ## One cone: two different members never share an open set -/

lemma tile_eq_of_open {X Y : Tile} {W : Set Pt3} (hW : IsOpen W) {y : Pt3} (hy : y ∈ W) (hX : W ⊆ solid X)
    (hY : W ⊆ solid Y) : X = Y := by
  have hc : ∀ k : Fin 3, ∃ ε : ℝ, 0 < ε ∧ (tileIdx X k : ℝ) ≤ y k - ε ∧ y k + ε ≤ tileIdx X k + 1 ∧
      (tileIdx Y k : ℝ) ≤ y k - ε ∧ y k + ε ≤ tileIdx Y k + 1 := by
    intro k
    obtain ⟨ε, hε, h1, h2⟩ := exists_push hW hy (Pi.single k 1)
    have a1 := (mem_cell_iff _ _).mp (solid_sub X (hX h1)) k
    have a2 := (mem_cell_iff _ _).mp (solid_sub X (hX h2)) k
    have b1 := (mem_cell_iff _ _).mp (solid_sub Y (hY h1)) k
    have b2 := (mem_cell_iff _ _).mp (solid_sub Y (hY h2)) k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at a1 a2 b1 b2
    exact ⟨ε, hε, by linarith [a2.1], by linarith [a1.2], by linarith [b2.1], by linarith [b1.2]⟩
  have hidx : tileIdx X = tileIdx Y := by
    funext k
    obtain ⟨ε, hε, h1, h2, h3, h4⟩ := hc k
    have u1 : (tileIdx X k : ℝ) < tileIdx Y k + 1 := by linarith
    have u2 : (tileIdx Y k : ℝ) < tileIdx X k + 1 := by linarith
    have v1 : tileIdx X k < tileIdx Y k + 1 := by exact_mod_cast u1
    have v2 : tileIdx Y k < tileIdx X k + 1 := by exact_mod_cast u2
    omega
  obtain ⟨ε, hε, h1, -⟩ := exists_push hW hy (Pi.single 0 1)
  have et : ∀ n : Z3, tsum n (y + ε • Pi.single 0 1) = tsum n y + ε := fun n => by
    simp only [tsum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide), Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    ring
  rcases X with n | n <;> rcases Y with m | m
  · exact congrArg Sum.inl hidx
  · exfalso
    have e : n = m := hidx
    subst e
    have p0 : tsum n (y + ε • Pi.single 0 1) ≤ 3 / 2 := (hX h1).2
    have w0 : 3 / 2 ≤ tsum n y := (hY hy).2
    rw [et] at p0
    linarith
  · exfalso
    have e : n = m := hidx
    subst e
    have p0 : tsum n (y + ε • Pi.single 0 1) ≤ 3 / 2 := (hY h1).2
    have w0 : 3 / 2 ≤ tsum n y := (hX hy).2
    rw [et] at p0
    linarith
  · exact congrArg Sum.inr hidx

/-! ## No overlap in a closed fan -/

section FanFill

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
  {s : Fin N → Fin 3 → V} {partner : Fin N → Fin 3 → Fin N} {σ σ' : Fin N → Fin 3 → Equiv.Perm (Fin 3)}

lemma cmap_add_single (st : Fin 3 → V) (μ : Pt3) (i : Fin 3) (ε : ℝ) :
    cmap st (μ + ε • Pi.single i 1) = cmap st μ + ε • st i := by
  rw [cmap_eq_sum, cmap_eq_sum]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [Fin.sum_univ_three, add_smul] <;> abel

/-- A point of a cone and of its partner across a wall has third coordinate `0` in the first cone. -/
lemma wall_zero (hF : ClosedFan s partner σ σ') (t : Fin N) (k : Fin 3) {μ ν : Pt3} (hμ : ∀ i, 0 ≤ μ i)
    (hν : ∀ j, 0 ≤ ν j) (h : cmap (s t) μ = cmap (s (partner t k)) ν) : μ k = 0 := by
  obtain ⟨α, β, γ, hγ, h0, h1, h2⟩ := hF.wall t k
  rw [← cmap_perm (s t) (σ t k) μ, ← cmap_perm (s (partner t k)) (σ' t k) ν] at h
  simp only [cmap, coordMap, Function.comp_apply, zero_add, h0, h1, h2] at h
  have hz : (μ (σ t k 0) - ν (σ' t k 0) - ν (σ' t k 2) * α) • (s t ∘ σ t k) 0 +
      (μ (σ t k 1) - ν (σ' t k 1) - ν (σ' t k 2) * β) • (s t ∘ σ t k) 1 +
      (μ (σ t k 2) + ν (σ' t k 2) * γ) • (s t ∘ σ t k) 2 = 0 := by
    rw [← sub_eq_zero.mpr h]
    simp only [Function.comp_apply]
    module
  obtain ⟨-, -, h3⟩ := ((hF.ind t).perm (σ t k)).hind _ _ _ hz
  have e := hF.opp t k
  have hm := hμ (σ t k 2)
  have hn := hν (σ' t k 2)
  rw [← e]
  nlinarith [mul_nonneg hn hγ.le]

lemma push_false [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {st : Fin 3 → V}
    {W : Set V} (hW : IsOpen W) {x : V} (hx : x ∈ W) (i : Fin 3)
    (hz : ∀ z ∈ W, ∀ μ : Pt3, cmap st μ = z → μ i = 0) (hcone : ∃ μ : Pt3, cmap st μ = x) : False := by
  obtain ⟨μ, rfl⟩ := hcone
  obtain ⟨ε, hε, h1, -⟩ := exists_push hW hx (st i)
  have e1 := hz _ h1 (μ + ε • Pi.single i 1) (cmap_add_single st μ i ε)
  have e0 := hz _ hx μ rfl
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at e1
  linarith

/-- **No overlap.** In a closed fan, two different members of the build (pieces and window pieces of any skins) have
disjoint interiors. -/
theorem fan_disjoint [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (hF : ClosedFan s partner σ σ') {P Q : Fin N × Tile} (hP : ∃ d, inSkin d P.2) (hQ : ∃ d, inSkin d Q.2)
    (hPQ : P ≠ Q) : Disjoint (interior (rSolid s P)) (interior (rSolid s Q)) := by
  rw [Set.disjoint_left]
  intro x hxP hxQ
  obtain ⟨t, X⟩ := P
  obtain ⟨t', Y⟩ := Q
  obtain ⟨d, hd⟩ := hP
  obtain ⟨d', hd'⟩ := hQ
  have hWo : IsOpen (interior (rSolid s (t, X)) ∩ interior (rSolid s (t', Y))) :=
    isOpen_interior.inter isOpen_interior
  have hxW : x ∈ interior (rSolid s (t, X)) ∩ interior (rSolid s (t', Y)) := ⟨hxP, hxQ⟩
  have hWA : interior (rSolid s (t, X)) ∩ interior (rSolid s (t', Y)) ⊆ cmap (s t) '' solid X :=
    fun z hz => interior_subset hz.1
  have hWB : interior (rSolid s (t, X)) ∩ interior (rSolid s (t', Y)) ⊆ cmap (s t') '' solid Y :=
    fun z hz => interior_subset hz.2
  have nX := inSkin_nonneg hd
  have nY := inSkin_nonneg hd'
  by_cases htt : t = t'
  · subst htt
    have hXY : X ≠ Y := fun h => hPQ (by rw [h])
    have hc : Continuous (cmap (s t)) := by
      have e : cmap (s t) = fun μ : Pt3 => ∑ i, μ i • s t i := funext (cmap_eq_sum (s t))
      rw [e]
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    obtain ⟨μ, -, hμx⟩ := hWA hxW
    refine hXY (tile_eq_of_open (hWo.preimage hc) (y := μ) (by rw [Set.mem_preimage, hμx]; exact hxW) ?_ ?_)
    · intro z hz
      obtain ⟨z', hz', he⟩ := hWA hz
      exact (hF.ind t).inj he ▸ hz'
    · intro z hz
      obtain ⟨z', hz', he⟩ := hWB hz
      exact (hF.ind t).inj he ▸ hz'
  · have key : ∃ i, ∀ z ∈ interior (rSolid s (t, X)) ∩ interior (rSolid s (t', Y)), ∀ μ : Pt3,
        cmap (s t) μ = z → μ i = 0 := by
      by_cases hk : ∃ k, partner t k = t'
      · obtain ⟨k, rfl⟩ := hk
        refine ⟨k, fun z hz μ hμ => ?_⟩
        obtain ⟨μ0, h0, e0⟩ := hWA hz
        obtain ⟨ν0, h1, e1⟩ := hWB hz
        have := wall_zero hF t k (solid_nonneg nX h0) (solid_nonneg nY h1) (e0.trans e1.symm)
        rwa [(hF.ind t).inj (e0.trans hμ.symm)] at this
      · simp only [not_exists] at hk
        obtain ⟨k, hk0⟩ := sep_zero (hF.sep t t' htt hk)
        obtain ⟨i, _, -, hik, -⟩ := fin3_two_other k
        refine ⟨i, fun z hz μ hμ => ?_⟩
        obtain ⟨μ0, h0, e0⟩ := hWA hz
        obtain ⟨ν0, h1, e1⟩ := hWB hz
        have := hk0 μ0 ν0 (solid_nonneg nX h0) (solid_nonneg nY h1) (e0.trans e1.symm) i hik
        rwa [(hF.ind t).inj (e0.trans hμ.symm)] at this
    obtain ⟨i, hi⟩ := key
    obtain ⟨μ, -, hμx⟩ := hWA hxW
    exact push_false hWo hxW i hi ⟨μ, hμx⟩

end FanFill

/-! ## Cover of `ℝ³` -/

section Cover

variable {N : ℕ}

/-- In `ℝ³`, independent steps span: every point has cone coordinates. -/
lemma Indep.surj {st : Fin 3 → Pt3} (h : Indep st) (x : Pt3) : ∃ μ : Pt3, cmap st μ = x := by
  let L : Pt3 →ₗ[ℝ] Pt3 :=
    { toFun := cmap st
      map_add' := fun a b => by
        simp only [cmap_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [cmap_eq_sum, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hinj : Function.Injective L := h.inj
  exact LinearMap.injective_iff_surjective.mp hinj x

/-- **The cones cover `ℝ³`** when each cone carries a linear form that, across each wall, agrees with the neighbour's on
the two shared steps and exceeds it on the third (a convex lifting). -/
theorem cover_of_heights (hN : 0 < N) (s : Fin N → Fin 3 → Pt3) (hi : ∀ t, Indep (s t))
    (f : Fin N → Pt3 →ₗ[ℝ] ℝ)
    (hc : ∀ t i, ∃ t', (∀ j, j ≠ i → f t (s t j) = f t' (s t j)) ∧ f t' (s t i) < f t (s t i)) (x : Pt3) :
    ∃ t, ∃ μ : Pt3, (∀ i, 0 ≤ μ i) ∧ cmap (s t) μ = x := by
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ (fun t => f t x)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  obtain ⟨μ, rfl⟩ := (hi t).surj x
  refine ⟨t, μ, fun i => ?_, rfl⟩
  obtain ⟨t', heq, hlt⟩ := hc t i
  have h1 : f t' (cmap (s t) μ) ≤ f t (cmap (s t) μ) := ht t' (Finset.mem_univ _)
  have e : ∀ g : Pt3 →ₗ[ℝ] ℝ, g (cmap (s t) μ) = μ 0 * g (s t 0) + μ 1 * g (s t 1) + μ 2 * g (s t 2) :=
    fun g => by rw [cmap_eq_sum, map_sum]; simp [map_smul, Fin.sum_univ_three]
  rw [e, e] at h1
  by_contra hneg
  rw [not_le] at hneg
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [heq 1 (by decide), heq 2 (by decide)] at h1
    have hm := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hlt)
    rw [mul_sub] at hm
    linarith
  · rw [heq 0 (by decide), heq 2 (by decide)] at h1
    have hm := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hlt)
    rw [mul_sub] at hm
    linarith
  · rw [heq 0 (by decide), heq 1 (by decide)] at h1
    have hm := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hlt)
    rw [mul_sub] at hm
    linarith

/-- If the cones cover `ℝ³`, so do the members of the build: a point with cone coordinates `μ ≥ 0` lies in the piece or
the window piece of the unit cell at `⌊μ⌋`. -/
theorem fill_cover (s : Fin N → Fin 3 → Pt3)
    (hcov : ∀ x, ∃ t, ∃ μ : Pt3, (∀ i, 0 ≤ μ i) ∧ cmap (s t) μ = x) (x : Pt3) :
    ∃ P : Fin N × Tile, (∃ d, inSkin d P.2) ∧ x ∈ rSolid s P := by
  obtain ⟨t, μ, hμ, rfl⟩ := hcov x
  have hfl : ∀ i, (0 : ℤ) ≤ ⌊μ i⌋ := fun i => Int.floor_nonneg.mpr (hμ i)
  have hn : nonneg (fun i => ⌊μ i⌋) := ⟨hfl 0, hfl 1, hfl 2⟩
  have hcell : μ ∈ cell (fun i => ⌊μ i⌋) :=
    (mem_cell_iff _ μ).mpr fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hsum : 0 ≤ isum (fun i => ⌊μ i⌋) := by
    show 0 ≤ ⌊μ 0⌋ + ⌊μ 1⌋ + ⌊μ 2⌋
    linarith [hfl 0, hfl 1, hfl 2]
  by_cases h : tsum (fun i => ⌊μ i⌋) μ ≤ 3 / 2
  · exact ⟨(t, Sum.inl fun i => ⌊μ i⌋), ⟨(isum fun i => ⌊μ i⌋).toNat, hn, by omega⟩, μ, ⟨hcell, h⟩, rfl⟩
  · exact ⟨(t, Sum.inr fun i => ⌊μ i⌋), ⟨(isum (fun i => ⌊μ i⌋) + 1).toNat, hn, by omega⟩, μ,
      ⟨hcell, by linarith⟩, rfl⟩

end Cover

/-! ## The four builds -/

/-- A build in `ℝ³` fills space: every point lies in a member (a piece or window piece of some skin), and two different
members have disjoint interiors. -/
def FillsSpace {N : ℕ} (s : Fin N → Fin 3 → Pt3) : Prop :=
  (∀ x : Pt3, ∃ P : Fin N × Tile, (∃ d, inSkin d P.2) ∧ x ∈ rSolid s P) ∧
    ∀ P Q : Fin N × Tile, (∃ d, inSkin d P.2) → (∃ d, inSkin d Q.2) → P ≠ Q →
      Disjoint (interior (rSolid s P)) (interior (rSolid s Q))

/-- The convex-lifting certificate: for each cone `t` and position `i`, the partner across the wall opposite `i` is a
cone, its form `ht` agrees with that of `t` on the two shared corner directions and is smaller on the third. -/
def htOk (B : BData) (N : ℕ) (ht : ℕ → ZV) : Bool :=
  (List.range N).all fun t => (List.range 3).all fun i => decide (B.partN t i < N) &&
    (List.range 3).all fun j =>
      if i = j then
        zpPos (zpSub (zvDot (ht t) (B.dir (B.triN t j))) (zvDot (ht (B.partN t i)) (B.dir (B.triN t j))))
      else decide (zvDot (ht t) (B.dir (B.triN t j)) = zvDot (ht (B.partN t i)) (B.dir (B.triN t j)))

theorem cover_of_htOk (B : BData) (N : ℕ) (hN : 0 < N) (hc : checkBuild B N = true) (ht : ℕ → ZV)
    (hh : htOk B N ht = true) (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) (x : Pt3) :
    ∃ t, ∃ μ : Pt3, (∀ i, 0 ≤ μ i) ∧ cmap (bSteps B N lam t) μ = x := by
  have hF := closedFan_of_check B N hc lam hlam
  refine cover_of_heights hN (bSteps B N lam) hF.ind (fun t => fLin (ht t)) (fun t i => ?_) x
  simp only [htOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨hlt, hj⟩ := hh t t.2 i i.2
  refine ⟨⟨B.partN t i, hlt⟩, fun j hji => ?_, ?_⟩
  · have h := hj j j.2
    split_ifs at h with hij
    · exact absurd (Fin.ext hij.symm) hji
    · try simp only [decide_eq_true_eq] at h
      simp only [bSteps, map_smul, fLin_evV, smul_eq_mul]
      rw [h]
  · have h := hj i i.2
    split_ifs at h with hij
    · have hp := ev_pos h
      rw [ev_sub] at hp
      simp only [bSteps, map_smul, fLin_evV, smul_eq_mul]
      have hl' : 0 < 2 / 3 * lam (B.triN t i) := mul_pos (by norm_num) (hlam (B.triN t i))
      nlinarith [mul_pos hl' hp]
    · exact absurd rfl hij

theorem fills_of_htOk (B : BData) (N : ℕ) (hN : 0 < N) (hc : checkBuild B N = true) (ht : ℕ → ZV)
    (hh : htOk B N ht = true) (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) : FillsSpace (bSteps B N lam) :=
  ⟨fill_cover _ (cover_of_htOk B N hN hc ht hh lam hlam),
    fun _ _ hP hQ hPQ => fan_disjoint (closedFan_of_check B N hc lam hlam) hP hQ hPQ⟩

/-- The forms of the icosahedron and octahedron builds: the sum of the three corner directions (the face normal). -/
def htSum (B : BData) (t : ℕ) : ZV :=
  zvAdd (zvAdd (B.dir (B.triN t 0)) (B.dir (B.triN t 1))) (B.dir (B.triN t 2))

/-- The forms of the dodecahedron build (the pentakis dodecahedron with its vertices at height `1` and its face-centre
directions at height `11/10`, scaled by `20`; generated by exact arithmetic in `ℚ(√5)` and checked by `dod_ht`). -/
def dodHt : List ZV :=
  [((19, -10), (-10, 11), (11, -1)), ((-10, 9), (9, 1), (21, -10)), ((-19, 10), (-10, 11), (11, -1)),
   ((10, -9), (9, 1), (21, -10)), ((0, 0), (-20, 20), (2, 0)), ((-10, 11), (11, -1), (19, -10)),
   ((9, 1), (21, -10), (-10, 9)), ((-10, 11), (11, -1), (-19, 10)), ((9, 1), (21, -10), (10, -9)),
   ((-20, 20), (2, 0), (0, 0)), ((21, -10), (-10, 9), (9, 1)), ((11, -1), (19, -10), (-10, 11)),
   ((11, -1), (-19, 10), (-10, 11)), ((21, -10), (10, -9), (9, 1)), ((2, 0), (0, 0), (-20, 20)),
   ((-10, 9), (9, 1), (-21, 10)), ((19, -10), (-10, 11), (-11, 1)), ((-19, 10), (-10, 11), (-11, 1)),
   ((10, -9), (9, 1), (-21, 10)), ((0, 0), (-20, 20), (-2, 0)), ((9, 1), (-21, 10), (-10, 9)),
   ((-10, 11), (-11, 1), (19, -10)), ((-10, 11), (-11, 1), (-19, 10)), ((9, 1), (-21, 10), (10, -9)),
   ((-20, 20), (-2, 0), (0, 0)), ((-21, 10), (-10, 9), (9, 1)), ((-11, 1), (19, -10), (-10, 11)),
   ((-11, 1), (-19, 10), (-10, 11)), ((-21, 10), (10, -9), (9, 1)), ((-2, 0), (0, 0), (-20, 20)),
   ((-10, 9), (-9, -1), (21, -10)), ((19, -10), (10, -11), (11, -1)), ((-19, 10), (10, -11), (11, -1)),
   ((10, -9), (-9, -1), (21, -10)), ((0, 0), (20, -20), (2, 0)), ((-9, -1), (21, -10), (-10, 9)),
   ((10, -11), (11, -1), (19, -10)), ((10, -11), (11, -1), (-19, 10)), ((-9, -1), (21, -10), (10, -9)),
   ((20, -20), (2, 0), (0, 0)), ((21, -10), (-10, 9), (-9, -1)), ((11, -1), (19, -10), (10, -11)),
   ((11, -1), (-19, 10), (10, -11)), ((21, -10), (10, -9), (-9, -1)), ((2, 0), (0, 0), (20, -20)),
   ((-10, 9), (-9, -1), (-21, 10)), ((19, -10), (10, -11), (-11, 1)), ((-19, 10), (10, -11), (-11, 1)),
   ((10, -9), (-9, -1), (-21, 10)), ((0, 0), (20, -20), (-2, 0)), ((-9, -1), (-21, 10), (-10, 9)),
   ((10, -11), (-11, 1), (19, -10)), ((10, -11), (-11, 1), (-19, 10)), ((-9, -1), (-21, 10), (10, -9)),
   ((20, -20), (-2, 0), (0, 0)), ((-21, 10), (-10, 9), (-9, -1)), ((-11, 1), (19, -10), (10, -11)),
   ((-21, 10), (10, -9), (-9, -1)), ((-11, 1), (-19, 10), (10, -11)), ((-2, 0), (0, 0), (20, -20))]

/-- The forms of the cube build (the tetrakis hexahedron with the cube's vertices at height `1` and its face-centre
directions at height `9/10`, scaled by `10`; checked by `cub_ht`). -/
def cubHt : List ZV :=
  [((9, 0), (1, 0), (0, 0)), ((9, 0), (0, 0), (1, 0)), ((9, 0), (0, 0), (-1, 0)), ((9, 0), (-1, 0), (0, 0)),
   ((-9, 0), (1, 0), (0, 0)), ((-9, 0), (0, 0), (1, 0)), ((-9, 0), (0, 0), (-1, 0)), ((-9, 0), (-1, 0), (0, 0)),
   ((1, 0), (9, 0), (0, 0)), ((0, 0), (9, 0), (1, 0)), ((0, 0), (9, 0), (-1, 0)), ((-1, 0), (9, 0), (0, 0)),
   ((1, 0), (-9, 0), (0, 0)), ((0, 0), (-9, 0), (1, 0)), ((0, 0), (-9, 0), (-1, 0)), ((-1, 0), (-9, 0), (0, 0)),
   ((1, 0), (0, 0), (9, 0)), ((0, 0), (1, 0), (9, 0)), ((0, 0), (-1, 0), (9, 0)), ((-1, 0), (0, 0), (9, 0)),
   ((1, 0), (0, 0), (-9, 0)), ((0, 0), (1, 0), (-9, 0)), ((0, 0), (-1, 0), (-9, 0)), ((-1, 0), (0, 0), (-9, 0))]

theorem ico_ht : htOk icoData 20 (htSum icoData) = true := by decide +kernel

theorem dod_ht : htOk dodData 60 (fun t => dodHt.getD t zv0) = true := by decide +kernel

theorem oct_ht : htOk octData 8 (htSum octData) = true := by decide +kernel

theorem cub_ht : htOk cubData 24 (fun t => cubHt.getD t zv0) = true := by decide +kernel

/-- **The icosahedron build fills space**, for any positive placement of the corners. -/
theorem ico_fills (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) : FillsSpace (bSteps icoData 20 lam) :=
  fills_of_htOk icoData 20 (by norm_num) ico_check _ ico_ht lam hlam

/-- **The dodecahedron build fills space.** -/
theorem dod_fills (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) : FillsSpace (bSteps dodData 60 lam) :=
  fills_of_htOk dodData 60 (by norm_num) dod_check _ dod_ht lam hlam

/-- **The octahedron build fills space.** -/
theorem oct_fills (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) : FillsSpace (bSteps octData 8 lam) :=
  fills_of_htOk octData 8 (by norm_num) oct_check _ oct_ht lam hlam

/-- **The cube build fills space.** -/
theorem cub_fills (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) : FillsSpace (bSteps cubData 24 lam) :=
  fills_of_htOk cubData 24 (by norm_num) cub_check _ cub_ht lam hlam

end DictoHeptahedraProof
