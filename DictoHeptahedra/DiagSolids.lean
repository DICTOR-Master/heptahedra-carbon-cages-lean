module

public import Mathlib
public import DictoHeptahedra.ConvexFanDiag

@[expose] public section

/-!
# Two convex solids with faces cut by diagonals (Theorems 7 and 8 of #126)

`pyr_diag`: the square pyramid with its base cut by a diagonal. `cyc_diag`: the cube with its four side faces cut by
diagonals chosen cyclically (each diagonal starts at the bottom where the one before it ended at the top), for which the
fan of the twelve cones has no convex lifting. Both satisfy `DiagSolid`, so their builds fill space (`pyr_fills`,
`cyc_fills`) and their skins are the dual graphs of `DiagSolid.skin_GC`. The coordinate forms of each triangle are given
by their coefficients (`pyrT`, `cycT`); every clause is then a comparison of rational numbers, one lemma per triangle.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

/-- The corners of a square pyramid round the centre `0`: the base at height `-1`, the apex `(0, 0, 1)`. -/
def pyrC : Fin 5 → Pt3 := ![![1, 1, -1], ![-1, 1, -1], ![-1, -1, -1], ![1, -1, -1], ![0, 0, 1]]

/-- Its triangles: the base cut by the diagonal from corner `0` to corner `2`, and the four sides. -/
def pyrL : Fin 6 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 2, 3], ![0, 1, 4], ![1, 2, 4], ![2, 3, 4], ![3, 0, 4]]

/-- The coefficients of the coordinate forms of the triangles. -/
noncomputable def pyrT : Fin 6 → Fin 3 → Fin 3 → ℝ :=
  ![![![1 / 2, 0, -1 / 2], ![-1 / 2, 1 / 2, 0], ![0, -1 / 2, -1 / 2]],
    ![![0, 1 / 2, -1 / 2], ![-1 / 2, 0, -1 / 2], ![1 / 2, -1 / 2, 0]],
    ![![1 / 2, 1 / 2, 0], ![-1 / 2, 1 / 2, 0], ![0, 1, 1]],
    ![![-1 / 2, 1 / 2, 0], ![-1 / 2, -1 / 2, 0], ![-1, 0, 1]],
    ![![-1 / 2, -1 / 2, 0], ![1 / 2, -1 / 2, 0], ![0, -1, 1]],
    ![![1 / 2, -1 / 2, 0], ![1 / 2, 1 / 2, 0], ![1, 0, 1]]]

/-- The coordinate forms of the triangles. -/
noncomputable def pyrW (t : Fin 6) (k : Fin 3) : Pt3 →ₗ[ℝ] ℝ := ∑ i : Fin 3, pyrT t k i • LinearMap.proj i

lemma pyrW_apply (t : Fin 6) (k : Fin 3) (x : Pt3) :
    pyrW t k x = pyrT t k 0 * x 0 + pyrT t k 1 * x 1 + pyrT t k 2 * x 2 := by
  simp [pyrW, Fin.sum_univ_three]

private lemma pyr_dual0 (i k : Fin 3) : pyrW 0 k (pyrC (pyrL 0 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_conv0 (v : Fin 5) (hv : ∀ i, pyrL 0 i ≠ v) :
    (pyrW 0 0 + pyrW 0 1 + pyrW 0 2) (pyrC v) < 1 ∨ ((pyrW 0 0 + pyrW 0 1 + pyrW 0 2) (pyrC v) = 1 ∧
      ∃ k, pyrW 0 k (pyrC v) < 0 ∧ ∀ i, i ≠ k → 0 < pyrW 0 i (pyrC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 2)
  · right; refine ⟨by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL], 1, by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_flat0 (t' : Fin 6) (hne : t' ≠ 0)
    (hcop : ∀ j, (pyrW 0 0 + pyrW 0 1 + pyrW 0 2) (pyrC (pyrL t' j)) = 1) :
    ∃ k, ∀ j, pyrW 0 k (pyrC (pyrL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]⟩
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])

private lemma pyr_dual1 (i k : Fin 3) : pyrW 1 k (pyrC (pyrL 1 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_conv1 (v : Fin 5) (hv : ∀ i, pyrL 1 i ≠ v) :
    (pyrW 1 0 + pyrW 1 1 + pyrW 1 2) (pyrC v) < 1 ∨ ((pyrW 1 0 + pyrW 1 1 + pyrW 1 2) (pyrC v) = 1 ∧
      ∃ k, pyrW 1 k (pyrC v) < 0 ∧ ∀ i, i ≠ k → 0 < pyrW 1 i (pyrC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 0)
  · right; refine ⟨by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL], 2, by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_flat1 (t' : Fin 6) (hne : t' ≠ 1)
    (hcop : ∀ j, (pyrW 1 0 + pyrW 1 1 + pyrW 1 2) (pyrC (pyrL t' j)) = 1) :
    ∃ k, ∀ j, pyrW 1 k (pyrC (pyrL t' j)) ≤ 0 := by
  fin_cases t'
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])

private lemma pyr_dual2 (i k : Fin 3) : pyrW 2 k (pyrC (pyrL 2 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_conv2 (v : Fin 5) (hv : ∀ i, pyrL 2 i ≠ v) :
    (pyrW 2 0 + pyrW 2 1 + pyrW 2 2) (pyrC v) < 1 ∨ ((pyrW 2 0 + pyrW 2 1 + pyrW 2 2) (pyrC v) = 1 ∧
      ∃ k, pyrW 2 k (pyrC v) < 0 ∧ ∀ i, i ≠ k → 0 < pyrW 2 i (pyrC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · exact absurd (by decide) (hv 2)

private lemma pyr_flat2 (t' : Fin 6) (hne : t' ≠ 2)
    (hcop : ∀ j, (pyrW 2 0 + pyrW 2 1 + pyrW 2 2) (pyrC (pyrL t' j)) = 1) :
    ∃ k, ∀ j, pyrW 2 k (pyrC (pyrL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])

private lemma pyr_dual3 (i k : Fin 3) : pyrW 3 k (pyrC (pyrL 3 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_conv3 (v : Fin 5) (hv : ∀ i, pyrL 3 i ≠ v) :
    (pyrW 3 0 + pyrW 3 1 + pyrW 3 2) (pyrC v) < 1 ∨ ((pyrW 3 0 + pyrW 3 1 + pyrW 3 2) (pyrC v) = 1 ∧
      ∃ k, pyrW 3 k (pyrC v) < 0 ∧ ∀ i, i ≠ k → 0 < pyrW 3 i (pyrC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · exact absurd (by decide) (hv 2)

private lemma pyr_flat3 (t' : Fin 6) (hne : t' ≠ 3)
    (hcop : ∀ j, (pyrW 3 0 + pyrW 3 1 + pyrW 3 2) (pyrC (pyrL t' j)) = 1) :
    ∃ k, ∀ j, pyrW 3 k (pyrC (pyrL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])

private lemma pyr_dual4 (i k : Fin 3) : pyrW 4 k (pyrC (pyrL 4 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_conv4 (v : Fin 5) (hv : ∀ i, pyrL 4 i ≠ v) :
    (pyrW 4 0 + pyrW 4 1 + pyrW 4 2) (pyrC v) < 1 ∨ ((pyrW 4 0 + pyrW 4 1 + pyrW 4 2) (pyrC v) = 1 ∧
      ∃ k, pyrW 4 k (pyrC v) < 0 ∧ ∀ i, i ≠ k → 0 < pyrW 4 i (pyrC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 2)

private lemma pyr_flat4 (t' : Fin 6) (hne : t' ≠ 4)
    (hcop : ∀ j, (pyrW 4 0 + pyrW 4 1 + pyrW 4 2) (pyrC (pyrL t' j)) = 1) :
    ∃ k, ∀ j, pyrW 4 k (pyrC (pyrL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])

private lemma pyr_dual5 (i k : Fin 3) : pyrW 5 k (pyrC (pyrL 5 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_conv5 (v : Fin 5) (hv : ∀ i, pyrL 5 i ≠ v) :
    (pyrW 5 0 + pyrW 5 1 + pyrW 5 2) (pyrC v) < 1 ∨ ((pyrW 5 0 + pyrW 5 1 + pyrW 5 2) (pyrC v) = 1 ∧
      ∃ k, pyrW 5 k (pyrC v) < 0 ∧ ∀ i, i ≠ k → 0 < pyrW 5 i (pyrC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · left; norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 2)

private lemma pyr_flat5 (t' : Fin 6) (hne : t' ≠ 5)
    (hcop : ∀ j, (pyrW 5 0 + pyrW 5 1 + pyrW 5 2) (pyrC (pyrL t' j)) = 1) :
    ∃ k, ∀ j, pyrW 5 k (pyrC (pyrL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL])
  · exact absurd rfl hne

/-- **The square pyramid with its base cut by a diagonal is a convex solid with its faces cut by diagonals.** -/
theorem pyr_diag : DiagSolid pyrC pyrL := by
  refine ⟨by decide, by decide, fun t => ⟨pyrW t, ?_, ?_, ?_⟩, by decide⟩
  · fin_cases t
    exacts [pyr_dual0, pyr_dual1, pyr_dual2, pyr_dual3, pyr_dual4, pyr_dual5]
  · fin_cases t
    exacts [pyr_conv0, pyr_conv1, pyr_conv2, pyr_conv3, pyr_conv4, pyr_conv5]
  · fin_cases t
    exacts [pyr_flat0, pyr_flat1, pyr_flat2, pyr_flat3, pyr_flat4, pyr_flat5]


/-- The corners `(±1, ±1, ±1)` of the cube (corner `4a + 2b + c`, the digits `0` for `-1` and `1` for `1`). -/
def cycC : Fin 8 → Pt3 := ![![-1, -1, -1], ![-1, -1, 1], ![-1, 1, -1], ![-1, 1, 1], ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1]]

/-- Its twelve triangles: going round the four side faces, each is cut by the diagonal from the lower corner where it
begins to the upper corner where it ends (triangles `0` to `7`); the top and the bottom are cut by a diagonal. -/
def cycL : Fin 12 → Fin 3 → Fin 8 := ![![4, 6, 7], ![4, 7, 5], ![6, 2, 3], ![6, 3, 7], ![2, 0, 1], ![2, 1, 3], ![0, 4, 5], ![0, 5, 1], ![5, 7, 3], ![5, 3, 1], ![4, 6, 2], ![4, 2, 0]]

/-- The coefficients of the coordinate forms of the triangles. -/
noncomputable def cycT : Fin 12 → Fin 3 → Fin 3 → ℝ :=
  ![![![1 / 2, -1 / 2, 0], ![0, 1 / 2, -1 / 2], ![1 / 2, 0, 1 / 2]],
    ![![1 / 2, 0, -1 / 2], ![1 / 2, 1 / 2, 0], ![0, -1 / 2, 1 / 2]],
    ![![1 / 2, 1 / 2, 0], ![-1 / 2, 0, -1 / 2], ![0, 1 / 2, 1 / 2]],
    ![![0, 1 / 2, -1 / 2], ![-1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2]],
    ![![-1 / 2, 1 / 2, 0], ![0, -1 / 2, -1 / 2], ![-1 / 2, 0, 1 / 2]],
    ![![-1 / 2, 0, -1 / 2], ![-1 / 2, -1 / 2, 0], ![0, 1 / 2, 1 / 2]],
    ![![-1 / 2, -1 / 2, 0], ![1 / 2, 0, -1 / 2], ![0, -1 / 2, 1 / 2]],
    ![![0, -1 / 2, -1 / 2], ![1 / 2, -1 / 2, 0], ![-1 / 2, 0, 1 / 2]],
    ![![0, -1 / 2, 1 / 2], ![1 / 2, 1 / 2, 0], ![-1 / 2, 0, 1 / 2]],
    ![![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 0]],
    ![![0, -1 / 2, -1 / 2], ![1 / 2, 1 / 2, 0], ![-1 / 2, 0, -1 / 2]],
    ![![1 / 2, 0, -1 / 2], ![0, 1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 0]]]

/-- The coordinate forms of the triangles. -/
noncomputable def cycW (t : Fin 12) (k : Fin 3) : Pt3 →ₗ[ℝ] ℝ := ∑ i : Fin 3, cycT t k i • LinearMap.proj i

lemma cycW_apply (t : Fin 12) (k : Fin 3) (x : Pt3) :
    cycW t k x = cycT t k 0 * x 0 + cycT t k 1 * x 1 + cycT t k 2 * x 2 := by
  simp [cycW, Fin.sum_univ_three]

private lemma cyc_dual0 (i k : Fin 3) : cycW 0 k (cycC (cycL 0 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv0 (v : Fin 8) (hv : ∀ i, cycL 0 i ≠ v) :
    (cycW 0 0 + cycW 0 1 + cycW 0 2) (cycC v) < 1 ∨ ((cycW 0 0 + cycW 0 1 + cycW 0 2) (cycC v) = 1 ∧
      ∃ k, cycW 0 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 0 i (cycC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 1, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 2)

private lemma cyc_flat0 (t' : Fin 12) (hne : t' ≠ 0)
    (hcop : ∀ j, (cycW 0 0 + cycW 0 1 + cycW 0 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 0 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual1 (i k : Fin 3) : cycW 1 k (cycC (cycL 1 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv1 (v : Fin 8) (hv : ∀ i, cycL 1 i ≠ v) :
    (cycW 1 0 + cycW 1 1 + cycW 1 2) (cycC v) < 1 ∨ ((cycW 1 0 + cycW 1 1 + cycW 1 2) (cycC v) = 1 ∧
      ∃ k, cycW 1 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 1 i (cycC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 2)
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 2, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)

private lemma cyc_flat1 (t' : Fin 12) (hne : t' ≠ 1)
    (hcop : ∀ j, (cycW 1 0 + cycW 1 1 + cycW 1 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 1 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual2 (i k : Fin 3) : cycW 2 k (cycC (cycL 2 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv2 (v : Fin 8) (hv : ∀ i, cycL 2 i ≠ v) :
    (cycW 2 0 + cycW 2 1 + cycW 2 2) (cycC v) < 1 ∨ ((cycW 2 0 + cycW 2 1 + cycW 2 2) (cycC v) = 1 ∧
      ∃ k, cycW 2 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 2 i (cycC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 1, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat2 (t' : Fin 12) (hne : t' ≠ 2)
    (hcop : ∀ j, (cycW 2 0 + cycW 2 1 + cycW 2 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 2 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual3 (i k : Fin 3) : cycW 3 k (cycC (cycL 3 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv3 (v : Fin 8) (hv : ∀ i, cycL 3 i ≠ v) :
    (cycW 3 0 + cycW 3 1 + cycW 3 2) (cycC v) < 1 ∨ ((cycW 3 0 + cycW 3 1 + cycW 3 2) (cycC v) = 1 ∧
      ∃ k, cycW 3 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 3 i (cycC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 2, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 2)

private lemma cyc_flat3 (t' : Fin 12) (hne : t' ≠ 3)
    (hcop : ∀ j, (cycW 3 0 + cycW 3 1 + cycW 3 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 3 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual4 (i k : Fin 3) : cycW 4 k (cycC (cycL 4 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv4 (v : Fin 8) (hv : ∀ i, cycL 4 i ≠ v) :
    (cycW 4 0 + cycW 4 1 + cycW 4 2) (cycC v) < 1 ∨ ((cycW 4 0 + cycW 4 1 + cycW 4 2) (cycC v) = 1 ∧
      ∃ k, cycW 4 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 4 i (cycC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 2)
  · exact absurd (by decide) (hv 0)
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 1, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat4 (t' : Fin 12) (hne : t' ≠ 4)
    (hcop : ∀ j, (cycW 4 0 + cycW 4 1 + cycW 4 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 4 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual5 (i k : Fin 3) : cycW 5 k (cycC (cycL 5 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv5 (v : Fin 8) (hv : ∀ i, cycL 5 i ≠ v) :
    (cycW 5 0 + cycW 5 1 + cycW 5 2) (cycC v) < 1 ∨ ((cycW 5 0 + cycW 5 1 + cycW 5 2) (cycC v) = 1 ∧
      ∃ k, cycW 5 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 5 i (cycC v)) := by
  fin_cases v
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 2, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat5 (t' : Fin 12) (hne : t' ≠ 5)
    (hcop : ∀ j, (cycW 5 0 + cycW 5 1 + cycW 5 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 5 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual6 (i k : Fin 3) : cycW 6 k (cycC (cycL 6 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv6 (v : Fin 8) (hv : ∀ i, cycL 6 i ≠ v) :
    (cycW 6 0 + cycW 6 1 + cycW 6 2) (cycC v) < 1 ∨ ((cycW 6 0 + cycW 6 1 + cycW 6 2) (cycC v) = 1 ∧
      ∃ k, cycW 6 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 6 i (cycC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 0)
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 1, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat6 (t' : Fin 12) (hne : t' ≠ 6)
    (hcop : ∀ j, (cycW 6 0 + cycW 6 1 + cycW 6 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 6 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual7 (i k : Fin 3) : cycW 7 k (cycC (cycL 7 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv7 (v : Fin 8) (hv : ∀ i, cycL 7 i ≠ v) :
    (cycW 7 0 + cycW 7 1 + cycW 7 2) (cycC v) < 1 ∨ ((cycW 7 0 + cycW 7 1 + cycW 7 2) (cycC v) = 1 ∧
      ∃ k, cycW 7 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 7 i (cycC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 0)
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 2, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat7 (t' : Fin 12) (hne : t' ≠ 7)
    (hcop : ∀ j, (cycW 7 0 + cycW 7 1 + cycW 7 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 7 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual8 (i k : Fin 3) : cycW 8 k (cycC (cycL 8 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv8 (v : Fin 8) (hv : ∀ i, cycL 8 i ≠ v) :
    (cycW 8 0 + cycW 8 1 + cycW 8 2) (cycC v) < 1 ∨ ((cycW 8 0 + cycW 8 1 + cycW 8 2) (cycC v) = 1 ∧
      ∃ k, cycW 8 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 8 i (cycC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 1, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)

private lemma cyc_flat8 (t' : Fin 12) (hne : t' ≠ 8)
    (hcop : ∀ j, (cycW 8 0 + cycW 8 1 + cycW 8 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 8 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual9 (i k : Fin 3) : cycW 9 k (cycC (cycL 9 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv9 (v : Fin 8) (hv : ∀ i, cycL 9 i ≠ v) :
    (cycW 9 0 + cycW 9 1 + cycW 9 2) (cycC v) < 1 ∨ ((cycW 9 0 + cycW 9 1 + cycW 9 2) (cycC v) = 1 ∧
      ∃ k, cycW 9 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 9 i (cycC v)) := by
  fin_cases v
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 2, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat9 (t' : Fin 12) (hne : t' ≠ 9)
    (hcop : ∀ j, (cycW 9 0 + cycW 9 1 + cycW 9 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 9 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])

private lemma cyc_dual10 (i k : Fin 3) : cycW 10 k (cycC (cycL 10 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv10 (v : Fin 8) (hv : ∀ i, cycL 10 i ≠ v) :
    (cycW 10 0 + cycW 10 1 + cycW 10 2) (cycC v) < 1 ∨ ((cycW 10 0 + cycW 10 1 + cycW 10 2) (cycC v) = 1 ∧
      ∃ k, cycW 10 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 10 i (cycC v)) := by
  fin_cases v
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 1, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat10 (t' : Fin 12) (hne : t' ≠ 10)
    (hcop : ∀ j, (cycW 10 0 + cycW 10 1 + cycW 10 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 10 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩

private lemma cyc_dual11 (i k : Fin 3) : cycW 11 k (cycC (cycL 11 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_conv11 (v : Fin 8) (hv : ∀ i, cycL 11 i ≠ v) :
    (cycW 11 0 + cycW 11 1 + cycW 11 2) (cycC v) < 1 ∨ ((cycW 11 0 + cycW 11 1 + cycW 11 2) (cycC v) = 1 ∧
      ∃ k, cycW 11 k (cycC v) < 0 ∧ ∀ i, i ≠ k → 0 < cycW 11 i (cycC v)) := by
  fin_cases v
  · exact absurd (by decide) (hv 2)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 1)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · exact absurd (by decide) (hv 0)
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · right; refine ⟨by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], 2, by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL], fun i hi => ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]
  · left; norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

private lemma cyc_flat11 (t' : Fin 12) (hne : t' ≠ 11)
    (hcop : ∀ j, (cycW 11 0 + cycW 11 1 + cycW 11 2) (cycC (cycL t' j)) = 1) :
    ∃ k, ∀ j, cycW 11 k (cycC (cycL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]⟩
  · exact absurd rfl hne

/-- **The cube with its four side diagonals chosen cyclically is a convex solid with its faces cut by diagonals.** -/
theorem cyc_diag : DiagSolid cycC cycL := by
  refine ⟨by decide, by decide, fun t => ⟨cycW t, ?_, ?_, ?_⟩, by decide⟩
  · fin_cases t
    exacts [cyc_dual0, cyc_dual1, cyc_dual2, cyc_dual3, cyc_dual4, cyc_dual5, cyc_dual6, cyc_dual7, cyc_dual8, cyc_dual9, cyc_dual10, cyc_dual11]
  · fin_cases t
    exacts [cyc_conv0, cyc_conv1, cyc_conv2, cyc_conv3, cyc_conv4, cyc_conv5, cyc_conv6, cyc_conv7, cyc_conv8, cyc_conv9, cyc_conv10, cyc_conv11]
  · fin_cases t
    exacts [cyc_flat0, cyc_flat1, cyc_flat2, cyc_flat3, cyc_flat4, cyc_flat5, cyc_flat6, cyc_flat7, cyc_flat8, cyc_flat9, cyc_flat10, cyc_flat11]


/-- **The build of the square pyramid with its base cut by a diagonal fills space.** -/
theorem pyr_fills (r : Fin 5 → ℝ) (hr : ∀ v, 0 < r v) : FillsSpace (solidSteps pyrC pyrL r) :=
  pyr_diag.fills (by norm_num) r hr

/-- **The build of the cube with its four side diagonals chosen cyclically fills space.** -/
theorem cyc_fills (r : Fin 8 → ℝ) (hr : ∀ v, 0 < r v) : FillsSpace (solidSteps cycC cycL r) :=
  cyc_diag.fills (by norm_num) r hr

end DictoHeptahedraProof
