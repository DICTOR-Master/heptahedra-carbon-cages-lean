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
by their coefficients (`pyrT`, `cycT`), and for each corner a form that touches the solid there only (`pyrE`, `cycE`);
every clause is then a comparison of rational numbers, one lemma per triangle or corner (`diagSolid_of_sides`).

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

/-- For each corner of the solid, the coefficients of a form that is `1` there and less than `1` at every other corner. -/
noncomputable def pyrE : Fin 5 → Fin 3 → ℝ := ![![1 / 3, 1 / 3, -1 / 3], ![-1 / 3, 1 / 3, -1 / 3], ![-1 / 3, -1 / 3, -1 / 3], ![1 / 3, -1 / 3, -1 / 3], ![0, 0, 1]]

/-- The forms that touch the solid at one corner. -/
noncomputable def pyrG (v : Fin 5) : Pt3 →ₗ[ℝ] ℝ := ∑ i : Fin 3, pyrE v i • LinearMap.proj i

lemma pyrG_apply (v : Fin 5) (x : Pt3) : pyrG v x = pyrE v 0 * x 0 + pyrE v 1 * x 1 + pyrE v 2 * x 2 := by
  simp [pyrG, Fin.sum_univ_three]

private lemma pyr_ext0 : pyrG 0 (pyrC 0) = 1 ∧ ∀ u, u ≠ 0 → pyrG 0 (pyrC u) < 1 :=
  ⟨by norm_num [pyrG_apply, pyrE, pyrC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [pyrG_apply, pyrE, pyrC]⟩

private lemma pyr_ext1 : pyrG 1 (pyrC 1) = 1 ∧ ∀ u, u ≠ 1 → pyrG 1 (pyrC u) < 1 :=
  ⟨by norm_num [pyrG_apply, pyrE, pyrC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [pyrG_apply, pyrE, pyrC]⟩

private lemma pyr_ext2 : pyrG 2 (pyrC 2) = 1 ∧ ∀ u, u ≠ 2 → pyrG 2 (pyrC u) < 1 :=
  ⟨by norm_num [pyrG_apply, pyrE, pyrC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [pyrG_apply, pyrE, pyrC]⟩

private lemma pyr_ext3 : pyrG 3 (pyrC 3) = 1 ∧ ∀ u, u ≠ 3 → pyrG 3 (pyrC u) < 1 :=
  ⟨by norm_num [pyrG_apply, pyrE, pyrC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [pyrG_apply, pyrE, pyrC]⟩

private lemma pyr_ext4 : pyrG 4 (pyrC 4) = 1 ∧ ∀ u, u ≠ 4 → pyrG 4 (pyrC u) < 1 :=
  ⟨by norm_num [pyrG_apply, pyrE, pyrC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [pyrG_apply, pyrE, pyrC]⟩

private lemma pyr_dual0 (i k : Fin 3) : pyrW 0 k (pyrC (pyrL 0 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [pyrW_apply, pyrT, pyrC, pyrL]

private lemma pyr_sup0 (v : Fin 5) : (pyrW 0 0 + pyrW 0 1 + pyrW 0 2) (pyrC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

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

private lemma pyr_sup1 (v : Fin 5) : (pyrW 1 0 + pyrW 1 1 + pyrW 1 2) (pyrC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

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

private lemma pyr_sup2 (v : Fin 5) : (pyrW 2 0 + pyrW 2 1 + pyrW 2 2) (pyrC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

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

private lemma pyr_sup3 (v : Fin 5) : (pyrW 3 0 + pyrW 3 1 + pyrW 3 2) (pyrC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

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

private lemma pyr_sup4 (v : Fin 5) : (pyrW 4 0 + pyrW 4 1 + pyrW 4 2) (pyrC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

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

private lemma pyr_sup5 (v : Fin 5) : (pyrW 5 0 + pyrW 5 1 + pyrW 5 2) (pyrC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, pyrW_apply, pyrT, pyrC, pyrL]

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
  refine diagSolid_of_sides (w := pyrW) (by decide) (by decide) (fun v => ⟨pyrG v, ?_⟩) (fun t => ?_) (fun t => ?_)
    (fun t => ?_) (by decide)
  · fin_cases v
    exacts [pyr_ext0, pyr_ext1, pyr_ext2, pyr_ext3, pyr_ext4]
  · fin_cases t
    exacts [pyr_dual0, pyr_dual1, pyr_dual2, pyr_dual3, pyr_dual4, pyr_dual5]
  · fin_cases t
    exacts [pyr_sup0, pyr_sup1, pyr_sup2, pyr_sup3, pyr_sup4, pyr_sup5]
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

/-- For each corner of the solid, the coefficients of a form that is `1` there and less than `1` at every other corner. -/
noncomputable def cycE : Fin 8 → Fin 3 → ℝ := ![![-1 / 3, -1 / 3, -1 / 3], ![-1 / 3, -1 / 3, 1 / 3], ![-1 / 3, 1 / 3, -1 / 3], ![-1 / 3, 1 / 3, 1 / 3], ![1 / 3, -1 / 3, -1 / 3], ![1 / 3, -1 / 3, 1 / 3], ![1 / 3, 1 / 3, -1 / 3], ![1 / 3, 1 / 3, 1 / 3]]

/-- The forms that touch the solid at one corner. -/
noncomputable def cycG (v : Fin 8) : Pt3 →ₗ[ℝ] ℝ := ∑ i : Fin 3, cycE v i • LinearMap.proj i

lemma cycG_apply (v : Fin 8) (x : Pt3) : cycG v x = cycE v 0 * x 0 + cycE v 1 * x 1 + cycE v 2 * x 2 := by
  simp [cycG, Fin.sum_univ_three]

private lemma cyc_ext0 : cycG 0 (cycC 0) = 1 ∧ ∀ u, u ≠ 0 → cycG 0 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_ext1 : cycG 1 (cycC 1) = 1 ∧ ∀ u, u ≠ 1 → cycG 1 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_ext2 : cycG 2 (cycC 2) = 1 ∧ ∀ u, u ≠ 2 → cycG 2 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_ext3 : cycG 3 (cycC 3) = 1 ∧ ∀ u, u ≠ 3 → cycG 3 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_ext4 : cycG 4 (cycC 4) = 1 ∧ ∀ u, u ≠ 4 → cycG 4 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_ext5 : cycG 5 (cycC 5) = 1 ∧ ∀ u, u ≠ 5 → cycG 5 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_ext6 : cycG 6 (cycC 6) = 1 ∧ ∀ u, u ≠ 6 → cycG 6 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_ext7 : cycG 7 (cycC 7) = 1 ∧ ∀ u, u ≠ 7 → cycG 7 (cycC u) < 1 :=
  ⟨by norm_num [cycG_apply, cycE, cycC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [cycG_apply, cycE, cycC]⟩

private lemma cyc_dual0 (i k : Fin 3) : cycW 0 k (cycC (cycL 0 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cycW_apply, cycT, cycC, cycL]

private lemma cyc_sup0 (v : Fin 8) : (cycW 0 0 + cycW 0 1 + cycW 0 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup1 (v : Fin 8) : (cycW 1 0 + cycW 1 1 + cycW 1 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup2 (v : Fin 8) : (cycW 2 0 + cycW 2 1 + cycW 2 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup3 (v : Fin 8) : (cycW 3 0 + cycW 3 1 + cycW 3 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup4 (v : Fin 8) : (cycW 4 0 + cycW 4 1 + cycW 4 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup5 (v : Fin 8) : (cycW 5 0 + cycW 5 1 + cycW 5 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup6 (v : Fin 8) : (cycW 6 0 + cycW 6 1 + cycW 6 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup7 (v : Fin 8) : (cycW 7 0 + cycW 7 1 + cycW 7 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup8 (v : Fin 8) : (cycW 8 0 + cycW 8 1 + cycW 8 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup9 (v : Fin 8) : (cycW 9 0 + cycW 9 1 + cycW 9 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup10 (v : Fin 8) : (cycW 10 0 + cycW 10 1 + cycW 10 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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

private lemma cyc_sup11 (v : Fin 8) : (cycW 11 0 + cycW 11 1 + cycW 11 2) (cycC v) ≤ 1 := by
  fin_cases v <;> norm_num [LinearMap.add_apply, cycW_apply, cycT, cycC, cycL]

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
  refine diagSolid_of_sides (w := cycW) (by decide) (by decide) (fun v => ⟨cycG v, ?_⟩) (fun t => ?_) (fun t => ?_)
    (fun t => ?_) (by decide)
  · fin_cases v
    exacts [cyc_ext0, cyc_ext1, cyc_ext2, cyc_ext3, cyc_ext4, cyc_ext5, cyc_ext6, cyc_ext7]
  · fin_cases t
    exacts [cyc_dual0, cyc_dual1, cyc_dual2, cyc_dual3, cyc_dual4, cyc_dual5, cyc_dual6, cyc_dual7, cyc_dual8, cyc_dual9, cyc_dual10, cyc_dual11]
  · fin_cases t
    exacts [cyc_sup0, cyc_sup1, cyc_sup2, cyc_sup3, cyc_sup4, cyc_sup5, cyc_sup6, cyc_sup7, cyc_sup8, cyc_sup9, cyc_sup10, cyc_sup11]
  · fin_cases t
    exacts [cyc_flat0, cyc_flat1, cyc_flat2, cyc_flat3, cyc_flat4, cyc_flat5, cyc_flat6, cyc_flat7, cyc_flat8, cyc_flat9, cyc_flat10, cyc_flat11]

/-- **The build of the square pyramid with its base cut by a diagonal fills space.** -/
theorem pyr_fills (r : Fin 5 → ℝ) (hr : ∀ v, 0 < r v) : FillsSpace (solidSteps pyrC pyrL r) :=
  pyr_diag.fills (by norm_num) r hr

/-- **The build of the cube with its four side diagonals chosen cyclically fills space.** -/
theorem cyc_fills (r : Fin 8 → ℝ) (hr : ∀ v, 0 < r v) : FillsSpace (solidSteps cycC cycL r) :=
  cyc_diag.fills (by norm_num) r hr

end DictoHeptahedraProof
