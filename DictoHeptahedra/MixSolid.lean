module

public import Mathlib
public import DictoHeptahedra.CutSolid

@[expose] public section

/-!
# A convex solid with faces cut both ways (Theorems 7 and 8 of #126)

`mix_cut`: the cube with its top cut from its centre point, its four side faces cut by diagonals chosen cyclically and
its bottom cut by a diagonal satisfies `CutSolid`, so its build fills space (`mix_fills`) and its skins are the dual
graphs of `CutSolid.skin_GC`. The coordinate forms of each triangle are given by their coefficients (`mixT`), and for
each corner of the cube a form that touches it there only (`mixE`); every clause is then a comparison of rational
numbers, one lemma per triangle or corner (`cutSolid_of_sides`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

/-- The corners `(±1, ±1, ±1)` of the cube (corner `4a + 2b + c`, the digits `0` for `-1` and `1` for `1`), and the
centre `(0, 0, 1)` of its top (corner `8`). -/
def mixC : Fin 9 → Pt3 := ![![-1, -1, -1], ![-1, -1, 1], ![-1, 1, -1], ![-1, 1, 1], ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1], ![0, 0, 1]]

/-- Its fourteen triangles: the four side faces cut by diagonals chosen cyclically (triangles `0` to `7`), the top cut
from its centre into four (triangles `8` to `11`), the bottom cut by a diagonal. -/
def mixL : Fin 14 → Fin 3 → Fin 9 := ![![4, 6, 7], ![4, 7, 5], ![6, 2, 3], ![6, 3, 7], ![2, 0, 1], ![2, 1, 3], ![0, 4, 5], ![0, 5, 1], ![5, 7, 8], ![7, 3, 8], ![3, 1, 8], ![1, 5, 8], ![4, 6, 2], ![4, 2, 0]]

/-- The marked points (points inside faces). -/
def mixM : Fin 9 → Bool := ![false, false, false, false, false, false, false, false, true]

/-- The coefficients of the coordinate forms of the triangles. -/
noncomputable def mixT : Fin 14 → Fin 3 → Fin 3 → ℝ :=
  ![![![1 / 2, -1 / 2, 0], ![0, 1 / 2, -1 / 2], ![1 / 2, 0, 1 / 2]],
    ![![1 / 2, 0, -1 / 2], ![1 / 2, 1 / 2, 0], ![0, -1 / 2, 1 / 2]],
    ![![1 / 2, 1 / 2, 0], ![-1 / 2, 0, -1 / 2], ![0, 1 / 2, 1 / 2]],
    ![![0, 1 / 2, -1 / 2], ![-1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2]],
    ![![-1 / 2, 1 / 2, 0], ![0, -1 / 2, -1 / 2], ![-1 / 2, 0, 1 / 2]],
    ![![-1 / 2, 0, -1 / 2], ![-1 / 2, -1 / 2, 0], ![0, 1 / 2, 1 / 2]],
    ![![-1 / 2, -1 / 2, 0], ![1 / 2, 0, -1 / 2], ![0, -1 / 2, 1 / 2]],
    ![![0, -1 / 2, -1 / 2], ![1 / 2, -1 / 2, 0], ![-1 / 2, 0, 1 / 2]],
    ![![1 / 2, -1 / 2, 0], ![1 / 2, 1 / 2, 0], ![-1, 0, 1]],
    ![![1 / 2, 1 / 2, 0], ![-1 / 2, 1 / 2, 0], ![0, -1, 1]],
    ![![-1 / 2, 1 / 2, 0], ![-1 / 2, -1 / 2, 0], ![1, 0, 1]],
    ![![-1 / 2, -1 / 2, 0], ![1 / 2, -1 / 2, 0], ![0, 1, 1]],
    ![![0, -1 / 2, -1 / 2], ![1 / 2, 1 / 2, 0], ![-1 / 2, 0, -1 / 2]],
    ![![1 / 2, 0, -1 / 2], ![0, 1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 0]]]

/-- The coordinate forms of the triangles. -/
noncomputable def mixW (t : Fin 14) (k : Fin 3) : Pt3 →ₗ[ℝ] ℝ := ∑ i : Fin 3, mixT t k i • LinearMap.proj i

lemma mixW_apply (t : Fin 14) (k : Fin 3) (x : Pt3) :
    mixW t k x = mixT t k 0 * x 0 + mixT t k 1 * x 1 + mixT t k 2 * x 2 := by
  simp [mixW, Fin.sum_univ_three]

/-- For each corner of the solid, the coefficients of a form that is `1` there and less than `1` at every other corner. -/
noncomputable def mixE : Fin 9 → Fin 3 → ℝ := ![![-1 / 3, -1 / 3, -1 / 3], ![-1 / 3, -1 / 3, 1 / 3], ![-1 / 3, 1 / 3, -1 / 3], ![-1 / 3, 1 / 3, 1 / 3], ![1 / 3, -1 / 3, -1 / 3], ![1 / 3, -1 / 3, 1 / 3], ![1 / 3, 1 / 3, -1 / 3], ![1 / 3, 1 / 3, 1 / 3], ![0, 0, 0]]

/-- The forms that touch the solid at one corner. -/
noncomputable def mixG (v : Fin 9) : Pt3 →ₗ[ℝ] ℝ := ∑ i : Fin 3, mixE v i • LinearMap.proj i

lemma mixG_apply (v : Fin 9) (x : Pt3) : mixG v x = mixE v 0 * x 0 + mixE v 1 * x 1 + mixE v 2 * x 2 := by
  simp [mixG, Fin.sum_univ_three]

private lemma mix_ext0 : mixG 0 (mixC 0) = 1 ∧ ∀ u, u ≠ 0 → mixG 0 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_ext1 : mixG 1 (mixC 1) = 1 ∧ ∀ u, u ≠ 1 → mixG 1 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_ext2 : mixG 2 (mixC 2) = 1 ∧ ∀ u, u ≠ 2 → mixG 2 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_ext3 : mixG 3 (mixC 3) = 1 ∧ ∀ u, u ≠ 3 → mixG 3 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_ext4 : mixG 4 (mixC 4) = 1 ∧ ∀ u, u ≠ 4 → mixG 4 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_ext5 : mixG 5 (mixC 5) = 1 ∧ ∀ u, u ≠ 5 → mixG 5 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_ext6 : mixG 6 (mixC 6) = 1 ∧ ∀ u, u ≠ 6 → mixG 6 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_ext7 : mixG 7 (mixC 7) = 1 ∧ ∀ u, u ≠ 7 → mixG 7 (mixC u) < 1 :=
  ⟨by norm_num [mixG_apply, mixE, mixC], fun u hu => by fin_cases u <;> first | exact absurd rfl hu | norm_num [mixG_apply, mixE, mixC]⟩

private lemma mix_dual0 (i k : Fin 3) : mixW 0 k (mixC (mixL 0 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup0 (v : Fin 9) : (mixW 0 0 + mixW 0 1 + mixW 0 2) (mixC v) ≤ 1 ∧ ((mixW 0 0 + mixW 0 1 + mixW 0 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 0 i = v) ∧ ∀ k, mixM (mixL 0 k) = true → 0 ≤ mixW 0 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat0 (t' : Fin 14) (hne : t' ≠ 0)
    (hcop : ∀ j, (mixW 0 0 + mixW 0 1 + mixW 0 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 0 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual1 (i k : Fin 3) : mixW 1 k (mixC (mixL 1 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup1 (v : Fin 9) : (mixW 1 0 + mixW 1 1 + mixW 1 2) (mixC v) ≤ 1 ∧ ((mixW 1 0 + mixW 1 1 + mixW 1 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 1 i = v) ∧ ∀ k, mixM (mixL 1 k) = true → 0 ≤ mixW 1 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat1 (t' : Fin 14) (hne : t' ≠ 1)
    (hcop : ∀ j, (mixW 1 0 + mixW 1 1 + mixW 1 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 1 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual2 (i k : Fin 3) : mixW 2 k (mixC (mixL 2 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup2 (v : Fin 9) : (mixW 2 0 + mixW 2 1 + mixW 2 2) (mixC v) ≤ 1 ∧ ((mixW 2 0 + mixW 2 1 + mixW 2 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 2 i = v) ∧ ∀ k, mixM (mixL 2 k) = true → 0 ≤ mixW 2 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat2 (t' : Fin 14) (hne : t' ≠ 2)
    (hcop : ∀ j, (mixW 2 0 + mixW 2 1 + mixW 2 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 2 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual3 (i k : Fin 3) : mixW 3 k (mixC (mixL 3 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup3 (v : Fin 9) : (mixW 3 0 + mixW 3 1 + mixW 3 2) (mixC v) ≤ 1 ∧ ((mixW 3 0 + mixW 3 1 + mixW 3 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 3 i = v) ∧ ∀ k, mixM (mixL 3 k) = true → 0 ≤ mixW 3 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat3 (t' : Fin 14) (hne : t' ≠ 3)
    (hcop : ∀ j, (mixW 3 0 + mixW 3 1 + mixW 3 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 3 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual4 (i k : Fin 3) : mixW 4 k (mixC (mixL 4 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup4 (v : Fin 9) : (mixW 4 0 + mixW 4 1 + mixW 4 2) (mixC v) ≤ 1 ∧ ((mixW 4 0 + mixW 4 1 + mixW 4 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 4 i = v) ∧ ∀ k, mixM (mixL 4 k) = true → 0 ≤ mixW 4 k (mixC v)) := by
  fin_cases v
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat4 (t' : Fin 14) (hne : t' ≠ 4)
    (hcop : ∀ j, (mixW 4 0 + mixW 4 1 + mixW 4 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 4 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual5 (i k : Fin 3) : mixW 5 k (mixC (mixL 5 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup5 (v : Fin 9) : (mixW 5 0 + mixW 5 1 + mixW 5 2) (mixC v) ≤ 1 ∧ ((mixW 5 0 + mixW 5 1 + mixW 5 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 5 i = v) ∧ ∀ k, mixM (mixL 5 k) = true → 0 ≤ mixW 5 k (mixC v)) := by
  fin_cases v
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat5 (t' : Fin 14) (hne : t' ≠ 5)
    (hcop : ∀ j, (mixW 5 0 + mixW 5 1 + mixW 5 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 5 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual6 (i k : Fin 3) : mixW 6 k (mixC (mixL 6 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup6 (v : Fin 9) : (mixW 6 0 + mixW 6 1 + mixW 6 2) (mixC v) ≤ 1 ∧ ((mixW 6 0 + mixW 6 1 + mixW 6 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 6 i = v) ∧ ∀ k, mixM (mixL 6 k) = true → 0 ≤ mixW 6 k (mixC v)) := by
  fin_cases v
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat6 (t' : Fin 14) (hne : t' ≠ 6)
    (hcop : ∀ j, (mixW 6 0 + mixW 6 1 + mixW 6 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 6 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual7 (i k : Fin 3) : mixW 7 k (mixC (mixL 7 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup7 (v : Fin 9) : (mixW 7 0 + mixW 7 1 + mixW 7 2) (mixC v) ≤ 1 ∧ ((mixW 7 0 + mixW 7 1 + mixW 7 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 7 i = v) ∧ ∀ k, mixM (mixL 7 k) = true → 0 ≤ mixW 7 k (mixC v)) := by
  fin_cases v
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat7 (t' : Fin 14) (hne : t' ≠ 7)
    (hcop : ∀ j, (mixW 7 0 + mixW 7 1 + mixW 7 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 7 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual8 (i k : Fin 3) : mixW 8 k (mixC (mixL 8 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup8 (v : Fin 9) : (mixW 8 0 + mixW 8 1 + mixW 8 2) (mixC v) ≤ 1 ∧ ((mixW 8 0 + mixW 8 1 + mixW 8 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 8 i = v) ∧ ∀ k, mixM (mixL 8 k) = true → 0 ≤ mixW 8 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun _ => ⟨2, by decide⟩, fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]

private lemma mix_flat8 (t' : Fin 14) (hne : t' ≠ 8)
    (hcop : ∀ j, (mixW 8 0 + mixW 8 1 + mixW 8 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 8 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd rfl hne
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual9 (i k : Fin 3) : mixW 9 k (mixC (mixL 9 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup9 (v : Fin 9) : (mixW 9 0 + mixW 9 1 + mixW 9 2) (mixC v) ≤ 1 ∧ ((mixW 9 0 + mixW 9 1 + mixW 9 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 9 i = v) ∧ ∀ k, mixM (mixL 9 k) = true → 0 ≤ mixW 9 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun _ => ⟨2, by decide⟩, fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]

private lemma mix_flat9 (t' : Fin 14) (hne : t' ≠ 9)
    (hcop : ∀ j, (mixW 9 0 + mixW 9 1 + mixW 9 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 9 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual10 (i k : Fin 3) : mixW 10 k (mixC (mixL 10 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup10 (v : Fin 9) : (mixW 10 0 + mixW 10 1 + mixW 10 2) (mixC v) ≤ 1 ∧ ((mixW 10 0 + mixW 10 1 + mixW 10 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 10 i = v) ∧ ∀ k, mixM (mixL 10 k) = true → 0 ≤ mixW 10 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun _ => ⟨2, by decide⟩, fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]

private lemma mix_flat10 (t' : Fin 14) (hne : t' ≠ 10)
    (hcop : ∀ j, (mixW 10 0 + mixW 10 1 + mixW 10 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 10 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual11 (i k : Fin 3) : mixW 11 k (mixC (mixL 11 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup11 (v : Fin 9) : (mixW 11 0 + mixW 11 1 + mixW 11 2) (mixC v) ≤ 1 ∧ ((mixW 11 0 + mixW 11 1 + mixW 11 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 11 i = v) ∧ ∀ k, mixM (mixL 11 k) = true → 0 ≤ mixW 11 k (mixC v)) := by
  fin_cases v
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun _ => ⟨2, by decide⟩, fun k hk => ?_⟩⟩
    fin_cases k <;> first | exact absurd hk (by decide) | norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]

private lemma mix_flat11 (t' : Fin 14) (hne : t' ≠ 11)
    (hcop : ∀ j, (mixW 11 0 + mixW 11 1 + mixW 11 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 11 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact ⟨0, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])

private lemma mix_dual12 (i k : Fin 3) : mixW 12 k (mixC (mixL 12 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup12 (v : Fin 9) : (mixW 12 0 + mixW 12 1 + mixW 12 2) (mixC v) ≤ 1 ∧ ((mixW 12 0 + mixW 12 1 + mixW 12 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 12 i = v) ∧ ∀ k, mixM (mixL 12 k) = true → 0 ≤ mixW 12 k (mixC v)) := by
  fin_cases v
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat12 (t' : Fin 14) (hne : t' ≠ 12)
    (hcop : ∀ j, (mixW 12 0 + mixW 12 1 + mixW 12 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 12 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd rfl hne
  · exact ⟨1, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩

private lemma mix_dual13 (i k : Fin 3) : mixW 13 k (mixC (mixL 13 i)) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [mixW_apply, mixT, mixC, mixL]

private lemma mix_sup13 (v : Fin 9) : (mixW 13 0 + mixW 13 1 + mixW 13 2) (mixC v) ≤ 1 ∧ ((mixW 13 0 + mixW 13 1 + mixW 13 2) (mixC v) = 1 →
    (mixM v = true → ∃ i, mixL 13 i = v) ∧ ∀ k, mixM (mixL 13 k) = true → 0 ≤ mixW 13 k (mixC v)) := by
  fin_cases v
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · refine ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun _ => ⟨fun h => absurd h (by decide), fun k hk => ?_⟩⟩
    fin_cases k <;> exact absurd hk (by decide)
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩
  · exact ⟨by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL], fun h => absurd h (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])⟩

private lemma mix_flat13 (t' : Fin 14) (hne : t' ≠ 13)
    (hcop : ∀ j, (mixW 13 0 + mixW 13 1 + mixW 13 2) (mixC (mixL t' j)) = 1) :
    ∃ k, ∀ j, mixW 13 k (mixC (mixL t' j)) ≤ 0 := by
  fin_cases t'
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 2) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 1) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact absurd (hcop 0) (by norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL])
  · exact ⟨2, fun j => by fin_cases j <;> norm_num [LinearMap.add_apply, mixW_apply, mixT, mixC, mixL]⟩
  · exact absurd rfl hne

/-- **The cube with its top cut from its centre point and its other faces cut by diagonals is a convex solid cut either
way.** -/
theorem mix_cut : CutSolid mixC mixL mixM := by
  refine cutSolid_of_sides (w := mixW) (by decide) (by decide) (fun v hv => ?_) (by decide) (by decide) (fun t => ?_)
    (fun t => ?_) (fun t => ?_) (by decide)
  · fin_cases v
    exacts [⟨_, mix_ext0⟩, ⟨_, mix_ext1⟩, ⟨_, mix_ext2⟩, ⟨_, mix_ext3⟩, ⟨_, mix_ext4⟩, ⟨_, mix_ext5⟩, ⟨_, mix_ext6⟩, ⟨_, mix_ext7⟩, absurd hv (by decide)]
  · fin_cases t
    exacts [mix_dual0, mix_dual1, mix_dual2, mix_dual3, mix_dual4, mix_dual5, mix_dual6, mix_dual7, mix_dual8, mix_dual9, mix_dual10, mix_dual11, mix_dual12, mix_dual13]
  · fin_cases t
    exacts [mix_sup0, mix_sup1, mix_sup2, mix_sup3, mix_sup4, mix_sup5, mix_sup6, mix_sup7, mix_sup8, mix_sup9, mix_sup10, mix_sup11, mix_sup12, mix_sup13]
  · fin_cases t
    exacts [mix_flat0, mix_flat1, mix_flat2, mix_flat3, mix_flat4, mix_flat5, mix_flat6, mix_flat7, mix_flat8, mix_flat9, mix_flat10, mix_flat11, mix_flat12, mix_flat13]

/-- **The build of the cube with its top cut from its centre point and its other faces cut by diagonals fills space.** -/
theorem mix_fills (r : Fin 9 → ℝ) (hr : ∀ v, 0 < r v) : FillsSpace (solidSteps mixC mixL r) :=
  mix_cut.fills (by norm_num) r hr

end DictoHeptahedraProof
