module

public import Mathlib
public import DictoHeptahedra.PentaData
public import DictoHeptahedra.IsoDefs

@[expose] public section

/-!
# The Penta-die build: cone count, independence, partners, walls and incidences

Kernel checks on the tables of `PentaData.lean`: the lists written out are the lists defined from the corners and faces
(`pdDirs_eq`, `pdTri_eq`), the build has 360 cones on 182 directions (`pd_cones`), and the core and incidence parts of
the closed-fan certificate (`chkCore`, `chkInc`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pdDirs_eq : pdDirs = pdDirsL := by decide +kernel

theorem pdTri_eq : pdTri = pdTriL := by decide +kernel

theorem pdData_eq : pdData = pdDataL := by unfold pdData pdDataL; rw [pdDirs_eq, pdTri_eq]

/-- **The Penta-die build has 360 cones** (72 faces, five each) on 182 directions (110 corners, 72 face centres). -/
theorem pd_cones : pdTri.length = 360 ∧ pdDirs.length = 182 ∧ pdCorners.length = 110 ∧ pdFaces.length = 72 := by
  rw [pdDirs_eq, pdTri_eq]; decide +kernel

theorem pd_coreB_b0 : (List.range' 0 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b1 : (List.range' 20 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b2 : (List.range' 40 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b3 : (List.range' 60 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b4 : (List.range' 80 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b5 : (List.range' 100 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b6 : (List.range' 120 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b7 : (List.range' 140 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b8 : (List.range' 160 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b9 : (List.range' 180 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b10 : (List.range' 200 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b11 : (List.range' 220 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b12 : (List.range' 240 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b13 : (List.range' 260 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b14 : (List.range' 280 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b15 : (List.range' 300 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b16 : (List.range' 320 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_b17 : (List.range' 340 20).all (chkCoreT pdDataL.toB 360) = true := by decide +kernel

theorem pd_coreB_all : (List.range 360).all (chkCoreT pdDataL.toB 360) = true :=
  all_range_of_blocks _ 360 20 (by norm_num) fun j hj => by
    have hj' : j < 18 := by omega
    interval_cases j
    · exact pd_coreB_b0
    · exact pd_coreB_b1
    · exact pd_coreB_b2
    · exact pd_coreB_b3
    · exact pd_coreB_b4
    · exact pd_coreB_b5
    · exact pd_coreB_b6
    · exact pd_coreB_b7
    · exact pd_coreB_b8
    · exact pd_coreB_b9
    · exact pd_coreB_b10
    · exact pd_coreB_b11
    · exact pd_coreB_b12
    · exact pd_coreB_b13
    · exact pd_coreB_b14
    · exact pd_coreB_b15
    · exact pd_coreB_b16
    · exact pd_coreB_b17

theorem pd_core : chkCore pdDataL.toB 360 = true := pd_coreB_all

theorem pd_incT_b0 : (List.range' 0 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b1 : (List.range' 20 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b2 : (List.range' 40 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b3 : (List.range' 60 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b4 : (List.range' 80 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b5 : (List.range' 100 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b6 : (List.range' 120 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b7 : (List.range' 140 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b8 : (List.range' 160 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b9 : (List.range' 180 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b10 : (List.range' 200 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b11 : (List.range' 220 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b12 : (List.range' 240 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b13 : (List.range' 260 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b14 : (List.range' 280 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b15 : (List.range' 300 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b16 : (List.range' 320 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_b17 : (List.range' 340 20).all (chkIncT pdDataL) = true := by decide +kernel

theorem pd_incT_all : (List.range 360).all (chkIncT pdDataL) = true :=
  all_range_of_blocks _ 360 20 (by norm_num) fun j hj => by
    have hj' : j < 18 := by omega
    interval_cases j
    · exact pd_incT_b0
    · exact pd_incT_b1
    · exact pd_incT_b2
    · exact pd_incT_b3
    · exact pd_incT_b4
    · exact pd_incT_b5
    · exact pd_incT_b6
    · exact pd_incT_b7
    · exact pd_incT_b8
    · exact pd_incT_b9
    · exact pd_incT_b10
    · exact pd_incT_b11
    · exact pd_incT_b12
    · exact pd_incT_b13
    · exact pd_incT_b14
    · exact pd_incT_b15
    · exact pd_incT_b16
    · exact pd_incT_b17

theorem pd_incV_len : pdDataL.dirs.length = 182 := by decide +kernel

theorem pd_incV_b0 : (List.range' 0 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b1 : (List.range' 20 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b2 : (List.range' 40 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b3 : (List.range' 60 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b4 : (List.range' 80 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b5 : (List.range' 100 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b6 : (List.range' 120 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b7 : (List.range' 140 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b8 : (List.range' 160 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_b9 : (List.range' 180 20).all (chkIncV pdDataL) = true := by decide +kernel

theorem pd_incV_all : (List.range 182).all (chkIncV pdDataL) = true :=
  all_range_of_blocks _ 182 20 (by norm_num) fun j hj => by
    have hj' : j < 10 := by omega
    interval_cases j
    · exact pd_incV_b0
    · exact pd_incV_b1
    · exact pd_incV_b2
    · exact pd_incV_b3
    · exact pd_incV_b4
    · exact pd_incV_b5
    · exact pd_incV_b6
    · exact pd_incV_b7
    · exact pd_incV_b8
    · exact pd_incV_b9

theorem pd_inc : chkInc pdDataL 360 = true := by
  simp only [chkInc, Bool.and_eq_true]; rw [pd_incV_len]; exact ⟨pd_incT_all, pd_incV_all⟩

end DictoHeptahedraProof
