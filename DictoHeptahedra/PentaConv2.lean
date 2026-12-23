module

public import Mathlib
public import DictoHeptahedra.PentaConv1

@[expose] public section

/-!
# The Penta-die build: the convexity certificate, cones 180 to 359

The corners at 120 times their directions and the face centres at 25 times the sum of their five corners (a little
outside the face) are in strictly convex position with the 360 cone triangles as faces: every other point lies strictly
on the centre's side of the plane of each triangle (`chkConvT`, by kernel computation in blocks of ten cones).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pd_convB_b18 : (List.range' 180 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b19 : (List.range' 190 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b20 : (List.range' 200 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b21 : (List.range' 210 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b22 : (List.range' 220 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b23 : (List.range' 230 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b24 : (List.range' 240 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b25 : (List.range' 250 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b26 : (List.range' 260 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b27 : (List.range' 270 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b28 : (List.range' 280 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b29 : (List.range' 290 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b30 : (List.range' 300 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b31 : (List.range' 310 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b32 : (List.range' 320 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b33 : (List.range' 330 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b34 : (List.range' 340 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b35 : (List.range' 350 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_all : (List.range 360).all (chkConvT pdDataL) = true :=
  all_range_of_blocks _ 360 10 (by norm_num) fun j hj => by
    have hj' : j < 36 := by omega
    interval_cases j
    · exact pd_convB_b0
    · exact pd_convB_b1
    · exact pd_convB_b2
    · exact pd_convB_b3
    · exact pd_convB_b4
    · exact pd_convB_b5
    · exact pd_convB_b6
    · exact pd_convB_b7
    · exact pd_convB_b8
    · exact pd_convB_b9
    · exact pd_convB_b10
    · exact pd_convB_b11
    · exact pd_convB_b12
    · exact pd_convB_b13
    · exact pd_convB_b14
    · exact pd_convB_b15
    · exact pd_convB_b16
    · exact pd_convB_b17
    · exact pd_convB_b18
    · exact pd_convB_b19
    · exact pd_convB_b20
    · exact pd_convB_b21
    · exact pd_convB_b22
    · exact pd_convB_b23
    · exact pd_convB_b24
    · exact pd_convB_b25
    · exact pd_convB_b26
    · exact pd_convB_b27
    · exact pd_convB_b28
    · exact pd_convB_b29
    · exact pd_convB_b30
    · exact pd_convB_b31
    · exact pd_convB_b32
    · exact pd_convB_b33
    · exact pd_convB_b34
    · exact pd_convB_b35

theorem pd_mult : (List.range pdDataL.dirs.length).all (fun v => decide (1 ≤ pdDataL.mult.getD v 0)) = true := by
  decide +kernel

theorem pd_conv : chkConv pdDataL 360 = true := by
  simp only [chkConv, Bool.and_eq_true]; exact ⟨pd_mult, pd_convB_all⟩

end DictoHeptahedraProof
