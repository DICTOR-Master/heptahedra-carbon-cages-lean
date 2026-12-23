module

public import Mathlib
public import DictoHeptahedra.PentaData
public import DictoHeptahedra.IsoDefs

@[expose] public section

/-!
# The Penta-die build: the convexity certificate, cones 0 to 179

The corners at 120 times their directions and the face centres at 25 times the sum of their five corners (a little
outside the face) are in strictly convex position with the 360 cone triangles as faces: every other point lies strictly
on the centre's side of the plane of each triangle (`chkConvT`, by kernel computation in blocks of ten cones).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pd_convB_b0 : (List.range' 0 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b1 : (List.range' 10 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b2 : (List.range' 20 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b3 : (List.range' 30 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b4 : (List.range' 40 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b5 : (List.range' 50 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b6 : (List.range' 60 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b7 : (List.range' 70 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b8 : (List.range' 80 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b9 : (List.range' 90 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b10 : (List.range' 100 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b11 : (List.range' 110 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b12 : (List.range' 120 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b13 : (List.range' 130 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b14 : (List.range' 140 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b15 : (List.range' 150 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b16 : (List.range' 160 10).all (chkConvT pdDataL) = true := by decide +kernel

theorem pd_convB_b17 : (List.range' 170 10).all (chkConvT pdDataL) = true := by decide +kernel

end DictoHeptahedraProof
