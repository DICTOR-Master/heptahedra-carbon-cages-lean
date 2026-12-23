module

public import Mathlib
public import DictoHeptahedra.PentaCore
public import DictoHeptahedra.PentaConv2
public import DictoHeptahedra.AllSkins

@[expose] public section

/-!
# The Penta-die build: 360 cones, a closed fan, and its networks at every skin

The solid is the exact member of the Penta-die family of `PentaData.lean` (the faces and corners of DICTO's Penta-die,
#35). `pd_surface`: finite coordinate checks that it is a convex solid with 110 corners and 72 pentagon faces, 12 regular
and 60 congruent. The build takes the 360 cones from the centre over the faces fanned from their centres
(`pd_cones`); it is a closed fan (`pd_closedFan`, by the convexity certificate with the face centres placed a little
outside their faces), so skin `d` has `360 (d + 1)²` members with three bonds each (`pd_bonds`) and its bond network is
the dual graph of the `(d + 1)`-fold subdivision of the fanned surface (`pd_skin_GC`).

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- **The Penta-die build is a closed fan** (any positive placement of its corners and face centres along their
directions). -/
theorem pd_closedFan (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    ClosedFan (bSteps pdData.toB 360 lam) (bPart pdData.toB 360) (bSg pdData.toB 360) (bSg' pdData.toB 360) := by
  rw [pdData_eq]; exact closedFan_of_convex pdDataL 360 pd_core pd_conv pd_inc lam hlam

/-- Penta-die build, skin `d`: bonds are the side contacts of the `(d + 1)²`-subdivided fanned surface. -/
theorem pd_network (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) (d : ℕ) {P Q : Fin 360 × Tile} (hP : inSkin d P.2)
    (hQ : inSkin d Q.2) (hPQ : P ≠ Q) :
    rPentContact (bSteps pdData.toB 360 lam) P Q ↔
      lineContact (rSect (bSteps pdData.toB 360 lam) P) (rSect (bSteps pdData.toB 360 lam) Q) :=
  global_network (pd_closedFan lam hlam) d hP hQ hPQ

open Classical in
/-- Penta-die build: `360 (d + 1)²` members, three bonds each, `540 (d + 1)²` bonds. -/
theorem pd_bonds (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) (d : ℕ) :
    (skinMembers (N := 360) d).card = 360 * (d + 1) ^ 2 ∧ (∀ P, (bondGraph (bSteps pdData.toB 360 lam) d).degree P = 3) ∧
      (bondGraph (bSteps pdData.toB 360 lam) d).edgeFinset.card = 540 * (d + 1) ^ 2 := by
  refine ⟨card_skinMembers d, bond_degree (pd_closedFan lam hlam) d, ?_⟩
  have := bond_count (pd_closedFan lam hlam) d
  omega

/-- Corner `i` (mod 5) of face `F` of a solid with corners `C`. -/
def faceC (C : List ZV) (F : List ℕ) (i : ℕ) : ZV := C.getD (F.getD (i % 5) 0) zv0

/-- The outer normal of face `F`. -/
def faceN (C : List ZV) (F : List ℕ) : ZV := zvCross (zvSub (faceC C F 1) (faceC C F 0)) (zvSub (faceC C F 2) (faceC C F 0))

/-- **A convex solid with 110 corners and 72 pentagon faces, 12 regular and 60 congruent**, as finite checks on the
corners `C` and the faces `F`: 110 different corners; 72 faces of five different corners; every face lies in a plane
with the centre strictly inside and every other corner strictly on the centre's side (so the face is a face of the convex
hull of the corners); every side of a face lies on exactly one other face (the faces close up); faces 0 to 11 have five
equal sides and five equal diagonals (regular); faces 12 to 71 have the ten corner distances of face 12, in order
(congruent to it), and face 12 has two unequal sides. -/
def pentaSurfOk (C : List ZV) (F : List (List ℕ)) : Bool :=
  decide (C.length = 110) && decide C.Nodup && decide (F.length = 72) &&
  (List.range 72).all (fun f =>
    decide ((F.getD f []).length = 5) && decide (F.getD f []).Nodup && (F.getD f []).all (fun v => decide (v < 110)) &&
    zpPos (zvDot (faceN C (F.getD f [])) (faceC C (F.getD f []) 0)) &&
    (List.range 110).all (fun v =>
      if v ∈ F.getD f [] then decide (zvDot (faceN C (F.getD f [])) (zvSub (faceC C (F.getD f []) 0) (C.getD v zv0)) = (0, 0))
      else zpPos (zvDot (faceN C (F.getD f [])) (zvSub (faceC C (F.getD f []) 0) (C.getD v zv0)))) &&
    (List.range 5).all (fun i => decide (((List.range 72).filter fun g => decide (g ≠ f) &&
      decide ((F.getD f []).getD i 0 ∈ F.getD g []) && decide ((F.getD f []).getD ((i + 1) % 5) 0 ∈ F.getD g [])).length = 1))) &&
  (List.range 12).all (fun f => (List.range 5).all fun i =>
    decide (zvD2 (faceC C (F.getD f []) i) (faceC C (F.getD f []) (i + 1)) =
      zvD2 (faceC C (F.getD f []) 0) (faceC C (F.getD f []) 1)) &&
    decide (zvD2 (faceC C (F.getD f []) i) (faceC C (F.getD f []) (i + 2)) =
      zvD2 (faceC C (F.getD f []) 0) (faceC C (F.getD f []) 2))) &&
  (List.range' 12 60).all (fun f => (List.range 5).all fun i => (List.range 5).all fun j =>
    decide (zvD2 (faceC C (F.getD f []) i) (faceC C (F.getD f []) j) =
      zvD2 (faceC C (F.getD 12 []) i) (faceC C (F.getD 12 []) j))) &&
  decide (zvD2 (faceC C (F.getD 12 []) 0) (faceC C (F.getD 12 []) 1) ≠
    zvD2 (faceC C (F.getD 12 []) 1) (faceC C (F.getD 12 []) 2))

theorem pdCorners_eq : pdCorners = pdDirsL.take 110 := by decide +kernel

/-- **The Penta-die member is a convex solid with 110 corners and 72 pentagon faces, 12 regular and 60 congruent**
(see `pentaSurfOk`). -/
theorem pd_surface : pentaSurfOk pdCorners pdFaces = true := by
  rw [pdCorners_eq]; decide +kernel

/-- Corner labels of the Penta-die build (110 corners, 72 face centres). -/
def pdL (t : Fin 360) (i : Fin 3) : Fin 182 := ⟨pdData.toB.triN t i % 182, Nat.mod_lt _ (by norm_num)⟩

def pdLL (t : Fin 360) (i : Fin 3) : Fin 182 := ⟨pdDataL.toB.triN t i % 182, Nat.mod_lt _ (by norm_num)⟩

theorem pdL_eq : pdL = pdLL := by
  funext t i
  exact Fin.ext (by show pdData.toB.triN t i % 182 = pdDataL.toB.triN t i % 182; rw [pdData_eq])

/-- Partner check through the incidence lists: a cone at the first label of wall `k` of cone `t` that also carries the
second label is `t` or its partner across wall `k`. -/
def chkPartT (C : CData) (t : ℕ) : Bool :=
  (List.range 3).all fun k => (C.inc.getD (C.toB.triN t ((k + 1) % 3)) []).all fun t' =>
    decide (t' = t) || decide (C.toB.partN t k = t') || !decide (C.toB.triN t ((k + 2) % 3) ∈ C.labs t')

theorem pd_partT : (List.range 360).all (chkPartT pdDataL) = true := by decide +kernel

theorem pd_labBound :
    (List.range 360).all (fun t => (List.range 3).all fun i => decide (pdDataL.toB.triN t i < 182)) = true := by
  decide +kernel

theorem pd_labels : Labels (bPart pdData.toB 360) (bSg pdData.toB 360) (bSg' pdData.toB 360) pdL := by
  rw [pdL_eq, pdData_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun t t' k htt hsh => ?_⟩
  have hb : ∀ (s : Fin 360) (i : Fin 3), pdDataL.toB.triN s i < 182 := fun s i => by
    have h := pd_labBound
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h s s.2 i i.2
  have hval : ∀ (s : Fin 360) (i : Fin 3), (pdLL s i : ℕ) = pdDataL.toB.triN s i := fun s i =>
    Nat.mod_eq_of_lt (hb s i)
  have hT := pd_incT_all
  have hP := pd_partT
  simp only [List.all_eq_true, List.mem_range, chkIncT, chkPartT, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hT hP
  have hk1 : (k.val + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hk2 : (k.val + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  obtain ⟨i1, e1⟩ := hsh ⟨(k.val + 1) % 3, hk1⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
  obtain ⟨i2, e2⟩ := hsh ⟨(k.val + 2) % 3, hk2⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
  have e1' : pdDataL.toB.triN t ((k.val + 1) % 3) = pdDataL.toB.triN t' i1 := by
    have := congrArg Fin.val e1; rwa [hval, hval] at this
  have e2' : pdDataL.toB.triN t ((k.val + 2) % 3) = pdDataL.toB.triN t' i2 := by
    have := congrArg Fin.val e2; rwa [hval, hval] at this
  have hmem : (t' : ℕ) ∈ pdDataL.inc.getD (pdDataL.toB.triN t ((k.val + 1) % 3)) [] := by
    rw [e1']; exact hT t' t'.2 i1 i1.2
  rcases hP t t.2 k k.2 t' hmem with (h | h) | h
  · exact absurd (Fin.ext h) (Ne.symm htt)
  · exact Fin.ext (by simp only [bPart]; rw [h]; exact Nat.mod_eq_of_lt t'.2)
  · exfalso; apply h; rw [e2']
    rcases fin3_cases i2 with rfl | rfl | rfl <;> simp [CData.labs]

/-- **Penta-die build, every skin `d`: the bond network is the dual graph of the `(d + 1)`-fold subdivision of the
fanned surface** (GC(d + 1, 0) of the body's network). -/
theorem pd_skin_GC (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) (d : ℕ) :
    Nonempty (bondGraph (bSteps pdData.toB 360 lam) d ≃g gcGraph pdL (d + 1)) :=
  bond_iso_gc (pd_closedFan lam hlam) pd_labels d

end DictoHeptahedraProof
