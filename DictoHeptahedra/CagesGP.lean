module

public import Mathlib
public import DictoHeptahedra.Iso
public import DictoHeptahedra.CoxNet
public import DictoHeptahedra.ClassBuilds

@[expose] public section

/-!
# The eight cages are Goldberg polyhedra of Coxeter's net

The graphs `gpC20`, `gpC80`, `gpC180`, `gpC320` and `gpC60`, `gpC240`, `gpC540`, `gpC960` are built from the coordinates
of the dodecahedron and the truncated icosahedron by chamfer and leapfrog. Each is isomorphic to the bond network of a
skin (`Iso`), and every skin is Coxeter's net of class `(d + 1, 0)` or `(d + 1, d + 1)` (`CoxNet`). So each of the eight
graphs is `coxGraph m 0` or `coxGraph m m`, with no theorem about chamfer or leapfrog taken from the literature.

`class_bodies`: for the classes (1,1), (2,0), (2,1), (3,1), (3,2) there is a closed fan (a convex solid given by exact
coordinates, `ClassBuilds`) whose body has the bond network of GP(h, k); Steinitz's theorem is not used.

With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

private lemma icoGP (d : ℕ) (m : ℤ) (hm : m = (d : ℤ) + 1) :
    Nonempty (bondGraph (bSteps icoData 20 fun _ => 1) d ≃g coxGraph m 0) := by
  subst hm; exact ico_skin_GP _ (fun _ => one_pos) d

private lemma dodGP (d : ℕ) (m : ℤ) (hm : m = (d : ℤ) + 1) :
    Nonempty (bondGraph (bSteps dodData 60 fun _ => 1) d ≃g coxGraph m m) := by
  subst hm; exact dod_skin_GP _ (fun _ => one_pos) d

private lemma glue {A B C : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {K : SimpleGraph C}
    (h1 : Nonempty (G ≃g H)) (h2 : Nonempty (G ≃g K)) : Nonempty (H ≃g K) :=
  let ⟨e1⟩ := h1
  let ⟨e2⟩ := h2
  ⟨e1.symm.trans e2⟩

/-- **The eight cages built by chamfer and leapfrog are the Goldberg polyhedra of Coxeter's net**: `GP(m, 0)` and
`GP(m, m)` for `m = 1, 2, 3, 4`. -/
theorem cages_GP :
    Nonempty (gpC20 ≃g coxGraph 1 0) ∧ Nonempty (gpC80 ≃g coxGraph 2 0) ∧ Nonempty (gpC180 ≃g coxGraph 3 0) ∧
    Nonempty (gpC320 ≃g coxGraph 4 0) ∧ Nonempty (gpC60 ≃g coxGraph 1 1) ∧ Nonempty (gpC240 ≃g coxGraph 2 2) ∧
    Nonempty (gpC540 ≃g coxGraph 3 3) ∧ Nonempty (gpC960 ≃g coxGraph 4 4) :=
  ⟨glue (ico_skin0_C20 _ fun _ => one_pos) (icoGP 0 1 (by norm_num)),
    glue (ico_skin1_C80 _ fun _ => one_pos) (icoGP 1 2 (by norm_num)),
    glue (ico_skin2_C180 _ fun _ => one_pos) (icoGP 2 3 (by norm_num)),
    glue (ico_skin3_C320 _ fun _ => one_pos) (icoGP 3 4 (by norm_num)),
    glue (dod_skin0_C60 _ fun _ => one_pos) (dodGP 0 1 (by norm_num)),
    glue (dod_skin1_C240 _ fun _ => one_pos) (dodGP 1 2 (by norm_num)),
    glue (dod_skin2_C540 _ fun _ => one_pos) (dodGP 2 3 (by norm_num)),
    glue (dod_skin3_C960 _ fun _ => one_pos) (dodGP 3 4 (by norm_num))⟩

/-- There is a closed fan of `N` cones in `ℝ³` whose body (skin 0) has the bond network of GP(h, k). -/
def HasBodyGP (h k : ℤ) (N : ℕ) : Prop :=
  ∃ s : Fin N → Fin 3 → Pt3, (∃ partner σ σ', ClosedFan s partner σ σ') ∧ Nonempty (bondGraph s 0 ≃g gpNet h k N)

/-- **Theorem 8 (b), five classes**: sets of heptahedra whose bodies have the networks of C60 = GP(1,1), C80 = GP(2,0),
C140 = GP(2,1), C260 = GP(3,1) and C380 = GP(3,2), the chiral ones included, from explicit convex solids. -/
theorem class_bodies : HasBodyGP 1 1 60 ∧ HasBodyGP 2 0 80 ∧ HasBodyGP 2 1 140 ∧ HasBodyGP 3 1 260 ∧ HasBodyGP 3 2 380 :=
  ⟨⟨_, ⟨_, _, _, c11_closedFan (fun _ => 1) fun _ => one_pos⟩, c11_body_GP _ fun _ => one_pos⟩,
    ⟨_, ⟨_, _, _, c20_closedFan (fun _ => 1) fun _ => one_pos⟩, c20_body_GP _ fun _ => one_pos⟩,
    ⟨_, ⟨_, _, _, c21_closedFan (fun _ => 1) fun _ => one_pos⟩, c21_body_GP _ fun _ => one_pos⟩,
    ⟨_, ⟨_, _, _, c31_closedFan (fun _ => 1) fun _ => one_pos⟩, c31_body_GP _ fun _ => one_pos⟩,
    ⟨_, ⟨_, _, _, c32_closedFan (fun _ => 1) fun _ => one_pos⟩, c32_body_GP _ fun _ => one_pos⟩⟩

end DictoHeptahedraProof
