module

public import Mathlib
public import DictoHeptahedra.IsoDefs
public import DictoHeptahedra.IsoData
public import DictoHeptahedra.GCOps

@[expose] public section

/-!
# Skins 0 to 3 of the two builds are the Goldberg cages C20, C80, C180, C320 and C60, C240, C540, C960

The Goldberg graphs are built from coordinates (`GPGraphs.lean`); the faces tables are checked against their definition by
the kernel (`dodPoly_ok`, `tiPoly_ok`); each isomorphism certificate (a permutation found by search) is checked by the kernel
(`isoOk`), and `iso_of_check` turns it into an isomorphism of graphs. With Claude (Anthropic).
-/

namespace DictoHeptahedraProof

theorem dodPoly_ok : dodPoly.facesOk = true ∧ dodPoly.nv = 20 ∧ dodPoly.nf = 12 ∧ dodPoly.nch = 80 := by
  decide +kernel

theorem tiPoly_ok : tiPoly.facesOk = true ∧ tiPoly.nv = 60 ∧ tiPoly.nf = 32 ∧ tiPoly.nch = 240 := by
  decide +kernel

/-- GP(1,0) = C20, the graph of the dodecahedron. -/
def gpC20 : SimpleGraph (Fin 20) := listGraph 20 dodPoly.nbrs

/-- GP(2,0) = C80, the chamfered dodecahedron. -/
def gpC80 : SimpleGraph (Fin 80) := listGraph 80 dodPoly.chNbrs

/-- GP(1,1) = C60, the graph of the truncated icosahedron. -/
def gpC60 : SimpleGraph (Fin 60) := listGraph 60 tiPoly.nbrs

/-- GP(2,2) = C240, the chamfered truncated icosahedron. -/
def gpC240 : SimpleGraph (Fin 240) := listGraph 240 tiPoly.chNbrs

theorem isoI0_check : isoOk icoData 20 0 (by norm_num) (20 * (0 + 1) ^ 2) dodPoly.nbrs piI0 piInvI0 = true := by
  decide +kernel

theorem isoI1_check : isoOk icoData 20 1 (by norm_num) (20 * (1 + 1) ^ 2) dodPoly.chNbrs piI1 piInvI1 = true := by
  decide +kernel

theorem isoD0_check : isoOk dodData 60 0 (by norm_num) (60 * (0 + 1) ^ 2) tiPoly.nbrs piD0 piInvD0 = true := by
  decide +kernel

theorem isoD1_check_b0 : (List.range' (0 * 40) 40).all (isoT dodData 60 1 (by norm_num) (60 * (1 + 1) ^ 2) tiPoly.chNbrs piD1 piInvD1) = true := by decide +kernel

theorem isoD1_check_b1 : (List.range' (1 * 40) 40).all (isoT dodData 60 1 (by norm_num) (60 * (1 + 1) ^ 2) tiPoly.chNbrs piD1 piInvD1) = true := by decide +kernel

theorem isoD1_check_b2 : (List.range' (2 * 40) 40).all (isoT dodData 60 1 (by norm_num) (60 * (1 + 1) ^ 2) tiPoly.chNbrs piD1 piInvD1) = true := by decide +kernel

theorem isoD1_check_b3 : (List.range' (3 * 40) 40).all (isoT dodData 60 1 (by norm_num) (60 * (1 + 1) ^ 2) tiPoly.chNbrs piD1 piInvD1) = true := by decide +kernel

theorem isoD1_check_b4 : (List.range' (4 * 40) 40).all (isoT dodData 60 1 (by norm_num) (60 * (1 + 1) ^ 2) tiPoly.chNbrs piD1 piInvD1) = true := by decide +kernel

theorem isoD1_check_b5 : (List.range' (5 * 40) 40).all (isoT dodData 60 1 (by norm_num) (60 * (1 + 1) ^ 2) tiPoly.chNbrs piD1 piInvD1) = true := by decide +kernel

theorem isoD1_check : isoOk dodData 60 1 (by norm_num) (60 * (1 + 1) ^ 2) tiPoly.chNbrs piD1 piInvD1 = true := by
  unfold isoOk
  exact
    all_range_of_blocks _ (60 * (1 + 1) ^ 2) 40 (by norm_num) fun j hj => by
      have hj' : j < 6 := by first | omega | (norm_num at hj; omega)
      interval_cases j
      · exact isoD1_check_b0
      · exact isoD1_check_b1
      · exact isoD1_check_b2
      · exact isoD1_check_b3
      · exact isoD1_check_b4
      · exact isoD1_check_b5

/-- **Icosahedron build, skin 0 (the body): its bond network is C20 = GP(1,0).** -/
theorem ico_skin0_C20 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps icoData 20 lam) 0 ≃g gpC20) :=
  iso_of_check (ico_closedFan lam hlam) (by norm_num) 0 _ _ _ isoI0_check

/-- **Icosahedron build, skin 1: C80 = GP(2,0).** -/
theorem ico_skin1_C80 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps icoData 20 lam) 1 ≃g gpC80) :=
  iso_of_check (ico_closedFan lam hlam) (by norm_num) 1 _ _ _ isoI1_check

/-- **Dodecahedron build, skin 0 (the body): C60 = GP(1,1).** -/
theorem dod_skin0_C60 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps dodData 60 lam) 0 ≃g gpC60) :=
  iso_of_check (dod_closedFan lam hlam) (by norm_num) 0 _ _ _ isoD0_check

/-- **Dodecahedron build, skin 1: C240 = GP(2,2).** -/
theorem dod_skin1_C240 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps dodData 60 lam) 1 ≃g gpC240) :=
  iso_of_check (dod_closedFan lam hlam) (by norm_num) 1 _ _ _ isoD1_check

/-! ## Skins 2 and 3: C180, C540 (leapfrog), C320, C960 (chamfer) -/

set_option maxRecDepth 100000

/-- A list equality from its length and blocks of entries (each block its own declaration). -/
lemma list_eq_of_blocks (L L' : List (List ℕ)) (B : ℕ) (hB : 0 < B) (hlen : L.length = L'.length)
    (h : ∀ j, j * B < L'.length →
      (List.range' (j * B) B).all (fun i => decide (L.getD i [] = L'.getD i [])) = true) : L = L' := by
  have hall := all_range_of_blocks (fun i => decide (L.getD i [] = L'.getD i [])) L'.length B hB h
  rw [List.all_eq_true] at hall
  apply List.ext_getElem hlen
  intro i h1 h2
  have hi := hall i (List.mem_range.mpr h2)
  simp only [decide_eq_true_eq] at hi
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hi

lemma pg_eq_of_parts (G H : PG) (hn : G.n = H.n) (hnb : G.nb = H.nb) (hf : G.faces = H.faces) : G = H := by
  cases G; cases H; simp_all

theorem pg20_eq : dodPG = pgT20 := by decide +kernel
theorem pg60_eq : tiPG = pgT60 := by decide +kernel
theorem pg80_eq : PG.chamfer pgT20 = pgT80 := by decide +kernel
theorem pg320_eq : PG.chamfer pgT80 = pgT320 := by decide +kernel
theorem pg240_eq : PG.chamfer pgT60 = pgT240 := by decide +kernel
theorem pg960_eq_nb_b0 : (List.range' (0 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b1 : (List.range' (1 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b2 : (List.range' (2 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b3 : (List.range' (3 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b4 : (List.range' (4 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b5 : (List.range' (5 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b6 : (List.range' (6 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b7 : (List.range' (7 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b8 : (List.range' (8 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b9 : (List.range' (9 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b10 : (List.range' (10 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b11 : (List.range' (11 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b12 : (List.range' (12 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b13 : (List.range' (13 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b14 : (List.range' (14 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b15 : (List.range' (15 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b16 : (List.range' (16 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b17 : (List.range' (17 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b18 : (List.range' (18 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b19 : (List.range' (19 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b20 : (List.range' (20 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b21 : (List.range' (21 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b22 : (List.range' (22 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b23 : (List.range' (23 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b24 : (List.range' (24 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b25 : (List.range' (25 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b26 : (List.range' (26 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b27 : (List.range' (27 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b28 : (List.range' (28 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b29 : (List.range' (29 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b30 : (List.range' (30 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b31 : (List.range' (31 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b32 : (List.range' (32 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b33 : (List.range' (33 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b34 : (List.range' (34 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b35 : (List.range' (35 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b36 : (List.range' (36 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b37 : (List.range' (37 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b38 : (List.range' (38 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b39 : (List.range' (39 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b40 : (List.range' (40 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b41 : (List.range' (41 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b42 : (List.range' (42 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b43 : (List.range' (43 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b44 : (List.range' (44 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b45 : (List.range' (45 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b46 : (List.range' (46 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_b47 : (List.range' (47 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).nb.getD i [] = pgT960.nb.getD i [])) = true := by decide +kernel

theorem pg960_eq_nb_len : (PG.chamfer pgT240).nb.length = pgT960.nb.length := by decide +kernel

theorem pg960_eq_nb_len' : pgT960.nb.length = 960 := by decide +kernel

theorem pg960_eq_nb : (PG.chamfer pgT240).nb = pgT960.nb :=
  list_eq_of_blocks _ _ 20 (by norm_num) pg960_eq_nb_len fun j hj => by
    rw [pg960_eq_nb_len'] at hj
    have hj' : j < 48 := by omega
    interval_cases j
    · exact pg960_eq_nb_b0
    · exact pg960_eq_nb_b1
    · exact pg960_eq_nb_b2
    · exact pg960_eq_nb_b3
    · exact pg960_eq_nb_b4
    · exact pg960_eq_nb_b5
    · exact pg960_eq_nb_b6
    · exact pg960_eq_nb_b7
    · exact pg960_eq_nb_b8
    · exact pg960_eq_nb_b9
    · exact pg960_eq_nb_b10
    · exact pg960_eq_nb_b11
    · exact pg960_eq_nb_b12
    · exact pg960_eq_nb_b13
    · exact pg960_eq_nb_b14
    · exact pg960_eq_nb_b15
    · exact pg960_eq_nb_b16
    · exact pg960_eq_nb_b17
    · exact pg960_eq_nb_b18
    · exact pg960_eq_nb_b19
    · exact pg960_eq_nb_b20
    · exact pg960_eq_nb_b21
    · exact pg960_eq_nb_b22
    · exact pg960_eq_nb_b23
    · exact pg960_eq_nb_b24
    · exact pg960_eq_nb_b25
    · exact pg960_eq_nb_b26
    · exact pg960_eq_nb_b27
    · exact pg960_eq_nb_b28
    · exact pg960_eq_nb_b29
    · exact pg960_eq_nb_b30
    · exact pg960_eq_nb_b31
    · exact pg960_eq_nb_b32
    · exact pg960_eq_nb_b33
    · exact pg960_eq_nb_b34
    · exact pg960_eq_nb_b35
    · exact pg960_eq_nb_b36
    · exact pg960_eq_nb_b37
    · exact pg960_eq_nb_b38
    · exact pg960_eq_nb_b39
    · exact pg960_eq_nb_b40
    · exact pg960_eq_nb_b41
    · exact pg960_eq_nb_b42
    · exact pg960_eq_nb_b43
    · exact pg960_eq_nb_b44
    · exact pg960_eq_nb_b45
    · exact pg960_eq_nb_b46
    · exact pg960_eq_nb_b47

theorem pg960_eq_faces_b0 : (List.range' (0 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b1 : (List.range' (1 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b2 : (List.range' (2 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b3 : (List.range' (3 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b4 : (List.range' (4 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b5 : (List.range' (5 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b6 : (List.range' (6 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b7 : (List.range' (7 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b8 : (List.range' (8 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b9 : (List.range' (9 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b10 : (List.range' (10 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b11 : (List.range' (11 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b12 : (List.range' (12 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b13 : (List.range' (13 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b14 : (List.range' (14 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b15 : (List.range' (15 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b16 : (List.range' (16 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b17 : (List.range' (17 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b18 : (List.range' (18 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b19 : (List.range' (19 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b20 : (List.range' (20 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b21 : (List.range' (21 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b22 : (List.range' (22 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b23 : (List.range' (23 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_b24 : (List.range' (24 * 20) 20).all (fun i => decide ((PG.chamfer pgT240).faces.getD i [] = pgT960.faces.getD i [])) = true := by decide +kernel

theorem pg960_eq_faces_len : (PG.chamfer pgT240).faces.length = pgT960.faces.length := by decide +kernel

theorem pg960_eq_faces_len' : pgT960.faces.length = 482 := by decide +kernel

theorem pg960_eq_faces : (PG.chamfer pgT240).faces = pgT960.faces :=
  list_eq_of_blocks _ _ 20 (by norm_num) pg960_eq_faces_len fun j hj => by
    rw [pg960_eq_faces_len'] at hj
    have hj' : j < 25 := by omega
    interval_cases j
    · exact pg960_eq_faces_b0
    · exact pg960_eq_faces_b1
    · exact pg960_eq_faces_b2
    · exact pg960_eq_faces_b3
    · exact pg960_eq_faces_b4
    · exact pg960_eq_faces_b5
    · exact pg960_eq_faces_b6
    · exact pg960_eq_faces_b7
    · exact pg960_eq_faces_b8
    · exact pg960_eq_faces_b9
    · exact pg960_eq_faces_b10
    · exact pg960_eq_faces_b11
    · exact pg960_eq_faces_b12
    · exact pg960_eq_faces_b13
    · exact pg960_eq_faces_b14
    · exact pg960_eq_faces_b15
    · exact pg960_eq_faces_b16
    · exact pg960_eq_faces_b17
    · exact pg960_eq_faces_b18
    · exact pg960_eq_faces_b19
    · exact pg960_eq_faces_b20
    · exact pg960_eq_faces_b21
    · exact pg960_eq_faces_b22
    · exact pg960_eq_faces_b23
    · exact pg960_eq_faces_b24

theorem pg960_eq_n : (PG.chamfer pgT240).n = pgT960.n := by decide +kernel

theorem pg960_eq : PG.chamfer pgT240 = pgT960 :=
  pg_eq_of_parts _ _ pg960_eq_n pg960_eq_nb pg960_eq_faces
theorem pg180_eq : PG.leapfrog pgT60 = pgT180 := by decide +kernel
theorem pg540_eq_nb_b0 : (List.range' (0 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b1 : (List.range' (1 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b2 : (List.range' (2 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b3 : (List.range' (3 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b4 : (List.range' (4 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b5 : (List.range' (5 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b6 : (List.range' (6 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b7 : (List.range' (7 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b8 : (List.range' (8 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b9 : (List.range' (9 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b10 : (List.range' (10 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b11 : (List.range' (11 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b12 : (List.range' (12 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b13 : (List.range' (13 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b14 : (List.range' (14 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b15 : (List.range' (15 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b16 : (List.range' (16 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b17 : (List.range' (17 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b18 : (List.range' (18 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b19 : (List.range' (19 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b20 : (List.range' (20 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b21 : (List.range' (21 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b22 : (List.range' (22 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b23 : (List.range' (23 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b24 : (List.range' (24 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b25 : (List.range' (25 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_b26 : (List.range' (26 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).nb.getD i [] = pgT540.nb.getD i [])) = true := by decide +kernel

theorem pg540_eq_nb_len : (PG.leapfrog pgT180).nb.length = pgT540.nb.length := by decide +kernel

theorem pg540_eq_nb_len' : pgT540.nb.length = 540 := by decide +kernel

theorem pg540_eq_nb : (PG.leapfrog pgT180).nb = pgT540.nb :=
  list_eq_of_blocks _ _ 20 (by norm_num) pg540_eq_nb_len fun j hj => by
    rw [pg540_eq_nb_len'] at hj
    have hj' : j < 27 := by omega
    interval_cases j
    · exact pg540_eq_nb_b0
    · exact pg540_eq_nb_b1
    · exact pg540_eq_nb_b2
    · exact pg540_eq_nb_b3
    · exact pg540_eq_nb_b4
    · exact pg540_eq_nb_b5
    · exact pg540_eq_nb_b6
    · exact pg540_eq_nb_b7
    · exact pg540_eq_nb_b8
    · exact pg540_eq_nb_b9
    · exact pg540_eq_nb_b10
    · exact pg540_eq_nb_b11
    · exact pg540_eq_nb_b12
    · exact pg540_eq_nb_b13
    · exact pg540_eq_nb_b14
    · exact pg540_eq_nb_b15
    · exact pg540_eq_nb_b16
    · exact pg540_eq_nb_b17
    · exact pg540_eq_nb_b18
    · exact pg540_eq_nb_b19
    · exact pg540_eq_nb_b20
    · exact pg540_eq_nb_b21
    · exact pg540_eq_nb_b22
    · exact pg540_eq_nb_b23
    · exact pg540_eq_nb_b24
    · exact pg540_eq_nb_b25
    · exact pg540_eq_nb_b26

theorem pg540_eq_faces_b0 : (List.range' (0 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b1 : (List.range' (1 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b2 : (List.range' (2 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b3 : (List.range' (3 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b4 : (List.range' (4 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b5 : (List.range' (5 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b6 : (List.range' (6 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b7 : (List.range' (7 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b8 : (List.range' (8 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b9 : (List.range' (9 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b10 : (List.range' (10 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b11 : (List.range' (11 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b12 : (List.range' (12 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_b13 : (List.range' (13 * 20) 20).all (fun i => decide ((PG.leapfrog pgT180).faces.getD i [] = pgT540.faces.getD i [])) = true := by decide +kernel

theorem pg540_eq_faces_len : (PG.leapfrog pgT180).faces.length = pgT540.faces.length := by decide +kernel

theorem pg540_eq_faces_len' : pgT540.faces.length = 272 := by decide +kernel

theorem pg540_eq_faces : (PG.leapfrog pgT180).faces = pgT540.faces :=
  list_eq_of_blocks _ _ 20 (by norm_num) pg540_eq_faces_len fun j hj => by
    rw [pg540_eq_faces_len'] at hj
    have hj' : j < 14 := by omega
    interval_cases j
    · exact pg540_eq_faces_b0
    · exact pg540_eq_faces_b1
    · exact pg540_eq_faces_b2
    · exact pg540_eq_faces_b3
    · exact pg540_eq_faces_b4
    · exact pg540_eq_faces_b5
    · exact pg540_eq_faces_b6
    · exact pg540_eq_faces_b7
    · exact pg540_eq_faces_b8
    · exact pg540_eq_faces_b9
    · exact pg540_eq_faces_b10
    · exact pg540_eq_faces_b11
    · exact pg540_eq_faces_b12
    · exact pg540_eq_faces_b13

theorem pg540_eq_n : (PG.leapfrog pgT180).n = pgT540.n := by decide +kernel

theorem pg540_eq : PG.leapfrog pgT180 = pgT540 :=
  pg_eq_of_parts _ _ pg540_eq_n pg540_eq_nb pg540_eq_faces

theorem isoI2_check : isoOk icoData 20 2 (by norm_num) (20 * (2 + 1) ^ 2) pgT180.nbrs piI2 piInvI2 = true := by
  decide +kernel

theorem isoI3_check_b0 : (List.range' (0 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check_b1 : (List.range' (1 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check_b2 : (List.range' (2 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check_b3 : (List.range' (3 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check_b4 : (List.range' (4 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check_b5 : (List.range' (5 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check_b6 : (List.range' (6 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check_b7 : (List.range' (7 * 40) 40).all (isoT icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3) = true := by decide +kernel

theorem isoI3_check : isoOk icoData 20 3 (by norm_num) (20 * (3 + 1) ^ 2) pgT320.nbrs piI3 piInvI3 = true := by
  unfold isoOk
  exact
    all_range_of_blocks _ (20 * (3 + 1) ^ 2) 40 (by norm_num) fun j hj => by
      have hj' : j < 8 := by first | omega | (norm_num at hj; omega)
      interval_cases j
      · exact isoI3_check_b0
      · exact isoI3_check_b1
      · exact isoI3_check_b2
      · exact isoI3_check_b3
      · exact isoI3_check_b4
      · exact isoI3_check_b5
      · exact isoI3_check_b6
      · exact isoI3_check_b7

theorem isoD2_check_b0 : (List.range' (0 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b1 : (List.range' (1 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b2 : (List.range' (2 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b3 : (List.range' (3 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b4 : (List.range' (4 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b5 : (List.range' (5 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b6 : (List.range' (6 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b7 : (List.range' (7 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b8 : (List.range' (8 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b9 : (List.range' (9 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b10 : (List.range' (10 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check_b11 : (List.range' (11 * 45) 45).all (isoT dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2) = true := by decide +kernel

theorem isoD2_check : isoOk dodData 60 2 (by norm_num) (60 * (2 + 1) ^ 2) pgT540.nbrs piD2 piInvD2 = true := by
  unfold isoOk
  exact
    all_range_of_blocks _ (60 * (2 + 1) ^ 2) 45 (by norm_num) fun j hj => by
      have hj' : j < 12 := by first | omega | (norm_num at hj; omega)
      interval_cases j
      · exact isoD2_check_b0
      · exact isoD2_check_b1
      · exact isoD2_check_b2
      · exact isoD2_check_b3
      · exact isoD2_check_b4
      · exact isoD2_check_b5
      · exact isoD2_check_b6
      · exact isoD2_check_b7
      · exact isoD2_check_b8
      · exact isoD2_check_b9
      · exact isoD2_check_b10
      · exact isoD2_check_b11

theorem isoD3_check_b0 : (List.range' (0 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b1 : (List.range' (1 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b2 : (List.range' (2 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b3 : (List.range' (3 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b4 : (List.range' (4 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b5 : (List.range' (5 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b6 : (List.range' (6 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b7 : (List.range' (7 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b8 : (List.range' (8 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b9 : (List.range' (9 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b10 : (List.range' (10 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b11 : (List.range' (11 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b12 : (List.range' (12 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b13 : (List.range' (13 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b14 : (List.range' (14 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b15 : (List.range' (15 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b16 : (List.range' (16 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b17 : (List.range' (17 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b18 : (List.range' (18 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b19 : (List.range' (19 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b20 : (List.range' (20 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b21 : (List.range' (21 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b22 : (List.range' (22 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check_b23 : (List.range' (23 * 40) 40).all (isoT dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3) = true := by decide +kernel

theorem isoD3_check : isoOk dodData 60 3 (by norm_num) (60 * (3 + 1) ^ 2) pgT960.nbrs piD3 piInvD3 = true := by
  unfold isoOk
  exact
    all_range_of_blocks _ (60 * (3 + 1) ^ 2) 40 (by norm_num) fun j hj => by
      have hj' : j < 24 := by first | omega | (norm_num at hj; omega)
      interval_cases j
      · exact isoD3_check_b0
      · exact isoD3_check_b1
      · exact isoD3_check_b2
      · exact isoD3_check_b3
      · exact isoD3_check_b4
      · exact isoD3_check_b5
      · exact isoD3_check_b6
      · exact isoD3_check_b7
      · exact isoD3_check_b8
      · exact isoD3_check_b9
      · exact isoD3_check_b10
      · exact isoD3_check_b11
      · exact isoD3_check_b12
      · exact isoD3_check_b13
      · exact isoD3_check_b14
      · exact isoD3_check_b15
      · exact isoD3_check_b16
      · exact isoD3_check_b17
      · exact isoD3_check_b18
      · exact isoD3_check_b19
      · exact isoD3_check_b20
      · exact isoD3_check_b21
      · exact isoD3_check_b22
      · exact isoD3_check_b23

/-- **Icosahedron build, skin 2: C180 = GP(3,0).** -/
theorem ico_skin2_C180 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps icoData 20 lam) 2 ≃g gpC180) := by
  have h := iso_of_check (ico_closedFan lam hlam) (by norm_num) 2 _ _ _ isoI2_check
  have e : PG.leapfrog tiPG = pgT180 := by rw [pg60_eq, pg180_eq]
  unfold gpC180
  rw [e]
  exact h

/-- **Icosahedron build, skin 3: C320 = GP(4,0).** -/
theorem ico_skin3_C320 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps icoData 20 lam) 3 ≃g gpC320) := by
  have h := iso_of_check (ico_closedFan lam hlam) (by norm_num) 3 _ _ _ isoI3_check
  have e : PG.chamfer (PG.chamfer dodPG) = pgT320 := by rw [pg20_eq, pg80_eq, pg320_eq]
  unfold gpC320
  rw [e]
  exact h

/-- **Dodecahedron build, skin 2: C540 = GP(3,3).** -/
theorem dod_skin2_C540 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps dodData 60 lam) 2 ≃g gpC540) := by
  have h := iso_of_check (dod_closedFan lam hlam) (by norm_num) 2 _ _ _ isoD2_check
  have e : PG.leapfrog (PG.leapfrog tiPG) = pgT540 := by rw [pg60_eq, pg180_eq, pg540_eq]
  unfold gpC540
  rw [e]
  exact h

/-- **Dodecahedron build, skin 3: C960 = GP(4,4).** -/
theorem dod_skin3_C960 (lam : ℕ → ℝ) (hlam : ∀ v, 0 < lam v) :
    Nonempty (bondGraph (bSteps dodData 60 lam) 3 ≃g gpC960) := by
  have h := iso_of_check (dod_closedFan lam hlam) (by norm_num) 3 _ _ _ isoD3_check
  have e : PG.chamfer (PG.chamfer tiPG) = pgT960 := by rw [pg60_eq, pg240_eq, pg960_eq]
  unfold gpC960
  rw [e]
  exact h

end DictoHeptahedraProof
