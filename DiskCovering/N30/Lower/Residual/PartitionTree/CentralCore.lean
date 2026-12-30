module

public import DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso

/-!
Unconditional central-core reconstruction (`CentralCoreRealized`) for the **3 remaining
core graph types** of `N30` residual (`k3Tree`), plus verified `native_decide` core-form
tables and top-level exclusion theorems for all 4 families of `PartitionTree.FaceIso`:

1. **`d = 3, f = 0` (`P_3` path on 3 deep vertices)**:
   - `d3_f0_centralCore_realized_of_hShell` (zero `deepMap`, zero `hDDD0`, zero chord premise).
   - Covers `K5` bundles `pt ∈ {27, 28, 34, 35}` (`sid = 33, 34` in `H[1..3, 6..10]`).
2. **`d = 4, cSS = 0, f = 2` (`K_4 - e`, 4-cycle with 1 internal Voronoi chord)**:
   - `d4_cSS0_f2_centralCore_realized_dichotomy` proves `dds = 4`, `ddd = 2`, 4 distinct
     deep vertices `(z0, z1, z2, z3)` (via `interior_degree_ge_four`), and the exact
     mutually-exclusive chord dichotomy:
     - `VoronoiAdjacent D.center z0 z2` → `d4f2Template K p0 p1 p2 p3` at shift `sh`
     - `VoronoiAdjacent D.center z1 z3` → `d4f2Template K 0 (p2 - p1) (p3 - p1) (p0 + K - p1)`
       at shift `sh + p1` (twin skeleton: `311↔313`, `314↔318`, `303↔316`, `304↔315`,
       `305↔319`, `312↔mirror(312)`, `183↔184`, `178↔185`).
   - Covers `PhysPart00[0..2]` (`46/206`), `candB17` (`369/369`), `cand11[0..10, 16..20]`
     (`16/21`), and `K5` `pt ∈ {6, 8}`.
3. **`d = 4, cSS = 1, f = 2` (`cand11[11..15]`, single shell ear + `K_4 - e`)**:
   - `d4_cSS1_f2_centralCore_realized_dichotomy` derives `(pureShellSites D).card = 1` from
     `singlePocketCount D = 1 ∧ doublePocketCount D = 0` (`pureShell_pocket_conservation_of_cover`),
     identifies the unique ear face `((e+K-1)%K, e, (e+1)%K) ∈ sssFaces D`, contracts onto the
     `(K - 1)`-vertex `deepRingEdges` cycle, and proves the exact `z0z2` vs `z1z3` chord dichotomy.
   - Covers `cand11[11..15]` (`5/21`).
4. **Top-level exclusions + verified core-form tables (`native_decide`)**:
   - `physPart00_all7_coreForm_ok` (`7/7`, `206/206` triangulations),
   - `cand11_all21_coreForm_and_edges_ok` (`11/11`, `21/21` `FAM_07` leaves incl. `cSS = 1`),
   - `candB17_all369_coreForm_ok` (`physLeaf[5,6,7,8,9,12,13]` + `H[14]` + `H[17]`, `369/369`),
   - `k5Nine_all335_coreForm_ok` (`H[0..17]` + `S[0..2]`, `335/335`),
   - `d4_chord_twin_pairs_ok` (exact chord-flip twin pairing),
   - `physPart00_all7_excluded_unconditional`, `cand11_all21_excluded_unconditional`,
     `candB17_all369_excluded_unconditional`, and `k5Nine_all335_excluded_unconditional`.

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices directedEdges directed_edge_unique
   directed_edge_owners)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent touch_iff)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (edge_has_face)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (SimpleCycle exists_simpleCycle finRotate_val outgoing incoming)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (CandidateLeaf candidateLeaf)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount interior_degree_ge_four adjacent_of_face site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites pureShellSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount oooBoundaryEdges siteDegree
   disjoint_shell_deep disjoint_boundary_shell
   ShellSites_subset_interior DeepSites_subset_interior
   ShellSites_card DeepSites_card shell_union_deep_eq_interior
   deep_site_degree_split deepShellSites deepDegree shellNeighborDegree
   boundaryEdgeApex boundaryEdgeApex_mem_boundary_or_shell boundaryEdgeFace_val)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (ddsFaces dssFaces dddFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData centralPatch_size_eq_shellCount centralPatch_size_pos
   centralFaces centralFaces_card_eq shellRing supIdx
   k1VertexEquiv k1VertexEquiv_shell k1VertexEquiv_deep
   k1FullFaces orient_pos_of_directedEdges_eq
   checkFacesEdgesInCandidateLeafIso clean_face_partition ssoFaces sooFacesClean)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (SkelMeta LeafObligation PhysWordTri PhysLeafCert validatePartitionTree)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (checkPhysTriEdgeIncidence checkPhysTriEdgeIncidence_props checkPhysTriMatchesK1Faces
   physTriFaceTriple)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction (findSkelBySid)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover canonicalDihedralWord canonicalDihedralHShell)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring (oooBoundaryEdges_empty_of_counts_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (deep_edge_face_double_count)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deep_euler_of_connected deepRingEdges DeepRingStarData deepRingEdges_star_data
   deepRingEdges_balanced_nonempty deepRingEdges_cycle_covers_all)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves (physLeafTolDefault7)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace HermitianCert checkK1FaceIso)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter (ptreeK5BundleIdxs)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract (sssFaces)
open DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
  (physPart00Owners globalOracleAllHermitianPayloads)
open DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
  (wordOfFaces candLeafWord obPosWords dihWords physPart00_all7_find_tri)
open DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch (physPart00OwnerPairs)
open DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
  (C30 optReflectCover optReflectCover_m optReflectCover_B optReflectCover_deepCount
   optReflectCover_residualTarget optReflectCover_attachedLeafCount
   optReflectCover_singleEarCount optReflectCover_quadCapCount
   optReflectCover_oooBoundaryEdges_empty optReflectCover_singlePocketCount
   optReflectCover_doublePocketCount
   rotatePatch shellRing_rotatePatch_eq_dihedral extractedHShell_rotatePatch_eq
   shiftedK1Faces k1_central_of_directed_bij CentralCoreRealized
   physLeaf_onlineSum_excluded_of_rotatedPatch
   cand11_excluded_of_rotatedPatch
   k5_hermitian_iso_excluded_of_rotatedPatch k5_schur_excluded_of_rotatedPatch
   triFacesOfPhys hShellOfFaces sortedDeepDegsOfFaces centralFacesOfTri
   isK1FullForm checkPairedDihMatch expectedDeepDegs candB17PhysLeafIdxsFixed
   sameCycTriB sameUnorderedTriB checkD3F1CentralForm d3_f1_centralCore_realized_of_hShell
   physPart00_all7_paired_k1_ok checkPhysPart00All7PairedK1 cand11_all21_paired_k1_ok
   candB17_all369_paired_k1_ok k5Nine_all335_paired_k1_ok
   candB17_excluded_of_physLeaf5_13_or_H14_H17 candB17_all369_find_paired
   physPart00_all7_excluded_of_core_iso cand11_all21_excluded_of_core_iso
   k5Nine_all335_excluded_of_core_iso)

open scoped BigOperators Classical

@[expose] public section

/-! ## Section 0: Shared Clean-Ring, Orientation, and Universal Deep-Coverage Helpers -/

private lemma dir_of_two_verts (D : C30) (f : D.Face) {a b c : Fin D.m}
    (h1 : (a, b) ∈ directedEdges (positiveTriangle f)) (hc : c ∈ f.val)
    (hca : c ≠ a) (hcb : c ≠ b) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} := by
  let t := positiveTriangle f
  have hmem (x : Fin D.m) (hx : x ∈ f.val) : x = t.a ∨ x = t.b ∨ x = t.c := by
    rw [← positiveTriangle_vertices f] at hx
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hx
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
  rcases hmem c hc with rfl | rfl | rfl <;>
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals try exact absurd ha.symm hca
  all_goals try exact absurd hb.symm hcb
  all_goals subst ha hb; unfold directedEdges; ext e; simp; tauto

private lemma dir_of_val_pair (D : C30) (f : D.Face) {a b c : Fin D.m}
    (hval : f.val = {a, b, c}) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} ∨
    directedEdges (positiveTriangle f) = {(a, c), (c, b), (b, a)} := by
  let t := positiveTriangle f
  have hmem (x : Fin D.m) (hx : x ∈ f.val) : x = t.a ∨ x = t.b ∨ x = t.c := by
    rw [← positiveTriangle_vertices f] at hx
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hx
  have hta := hmem a (by rw [hval]; simp)
  have htb := hmem b (by rw [hval]; simp)
  have htc := hmem c (by rw [hval]; simp)
  rcases hta with ha | ha | ha <;> rcases htb with hb | hb | hb <;> rcases htc with hc | hc | hc
  all_goals try exact absurd (ha.trans hb.symm) hab
  all_goals try exact absurd (hb.trans hc.symm) hbc
  all_goals try exact absurd (hc.trans ha.symm) hca
  · left; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · right; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · right; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · left; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · left; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · right; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto

private lemma face_val_of_dir {D : C30} {f : D.Face} {a b c : Fin D.m}
    (hd : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    f.val = {a, b, c} := by
  obtain ⟨_, _, ha, hb, hab, _, _, _⟩ :=
    directed_edge_owners D.normalizedCover f (by rw [hd]; exact Finset.mem_insert_self _ _)
  obtain ⟨_, _, _, hc, hbc, _, _, _⟩ := directed_edge_owners D.normalizedCover f
    (by rw [hd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨_, _, _, _, hca, _, _, _⟩ := directed_edge_owners D.normalizedCover f
    (by rw [hd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton, f.card]

private lemma sameCycTriB_spec {f g : TriFace} (h : sameCycTriB f g = true) :
    g = f ∨ g = (f.2.1, f.2.2, f.1) ∨ g = (f.2.2, f.1, f.2.1) := by
  unfold sameCycTriB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inr (Or.inr h3.symm)

private lemma dirSet_cyc {α : Type*} [DecidableEq α] (a b c : α) :
    ({(b, c), (c, a), (a, b)} : Finset (α × α)) = {(a, b), (b, c), (c, a)} ∧
    ({(c, a), (a, b), (b, c)} : Finset (α × α)) = {(a, b), (b, c), (c, a)} :=
  ⟨by ext x; simp; tauto, by ext x; simp; tauto⟩

private lemma cyc_val_eq {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, c, a} : Finset α) = {a, b, c} ∧ ({c, a, b} : Finset α) = {a, b, c} :=
  ⟨by ext x; simp; tauto, by ext x; simp; tauto⟩

private lemma dss_mem_central (D : C30) (f : D.Face) (hf : f ∈ dssFaces D) :
    f ∈ centralFaces D := by
  have h1 := (Finset.mem_filter.mp hf).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
  by_cases hzv : z = v
  · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
  · have hSub := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1
      (mem_neighbors.mpr (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv))
    rwa [shell_union_deep_eq_interior D] at hSub

private lemma dds_mem_central (D : C30) (f : D.Face) (hf : f ∈ ddsFaces D) :
    f ∈ centralFaces D := by
  have h2 := (Finset.mem_filter.mp hf).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
  by_cases hzv : z = v
  · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
  · have hSub := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1
      (mem_neighbors.mpr (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv))
    rwa [shell_union_deep_eq_interior D] at hSub

private lemma ddd_mem_central (D : C30) (f : D.Face) (hf : f ∈ dddFaces D) :
    f ∈ centralFaces D :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((mem_dddFaces_iff D f).mp hf).trans (DeepSites_subset_interior D)⟩

private lemma centralFaces_card_partition' (D : C30) :
    (centralFaces D).card =
      (sssFaces D).card + (dssFaces D).card + (ddsFaces D).card + (dddFaces D).card := by
  have hEq : centralFaces D = (sssFaces D ∪ dssFaces D) ∪ (ddsFaces D ∪ dddFaces D) := by
    ext f
    simp only [Finset.mem_union, sssFaces, dssFaces, ddsFaces, dddFaces,
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf
      have hle : (f.val ∩ DeepSites D).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans f.card.le
      interval_cases (f.val ∩ DeepSites D).card
      · exact Or.inl (Or.inl ⟨hf, rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((⟨hf, _⟩ | hc) | (hc | hc))
      · exact hf
      · exact dss_mem_central D f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · exact dds_mem_central D f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · exact ddd_mem_central D f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have hDisj (a b : ℕ) (hab : a ≠ b) (S1 S2 : Finset D.Face)
      (h1 : ∀ f ∈ S1, (f.val ∩ DeepSites D).card = a)
      (h2 : ∀ f ∈ S2, (f.val ∩ DeepSites D).card = b) : Disjoint S1 S2 :=
    Finset.disjoint_left.mpr fun f hf1 hf2 => hab ((h1 f hf1).symm.trans (h2 f hf2))
  rw [hEq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
  · ring
  · exact hDisj 2 3 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
      (fun f hf => (Finset.mem_filter.mp hf).2)
  · exact hDisj 0 1 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
      (fun f hf => (Finset.mem_filter.mp hf).2)
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hDisj 0 2 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2),
         hDisj 0 3 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2)⟩,
       Finset.disjoint_union_right.mpr
        ⟨hDisj 1 2 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2),
         hDisj 1 3 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2)⟩⟩

private lemma fOut_injective_of_star (D : C30) {C : SimpleCycle (deepRingEdges D)}
    (hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D)
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext) :
    Function.Injective (fun i : Fin C.length => (st i).fOut) := by
  intro i j hij; dsimp only at hij
  have hVal : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
      {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
    have h1 := (st i).fOut_val; rw [← hNext i] at h1
    have h2 := (st j).fOut_val; rw [← hNext j] at h2
    rw [← h1, ← h2, hij]
  have hiM : C.vertex i ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset (Fin D.m)) := by
    rw [← hVal]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hiM
  rcases hiM with hD | hEq | hSwap
  · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (hD ▸ (st j).vR_mem)).elim
  · exact C.vertex_injective hEq
  · have hiN : C.vertex (finRotate C.length i) ∈
        ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset (Fin D.m)) := by
      rw [← hVal]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiN
    rcases hiN with hD | hRev | hEqN
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (hD ▸ (st j).vR_mem)).elim
    · have hDirI : (C.vertex i, C.vertex (finRotate C.length i)) ∈
          directedEdges (positiveTriangle (st i).fOut) := by rw [hNext i]; exact (st i).fOut_dir
      have hDirJ : (C.vertex j, C.vertex (finRotate C.length j)) ∈
          directedEdges (positiveTriangle (st i).fOut) := by rw [hij, hNext j]; exact (st j).fOut_dir
      rw [← hSwap, ← hRev] at hDirJ
      exact (positive_no_reverse D.normalizedCover _ hDirI hDirJ).elim
    · have hBad := congrArg Fin.val ((C.vertex_injective hSwap).trans (C.vertex_injective hEqN).symm)
      rw [finRotate_val] at hBad
      have hL := i.isLt
      by_cases hlt : i.val + 1 < C.length
      · rw [Nat.mod_eq_of_lt hlt] at hBad; omega
      · rw [show i.val + 1 = C.length by omega, Nat.mod_self] at hBad; omega

private lemma face_of_adjacent (D : C30) {a b : Fin D.m} (h : VoronoiAdjacent D.center a b) :
    ∃ f : D.Face, a ∈ f.val ∧ b ∈ f.val := by
  let e := edgeOfAdjacent h
  obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half e
  have htc := (touch_iff f e).mpr ⟨hf1, hf2⟩
  exact ⟨f, htc (by simp [e, edgeOfAdjacent]), htc (by simp [e, edgeOfAdjacent])⟩

private lemma deep_mem_some_ddsV (D : C30) (hD4 : deepCount D ≤ 4)
    {C : SimpleCycle (deepRingEdges D)}
    (hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D)
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext)
    (hDssImg : Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D)
    (hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF)
    {z : Fin D.m} (hzD : z ∈ DeepSites D) :
    ∃ i : Fin C.length, z ∈ (st i).ddsV := by
  by_contra hNone
  push Not at hNone
  have hDeg := interior_degree_ge_four D (DeepSites_subset_interior D hzD)
  have hSub : neighbors D.center z ⊆ (DeepSites D).erase z := fun x hx => by
    have hadj := mem_neighbors.mp hx
    have hxI := (deep_site_degree_split D hzD).1 hx
    rcases Finset.mem_union.mp hxI with hxS | hxD
    · exfalso
      obtain ⟨f, hzF, hxF⟩ := face_of_adjacent D hadj
      have hge1 : 1 ≤ (f.val ∩ DeepSites D).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzF, hzD⟩⟩
      have hle2 : (f.val ∩ DeepSites D).card ≤ 2 := by
        have hSubF : f.val ∩ DeepSites D ⊆ f.val.erase x := fun y hy =>
          Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp (disjoint_shell_deep D)
            (e ▸ hxS) (Finset.mem_inter.mp hy).2, (Finset.mem_inter.mp hy).1⟩
        have hC := Finset.card_le_card hSubF
        rw [Finset.card_erase_of_mem hxF, f.card] at hC; omega
      interval_cases hc : (f.val ∩ DeepSites D).card
      · have hDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        rw [← hDssImg] at hDss
        obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hDss
        have hVal := (st i).fOut_val; rw [← hNext i, hiEq] at hVal; rw [hVal] at hzF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
        rcases hzF with hzR | hz1 | hz2
        · exact hNone i (hzR ▸ List.mem_of_getLast? (st i).ddsV_last)
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hz1 ▸ hS i) hzD
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hz2 ▸ hS _) hzD
      · have hDds : f ∈ ddsFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        obtain ⟨i, hiF, _⟩ := hDdsUniq f hDds
        obtain ⟨r, hr, hFr⟩ := List.getElem_of_mem hiF
        have hVal := (st i).ddsF_verts r hr; rw [hFr] at hVal; rw [hVal] at hzF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
        rcases hzF with hzS | hz1 | hz2
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hzS ▸ hS i) hzD
        · exact hNone i (hz1 ▸ List.getElem_mem _)
        · exact hNone i (hz2 ▸ List.getElem_mem _)
    · exact Finset.mem_erase.mpr ⟨hadj.1.symm, hxD⟩
  have hLe := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem hzD, DeepSites_card] at hLe
  change 4 ≤ (neighbors D.center z).card at hDeg; omega

private lemma ddsV_subset_ends {D : C30} {s : Fin D.m} (sq : DeepRingStarData D s)
    (hle1 : sq.ddsF.length ≤ 1) {z : Fin D.m} (hz : z ∈ sq.ddsV) :
    z = sq.vL ∨ z = sq.vR := by
  have hLen := sq.hLen
  match hV : sq.ddsV with
  | [] => rw [hV] at hz; simp at hz
  | [u] =>
    rw [hV] at hz; simp only [List.mem_singleton] at hz
    have hL := sq.ddsV_head; rw [hV] at hL; left; exact hz.trans (Option.some.inj hL)
  | [u, v] =>
    rw [hV] at hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have hL := sq.ddsV_head; rw [hV] at hL
    have hR := sq.ddsV_last; rw [hV] at hR
    exact hz.elim (fun h => Or.inl (h.trans (Option.some.inj hL)))
      (fun h => Or.inr (h.trans (Option.some.inj hR)))
  | _ :: _ :: _ :: _ => simp [hV] at hLen; omega

private lemma ddsV_subset_ends2 {D : C30} {s : Fin D.m} (sq : DeepRingStarData D s)
    (h2 : sq.ddsF.length = 2) {uMid : Fin D.m}
    (huM : sq.ddsV[1]'(by rw [sq.hLen]; omega) = uMid)
    {z : Fin D.m} (hz : z ∈ sq.ddsV) :
    z = sq.vL ∨ z = uMid ∨ z = sq.vR := by
  have hLen := sq.hLen
  match hV : sq.ddsV with
  | [u, v, w] =>
    rw [hV] at hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have hL := sq.ddsV_head; rw [hV] at hL
    have hR := sq.ddsV_last; rw [hV] at hR
    have hM : v = uMid := by simpa [hV] using huM
    rcases hz with rfl | rfl | rfl
    · exact Or.inl (Option.some.inj hL)
    · exact Or.inr (Or.inl hM)
    · exact Or.inr (Or.inr (Option.some.inj hR))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    have hV3 : sq.ddsV.length = 3 := by rw [sq.hLen, h2]
    simp [hV] at hV3

private theorem deepRing_base_props' (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30) :
    ∃ (C : SimpleCycle (deepRingEdges D)) (_ : ∀ i : Fin C.length, C.vertex i ∈ deepShellSites D)
      (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)),
      Finset.univ.image C.vertex = deepShellSites D ∧
      C.length = (deepShellSites D).card ∧
      4 ≤ C.length ∧
      (∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext) ∧
      (∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev) ∧
      (∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL) ∧
      Function.Injective (fun i : Fin C.length => (st i).fOut) ∧
      (∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF) ∧
      (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card ∧
      (ddsFaces D).card + (dddFaces D).card + 2 = 2 * deepCount D := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hBN := deepRingEdges_balanced_nonempty D hT hConn
  let C : SimpleCycle (deepRingEdges D) := Classical.choice (exists_simpleCycle hBN.1 hBN.2)
  have hCov := deepRingEdges_cycle_covers_all D hConn C
  have hCLen : C.length = (deepShellSites D).card := by
    have := congrArg Finset.card hCov.1
    rw [Finset.card_image_of_injective _ C.vertex_injective, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hDS (i : Fin C.length) : C.vertex i ∈ deepShellSites D := by
    rw [← hCov.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hS (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  let st (i : Fin C.length) : DeepRingStarData D (C.vertex i) :=
    deepRingEdges_star_data D hConn (C.vertex i) (hDS i)
  have hNext (i : Fin C.length) : C.vertex (finRotate C.length i) = (st i).sNext := by
    have hm : (C.vertex i, C.vertex (finRotate C.length i)) ∈ outgoing (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨C.edge_mem i, rfl⟩
    rw [(st i).out_eq, Finset.mem_singleton] at hm
    exact congrArg Prod.snd hm
  have hPrev (i : Fin C.length) : C.vertex ((finRotate C.length).symm i) = (st i).sPrev := by
    have hE : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ deepRingEdges D := by
      have h := C.edge_mem ((finRotate C.length).symm i)
      rwa [(finRotate C.length).apply_symm_apply i] at h
    have hm : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈
        incoming (deepRingEdges D) (C.vertex i) := Finset.mem_filter.mpr ⟨hE, rfl⟩
    rw [(st i).in_eq, Finset.mem_singleton] at hm
    exact congrArg Prod.fst hm
  have hFOutEq (i : Fin C.length) : (st i).fOut = (st (finRotate C.length i)).fIn := by
    have h1 : (C.vertex i, C.vertex (finRotate C.length i)) ∈
        directedEdges (positiveTriangle (st i).fOut) := by rw [hNext i]; exact (st i).fOut_dir
    have h2 : (C.vertex i, C.vertex (finRotate C.length i)) ∈
        directedEdges (positiveTriangle (st (finRotate C.length i)).fIn) := by
      have hP := hPrev (finRotate C.length i)
      rw [(finRotate C.length).symm_apply_apply i] at hP
      rw [hP]; exact (st (finRotate C.length i)).fIn_dir
    exact directed_edge_unique D.normalizedCover _ _ _ h1 h2
  have hVRL (i : Fin C.length) : (st i).vR = (st (finRotate C.length i)).vL := by
    have hSet : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
        {(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st (finRotate C.length i)).fIn_val
      have hP := hPrev (finRotate C.length i)
      rw [(finRotate C.length).symm_apply_apply i] at hP; rw [← hP] at h2
      rw [← h1, ← h2, hFOutEq i]
    have hRmem : (st i).vR ∈ ({(st (finRotate C.length i)).vL, C.vertex i,
        C.vertex (finRotate C.length i)} : Finset (Fin D.m)) := by rw [← hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
    rcases hRmem with hEq | h1 | h2
    · exact hEq
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (h1.symm ▸ hS i) (st i).vR_mem).elim
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D)
        (h2.symm ▸ hS (finRotate C.length i)) (st i).vR_mem).elim
  have hFOutInj := fOut_injective_of_star D hS hNext
  have hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF := by
    intro f hf
    have hCard := (Finset.mem_filter.mp hf).2
    have hSubS : (f.val \ DeepSites D).card = 1 := by
      have hC := congrArg Finset.card (Finset.sdiff_union_inter f.val (DeepSites D))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), f.card, hCard] at hC; omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hSubS
    have hsMem : s ∈ f.val \ DeepSites D := by rw [hsEq]; simp
    have hsF := (Finset.mem_sdiff.mp hsMem).1
    have hsND := (Finset.mem_sdiff.mp hsMem).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by rw [hCard]; omega)
    have hzs : z ≠ s := fun h => hsND (h ▸ (Finset.mem_inter.mp hz).2)
    have hadj := adjacent_of_face D f hzs (Finset.mem_inter.mp hz).1 hsF
    have hsI := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1 (mem_neighbors.mpr hadj)
    have hsDS : s ∈ deepShellSites D :=
      Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hsI).resolve_right hsND, z, (Finset.mem_inter.mp hz).2, hadj.symm⟩
    rw [← hCov.1] at hsDS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsDS
    refine ⟨i, ((st i).ddsF_iff f).mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hsF⟩, hf⟩), ?_⟩
    intro j hj
    have hInc := Finset.mem_inter.mp (((st j).ddsF_iff f).mp hj)
    have hMemS : C.vertex j ∈ f.val \ DeepSites D :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hInc.1).2, Finset.disjoint_left.mp (disjoint_shell_deep D) (hS j)⟩
    rw [hsEq, Finset.mem_singleton] at hMemS
    exact C.vertex_injective hMemS
  have hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card := by
    have hCardEq (i : Fin C.length) : (st i).ddsF.length = (st i).ddsF.toFinset.card :=
      (List.toFinset_card_of_nodup (st i).ddsF_nodup).symm
    simp_rw [hCardEq]
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.length)) : Set (Fin C.length))
        (fun i => (st i).ddsF.toFinset) := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun f hfi hfj => by
        obtain ⟨k, _, hkU⟩ := hDdsUniq f (Finset.mem_inter.mp (((st i).ddsF_iff f).mp (List.mem_toFinset.mp hfi))).2
        exact hij ((hkU i (List.mem_toFinset.mp hfi)).trans (hkU j (List.mem_toFinset.mp hfj)).symm)
    have hUn : Finset.univ.biUnion (fun i : Fin C.length => (st i).ddsF.toFinset) = ddsFaces D := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun ⟨i, hf⟩ => (Finset.mem_inter.mp (((st i).ddsF_iff f).mp hf)).2,
             fun hf => let ⟨i, hi, _⟩ := hDdsUniq f hf; ⟨i, hi⟩⟩
    rw [← Finset.card_biUnion hDisj, hUn]
  have hEulerD := (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT hConn).1
  exact ⟨C, hDS, st, hCov.1, hCLen, hCov.2, hNext, hPrev, hVRL, hFOutInj, hDdsUniq, hSumDds, hEulerD⟩

private lemma ddsFaces_dir_chain (D : C30) {s : Fin D.m} (hs : s ∈ ShellSites D)
    (sq : DeepRingStarData D s) :
    ∀ r (hr : r < sq.ddsF.length),
      let u := sq.ddsV[r]'(by rw [sq.hLen]; omega)
      let v := sq.ddsV[r + 1]'(by rw [sq.hLen]; omega)
      u ≠ v ∧
      directedEdges (positiveTriangle (sq.ddsF[r]'hr)) = {(s, v), (v, u), (u, s)} := by
  intro r
  induction r with
  | zero =>
    intro hr
    set u := sq.ddsV[0]'(by rw [sq.hLen]; omega)
    set v := sq.ddsV[1]'(by rw [sq.hLen]; omega)
    have huEq : u = sq.vL := by
      have hH := sq.ddsV_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hH
      exact Option.some.inj hH
    have huD : u ∈ DeepSites D := sq.ddsV_mem u (List.getElem_mem _)
    have hvD : v ∈ DeepSites D := sq.ddsV_mem v (List.getElem_mem _)
    have hsu : s ≠ u := fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hs (e ▸ huD)
    have hsv : s ≠ v := fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hs (e ▸ hvD)
    have hfVal := sq.ddsF_verts 0 hr
    have huv : u ≠ v := fun e => by
      have hle : (sq.ddsF[0]'hr).val.card ≤ 2 := by
        rw [hfVal, show sq.ddsV[0 + 1]'(by rw [sq.hLen]; omega) = sq.ddsV[0]'(by rw [sq.hLen]; omega) from e.symm]
        calc ({s, sq.ddsV[0]'(by rw [sq.hLen]; omega), sq.ddsV[0]'(by rw [sq.hLen]; omega)} : Finset _).card =
              ({s, sq.ddsV[0]'(by rw [sq.hLen]; omega)} : Finset _).card := by congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      have := (sq.ddsF[0]'hr).card; omega
    have hInP : sq.vL ≠ sq.sPrev := fun e => by
      have hle : sq.fIn.val.card ≤ 2 := by
        rw [sq.fIn_val, e]
        calc ({sq.sPrev, sq.sPrev, s} : Finset _).card = ({sq.sPrev, s} : Finset _).card := by
              congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      have := sq.fIn.card; omega
    have hdIn := dir_of_two_verts D sq.fIn sq.fIn_dir (by rw [sq.fIn_val]; simp) hInP
      (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e.symm ▸ hs) sq.vL_mem)
    refine ⟨huv, ?_⟩
    rcases dir_of_val_pair D (sq.ddsF[0]'hr) hfVal hsu huv hsv.symm with h | h
    · exfalso
      have hEqF := directed_edge_unique D.normalizedCover (sq.ddsF[0]'hr) sq.fIn (s, u)
        (by rw [h]; simp [u]) (by rw [huEq, hdIn]; simp)
      have hC2 : ((sq.ddsF[0]'hr).val ∩ DeepSites D).card = 2 :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem hr))).2).2
      have hC1 : (sq.fIn.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp sq.fIn_dss).2
      rw [hEqF] at hC2; omega
    · exact h
  | succ m ih =>
    intro hr
    have hm : m < sq.ddsF.length := by omega
    obtain ⟨_, hdPrev⟩ := ih hm
    set u := sq.ddsV[m + 1]'(by rw [sq.hLen]; omega)
    set v := sq.ddsV[m + 2]'(by rw [sq.hLen]; omega)
    have hsu : s ≠ u := fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hs (e ▸ sq.ddsV_mem u (List.getElem_mem _))
    have hsv : s ≠ v := fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hs (e ▸ sq.ddsV_mem v (List.getElem_mem _))
    have hfVal := sq.ddsF_verts (m + 1) hr
    have huv : u ≠ v := fun e => by
      have hle : (sq.ddsF[m + 1]'hr).val.card ≤ 2 := by
        rw [hfVal, show sq.ddsV[m + 1 + 1]'(by rw [sq.hLen]; omega) = sq.ddsV[m + 1]'(by rw [sq.hLen]; omega) from e.symm]
        calc ({s, sq.ddsV[m + 1]'(by rw [sq.hLen]; omega), sq.ddsV[m + 1]'(by rw [sq.hLen]; omega)} : Finset _).card =
              ({s, sq.ddsV[m + 1]'(by rw [sq.hLen]; omega)} : Finset _).card := by congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      have := (sq.ddsF[m + 1]'hr).card; omega
    refine ⟨huv, ?_⟩
    rcases dir_of_val_pair D (sq.ddsF[m + 1]'hr) hfVal hsu huv hsv.symm with h | h
    · exfalso
      have hEqF := directed_edge_unique D.normalizedCover (sq.ddsF[m + 1]'hr) (sq.ddsF[m]'hm) (s, u)
        (by rw [h]; simp [u]) (by rw [hdPrev]; simp)
      have hIdxEq := (List.nodup_iff_injective_getElem.mp sq.ddsF_nodup)
        (a₁ := ⟨m + 1, hr⟩) (a₂ := ⟨m, hm⟩) hEqF
      have : m + 1 = m := congrArg Fin.val hIdxEq
      omega
    · exact h

private lemma vL_eq_vR_of_len0 {D : C30} {s : Fin D.m} (sq : DeepRingStarData D s)
    (h0 : sq.ddsF.length = 0) : sq.vL = sq.vR := by
  have h1 : sq.ddsV.length = 1 := by rw [sq.hLen, h0]
  match hV : sq.ddsV with
  | [u] =>
    have hL := sq.ddsV_head; rw [hV] at hL
    have hR := sq.ddsV_last; rw [hV] at hR
    exact (Option.some.inj hL).symm.trans (Option.some.inj hR)
  | [] | _ :: _ :: _ => simp [hV] at h1

private lemma ddsFace_of_len1 {D : C30} {s : Fin D.m} (hs : s ∈ ShellSites D)
    (sq : DeepRingStarData D s) (h1 : sq.ddsF.length = 1) :
    ∃ f ∈ ddsFaces D,
      sq.vL ≠ sq.vR ∧
      directedEdges (positiveTriangle f) = {(s, sq.vR), (sq.vR, sq.vL), (sq.vL, s)} := by
  obtain ⟨hne, hd⟩ := ddsFaces_dir_chain D hs sq 0 (by omega)
  have h0 : sq.ddsV[0]'(by rw [sq.hLen]; omega) = sq.vL := by
    have hH := sq.ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hH
    exact Option.some.inj hH
  have hL : sq.ddsV[1]'(by rw [sq.hLen]; omega) = sq.vR := by
    have hG := sq.ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hG
    simpa [sq.hLen, h1] using Option.some.inj hG
  rw [h0, hL] at hne hd
  exact ⟨sq.ddsF[0]'(by omega),
    (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem (by omega)))).2, hne, hd⟩

private lemma ddsFaces_of_len2 {D : C30} {s : Fin D.m} (hs : s ∈ ShellSites D)
    (sq : DeepRingStarData D s) (h2 : sq.ddsF.length = 2) :
    ∃ (uMid : Fin D.m) (f0 f1 : D.Face),
      uMid ∈ DeepSites D ∧ sq.ddsV[1]'(by rw [sq.hLen]; omega) = uMid ∧
      f0 ∈ ddsFaces D ∧ f1 ∈ ddsFaces D ∧
      sq.vL ≠ uMid ∧ uMid ≠ sq.vR ∧
      directedEdges (positiveTriangle f0) = {(s, uMid), (uMid, sq.vL), (sq.vL, s)} ∧
      directedEdges (positiveTriangle f1) = {(s, sq.vR), (sq.vR, uMid), (uMid, s)} := by
  obtain ⟨hne0, hd0⟩ := ddsFaces_dir_chain D hs sq 0 (by omega)
  obtain ⟨hne1, hd1⟩ := ddsFaces_dir_chain D hs sq 1 (by omega)
  have h0 : sq.ddsV[0]'(by rw [sq.hLen]; omega) = sq.vL := by
    have hH := sq.ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hH
    exact Option.some.inj hH
  have hL : sq.ddsV[2]'(by rw [sq.hLen]; omega) = sq.vR := by
    have hG := sq.ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hG
    simpa [sq.hLen, h2] using Option.some.inj hG
  set uMid := sq.ddsV[1]'(by rw [sq.hLen]; omega)
  rw [h0] at hne0 hd0; rw [hL] at hne1 hd1
  exact ⟨uMid, sq.ddsF[0]'(by omega), sq.ddsF[1]'(by omega),
    sq.ddsV_mem uMid (List.getElem_mem _), rfl,
    (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem (by omega)))).2,
    (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem (by omega)))).2,
    hne0, hne1, hd0, hd1⟩

private lemma fOut_dir_of_star (D : C30) {C : SimpleCycle (deepRingEdges D)}
    (hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D)
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext)
    (i : Fin C.length) :
    directedEdges (positiveTriangle (st i).fOut) =
      {(C.vertex i, C.vertex (finRotate C.length i)),
       (C.vertex (finRotate C.length i), (st i).vR),
       ((st i).vR, C.vertex i)} := by
  have hfO := (st i).fOut_dir
  have hVal := (st i).fOut_val
  rw [← hNext i] at hfO hVal
  exact dir_of_two_verts D (st i).fOut hfO (by rw [hVal]; simp)
    (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e.symm ▸ hS i) (st i).vR_mem)
    (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e.symm ▸ hS _) (st i).vR_mem)

private lemma mem_central_or_sso_of_two_shell' (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hCleanOOO : oooBoundaryEdges D = ∅)
    {f : D.Face} {s w : Fin D.m} (hs : s ∈ ShellSites D) (hw : w ∈ ShellSites D)
    (hne : s ≠ w) (hsf : s ∈ f.val) (hwf : w ∈ f.val) :
    f ∈ centralFaces D ∨
      f ∈ ssoFaces (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) := by
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) P hCleanOOO
  have hfMem : f ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
    rw [hPart.2.2.2]; exact Finset.mem_univ f
  rcases Finset.mem_union.mp hfMem with h12 | h3
  · exact Finset.mem_union.mp h12
  · exfalso
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
    have hApexSh : boundaryEdgeApex D k ∈ ShellSites D := by
      rcases boundaryEdgeApex_mem_boundary_or_shell D k with hb | hsh
      · exfalso
        have hk : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩
        rw [hCleanOOO] at hk; exact Finset.notMem_empty k hk
      · exact hsh
    rw [boundaryEdgeFace_val D k] at hsf hwf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsf hwf
    have hNotB (x : Fin D.m) (hx : x ∈ ShellSites D) : ∀ b : Fin D.B, x ≠ D.boundary.owner b :=
      fun b heq => Finset.disjoint_left.mp (disjoint_boundary_shell D)
        (heq ▸ D.boundary.owner_boundary b) hx
    have hsA : s = boundaryEdgeApex D k := by
      rcases hsf with h | h | h
      · exact (hNotB s hs k h).elim
      · exact (hNotB s hs _ h).elim
      · exact h
    have hwA : w = boundaryEdgeApex D k := by
      rcases hwf with h | h | h
      · exact (hNotB w hw k h).elim
      · exact (hNotB w hw _ h).elim
      · exact h
    exact hne (hsA.trans hwA.symm)

private lemma ring_run_const (D : C30) {C : SimpleCycle (deepRingEdges D)}
    {L : Nat} (hCLen : C.length = L) (_hLPos : 0 < L)
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    (hVRL : ∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL)
    (s0 : Nat) (a len : Nat)
    (hMid : ∀ j, 0 < j → j < len →
      (st ⟨(s0 + (a + j) % L) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length = 0) :
    ∀ j ≤ len,
      (if j < len then
        (st ⟨(s0 + (a + j) % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vR =
        (st ⟨(s0 + a % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vR else True) ∧
      (if 0 < j then
        (st ⟨(s0 + (a + j) % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vL =
        (st ⟨(s0 + a % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vR else True) := by
  let idx (x : Nat) : Fin C.length := ⟨(s0 + x % L) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hRot (x : Nat) : finRotate C.length (idx x) = idx (x + 1) := by
    apply Fin.ext; rw [finRotate_val]; simp only [idx, hCLen, Nat.add_mod_mod, Nat.mod_add_mod]
    exact congrArg (· % L) (by omega)
  intro j hjle
  induction j with
  | zero => exact ⟨by simp, by simp⟩
  | succ m ih =>
    have ihm := ih (by omega)
    have hStep := hVRL (idx (a + m))
    rw [hRot (a + m)] at hStep
    have hLm : (st (idx (a + (m + 1)))).vL = (st (idx a)).vR := by
      rw [show a + (m + 1) = a + m + 1 by omega]
      exact hStep.symm.trans (by simpa [show m < len by omega] using ihm.1)
    refine ⟨?_, by simpa using hLm⟩
    by_cases hml : m + 1 < len
    · simp only [hml, ↓reduceIte]
      exact (vL_eq_vR_of_len0 (st (idx (a + (m + 1)))) (hMid (m + 1) (by omega) hml)).symm.trans hLm
    · simp [hml]

private lemma idx_surj {D : C30} {L : Nat} (hLPos : 0 < L) (s0 : Nat)
    {C : SimpleCycle (deepRingEdges D)} (hCLen : C.length = L) (i : Fin C.length) :
    ∃ r < L, i = ⟨(s0 + r % L) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
  refine ⟨(i.val + L - s0 % L) % L, Nat.mod_lt _ hLPos, Fin.ext ?_⟩
  change i.val = (s0 + (i.val + L - s0 % L) % L % L) % C.length
  rw [show (s0 + (i.val + L - s0 % L) % L % L) % C.length =
    (s0 + (i.val + L - s0 % L) % L % L) % L from congrArg (fun n => _ % n) hCLen]
  rw [Nat.mod_mod, Nat.add_mod_mod]
  have h1 : s0 % L < L := Nat.mod_lt _ hLPos
  have h2 : s0 - s0 % L = L * (s0 / L) := by have := Nat.div_add_mod s0 L; omega
  have h3 : s0 % L ≤ s0 := Nat.mod_le _ _
  rw [show s0 + (i.val + L - s0 % L) = i.val + (s0 - s0 % L) + L by omega,
    Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hCLen ▸ i.isLt)]

private lemma sum_ddsF_over_range {D : C30} {C : SimpleCycle (deepRingEdges D)}
    {L : Nat} (hCLen : C.length = L)
    (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)) (s0 : Nat) :
    ((List.range L).map fun i =>
      (st ⟨(s0 + i % L) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length).sum =
    ∑ i : Fin C.length, (st i).ddsF.length := by
  let e : Fin L ≃ Fin C.length :=
    { toFun := fun i => ⟨(s0 + i.val % L) % C.length, Nat.mod_lt _ C.length_pos⟩
      invFun := fun j => ⟨(j.val + (L - s0 % L)) % L, Nat.mod_lt _ (hCLen ▸ j.pos)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only; rw [hCLen]
        have h1 : s0 % L < L := Nat.mod_lt _ i.pos
        have h2 : s0 - s0 % L = L * (s0 / L) := by have := Nat.div_add_mod s0 L; omega
        have h3 : s0 % L ≤ s0 := Nat.mod_le _ _
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_add_mod,
          show s0 + i.val + (L - s0 % L) = i.val + (s0 - s0 % L) + L by omega,
          Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun j => by
        apply Fin.ext
        change (s0 + (j.val + (L - s0 % L)) % L % L) % C.length = j.val
        rw [show (s0 + (j.val + (L - s0 % L)) % L % L) % C.length =
          (s0 + (j.val + (L - s0 % L)) % L % L) % L from congrArg (fun n => _ % n) hCLen]
        have hL : 0 < L := hCLen ▸ j.pos
        have h1 : s0 % L < L := Nat.mod_lt _ hL
        have h2 : s0 - s0 % L = L * (s0 / L) := by have := Nat.div_add_mod s0 L; omega
        have h3 : s0 % L ≤ s0 := Nat.mod_le _ _
        rw [Nat.mod_mod, Nat.add_mod_mod,
          show s0 + (j.val + (L - s0 % L)) = j.val + (s0 - s0 % L) + L by omega,
          Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hCLen ▸ j.isLt)] }
  rw [← Equiv.sum_comp e, Fin.sum_univ_def]
  have hEqL : (List.range L).map (fun i =>
      (st ⟨(s0 + i % L) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length) =
      (List.finRange L).map (fun i => (st (e i)).ddsF.length) := by
    apply List.ext_getElem (by simp); intro i h1 h2
    simp only [List.getElem_map]
    congr 1; exact congrArg (fun x => (st x).ddsF) (Fin.ext (by simp [e]))
  exact congrArg List.sum hEqL

private lemma sum_range_ite1 (n x : Nat) :
    ((List.range n).map fun i => if i = x then 1 else 0).sum = if x < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    by_cases hxm : x = m
    · subst hxm; simp
    · have hne : m ≠ x := Ne.symm hxm
      have hlt : (x < m + 1) ↔ (x < m) := by omega
      simp [hne, hlt]

private lemma sum_range_ite4 (n a b c d : Nat) :
    ((List.range n).map fun i =>
      (if i = a then 1 else 0) + (if i = b then 1 else 0) +
      (if i = c then 1 else 0) + (if i = d then 1 else 0)).sum =
    (if a < n then 1 else 0) + (if b < n then 1 else 0) +
    (if c < n then 1 else 0) + (if d < n then 1 else 0) := by
  have hAdd (f g : Nat → Nat) :
      ((List.range n).map fun i => f i + g i).sum =
      ((List.range n).map f).sum + ((List.range n).map g).sum := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
      omega
  rw [hAdd, hAdd, hAdd, sum_range_ite1, sum_range_ite1, sum_range_ite1, sum_range_ite1]

private theorem deepRing_clean_align (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30)
    (hPureEmpty : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) :
    let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
    let hS := (canonicalDihedralHShell D hT ha0 hK sh false).toList
    ∃ (C : SimpleCycle (deepRingEdges D)) (hCLen : C.length = K)
      (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
      (s0 : Nat),
      (∀ i : Fin C.length, C.vertex i ∈ ShellSites D) ∧
      (∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext) ∧
      (∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL) ∧
      Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D ∧
      (∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF) ∧
      (∀ (i : Nat) (hi : i < K),
        P.vertex ⟨i, by have := centralPatch_size_eq_shellCount P; omega⟩ =
        C.vertex ⟨(s0 + i % K) % C.length, Nat.mod_lt _ C.length_pos⟩) ∧
      (∀ (i : Nat) (_hi : i < K),
        3 + (st ⟨(s0 + i % K) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length = hS.getD i 0) ∧
      (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card ∧
      (ddsFaces D).card + (dddFaces D).card + 2 = 2 * deepCount D ∧
      (centralFaces D).card = K + (ddsFaces D).card + (dddFaces D).card ∧
      (dssFaces D).card = K := by
  intro P hS
  obtain ⟨C, hCLen, st, sBase, hC4, hNext, _, hCShell, hVRL, hShRing, hIntDeg, hSumDds, hEulerD, hDdsUniq⟩ :=
    DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deepRing_clean_props D hT ha0 hm30 hPureEmpty hClean hK
  have hPeq : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hKPos : 0 < K := hCLen ▸ C.length_pos
  let s0 := sBase + sh
  have hPVtx (i : Nat) (hi : i < K) :
      P.vertex ⟨i, by omega⟩ = C.vertex ⟨(s0 + i % K) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
    have h1 := shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨i, hi⟩
    have h2 := hShRing ⟨(sh + i) % K, Nat.mod_lt _ hKPos⟩
    have hLHS : P.vertex ⟨i, by omega⟩ = shellRing P ((⟨i, hi⟩ : Fin K).cast hK.symm) := by
      unfold shellRing; exact congrArg P.vertex (Fin.ext rfl)
    rw [hLHS, h1]
    unfold DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only at h2
    rw [h2]; congr 1; apply Fin.ext; dsimp only [s0]
    rw [hCLen, Nat.mod_eq_of_lt hi, Nat.add_mod_mod]; congr 1; omega
  have hHSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = K :=
    DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_size D _
  have hDegAt (i : Nat) (hi : i < K) :
      3 + (st ⟨(s0 + i % K) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length = hS.getD i 0 := by
    rw [← hIntDeg _, ← hPVtx i hi]
    have hGet : hS.getD i 0 = (canonicalDihedralHShell D hT ha0 hK sh false).getD i 0 := by
      simp [hS, Array.getD, List.getD, hHSz, hi]
    rw [hGet, ← extractedHShell_rotatePatch_eq D hT ha0 hK sh,
      DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_getD D (shellRing P) (by omega : i < shellCount D) 0]
    unfold shellRing; congr 1
  have hFOutInj := fOut_injective_of_star D hCShell hNext
  have hDssGe : K ≤ (dssFaces D).card := by
    have hc := Finset.card_le_card (show Finset.univ.image (fun i : Fin C.length => (st i).fOut) ⊆ dssFaces D from
      fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  have hCC := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0)
    (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
  have hPart := centralFaces_card_partition' D
  have hSss0 : (sssFaces D).card = 0 := by omega
  have hDssK : (dssFaces D).card = K := by omega
  have hDssImg : Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen, hDssK])
  exact ⟨C, hCLen, st, s0, hCShell, hNext, hVRL, hDssImg, hDdsUniq, hPVtx, hDegAt, hSumDds, hEulerD,
    by rw [hPart, hSss0, hDssK, zero_add], hDssK⟩

private theorem centralCore_of_exp_match
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (allExp : List TriFace) (cFaces : Array TriFace)
    (hLen : allExp.length = (centralFaces D).card)
    (hExpDir : ∀ ef ∈ allExp,
      let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
      let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ (ha : D.B + ef.1 < D.m) (hb : D.B + ef.2.1 < D.m) (hc : D.B + ef.2.2 < D.m)
        (df : D.Face), df ∈ centralFaces D ∧
        directedEdges (positiveTriangle df) =
          {(vK1 ⟨D.B + ef.1, ha⟩, vK1 ⟨D.B + ef.2.1, hb⟩),
           (vK1 ⟨D.B + ef.2.1, hb⟩, vK1 ⟨D.B + ef.2.2, hc⟩),
           (vK1 ⟨D.B + ef.2.2, hc⟩, vK1 ⟨D.B + ef.1, ha⟩)})
    (hAllExpNoCyc : ∀ (i j : Fin allExp.length),
      let g := allExp[i.val]'i.isLt; let h := allExp[j.val]'j.isLt
      (g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h) → i = j)
    (hAllExp : allExp.all (fun ef => cFaces.toList.any (sameCycTriB ef)) = true)
    (hAllCf : cFaces.toList.all (fun cf => allExp.any (sameCycTriB cf)) = true) :
    CentralCoreRealized D hT ha0 hK sh cFaces := by
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
  let vK1 := k1VertexEquiv D P deepMap rot
  have hFwd : ∀ f ∈ cFaces.toList,
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧ vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ DiskCovering.Geometry.Rod.orient
            (D.center (vK1 ⟨D.B + f.1, ha⟩))
            (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
            (D.center (vK1 ⟨D.B + f.2.2, hc⟩)) := by
    intro cf hcf ha hb hc
    obtain ⟨ef, hef, hcyc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hAllCf cf hcf)
    obtain ⟨ha', hb', hc', df, _, hd⟩ := hExpDir ef hef
    have hDirCf : directedEdges (positiveTriangle df) =
        {(vK1 ⟨D.B + cf.1, ha⟩, vK1 ⟨D.B + cf.2.1, hb⟩),
         (vK1 ⟨D.B + cf.2.1, hb⟩, vK1 ⟨D.B + cf.2.2, hc⟩),
         (vK1 ⟨D.B + cf.2.2, hc⟩, vK1 ⟨D.B + cf.1, ha⟩)} := by
      rcases sameCycTriB_spec hcyc with h | h | h
      · subst h; exact hd
      · subst h; exact hd.trans (dirSet_cyc _ _ _).2.symm
      · subst h; exact hd.trans (dirSet_cyc _ _ _).1.symm
    obtain ⟨_, _, ha1, hb1, hab1, _, _, _⟩ :=
      directed_edge_owners D.normalizedCover df (by rw [hDirCf]; exact Finset.mem_insert_self _ _)
    obtain ⟨_, _, _, hc2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover df
      (by rw [hDirCf]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact ⟨df, ha1, hb1, hc2, (orient_pos_of_directedEdges_eq D df hab1 hDirCf).le⟩
  have ⟨_, hCovExp⟩ := k1_central_of_directed_bij D P deepMap rot allExp.toArray
    (fun g hg => hExpDir g (by simpa using hg))
    (fun i j h => Fin.ext (congrArg Fin.val
      (hAllExpNoCyc ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩ (by simpa using h))))
    (by simp [hLen])
  refine ⟨⟨deepMap, hFwd, fun df hdf => ?_⟩⟩
  obtain ⟨ef, hef, ha, hb, hc, hdfVal⟩ := hCovExp df hdf
  have hef' : ef ∈ allExp := by simpa only [List.mem_toArray] using hef
  obtain ⟨cf, hcf, hcyc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hAllExp ef hef')
  rcases sameCycTriB_spec hcyc with h | h | h
  · exact ⟨cf, hcf, by simp only [h]; exact ha, by simp only [h]; exact hb,
      by simp only [h]; exact hc, by simp only [h]; exact hdfVal⟩
  · exact ⟨cf, hcf, by simp only [h]; exact hb, by simp only [h]; exact hc,
      by simp only [h]; exact ha, by simp only [h]; rw [hdfVal, ← (cyc_val_eq _ _ _).1]⟩
  · exact ⟨cf, hcf, by simp only [h]; exact hc, by simp only [h]; exact ha,
      by simp only [h]; exact hb, by simp only [h]; rw [hdfVal, ← (cyc_val_eq _ _ _).2]⟩

private lemma cntD_inv (K : Nat) (g h : TriFace)
    (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h) :
    ((if K ≤ g.1 then 1 else 0) + (if K ≤ g.2.1 then 1 else 0) + (if K ≤ g.2.2 then 1 else 0)) =
    ((if K ≤ h.1 then 1 else 0) + (if K ≤ h.2.1 then 1 else 0) + (if K ≤ h.2.2 then 1 else 0)) := by
  rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

private lemma fst_eq_of_two_shell (K : Nat) (g h : TriFace)
    (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h)
    (g1 : g.1 < K) (g2 : g.2.1 < K) (_g3 : K ≤ g.2.2)
    (_h1 : h.1 < K) (_h2 : h.2.1 < K) (h3 : K ≤ h.2.2) : g.1 = h.1 := by
  rcases hr with he | he | he
  · exact congrArg Prod.fst he
  · have := congrArg (fun t : TriFace => t.2.2) he; dsimp only at this; omega
  · have := congrArg (fun t : TriFace => t.2.2) he; dsimp only at this; omega

private lemma fst_eq_of_two_deep (K : Nat) (g h : TriFace)
    (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h)
    (_g1 : g.1 < K) (g2 : K ≤ g.2.1) (g3 : K ≤ g.2.2)
    (h1 : h.1 < K) (_h2 : K ≤ h.2.1) (_h3 : K ≤ h.2.2) : g.1 = h.1 := by
  rcases hr with he | he | he
  · exact congrArg Prod.fst he
  · have := congrArg Prod.fst he; dsimp only at this; omega
  · have := congrArg Prod.fst he; dsimp only at this; omega

private lemma snd_eq_of_two_deep (K : Nat) (g h : TriFace)
    (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h)
    (g1 : g.1 < K) (_g2 : K ≤ g.2.1) (_g3 : K ≤ g.2.2)
    (h1 : h.1 < K) (h2 : K ≤ h.2.1) (_h3 : K ≤ h.2.2) : g.2.1 = h.2.1 := by
  rcases hr with he | he | he
  · exact congrArg (fun t : TriFace => t.2.1) he
  · have := congrArg Prod.fst he; dsimp only at this; omega
  · have := congrArg (fun t : TriFace => t.2.1) he; dsimp only at this; omega

private lemma ddd_val_eq {g h : TriFace}
    (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h) :
    ({g.1, g.2.1, g.2.2} : Finset Nat) = {h.1, h.2.1, h.2.2} := by
  rcases hr with rfl | rfl | rfl
  · rfl
  · exact (cyc_val_eq _ _ _).1.symm
  · exact (cyc_val_eq _ _ _).2.symm

private noncomputable def deepMap3Of (D : C30) (hD3 : deepCount D = 3)
    (w0 w1 w2 : Fin D.m)
    (h0 : w0 ∈ DeepSites D) (h1 : w1 ∈ DeepSites D) (h2 : w2 ∈ DeepSites D)
    (n01 : w0 ≠ w1) (n12 : w1 ≠ w2) (n02 : w0 ≠ w2) :
    Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D} :=
  let zFn : Fin 3 → Fin D.m := fun r => match r.val with | 0 => w0 | 1 => w1 | _ => w2
  (finCongr hD3).trans (Equiv.ofBijective
    (fun r => ⟨zFn r, by fin_cases r <;> assumption⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab => by
        have h := congrArg Subtype.val hab
        fin_cases a <;> fin_cases b <;> dsimp [zFn] at h ⊢
        all_goals first | exact absurd h n01 | exact absurd h n01.symm |
          exact absurd h n12 | exact absurd h n12.symm |
          exact absurd h n02 | exact absurd h n02.symm,
       by rw [Fintype.card_coe, DeepSites_card, hD3]; exact (Fintype.card_fin 3).symm⟩))

private noncomputable def deepMap4Of (D : C30) (hD4 : deepCount D = 4)
    (z0 z1 z2 z3 : Fin D.m)
    (h0 : z0 ∈ DeepSites D) (h1 : z1 ∈ DeepSites D)
    (h2 : z2 ∈ DeepSites D) (h3 : z3 ∈ DeepSites D)
    (n01 : z0 ≠ z1) (n02 : z0 ≠ z2) (n03 : z0 ≠ z3)
    (n12 : z1 ≠ z2) (n13 : z1 ≠ z3) (n23 : z2 ≠ z3) :
    Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D} :=
  let zFn : Fin 4 → Fin D.m := fun r =>
    match r.val with | 0 => z0 | 1 => z1 | 2 => z2 | _ => z3
  (finCongr hD4).trans (Equiv.ofBijective
    (fun r => ⟨zFn r, by fin_cases r <;> assumption⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab => by
        have h := congrArg Subtype.val hab
        fin_cases a <;> fin_cases b <;> dsimp [zFn] at h ⊢
        all_goals first | exact absurd h n01 | exact absurd h n01.symm |
          exact absurd h n02 | exact absurd h n02.symm |
          exact absurd h n03 | exact absurd h n03.symm |
          exact absurd h n12 | exact absurd h n12.symm |
          exact absurd h n13 | exact absurd h n13.symm |
          exact absurd h n23 | exact absurd h n23.symm,
       by rw [Fintype.card_coe, DeepSites_card, hD4]; exact (Fintype.card_fin 4).symm⟩))

/-- `K_4 - e` directed-edge uniqueness lemma: exact mutually-exclusive dichotomy between
chord `(z0, z2)` and chord `(z1, z3)`. -/
private theorem d4_ddd_dichotomy (D : C30) (hD4 : deepCount D = 4)
    (hDds4 : (ddsFaces D).card = 4) (hDdd2 : (dddFaces D).card = 2)
    (z0 z1 z2 z3 s0 s1 s2 s3 : Fin D.m)
    (hz0D : z0 ∈ DeepSites D) (hz1D : z1 ∈ DeepSites D)
    (hz2D : z2 ∈ DeepSites D) (hz3D : z3 ∈ DeepSites D)
    (hs0S : s0 ∈ ShellSites D) (hs1S : s1 ∈ ShellSites D)
    (hs2S : s2 ∈ ShellSites D) (hs3S : s3 ∈ ShellSites D)
    (n01 : z0 ≠ z1) (n02 : z0 ≠ z2) (n03 : z0 ≠ z3)
    (n12 : z1 ≠ z2) (n13 : z1 ≠ z3) (n23 : z2 ≠ z3)
    (fD0 fD1 fD2 fD3 : D.Face)
    (hD0 : fD0 ∈ ddsFaces D) (hD1 : fD1 ∈ ddsFaces D)
    (hD2 : fD2 ∈ ddsFaces D) (hD3 : fD3 ∈ ddsFaces D)
    (hd0 : directedEdges (positiveTriangle fD0) = {(s0, z0), (z0, z3), (z3, s0)})
    (hd1 : directedEdges (positiveTriangle fD1) = {(s1, z1), (z1, z0), (z0, s1)})
    (hd2 : directedEdges (positiveTriangle fD2) = {(s2, z2), (z2, z1), (z1, s2)})
    (hd3 : directedEdges (positiveTriangle fD3) = {(s3, z3), (z3, z2), (z2, s3)}) :
    (VoronoiAdjacent D.center z0 z2 ∧ ¬ VoronoiAdjacent D.center z1 z3 ∧
      ∃ fA ∈ dddFaces D, ∃ fB ∈ dddFaces D,
        directedEdges (positiveTriangle fA) = {(z0, z1), (z1, z2), (z2, z0)} ∧
        directedEdges (positiveTriangle fB) = {(z0, z2), (z2, z3), (z3, z0)}) ∨
    (VoronoiAdjacent D.center z1 z3 ∧ ¬ VoronoiAdjacent D.center z0 z2 ∧
      ∃ fA ∈ dddFaces D, ∃ fB ∈ dddFaces D,
        directedEdges (positiveTriangle fA) = {(z1, z2), (z2, z3), (z3, z1)} ∧
        directedEdges (positiveTriangle fB) = {(z1, z3), (z3, z0), (z0, z1)}) := by
  have hDeepEq : DeepSites D = {z0, z1, z2, z3} :=
    (Finset.eq_of_subset_of_card_le (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
              Finset.card_insert_of_notMem (by simp [n12, n13]),
              Finset.card_insert_of_notMem (by simp [n23]),
              Finset.card_singleton, DeepSites_card, hD4])).symm
  have hNotD (s z : Fin D.m) (hs : s ∈ ShellSites D) (hz : z ∈ DeepSites D) : s ≠ z :=
    fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hs (e ▸ hz)
  have hFv0 := face_val_of_dir hd0
  have hFv1 := face_val_of_dir hd1
  have hFv2 := face_val_of_dir hd2
  have hFv3 := face_val_of_dir hd3
  have hDdsEq : ddsFaces D = {fD0, fD1, fD2, fD3} := by
    apply (Finset.eq_of_subset_of_card_le (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption) ?_).symm
    have hNe (fa fb : D.Face) (a b : Fin D.m) (ha : a ∈ fa.val) (hb : b ∈ fa.val)
        (hOut : a ∉ fb.val ∨ b ∉ fb.val) : fa ≠ fb := fun e => by
      subst e; exact hOut.elim (fun h => h ha) (fun h => h hb)
    have f01 : fD0 ≠ fD1 := hNe fD0 fD1 z3 z0 (by rw [hFv0]; simp) (by rw [hFv0]; simp)
      (Or.inl (by rw [hFv1]; simp [hNotD s1 z3 hs1S hz3D |>.symm, n03.symm, n13.symm]))
    have f02 : fD0 ≠ fD2 := hNe fD0 fD2 z0 z3 (by rw [hFv0]; simp) (by rw [hFv0]; simp)
      (Or.inl (by rw [hFv2]; simp [hNotD s2 z0 hs2S hz0D |>.symm, n01, n02]))
    have f03 : fD0 ≠ fD3 := hNe fD0 fD3 z0 z3 (by rw [hFv0]; simp) (by rw [hFv0]; simp)
      (Or.inl (by rw [hFv3]; simp [hNotD s3 z0 hs3S hz0D |>.symm, n02, n03]))
    have f12 : fD1 ≠ fD2 := hNe fD1 fD2 z0 z1 (by rw [hFv1]; simp) (by rw [hFv1]; simp)
      (Or.inl (by rw [hFv2]; simp [hNotD s2 z0 hs2S hz0D |>.symm, n01, n02]))
    have f13 : fD1 ≠ fD3 := hNe fD1 fD3 z0 z1 (by rw [hFv1]; simp) (by rw [hFv1]; simp)
      (Or.inl (by rw [hFv3]; simp [hNotD s3 z0 hs3S hz0D |>.symm, n02, n03]))
    have f23 : fD2 ≠ fD3 := hNe fD2 fD3 z1 z2 (by rw [hFv2]; simp) (by rw [hFv2]; simp)
      (Or.inl (by rw [hFv3]; simp [hNotD s3 z1 hs3S hz1D |>.symm, n12, n13]))
    rw [Finset.card_insert_of_notMem (by simp [f01, f02, f03]),
        Finset.card_insert_of_notMem (by simp [f12, f13]),
        Finset.card_insert_of_notMem (by simp [f23]), Finset.card_singleton, hDds4]
  have hNoColl (f fd : D.Face) (hf : f ∈ dddFaces D) (hfd : fd ∈ ddsFaces D) (e : Fin D.m × Fin D.m)
      (h1 : e ∈ directedEdges (positiveTriangle f)) (h2 : e ∈ directedEdges (positiveTriangle fd)) :
      False := by
    have hEq := directed_edge_unique D.normalizedCover f fd e h1 h2
    have c3 : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf).2
    have c2 : (fd.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hfd).2
    rw [hEq] at c3; omega
  have hClassify (f : D.Face) (hf : f ∈ dddFaces D) :
      directedEdges (positiveTriangle f) = {(z0, z1), (z1, z2), (z2, z0)} ∨
      directedEdges (positiveTriangle f) = {(z1, z2), (z2, z3), (z3, z1)} ∨
      directedEdges (positiveTriangle f) = {(z2, z3), (z3, z0), (z0, z2)} ∨
      directedEdges (positiveTriangle f) = {(z3, z0), (z0, z1), (z1, z3)} := by
    have hSub : f.val ⊆ {z0, z1, z2, z3} := hDeepEq ▸ (mem_dddFaces_iff D f).mp hf
    have hC3 : f.val.card = 3 := f.card
    by_cases h3 : z3 ∉ f.val
    · have hEq : f.val = {z0, z1, z2} :=
        Finset.eq_of_subset_of_card_le (fun x hx => by
          have := hSub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hx h3)
          (by rw [hC3, Finset.card_insert_of_notMem (by simp [n01, n02]),
                  Finset.card_insert_of_notMem (by simp [n12]), Finset.card_singleton])
      rcases dir_of_val_pair D f hEq n01 n12 n02.symm with h | h
      · exact Or.inl h
      · exact (hNoColl f fD2 hf hD2 (z2, z1) (by rw [h]; simp) (by rw [hd2]; simp)).elim
    · push Not at h3
      by_cases h0 : z0 ∉ f.val
      · have hEq : f.val = {z1, z2, z3} :=
          Finset.eq_of_subset_of_card_le (fun x hx => by
            have := hSub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact absurd hx h0
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl))
            (by rw [hC3, Finset.card_insert_of_notMem (by simp [n12, n13]),
                    Finset.card_insert_of_notMem (by simp [n23]), Finset.card_singleton])
        rcases dir_of_val_pair D f hEq n12 n23 n13.symm with h | h
        · exact Or.inr (Or.inl h)
        · exact (hNoColl f fD3 hf hD3 (z3, z2) (by rw [h]; simp) (by rw [hd3]; simp)).elim
      · push Not at h0
        by_cases h1 : z1 ∉ f.val
        · have hEq : f.val = {z2, z3, z0} :=
            Finset.eq_of_subset_of_card_le (fun x hx => by
              have := hSub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr rfl)
              · exact absurd hx h1
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl))
              (by rw [hC3, Finset.card_insert_of_notMem (by simp [n23, n02.symm]),
                      Finset.card_insert_of_notMem (by simp [n03.symm]), Finset.card_singleton])
          rcases dir_of_val_pair D f hEq n23 n03.symm n02 with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact (hNoColl f fD0 hf hD0 (z0, z3) (by rw [h]; simp) (by rw [hd0]; simp)).elim
        · push Not at h1
          by_cases h2 : z2 ∉ f.val
          · have hEq : f.val = {z3, z0, z1} :=
              Finset.eq_of_subset_of_card_le (fun x hx => by
                have := hSub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd hx h2
                · exact Or.inl rfl)
                (by rw [hC3, Finset.card_insert_of_notMem (by simp [n03.symm, n13.symm]),
                        Finset.card_insert_of_notMem (by simp [n01]), Finset.card_singleton])
            rcases dir_of_val_pair D f hEq n03.symm n01 n13 with h | h
            · exact Or.inr (Or.inr (Or.inr h))
            · exact (hNoColl f fD1 hf hD1 (z1, z0) (by rw [h]; simp) (by rw [hd1]; simp)).elim
          · push Not at h2; exfalso
            have hLe := Finset.card_le_card (show ({z0, z1, z2, z3} : Finset (Fin D.m)) ⊆ f.val from
              fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption)
            rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
                Finset.card_insert_of_notMem (by simp [n12, n13]),
                Finset.card_insert_of_notMem (by simp [n23]),
                Finset.card_singleton, hC3] at hLe; omega
  obtain ⟨fA, fB, hAB, hEqSet⟩ := Finset.card_eq_two.mp hDdd2
  have hfA : fA ∈ dddFaces D := by rw [hEqSet]; simp
  have hfB : fB ∈ dddFaces D := by rw [hEqSet]; simp
  have hCollAB (e : Fin D.m × Fin D.m)
      (h1 : e ∈ directedEdges (positiveTriangle fA))
      (h2 : e ∈ directedEdges (positiveTriangle fB)) : False :=
    hAB (directed_edge_unique D.normalizedCover fA fB e h1 h2)
  have hNoEdge {u v : Fin D.m} (huD : u ∈ DeepSites D) (hvD : v ∈ DeepSites D)
      (hNoA : ¬ (u ∈ fA.val ∧ v ∈ fA.val)) (hNoB : ¬ (u ∈ fB.val ∧ v ∈ fB.val))
      (hNoD : ∀ fd ∈ ddsFaces D, ¬ (u ∈ fd.val ∧ v ∈ fd.val)) :
      ¬ VoronoiAdjacent D.center u v := fun hadj => by
    obtain ⟨f, hu, hv⟩ := face_of_adjacent D hadj
    have hge2 : 2 ≤ (f.val ∩ DeepSites D).card :=
      (Finset.card_pair hadj.1).symm.trans_le (Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩)
    have hle3 : (f.val ∩ DeepSites D).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans f.card.le
    interval_cases hc : (f.val ∩ DeepSites D).card
    · exact hNoD f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩) ⟨hu, hv⟩
    · have hm : f ∈ dddFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      rw [hEqSet] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun e => hNoA (e ▸ ⟨hu, hv⟩)) (fun e => hNoB (e ▸ ⟨hu, hv⟩))
  have hNoD13 : ∀ fd ∈ ddsFaces D, ¬ (z1 ∈ fd.val ∧ z3 ∈ fd.val) := by
    intro fd hfd ⟨h1, h3⟩; rw [hDdsEq] at hfd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfd
    rcases hfd with rfl | rfl | rfl | rfl
    · rw [hFv0] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h
      · exact hNotD s0 z1 hs0S hz1D h.symm
      · exact n01 h.symm
      · exact n13 h
    · rw [hFv1] at h3; simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h | h | h
      · exact hNotD s1 z3 hs1S hz3D h.symm
      · exact n13 h.symm
      · exact n03 h.symm
    · rw [hFv2] at h3; simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h | h | h
      · exact hNotD s2 z3 hs2S hz3D h.symm
      · exact n23 h.symm
      · exact n13 h.symm
    · rw [hFv3] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h
      · exact hNotD s3 z1 hs3S hz1D h.symm
      · exact n13 h
      · exact n12 h
  have hNoD02 : ∀ fd ∈ ddsFaces D, ¬ (z0 ∈ fd.val ∧ z2 ∈ fd.val) := by
    intro fd hfd ⟨h0, h2⟩; rw [hDdsEq] at hfd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfd
    rcases hfd with rfl | rfl | rfl | rfl
    · rw [hFv0] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h
      · exact hNotD s0 z2 hs0S hz2D h.symm
      · exact n02 h.symm
      · exact n23 h
    · rw [hFv1] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h
      · exact hNotD s1 z2 hs1S hz2D h.symm
      · exact n12 h.symm
      · exact n02 h.symm
    · rw [hFv2] at h0; simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h | h
      · exact hNotD s2 z0 hs2S hz0D h.symm
      · exact n02 h
      · exact n01 h
    · rw [hFv3] at h0; simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h | h
      · exact hNotD s3 z0 hs3S hz0D h.symm
      · exact n03 h
      · exact n02 h
  have hm1 {a b c : Fin D.m} : (a, b) ∈ ({(a, b), (b, c), (c, a)} : Finset _) :=
    Finset.mem_insert_self _ _
  have hm2 {a b c : Fin D.m} : (b, c) ∈ ({(a, b), (b, c), (c, a)} : Finset _) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rcases hClassify fA hfA with hA | hA | hA | hA <;>
    rcases hClassify fB hfB with hB | hB | hB | hB
  · exfalso; exact hAB (Subtype.ext ((face_val_of_dir hA).trans (face_val_of_dir hB).symm))
  · exact (hCollAB (z1, z2) (hA.symm ▸ hm2) (hB.symm ▸ hm1)).elim
  · left
    refine ⟨adjacent_of_face D fA n02 (by rw [face_val_of_dir hA]; simp) (by rw [face_val_of_dir hA]; simp),
      hNoEdge hz1D hz3D (fun ⟨_, h3⟩ => by rw [face_val_of_dir hA] at h3; simp [n03.symm, n13.symm, n23.symm] at h3)
        (fun ⟨h1, _⟩ => by rw [face_val_of_dir hB] at h1; simp [n12, n13, n01.symm] at h1) hNoD13,
      fA, hfA, fB, hfB, hA, hB.trans (dirSet_cyc z0 z2 z3).1⟩
  · exact (hCollAB (z0, z1) (hA.symm ▸ hm1) (hB.symm ▸ hm2)).elim
  · exact (hCollAB (z1, z2) (hA.symm ▸ hm1) (hB.symm ▸ hm2)).elim
  · exfalso; exact hAB (Subtype.ext ((face_val_of_dir hA).trans (face_val_of_dir hB).symm))
  · exact (hCollAB (z2, z3) (hA.symm ▸ hm2) (hB.symm ▸ hm1)).elim
  · right
    refine ⟨adjacent_of_face D fA n13 (by rw [face_val_of_dir hA]; simp) (by rw [face_val_of_dir hA]; simp),
      hNoEdge hz0D hz2D (fun ⟨h0, _⟩ => by rw [face_val_of_dir hA] at h0; simp [n01, n02, n03] at h0)
        (fun ⟨_, h2⟩ => by rw [face_val_of_dir hB] at h2; simp [n23, n02.symm, n12.symm] at h2) hNoD02,
      fA, hfA, fB, hfB, hA, hB.trans (dirSet_cyc z1 z3 z0).1⟩
  · left
    refine ⟨adjacent_of_face D fB n02 (by rw [face_val_of_dir hB]; simp) (by rw [face_val_of_dir hB]; simp),
      hNoEdge hz1D hz3D (fun ⟨h1, _⟩ => by rw [face_val_of_dir hA] at h1; simp [n12, n13, n01.symm] at h1)
        (fun ⟨_, h3⟩ => by rw [face_val_of_dir hB] at h3; simp [n03.symm, n13.symm, n23.symm] at h3) hNoD13,
      fB, hfB, fA, hfA, hB, hA.trans (dirSet_cyc z0 z2 z3).1⟩
  · exact (hCollAB (z2, z3) (hA.symm ▸ hm1) (hB.symm ▸ hm2)).elim
  · exfalso; exact hAB (Subtype.ext ((face_val_of_dir hA).trans (face_val_of_dir hB).symm))
  · exact (hCollAB (z3, z0) (hA.symm ▸ hm2) (hB.symm ▸ hm1)).elim
  · exact (hCollAB (z0, z1) (hA.symm ▸ hm2) (hB.symm ▸ hm1)).elim
  · right
    refine ⟨adjacent_of_face D fB n13 (by rw [face_val_of_dir hB]; simp) (by rw [face_val_of_dir hB]; simp),
      hNoEdge hz0D hz2D (fun ⟨_, h2⟩ => by rw [face_val_of_dir hA] at h2; simp [n23, n02.symm, n12.symm] at h2)
        (fun ⟨h0, _⟩ => by rw [face_val_of_dir hB] at h0; simp [n01, n02, n03] at h0) hNoD02,
      fB, hfB, fA, hfA, hB, hA.trans (dirSet_cyc z1 z3 z0).1⟩
  · exact (hCollAB (z3, z0) (hA.symm ▸ hm1) (hB.symm ▸ hm2)).elim
  · exfalso; exact hAB (Subtype.ext ((face_val_of_dir hA).trans (face_val_of_dir hB).symm))

private lemma physTriMatchesK1_of_isK1FullForm {B K : Nat} {tri : PhysWordTri}
    (hInc : checkPhysTriEdgeIncidence tri = true)
    (hK1 : isK1FullForm B K tri.word (triFacesOfPhys tri) = true) :
    checkPhysTriMatchesK1Faces tri
      (k1FullFaces B K (centralFacesOfTri B (triFacesOfPhys tri)) tri.word) = true := by
  unfold isK1FullForm at hK1
  simp only [Bool.and_eq_true] at hK1
  unfold checkPhysTriMatchesK1Faces
  refine List.all_eq_true.mpr fun kf hkf => ?_
  obtain ⟨g, hgMem, hSame⟩ := List.any_eq_true.mp (List.all_eq_true.mp hK1.1.2 kf hkf)
  obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hgMem
  have hidxSz : idx < tri.faces.size := by simpa [triFacesOfPhys] using hidxLt
  refine List.any_eq_true.mpr ⟨tri.faces[idx]'hidxSz, Array.getElem_mem_toList hidxSz, ?_⟩
  have hSz3 := ((checkPhysTriEdgeIncidence_props hInc).2.2.2.2.2.1 _ (Array.getElem_mem_toList hidxSz)).1
  simp only [Bool.and_eq_true, beq_iff_eq, hSz3, true_and]
  have hEqTri : (triFacesOfPhys tri)[idx]'hidxLt = physTriFaceTriple (tri.faces[idx]'hidxSz) := by
    simp [triFacesOfPhys]
  rw [hEqTri] at hSame
  rcases kf with ⟨x1, x2, x3⟩
  generalize hPT : physTriFaceTriple (tri.faces[idx]'hidxSz) = pt at hSame ⊢
  rcases pt with ⟨y1, y2, y3⟩
  unfold sameUnorderedTriB at hSame
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hSame
  rcases hSame with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) <;>
    simp [DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.sameUnorderedTriple]

/-- Direct identity-`K1FaceIso` check (includes `v < 30` and exact `canonFace`). -/
def checkK1FaceIsoId (B K : Nat) (w : List Nat) (fs : Array TriFace) : Bool :=
  let id30 := (List.range 30).toArray
  checkK1FaceIso 30 B (k1FullFaces B K (centralFacesOfTri B fs.toList) w) fs 0 false id30 id30

/-! ## Section 1: `d = 3, f = 0` (`P_3` Path) Unconditional Reconstruction -/

/-- Canonical `d = 3, f = 0` (`P_3`) central face list for the `5`-event template (`sid = 33`). -/
def d3f0Template5 (K p0 q p2 : Nat) : List TriFace :=
  let zOf (i : Nat) : Nat :=
    if p0 ≤ i && i < q then K + 0 else if q ≤ i && i < p2 then K + 2 else K + 1
  [(p0, K + 0, K + 1), (q, K + 1, K + 0), (q, K + 2, K + 1), (p2, K + 1, K + 2)] ++
    (List.range K).map fun i => (i, (i + 1) % K, zOf i)

/-- Canonical `d = 3, f = 0` (`P_3`) central face list for the `4444`-event template (`sid = 34`). -/
def d3f0Template44 (K p0 p1 p2 p3 : Nat) : List TriFace :=
  let zOf (i : Nat) : Nat :=
    if p0 ≤ i && i < p1 then K + 0
    else if p1 ≤ i && i < p2 then K + 1
    else if p2 ≤ i && i < p3 then K + 2
    else K + 1
  [(p0, K + 0, K + 1), (p1, K + 1, K + 0), (p2, K + 2, K + 1), (p3, K + 1, K + 2)] ++
    (List.range K).map fun i => (i, (i + 1) % K, zOf i)

/-- Exact cyclic-orientation checker for a clean `d = 3, f = 0` (`P_3`) central triangulation
(handles both `sid = 33` (`[4,3,3,3,5,3,3,3,4,3]`) and `sid = 34` (`[4,3,3,3,4,4,3,3,3,4]`)). -/
def checkD3F0CentralForm (K : Nat) (hS : List Nat) (cFaces : Array TriFace) : Bool :=
  let fives := (List.range K).filter fun i => hS.getD i 0 == 5
  let fours := (List.range K).filter fun i => hS.getD i 0 == 4
  (hS.length == K) &&
  hS.all (fun x => x == 3 || x == 4 || x == 5) &&
  (cFaces.size == K + 4) &&
  match fives, fours with
  | [q], [p0, p2] =>
    (p0 < q) && (q < p2) &&
    let exp := d3f0Template5 K p0 q p2
    exp.all (fun ef => cFaces.toList.any (sameCycTriB ef)) &&
    cFaces.toList.all (fun cf => exp.any (sameCycTriB cf))
  | [], [p0, p1, p2, p3] =>
    (p2 - p1 == 1) && (p0 + K - p3 == 1) &&
    let exp := d3f0Template44 K p0 p1 p2 p3
    exp.all (fun ef => cFaces.toList.any (sameCycTriB ef)) &&
    cFaces.toList.all (fun cf => exp.any (sameCycTriB cf))
  | _, _ => false

/-- Helper: cyclic-distinctness for any `4 dds + K dss` central-face list where the `4 dds`
faces have distinct `(shell, vR)` pairs. -/
private lemma noCyc_4dds_Kdss {K : Nat} (hKPos : 0 < K)
    (dds : List TriFace) (hDdsLen : dds.length = 4)
    (hDdsShape : ∀ t ∈ dds, t.1 < K ∧ K ≤ t.2.1 ∧ K ≤ t.2.2)
    (hDdsNoDup : ∀ i j : Fin dds.length,
      (dds[i.val]'i.isLt).1 = (dds[j.val]'j.isLt).1 →
      (dds[i.val]'i.isLt).2.1 = (dds[j.val]'j.isLt).2.1 → i = j)
    (zOf : Nat → Nat) (hzGe : ∀ i, K ≤ zOf i) :
    let allExp := dds ++ (List.range K).map fun i => (i, (i + 1) % K, zOf i)
    ∀ (i j : Fin allExp.length),
      (allExp[i.val]'i.isLt = allExp[j.val]'j.isLt ∨
        ((allExp[i.val]'i.isLt).2.1, (allExp[i.val]'i.isLt).2.2, (allExp[i.val]'i.isLt).1) = allExp[j.val]'j.isLt ∨
        ((allExp[i.val]'i.isLt).2.2, (allExp[i.val]'i.isLt).1, (allExp[i.val]'i.isLt).2.1) = allExp[j.val]'j.isLt) →
      i = j := by
  intro allExp i j hRel
  have hC := cntD_inv K _ _ hRel
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
  · have hEi : allExp[i.val]'i.isLt = dds[i.val]'(by omega) := List.getElem_append_left (by omega)
    have hEj : allExp[j.val]'j.isLt = dds[j.val]'(by omega) := List.getElem_append_left (by omega)
    rw [hEi, hEj] at hRel
    have hMi : dds[i.val]'(by omega) ∈ dds := List.getElem_mem (by omega)
    have hMj : dds[j.val]'(by omega) ∈ dds := List.getElem_mem (by omega)
    obtain ⟨a1, a2, a3⟩ := hDdsShape _ hMi
    obtain ⟨b1, b2, b3⟩ := hDdsShape _ hMj
    have e1 := fst_eq_of_two_deep K _ _ hRel a1 a2 a3 b1 b2 b3
    have e2 := snd_eq_of_two_deep K _ _ hRel a1 a2 a3 b1 b2 b3
    have hEq := congrArg Fin.val (hDdsNoDup ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ e1 e2)
    exact Fin.ext (by dsimp only at hEq; exact hEq)
  · have hEi : allExp[i.val]'i.isLt = dds[i.val]'(by omega) := List.getElem_append_left (by omega)
    have hEj : allExp[j.val]'j.isLt = (j.val - 4, (j.val - 4 + 1) % K, zOf (j.val - 4)) := by
      simp [allExp, List.getElem_append_right (by omega : dds.length ≤ j.val), hDdsLen]
    rw [hEi, hEj] at hC
    have hMi : dds[i.val]'(by omega) ∈ dds := List.getElem_mem (by omega)
    obtain ⟨a1, a2, a3⟩ := hDdsShape _ hMi
    have hjLt := j.isLt; simp [allExp, hDdsLen] at hjLt
    have hzm := hzGe (j.val - 4); have hM := Nat.mod_lt (j.val - 4 + 1) hKPos
    dsimp only at hC; split_ifs at hC <;> omega
  · have hEi : allExp[i.val]'i.isLt = (i.val - 4, (i.val - 4 + 1) % K, zOf (i.val - 4)) := by
      simp [allExp, List.getElem_append_right (by omega : dds.length ≤ i.val), hDdsLen]
    have hEj : allExp[j.val]'j.isLt = dds[j.val]'(by omega) := List.getElem_append_left (by omega)
    rw [hEi, hEj] at hC
    have hMj : dds[j.val]'(by omega) ∈ dds := List.getElem_mem (by omega)
    obtain ⟨b1, b2, b3⟩ := hDdsShape _ hMj
    have hiLt := i.isLt; simp [allExp, hDdsLen] at hiLt
    have hzm := hzGe (i.val - 4); have hM := Nat.mod_lt (i.val - 4 + 1) hKPos
    dsimp only at hC; split_ifs at hC <;> omega
  · have hEi : allExp[i.val]'i.isLt = (i.val - 4, (i.val - 4 + 1) % K, zOf (i.val - 4)) := by
      simp [allExp, List.getElem_append_right (by omega : dds.length ≤ i.val), hDdsLen]
    have hEj : allExp[j.val]'j.isLt = (j.val - 4, (j.val - 4 + 1) % K, zOf (j.val - 4)) := by
      simp [allExp, List.getElem_append_right (by omega : dds.length ≤ j.val), hDdsLen]
    rw [hEi, hEj] at hRel
    have hiLt := i.isLt; have hjLt := j.isLt; simp [allExp, hDdsLen] at hiLt hjLt
    have hiK : i.val - 4 < K := by omega
    have hjK : j.val - 4 < K := by omega
    have e1 := fst_eq_of_two_shell K _ _ hRel hiK (Nat.mod_lt _ hKPos) (hzGe _)
      hjK (Nat.mod_lt _ hKPos) (hzGe _)
    dsimp only at e1; exact Fin.ext (by omega)

/-- Helper: cyclic-distinctness for any `2 ddd + 4 dds + K dss` central-face list
(reused by both `d = 4, cSS = 0` and `d = 4, cSS = 1`!). -/
private lemma noCyc_2ddd_4dds_Kdss {K : Nat} (_hKPos : 0 < K)
    (ddd : List TriFace) (hDddLen : ddd.length = 2)
    (hDddShape : ∀ t ∈ ddd, K ≤ t.1 ∧ K ≤ t.2.1 ∧ K ≤ t.2.2)
    (hDddDisj : ({(ddd[0]'(by omega)).1, (ddd[0]'(by omega)).2.1, (ddd[0]'(by omega)).2.2} : Finset Nat) ≠
      {(ddd[1]'(by omega)).1, (ddd[1]'(by omega)).2.1, (ddd[1]'(by omega)).2.2})
    (dds : List TriFace) (hDdsLen : dds.length = 4)
    (hDdsShape : ∀ t ∈ dds, t.1 < K ∧ K ≤ t.2.1 ∧ K ≤ t.2.2)
    (hDdsNoDup : ∀ i j : Fin dds.length,
      (dds[i.val]'i.isLt).1 = (dds[j.val]'j.isLt).1 → i = j)
    (dss : List TriFace) (hDssShape : ∀ t ∈ dss, t.1 < K ∧ t.2.1 < K ∧ K ≤ t.2.2)
    (hDssNoDup : ∀ i j : Fin dss.length,
      (dss[i.val]'i.isLt).1 = (dss[j.val]'j.isLt).1 → i = j)
    (sss : List TriFace) (hSssLen : sss.length ≤ 1)
    (hSssShape : ∀ t ∈ sss, t.1 < K ∧ t.2.1 < K ∧ t.2.2 < K) :
    let allExp := sss ++ ddd ++ dds ++ dss
    ∀ (i j : Fin allExp.length),
      (allExp[i.val]'i.isLt = allExp[j.val]'j.isLt ∨
        ((allExp[i.val]'i.isLt).2.1, (allExp[i.val]'i.isLt).2.2, (allExp[i.val]'i.isLt).1) = allExp[j.val]'j.isLt ∨
        ((allExp[i.val]'i.isLt).2.2, (allExp[i.val]'i.isLt).1, (allExp[i.val]'i.isLt).2.1) = allExp[j.val]'j.isLt) →
      i = j := by
  intro allExp i j hRel
  have hC := cntD_inv K _ _ hRel
  have hKind (k : Fin allExp.length) :
      (k.val < sss.length ∧
        ((if K ≤ (allExp[k.val]'k.isLt).1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.2 then 1 else 0)) = 0) ∨
      (∃ (m : Nat) (hm : m < ddd.length), k.val = sss.length + m ∧
        allExp[k.val]'k.isLt = ddd[m]'hm ∧
        ((if K ≤ (allExp[k.val]'k.isLt).1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.2 then 1 else 0)) = 3) ∨
      (∃ (m : Nat) (hm : m < dds.length), k.val = sss.length + 2 + m ∧
        allExp[k.val]'k.isLt = dds[m]'hm ∧
        (allExp[k.val]'k.isLt).1 < K ∧ K ≤ (allExp[k.val]'k.isLt).2.1 ∧ K ≤ (allExp[k.val]'k.isLt).2.2 ∧
        ((if K ≤ (allExp[k.val]'k.isLt).1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.2 then 1 else 0)) = 2) ∨
      (∃ (m : Nat) (hm : m < dss.length), k.val = sss.length + 6 + m ∧
        allExp[k.val]'k.isLt = dss[m]'hm ∧
        (allExp[k.val]'k.isLt).1 < K ∧ (allExp[k.val]'k.isLt).2.1 < K ∧ K ≤ (allExp[k.val]'k.isLt).2.2 ∧
        ((if K ≤ (allExp[k.val]'k.isLt).1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.1 then 1 else 0) +
         (if K ≤ (allExp[k.val]'k.isLt).2.2 then 1 else 0)) = 1) := by
    by_cases c0 : k.val < sss.length
    · left
      have hEq : allExp[k.val]'k.isLt = sss[k.val]'c0 := by
        change (((sss ++ ddd) ++ dds) ++ dss)[k.val]'k.isLt = sss[k.val]'c0
        rw [List.getElem_append_left (by simp [hDddLen, hDdsLen]; omega),
            List.getElem_append_left (by simp [hDddLen]; omega),
            List.getElem_append_left c0]
      have hM : sss[k.val]'c0 ∈ sss := List.getElem_mem c0
      obtain ⟨a1, a2, a3⟩ := hSssShape _ hM
      refine ⟨c0, ?_⟩; rw [hEq]; split_ifs <;> omega
    · by_cases c1 : k.val < sss.length + 2
      · right; left
        have hm : k.val - sss.length < ddd.length := by omega
        have hEq : allExp[k.val]'k.isLt = ddd[k.val - sss.length]'hm := by
          change (((sss ++ ddd) ++ dds) ++ dss)[k.val]'k.isLt = ddd[k.val - sss.length]'hm
          rw [List.getElem_append_left (by simp [hDddLen, hDdsLen]; omega),
              List.getElem_append_left (by simp [hDddLen]; omega),
              List.getElem_append_right (by omega)]
        have hM : ddd[k.val - sss.length]'hm ∈ ddd := List.getElem_mem hm
        obtain ⟨a1, a2, a3⟩ := hDddShape _ hM
        exact ⟨k.val - sss.length, hm, by omega, hEq, by rw [hEq]; simp [a1, a2, a3]⟩
      · by_cases c2 : k.val < sss.length + 6
        · right; right; left
          have hm : k.val - (sss.length + 2) < dds.length := by omega
          have hEq : allExp[k.val]'k.isLt = dds[k.val - (sss.length + 2)]'hm := by
            change (((sss ++ ddd) ++ dds) ++ dss)[k.val]'k.isLt = dds[k.val - (sss.length + 2)]'hm
            rw [List.getElem_append_left (by simp [hDddLen, hDdsLen]; omega),
                List.getElem_append_right (by simp [hDddLen]; omega)]
            congr 1; simp [hDddLen]
          have hM : dds[k.val - (sss.length + 2)]'hm ∈ dds := List.getElem_mem hm
          obtain ⟨a1, a2, a3⟩ := hDdsShape _ hM
          exact ⟨k.val - (sss.length + 2), hm, by omega, hEq,
            by rw [hEq]; exact ⟨a1, a2, a3, by split_ifs <;> omega⟩⟩
        · right; right; right
          have hk := k.isLt; simp [allExp, hDddLen, hDdsLen] at hk
          have hm : k.val - (sss.length + 6) < dss.length := by omega
          have hEq : allExp[k.val]'k.isLt = dss[k.val - (sss.length + 6)]'hm := by
            change (((sss ++ ddd) ++ dds) ++ dss)[k.val]'k.isLt = dss[k.val - (sss.length + 6)]'hm
            rw [List.getElem_append_right (by simp [hDddLen, hDdsLen]; omega)]
            congr 1; simp [hDddLen, hDdsLen]
          have hM : dss[k.val - (sss.length + 6)]'hm ∈ dss := List.getElem_mem hm
          obtain ⟨a1, a2, a3⟩ := hDssShape _ hM
          exact ⟨k.val - (sss.length + 6), hm, by omega, hEq,
            by rw [hEq]; exact ⟨a1, a2, a3, by split_ifs <;> omega⟩⟩
  rcases hKind i with ⟨i0, ci⟩ | ⟨mi, hmi, hki, hEi, ci⟩ | ⟨mi, hmi, hki, hEi, a1, a2, a3, ci⟩ | ⟨mi, hmi, hki, hEi, a1, a2, a3, ci⟩
  · rcases hKind j with ⟨j0, cj⟩ | ⟨_, _, _, _, cj⟩ | ⟨_, _, _, _, _, _, _, cj⟩ | ⟨_, _, _, _, _, _, _, cj⟩
    · exact Fin.ext (by omega)
    · rw [ci, cj] at hC; omega
    · rw [ci, cj] at hC; omega
    · rw [ci, cj] at hC; omega
  · rcases hKind j with ⟨_, cj⟩ | ⟨mj, hmj, hkj, hEj, cj⟩ | ⟨_, _, _, _, _, _, _, cj⟩ | ⟨_, _, _, _, _, _, _, cj⟩
    · rw [ci, cj] at hC; omega
    · have hVE := ddd_val_eq hRel
      rw [hEi, hEj] at hVE
      have hEqM : mi = mj := by
        by_contra hne
        have : (mi = 0 ∧ mj = 1) ∨ (mi = 1 ∧ mj = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hDddDisj hVE
        · exact hDddDisj hVE.symm
      exact Fin.ext (by omega)
    · rw [ci, cj] at hC; omega
    · rw [ci, cj] at hC; omega
  · rcases hKind j with ⟨_, cj⟩ | ⟨_, _, _, _, cj⟩ | ⟨mj, hmj, hkj, hEj, b1, b2, b3, cj⟩ | ⟨_, _, _, _, _, _, _, cj⟩
    · rw [ci, cj] at hC; omega
    · rw [ci, cj] at hC; omega
    · have e1 := fst_eq_of_two_deep K _ _ hRel a1 a2 a3 b1 b2 b3
      rw [hEi, hEj] at e1
      have hEq := congrArg Fin.val (hDdsNoDup ⟨mi, hmi⟩ ⟨mj, hmj⟩ e1)
      exact Fin.ext (by dsimp only at hEq; omega)
    · rw [ci, cj] at hC; omega
  · rcases hKind j with ⟨_, cj⟩ | ⟨_, _, _, _, cj⟩ | ⟨_, _, _, _, _, _, _, cj⟩ | ⟨mj, hmj, hkj, hEj, b1, b2, b3, cj⟩
    · rw [ci, cj] at hC; omega
    · rw [ci, cj] at hC; omega
    · rw [ci, cj] at hC; omega
    · have e1 := fst_eq_of_two_shell K _ _ hRel a1 a2 a3 b1 b2 b3
      rw [hEi, hEj] at e1
      have hEq := congrArg Fin.val (hDssNoDup ⟨mi, hmi⟩ ⟨mj, hmj⟩ e1)
      exact Fin.ext (by dsimp only at hEq; omega)

private lemma idx_rot_eq (s0 K n i : Nat) (hn : n = K) :
    ((s0 + i % K) % n + 1) % n = (s0 + (i + 1) % K % K) % n := by
  subst hn
  simp only [Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  exact congrArg (· % _) (by omega)

private theorem deepMap3Of_val (D : C30) (hD3 : deepCount D = 3)
    (w0 w1 w2 : Fin D.m)
    (h0 : w0 ∈ DeepSites D) (h1 : w1 ∈ DeepSites D) (h2 : w2 ∈ DeepSites D)
    (n01 : w0 ≠ w1) (n12 : w1 ≠ w2) (n02 : w0 ≠ w2)
    (r : Nat) (hr : r < 3) :
    (deepMap3Of D hD3 w0 w1 w2 h0 h1 h2 n01 n12 n02 ⟨r, by omega⟩).val =
      match r with | 0 => w0 | 1 => w1 | _ => w2 := by
  unfold deepMap3Of
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private theorem deepMap4Of_val (D : C30) (hD4 : deepCount D = 4)
    (z0 z1 z2 z3 : Fin D.m)
    (h0 : z0 ∈ DeepSites D) (h1 : z1 ∈ DeepSites D)
    (h2 : z2 ∈ DeepSites D) (h3 : z3 ∈ DeepSites D)
    (n01 : z0 ≠ z1) (n02 : z0 ≠ z2) (n03 : z0 ≠ z3)
    (n12 : z1 ≠ z2) (n13 : z1 ≠ z3) (n23 : z2 ≠ z3)
    (r : Nat) (hr : r < 4) :
    (deepMap4Of D hD4 z0 z1 z2 z3 h0 h1 h2 h3 n01 n02 n03 n12 n13 n23 ⟨r, by omega⟩).val =
      match r with | 0 => z0 | 1 => z1 | 2 => z2 | _ => z3 := by
  unfold deepMap4Of
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem ddsL4_d3b5_cyc (K p0 q p2 : Nat) (hp0q : p0 < q) (hqp2 : q < p2) :
    let ddsL : List TriFace := [(p0, K + 0, K + 1), (q, K + 1, K + 0), (q, K + 2, K + 1), (p2, K + 1, K + 2)]
    ∀ (i j : Fin ddsL.length),
      ddsL[i.val].1 = ddsL[j.val].1 → ddsL[i.val].2.1 = ddsL[j.val].2.1 → i = j := by
  intro ddsL ⟨iv, hi⟩ ⟨jv, hj⟩ h1 h2
  have hi' : iv < 4 := hi; have hj' : jv < 4 := hj
  match iv, hi', jv, hj' with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
    dsimp [ddsL] at h1; omega
  | 1, _, 2, _ | 2, _, 1, _ =>
    dsimp [ddsL] at h2; omega

private theorem ddsL4_d3b44_inj (K p0 p1 p2 p3 : Nat) (hp01 : p0 < p1) (hp12 : p1 < p2) (hp23 : p2 < p3) :
    let ddsL : List TriFace := [(p0, K + 0, K + 1), (p1, K + 1, K + 0), (p2, K + 2, K + 1), (p3, K + 1, K + 2)]
    ∀ (i j : Fin ddsL.length), ddsL[i.val].1 = ddsL[j.val].1 → i = j := by
  intro ddsL ⟨iv, hi⟩ ⟨jv, hj⟩ h1
  have hi' : iv < 4 := hi; have hj' : jv < 4 := hj
  match iv, hi', jv, hj' with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => dsimp [ddsL] at h1; omega

private theorem ddsL4_d4_inj (K p0 p1 p2 p3 : Nat) (hp01 : p0 < p1) (hp12 : p1 < p2) (hp23 : p2 < p3) :
    let ddsL : List TriFace := [(p0, K + 0, K + 3), (p1, K + 1, K + 0), (p2, K + 2, K + 1), (p3, K + 3, K + 2)]
    ∀ (i j : Fin ddsL.length), ddsL[i.val].1 = ddsL[j.val].1 → i = j := by
  intro ddsL ⟨iv, hi⟩ ⟨jv, hj⟩ h1
  have hi' : iv < 4 := hi; have hj' : jv < 4 := hj
  match iv, hi', jv, hj' with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => dsimp [ddsL] at h1; omega

set_option maxHeartbeats 400000 in
/-- Helper branch 1 of `d3_f0_centralCore_realized_of_hShell` (`fives = [q]`, `fours = [p0, p2]`). -/
private theorem d3_f0_branch5
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅)
    (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (cFaces : Array TriFace) (q p0 p2 : Nat)
    (hCent : cFaces.size = K + 4)
    (hSLen : (canonicalDihedralHShell D hT ha0 hK sh false).toList.length = K)
    (hHS : ((canonicalDihedralHShell D hT ha0 hK sh false).toList.all fun x => x == 3 || x == 4 || x == 5) = true)
    (hfives : (List.range K).filter (fun i => (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 5) = [q])
    (hfours : (List.range K).filter (fun i => (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 4) = [p0, p2])
    (hp0q : p0 < q) (hqp2 : q < p2)
    (hAllExp : ((d3f0Template5 K p0 q p2).all fun ef => cFaces.toList.any (sameCycTriB ef)) = true)
    (hAllCf : (cFaces.toList.all fun cf => (d3f0Template5 K p0 q p2).any (sameCycTriB cf)) = true) :
    CentralCoreRealized D hT ha0 hK sh cFaces := by
  set hS := (canonicalDihedralHShell D hT ha0 hK sh false).toList
  obtain ⟨C, hCLen, st, s0, hCShell, hNext, hVRL, hDssImg, hDdsUniq, hPVtx, hDegAt, hSumDds, hEulerD, hCentPart, _⟩ :=
    deepRing_clean_align D hT ha0 hm30 hPureEmpty hClean hK sh
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hPeq : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  let idx (i : Nat) : Fin C.length := ⟨(s0 + i % K) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hIdxRot (i : Nat) : finRotate C.length (idx i) = idx ((i + 1) % K) :=
    Fin.ext (by rw [finRotate_val]; exact idx_rot_eq s0 K C.length i hCLen)
  have hM30 : D.B + K + 3 = D.m := by
    have hSD := site_decomposition D; rw [hK, hD3] at hSD; omega
  have hS345 (i : Nat) (hi : i < K) : hS.getD i 0 = 3 ∨ hS.getD i 0 = 4 ∨ hS.getD i 0 = 5 := by
    have hL : i < hS.length := by omega
    rw [show hS.getD i 0 = hS[i]'hL by simp [List.getD, hL]]
    have h := List.all_eq_true.mp hHS _ (List.getElem_mem hL)
    simp only [Bool.or_eq_true, beq_iff_eq] at h; tauto
  · have hqMem : q < K ∧ hS.getD q 0 = 5 := by
      have : q ∈ (List.range K).filter (fun i => hS.getD i 0 == 5) := by rw [hfives]; simp
      simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
    have hp0Mem : p0 < K ∧ hS.getD p0 0 = 4 := by
      have : p0 ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) := by rw [hfours]; simp
      simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
    have hp2Mem : p2 < K ∧ hS.getD p2 0 = 4 := by
      have : p2 ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) := by rw [hfours]; simp
      simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
    have hKPos : 0 < K := by omega
    have hDdsLen (i : Nat) (hi : i < K) :
        (st (idx i)).ddsF.length = if i = q then 2 else if i = p0 ∨ i = p2 then 1 else 0 := by
      have hd : 3 + (st (idx i)).ddsF.length = hS.getD i 0 := hDegAt i hi
      by_cases hq : i = q
      · rw [ite_eq_left hq]; subst hq; rw [hqMem.2] at hd; omega
      · rw [ite_eq_right hq]
        have hne5 : hS.getD i 0 ≠ 5 := fun h5 => hq (by
          have : i ∈ (List.range K).filter (fun j => hS.getD j 0 == 5) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h5⟩
          rw [hfives] at this; simpa using this)
        by_cases h4 : i = p0 ∨ i = p2
        · rw [ite_eq_left h4]; rcases h4 with rfl | rfl
          · rw [hp0Mem.2] at hd; omega
          · rw [hp2Mem.2] at hd; omega
        · rw [ite_eq_right h4]
          have hne4 : hS.getD i 0 ≠ 4 := fun h4' => h4 (by
            have : i ∈ (List.range K).filter (fun j => hS.getD j 0 == 4) :=
              List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h4'⟩
            rw [hfours] at this; simpa using this)
          rcases hS345 i hi with h3 | h4' | h5'
          · rw [h3] at hd; omega
          · exact absurd h4' hne4
          · exact absurd h5' hne5
    have hDds4 : (ddsFaces D).card = 4 := by
      rw [← hSumDds, ← sum_ddsF_over_range hCLen st s0]
      have hFn : ((List.range K).map fun i => (st (idx i)).ddsF.length) =
          (List.range K).map fun i =>
            (if i = q then 1 else 0) + (if i = q then 1 else 0) +
            (if i = p0 then 1 else 0) + (if i = p2 then 1 else 0) :=
        List.map_congr_left fun i hi => by rw [hDdsLen i (List.mem_range.mp hi)]; split_ifs <;> omega
      rw [hFn, sum_range_ite4 K q q p0 p2]; split_ifs <;> omega
    have hDdd0 : (dddFaces D).card = 0 := by omega
    have hRun0 := ring_run_const D hCLen hKPos hVRL s0 p0 (q - p0) fun j h1 h2 => by
      have hlt : p0 + j < K := by omega
      change (st ⟨(s0 + (p0 + j) % K) % C.length, _⟩).ddsF.length = 0
      rw [← show idx (p0 + j) = ⟨(s0 + (p0 + j) % K) % C.length, _⟩ from rfl]
      rw [hDdsLen _ hlt]; split_ifs <;> omega
    have hRun1 := ring_run_const D hCLen hKPos hVRL s0 q (p2 - q) fun j h1 h2 => by
      have hlt : q + j < K := by omega
      change (st ⟨(s0 + (q + j) % K) % C.length, _⟩).ddsF.length = 0
      rw [← show idx (q + j) = ⟨(s0 + (q + j) % K) % C.length, _⟩ from rfl]
      rw [hDdsLen _ hlt]; split_ifs <;> omega
    have hRun2 := ring_run_const D hCLen hKPos hVRL s0 p2 (p0 + K - p2) fun j h1 h2 => by
      have hNe : (p2 + j) % K ≠ q ∧ (p2 + j) % K ≠ p0 ∧ (p2 + j) % K ≠ p2 := by
        by_cases c : p2 + j < K
        · rw [Nat.mod_eq_of_lt c]; omega
        · rw [show p2 + j = (p2 + j - K) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      change (st ⟨(s0 + (p2 + j) % K) % C.length, _⟩).ddsF.length = 0
      have hEqI : (⟨(s0 + (p2 + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx ((p2 + j) % K) :=
        Fin.ext (by simp [idx])
      rw [hEqI, hDdsLen _ (Nat.mod_lt _ hKPos)]; split_ifs <;> omega
    obtain ⟨fD0, hfD0, hne_p0, hdD0⟩ := ddsFace_of_len1 (hCShell (idx p0)) (st (idx p0))
      (by rw [hDdsLen p0 hp0Mem.1]; split_ifs <;> omega)
    obtain ⟨uMid, fDq0, fDq1, huMidD, huMidAt, hfDq0, hfDq1, hne_q0, hne_q1, hdDq0, hdDq1⟩ :=
      ddsFaces_of_len2 (hCShell (idx q)) (st (idx q))
      (by rw [hDdsLen q hqMem.1]; split_ifs <;> omega)
    obtain ⟨fD2, hfD2, hne_p2, hdD2⟩ := ddsFace_of_len1 (hCShell (idx p2)) (st (idx p2))
      (by rw [hDdsLen p2 hp2Mem.1]; split_ifs <;> omega)
    set w0 := (st (idx p0)).vR
    set w2 := (st (idx q)).vR
    set w1 := (st (idx p2)).vR
    have hqL : (st (idx q)).vL = w0 := by
      have h := (hRun0 (q - p0) le_rfl).2
      rw [ite_eq_left (by omega : 0 < q - p0)] at h
      have hEq : (⟨(s0 + (p0 + (q - p0)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx q :=
        Fin.ext (by simp [idx, show p0 + (q - p0) = q by omega])
      exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
    have hp2L : (st (idx p2)).vL = w2 := by
      have h := (hRun1 (p2 - q) le_rfl).2
      rw [ite_eq_left (by omega : 0 < p2 - q)] at h
      have hEq : (⟨(s0 + (q + (p2 - q)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p2 :=
        Fin.ext (by simp [idx, show q + (p2 - q) = p2 by omega])
      exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
    have hp0L : (st (idx p0)).vL = w1 := by
      have h := (hRun2 (p0 + K - p2) le_rfl).2
      rw [ite_eq_left (by omega : 0 < p0 + K - p2)] at h
      have hM : (p2 + (p0 + K - p2)) % K = p0 % K := by
        rw [show p2 + (p0 + K - p2) = p0 + K by omega, Nat.add_mod_right]
      have hEq : (⟨(s0 + (p2 + (p0 + K - p2)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p0 :=
        Fin.ext (by simp [idx, hM])
      exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
    rw [hp0L] at hdD0 hne_p0; rw [hqL] at hdDq0 hne_q0; rw [hp2L] at hdD2 hne_p2
    have hVR_at (j : Nat) (hj : j < K) :
        (st (idx j)).vR = if p0 ≤ j ∧ j < q then w0 else if q ≤ j ∧ j < p2 then w2 else w1 := by
      by_cases c0 : p0 ≤ j ∧ j < q
      · rw [ite_eq_left c0]
        have h := (hRun0 (j - p0) (by omega)).1
        rw [ite_eq_left (by omega : j - p0 < q - p0)] at h
        have hEq : (⟨(s0 + (p0 + (j - p0)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
          Fin.ext (by simp [idx, show p0 + (j - p0) = j by omega])
        exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
      · rw [ite_eq_right c0]
        by_cases c1 : q ≤ j ∧ j < p2
        · rw [ite_eq_left c1]
          have h := (hRun1 (j - q) (by omega)).1
          rw [ite_eq_left (by omega : j - q < p2 - q)] at h
          have hEq : (⟨(s0 + (q + (j - q)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
            Fin.ext (by simp [idx, show q + (j - q) = j by omega])
          exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
        · rw [ite_eq_right c1]
          let jj := (j + K - p2) % K
          have hjjLt : jj < p0 + K - p2 := by
            dsimp only [jj]; by_cases hge : p2 ≤ j
            · have hSubLt : j - p2 < K := by omega
              have hEqA : j + K - p2 = (j - p2) + K := by omega
              rw [hEqA, Nat.add_mod_right, Nat.mod_eq_of_lt hSubLt]; omega
            · have hSubLt : j + K - p2 < K := by omega
              rw [Nat.mod_eq_of_lt hSubLt]; omega
          have hM : (p2 + jj) % K = j % K := by
            dsimp only [jj]; rw [Nat.add_mod_mod, show p2 + (j + K - p2) = j + K by omega, Nat.add_mod_right]
          have h := (hRun2 jj (by omega)).1
          rw [ite_eq_left hjjLt] at h
          have hEq : (⟨(s0 + (p2 + jj) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
            Fin.ext (show (s0 + (p2 + jj) % K) % C.length = (s0 + j % K) % C.length by rw [hM])
          exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
    have hDdsEq : ddsFaces D = {fD0, fDq0, fDq1, fD2} := by
      apply (Finset.eq_of_subset_of_card_le (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption) ?_).symm
      have hV0 := face_val_of_dir hdD0; have hVq0 := face_val_of_dir hdDq0
      have hVq1 := face_val_of_dir hdDq1; have hV2 := face_val_of_dir hdD2
      have hShNe (a b : Nat) (ha : a < K) (hb : b < K) (hab : a ≠ b) :
          C.vertex (idx a) ≠ C.vertex (idx b) := fun e => by
        have hv := congrArg Fin.val (C.vertex_injective e)
        dsimp [idx] at hv; rw [hCLen, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
        have h1 : s0 % K < K := Nat.mod_lt _ hKPos
        have h2 : s0 - s0 % K = K * (s0 / K) := by have := Nat.div_add_mod s0 K; omega
        have h3 : s0 % K ≤ s0 := Nat.mod_le _ _
        exact hab (by
          have hmod : (s0 + a) % K = (s0 + b) % K := by
            simpa only [Nat.mod_mod] using hv
          have ha' : ((s0 + a) % K + (K - s0 % K)) % K = a := by
            rw [Nat.mod_add_mod, show s0 + a + (K - s0 % K) = a + (s0 - s0 % K) + K by omega,
              Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
          have hb' : ((s0 + b) % K + (K - s0 % K)) % K = b := by
            rw [Nat.mod_add_mod, show s0 + b + (K - s0 % K) = b + (s0 - s0 % K) + K by omega,
              Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
          rw [← ha', ← hb', hmod])
      have hNotD (a : Nat) (z : Fin D.m) (hz : z ∈ DeepSites D) : C.vertex (idx a) ≠ z :=
        fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e ▸ hCShell _) hz
      have n0q0 : fD0 ≠ fDq0 := fun e => by
        have hm : C.vertex (idx p0) ∈ fDq0.val := by rw [← e, hV0]; simp
        rw [hVq0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p0 q hp0Mem.1 hqMem.1 (by omega) h
        · exact hNotD p0 _ huMidD h
        · exact hNotD p0 _ (st (idx p0)).vR_mem h
      have n0q1 : fD0 ≠ fDq1 := fun e => by
        have hm : C.vertex (idx p0) ∈ fDq1.val := by rw [← e, hV0]; simp
        rw [hVq1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p0 q hp0Mem.1 hqMem.1 (by omega) h
        · exact hNotD p0 _ (st (idx q)).vR_mem h
        · exact hNotD p0 _ huMidD h
      have n02f : fD0 ≠ fD2 := fun e => by
        have hm : C.vertex (idx p0) ∈ fD2.val := by rw [← e, hV0]; simp
        rw [hV2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p0 p2 hp0Mem.1 hp2Mem.1 (by omega) h
        · exact hNotD p0 _ (st (idx p2)).vR_mem h
        · exact hNotD p0 _ (st (idx q)).vR_mem h
      have nq0q1 : fDq0 ≠ fDq1 := fun e => by
        have hIn : (C.vertex (idx q), uMid) ∈ directedEdges (positiveTriangle fDq1) := by
          rw [← e, hdDq0]; simp
        rw [hdDq1] at hIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hIn
        rcases hIn with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_q1 h1
        · exact hNotD q _ (st (idx q)).vR_mem h1
        · exact hNotD q _ huMidD h1
      have nq02 : fDq0 ≠ fD2 := fun e => by
        have hm : C.vertex (idx q) ∈ fD2.val := by rw [← e, hVq0]; simp
        rw [hV2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe q p2 hqMem.1 hp2Mem.1 (by omega) h
        · exact hNotD q _ (st (idx p2)).vR_mem h
        · exact hNotD q _ (st (idx q)).vR_mem h
      have nq12 : fDq1 ≠ fD2 := fun e => by
        have hm : C.vertex (idx q) ∈ fD2.val := by rw [← e, hVq1]; simp
        rw [hV2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe q p2 hqMem.1 hp2Mem.1 (by omega) h
        · exact hNotD q _ (st (idx p2)).vR_mem h
        · exact hNotD q _ (st (idx q)).vR_mem h
      rw [Finset.card_insert_of_notMem (by simp [n0q0, n0q1, n02f]),
          Finset.card_insert_of_notMem (by simp [nq0q1, nq02]),
          Finset.card_insert_of_notMem (by simp [nq12]), Finset.card_singleton, hDds4]
    have h02 : w0 ≠ w2 := fun hEq => by
      have hNotUmidEqW1 : uMid ≠ w1 := fun huW1 => by
        have hAllSub : DeepSites D ⊆ {w0, w1} := fun z hz => by
          obtain ⟨i', hi'⟩ := deep_mem_some_ddsV D (by omega) hCShell hNext hDssImg hDdsUniq hz
          obtain ⟨j', hj'Lt, rfl⟩ := idx_surj hKPos s0 hCLen i'
          by_cases hqj : j' = q
          · rw [hqj] at hi'
            rcases ddsV_subset_ends2 (st (idx q)) (by rw [hDdsLen q hqMem.1]; split_ifs <;> omega) huMidAt hi' with h' | h' | h'
            · exact Finset.mem_insert.mpr (Or.inl (h'.trans hqL))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h'.trans huW1)))
            · exact Finset.mem_insert.mpr (Or.inl (h'.trans hEq.symm))
          · have hle1 : (st (idx j')).ddsF.length ≤ 1 := by rw [hDdsLen j' hj'Lt]; split_ifs <;> omega
            rcases ddsV_subset_ends (st (idx j')) hle1 hi' with hL | hR
            · rw [hL]
              have hPrev : (st (idx j')).vL = (st (idx ((j' + K - 1) % K))).vR := by
                have hS := hVRL (idx ((j' + K - 1) % K))
                rw [hIdxRot, show ((j' + K - 1) % K + 1) % K = j' by
                  rw [Nat.mod_add_mod, show j' + K - 1 + 1 = j' + K by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hj'Lt]] at hS
                exact hS.symm
              rw [hPrev, hVR_at _ (Nat.mod_lt _ hKPos)]
              split_ifs <;> simp [hEq]
            · rw [hR, hVR_at j' hj'Lt]; split_ifs <;> simp [hEq]
        have hLe := Finset.card_le_card hAllSub
        have hC2 := Finset.card_le_two (a := w0) (b := w1)
        rw [DeepSites_card, hD3] at hLe; omega
      have hDeg := interior_degree_ge_four D (DeepSites_subset_interior D huMidD)
      have hSub : neighbors D.center uMid ⊆ {C.vertex (idx q), w0} := fun x hx => by
        have hadj := mem_neighbors.mp hx
        obtain ⟨f, huF, hxF⟩ := face_of_adjacent D hadj
        have hle2 : (f.val ∩ DeepSites D).card ≤ 2 := by
          have hne3 : (f.val ∩ DeepSites D).card ≠ 3 := fun h3 => by
            have hm : f ∈ dddFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
            rw [Finset.card_eq_zero.mp hDdd0] at hm; exact Finset.notMem_empty _ hm
          have hle3 : (f.val ∩ DeepSites D).card ≤ 3 :=
            (Finset.card_le_card (Finset.inter_subset_left (s₂ := DeepSites D))).trans f.card.le
          omega
        have hge1 : 1 ≤ (f.val ∩ DeepSites D).card :=
          Finset.card_pos.mpr ⟨uMid, Finset.mem_inter.mpr ⟨huF, huMidD⟩⟩
        interval_cases hc : (f.val ∩ DeepSites D).card
        · exfalso
          have hDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          rw [← hDssImg] at hDss; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hDss
          have hV := (st i).fOut_val; rw [← hNext i, hi] at hV; rw [hV] at huF
          simp only [Finset.mem_insert, Finset.mem_singleton] at huF
          rcases huF with huR | huS1 | huS2
          · obtain ⟨j, hjLt, rfl⟩ := idx_surj hKPos s0 hCLen i
            have hA := hVR_at j hjLt; rw [← huR] at hA; split_ifs at hA
            · exact hne_q0 hA.symm
            · exact hne_q1 hA
            · exact hNotUmidEqW1 hA
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (huS1 ▸ hCShell _) huMidD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (huS2 ▸ hCShell _) huMidD
        · have hDds : f ∈ ddsFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          rw [hDdsEq] at hDds; simp only [Finset.mem_insert, Finset.mem_singleton] at hDds
          rcases hDds with rfl | rfl | rfl | rfl
          · rw [face_val_of_dir hdD0] at huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with h | h | h
            · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hCShell _) huMidD).elim
            · exact (hne_q0 h.symm).elim
            · exact (hNotUmidEqW1 h).elim
          · rw [face_val_of_dir hdDq0] at hxF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
            rcases hxF with h | h | h
            · simp [h]
            · exact (hadj.1 h.symm).elim
            · simp [h]
          · rw [face_val_of_dir hdDq1] at hxF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
            rcases hxF with h | h | h
            · simp [h]
            · simp [h, hEq]
            · exact (hadj.1 h.symm).elim
          · rw [face_val_of_dir hdD2] at huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with h | h | h
            · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hCShell _) huMidD).elim
            · exact (hNotUmidEqW1 h).elim
            · exact (hne_q1 h).elim
      have hLe := Finset.card_le_card hSub
      have hC2 := Finset.card_le_two (a := C.vertex (idx q)) (b := w0)
      change 4 ≤ (neighbors D.center uMid).card at hDeg; omega
    have h01 : w0 ≠ w1 := hne_p0.symm
    have h12 : w1 ≠ w2 := hne_p2.symm
    have hDeepEq : DeepSites D = {w0, w1, w2} :=
      (Finset.eq_of_subset_of_card_le (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (st (idx p0)).vR_mem
        · exact (st (idx p2)).vR_mem
        · exact (st (idx q)).vR_mem)
        (by rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
                Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton, DeepSites_card, hD3])).symm
    have huMid_eq_w1 : uMid = w1 := by
      have hm : uMid ∈ ({w0, w1, w2} : Finset (Fin D.m)) := hDeepEq ▸ huMidD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd h.symm hne_q0
      · exact h
      · exact absurd h hne_q1
    subst huMid_eq_w1
    let deepMap := deepMap3Of D hD3 w0 w1 w2 (st (idx p0)).vR_mem (st (idx p2)).vR_mem (st (idx q)).vR_mem h01 h12 h02
    let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
    let vK1 := k1VertexEquiv D P deepMap rot
    have hVK1_sh (i : Nat) (hi : i < K) : vK1 ⟨D.B + i, by omega⟩ = C.vertex (idx i) := by
      have h1 := k1VertexEquiv_shell D P deepMap rot ⟨i, by rw [hPeq]; exact hi⟩ (by omega)
      exact h1.trans (hPVtx i hi)
    have hVK1_dp (r : Nat) (hr : r < 3) :
        vK1 ⟨D.B + (K + r), by omega⟩ = match r with | 0 => w0 | 1 => w1 | _ => w2 := by
      have h1 := k1VertexEquiv_deep D P deepMap rot ⟨r, by omega⟩ (by omega)
      have hFin : (⟨D.B + P.size + r, by omega⟩ : Fin D.m) = ⟨D.B + (K + r), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hFin] at h1
      exact h1.trans (deepMap3Of_val D hD3 w0 w1 w2 _ _ _ h01 h12 h02 r hr)
    let zOf (i : Nat) : Nat := if p0 ≤ i && i < q then K + 0 else if q ≤ i && i < p2 then K + 2 else K + 1
    let ddsL : List TriFace := [(p0, K + 0, K + 1), (q, K + 1, K + 0), (q, K + 2, K + 1), (p2, K + 1, K + 2)]
    let allExp := d3f0Template5 K p0 q p2
    have hExpDir : ∀ ef ∈ allExp,
        ∃ (ha : D.B + ef.1 < D.m) (hb : D.B + ef.2.1 < D.m) (hc : D.B + ef.2.2 < D.m)
          (df : D.Face), df ∈ centralFaces D ∧
          directedEdges (positiveTriangle df) =
            {(vK1 ⟨D.B + ef.1, ha⟩, vK1 ⟨D.B + ef.2.1, hb⟩),
             (vK1 ⟨D.B + ef.2.1, hb⟩, vK1 ⟨D.B + ef.2.2, hc⟩),
             (vK1 ⟨D.B + ef.2.2, hc⟩, vK1 ⟨D.B + ef.1, ha⟩)} := by
      intro ef hef
      rcases List.mem_append.mp hef with hD | hS'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl | rfl
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD0, dds_mem_central D _ hfD0, ?_⟩
          rw [hVK1_sh p0 hp0Mem.1, hVK1_dp 0 (by decide), hVK1_dp 1 (by decide)]; exact hdD0
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fDq0, dds_mem_central D _ hfDq0, ?_⟩
          rw [hVK1_sh q hqMem.1, hVK1_dp 1 (by decide), hVK1_dp 0 (by decide)]; exact hdDq0
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fDq1, dds_mem_central D _ hfDq1, ?_⟩
          rw [hVK1_sh q hqMem.1, hVK1_dp 2 (by decide), hVK1_dp 1 (by decide)]; exact hdDq1
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD2, dds_mem_central D _ hfD2, ?_⟩
          rw [hVK1_sh p2 hp2Mem.1, hVK1_dp 1 (by decide), hVK1_dp 2 (by decide)]; exact hdD2
      · obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hS'
        have hi : i < K := List.mem_range.mp hiR
        have hni : (i + 1) % K < K := Nat.mod_lt _ hKPos
        have hzLt : D.B + (if p0 ≤ i && i < q then K + 0 else if q ≤ i && i < p2 then K + 2 else K + 1) < D.m := by
          split_ifs <;> omega
        refine ⟨by dsimp only; omega, by dsimp only; omega, hzLt, (st (idx i)).fOut, dss_mem_central D _ (st (idx i)).fOut_dss, ?_⟩
        have hd := fOut_dir_of_star D hCShell hNext (idx i)
        rw [hIdxRot i] at hd
        have hzEq : vK1 ⟨D.B + (if p0 ≤ i && i < q then K + 0 else if q ≤ i && i < p2 then K + 2 else K + 1), hzLt⟩ =
            (st (idx i)).vR := by
          rw [hVR_at i hi]
          by_cases c0 : p0 ≤ i ∧ i < q
          · rw [ite_eq_left c0]
            simp only [c0, decide_true, Bool.and_self, ↓reduceIte]; exact hVK1_dp 0 (by decide)
          · rw [ite_eq_right c0]
            by_cases c1 : q ≤ i ∧ i < p2
            · rw [ite_eq_left c1]
              simp only [show (decide (p0 ≤ i) && decide (i < q)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  Bool.false_eq_true, ↓reduceIte, c1, decide_true, Bool.and_self]
              exact hVK1_dp 2 (by decide)
            · rw [ite_eq_right c1]
              simp only [show (decide (p0 ≤ i) && decide (i < q)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  show (decide (q ≤ i) && decide (i < p2)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  Bool.false_eq_true, ↓reduceIte]
              exact hVK1_dp 1 (by decide)
        rw [hVK1_sh i hi, hVK1_sh ((i + 1) % K) hni, hzEq]; exact hd
    have hNoCyc := noCyc_4dds_Kdss hKPos ddsL rfl
      (fun t ht => by
        simp only [ddsL, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      (ddsL4_d3b5_cyc K p0 q p2 hp0q hqp2)
      zOf (fun i => by dsimp [zOf]; split_ifs <;> omega)
    exact centralCore_of_exp_match D hT ha0 hK sh deepMap allExp cFaces
      (by simp [allExp, d3f0Template5, hCentPart, hDds4, hDdd0]) hExpDir hNoCyc hAllExp hAllCf

set_option maxHeartbeats 400000 in
/-- Helper branch 2 of `d3_f0_centralCore_realized_of_hShell` (`fives = []`, `fours = [p0, p1, p2, p3]`). -/
private theorem d3_f0_branch44
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅)
    (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (cFaces : Array TriFace) (p0 p1 p2 p3 : Nat)
    (hCent : cFaces.size = K + 4)
    (hSLen : (canonicalDihedralHShell D hT ha0 hK sh false).toList.length = K)
    (hHS : ((canonicalDihedralHShell D hT ha0 hK sh false).toList.all fun x => x == 3 || x == 4 || x == 5) = true)
    (hfives : (List.range K).filter (fun i => (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 5) = [])
    (hfours : (List.range K).filter (fun i => (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 4) = [p0, p1, p2, p3])
    (hGap1 : p2 - p1 = 1) (hGap3 : p0 + K - p3 = 1)
    (hAllExp : ((d3f0Template44 K p0 p1 p2 p3).all fun ef => cFaces.toList.any (sameCycTriB ef)) = true)
    (hAllCf : (cFaces.toList.all fun cf => (d3f0Template44 K p0 p1 p2 p3).any (sameCycTriB cf)) = true) :
    CentralCoreRealized D hT ha0 hK sh cFaces := by
  set hS := (canonicalDihedralHShell D hT ha0 hK sh false).toList
  obtain ⟨C, hCLen, st, s0, hCShell, hNext, hVRL, hDssImg, hDdsUniq, hPVtx, hDegAt, hSumDds, hEulerD, hCentPart, _⟩ :=
    deepRing_clean_align D hT ha0 hm30 hPureEmpty hClean hK sh
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hPeq : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  let idx (i : Nat) : Fin C.length := ⟨(s0 + i % K) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hIdxRot (i : Nat) : finRotate C.length (idx i) = idx ((i + 1) % K) :=
    Fin.ext (by rw [finRotate_val]; exact idx_rot_eq s0 K C.length i hCLen)
  have hM30 : D.B + K + 3 = D.m := by
    have hSD := site_decomposition D; rw [hK, hD3] at hSD; omega
  have hS345 (i : Nat) (hi : i < K) : hS.getD i 0 = 3 ∨ hS.getD i 0 = 4 ∨ hS.getD i 0 = 5 := by
    have hL : i < hS.length := by omega
    rw [show hS.getD i 0 = hS[i]'hL by simp [List.getD, hL]]
    have h := List.all_eq_true.mp hHS _ (List.getElem_mem hL)
    simp only [Bool.or_eq_true, beq_iff_eq] at h; tauto
  · have hPw : [p0, p1, p2, p3].Pairwise (· < ·) := by
      rw [← hfours]; exact (List.pairwise_lt_range (n := K)).filter _
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
    have hp01 : p0 < p1 := hPw.1 p1 (Or.inl rfl)
    have hp12 : p1 < p2 := hPw.2.1 p2 (Or.inl rfl)
    have hp23 : p2 < p3 := hPw.2.2.1 p3 rfl
    have hMem4 (x : Nat) (hx : x ∈ [p0, p1, p2, p3]) : x < K ∧ hS.getD x 0 = 4 := by
      have : x ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) := by rw [hfours]; exact hx
      simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
    have hp0Lt := (hMem4 p0 (by simp)).1; have hp1Lt := (hMem4 p1 (by simp)).1
    have hp2Lt := (hMem4 p2 (by simp)).1; have hp3Lt := (hMem4 p3 (by simp)).1
    have hKPos : 0 < K := by omega
    have hDdsLen (i : Nat) (hi : i < K) :
        (st (idx i)).ddsF.length = if i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3 then 1 else 0 := by
      have hd := hDegAt i hi
      have hne5 : hS.getD i 0 ≠ 5 := fun h5 => by
        have : i ∈ (List.range K).filter (fun j => hS.getD j 0 == 5) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h5⟩
        rw [hfives] at this; simp at this
      by_cases h4 : i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3
      · rw [ite_eq_left h4]
        have hEq4 : hS.getD i 0 = 4 := (hMem4 i (by simpa using h4)).2
        have hd' : 3 + (st (idx i)).ddsF.length = hS.getD i 0 := hd
        rw [hEq4] at hd'; omega
      · rw [ite_eq_right h4]
        have hne4 : hS.getD i 0 ≠ 4 := fun h4' => h4 (by
          have : i ∈ (List.range K).filter (fun j => hS.getD j 0 == 4) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h4'⟩
          rw [hfours] at this; simpa using this)
        have hd' : 3 + (st (idx i)).ddsF.length = hS.getD i 0 := hd
        rcases hS345 i hi with h3 | h4' | h5'
        · rw [h3] at hd'; omega
        · exact absurd h4' hne4
        · exact absurd h5' hne5
    have hDds4 : (ddsFaces D).card = 4 := by
      rw [← hSumDds, ← sum_ddsF_over_range hCLen st s0]
      have hFn : ((List.range K).map fun i => (st (idx i)).ddsF.length) =
          (List.range K).map fun i =>
            (if i = p0 then 1 else 0) + (if i = p1 then 1 else 0) +
            (if i = p2 then 1 else 0) + (if i = p3 then 1 else 0) :=
        List.map_congr_left fun i hi => by rw [hDdsLen i (List.mem_range.mp hi)]; split_ifs <;> omega
      rw [hFn, sum_range_ite4 K p0 p1 p2 p3]; split_ifs; omega
    have hDdd0 : (dddFaces D).card = 0 := by omega
    have hRun0 := ring_run_const D hCLen hKPos hVRL s0 p0 (p1 - p0) fun j h1 h2 => by
      have hlt : p0 + j < K := by omega
      change (st ⟨(s0 + (p0 + j) % K) % C.length, _⟩).ddsF.length = 0
      rw [show (⟨(s0 + (p0 + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (p0 + j) from rfl,
        hDdsLen _ hlt]; split_ifs <;> omega
    have hRun1 := ring_run_const D hCLen hKPos hVRL s0 p1 (p2 - p1) fun j h1 h2 => by omega
    have hRun2 := ring_run_const D hCLen hKPos hVRL s0 p2 (p3 - p2) fun j h1 h2 => by
      have hlt : p2 + j < K := by omega
      change (st ⟨(s0 + (p2 + j) % K) % C.length, _⟩).ddsF.length = 0
      rw [show (⟨(s0 + (p2 + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (p2 + j) from rfl,
        hDdsLen _ hlt]; split_ifs <;> omega
    have hRun3 := ring_run_const D hCLen hKPos hVRL s0 p3 (p0 + K - p3) fun j h1 h2 => by omega
    obtain ⟨fD0, hfD0, hne0, hdD0⟩ := ddsFace_of_len1 (hCShell (idx p0)) (st (idx p0))
      (by rw [hDdsLen p0 hp0Lt]; split_ifs <;> omega)
    obtain ⟨fD1, hfD1, hne1, hdD1⟩ := ddsFace_of_len1 (hCShell (idx p1)) (st (idx p1))
      (by rw [hDdsLen p1 hp1Lt]; split_ifs <;> omega)
    obtain ⟨fD2, hfD2, hne2, hdD2⟩ := ddsFace_of_len1 (hCShell (idx p2)) (st (idx p2))
      (by rw [hDdsLen p2 hp2Lt]; split_ifs <;> omega)
    obtain ⟨fD3, hfD3, hne3, hdD3⟩ := ddsFace_of_len1 (hCShell (idx p3)) (st (idx p3))
      (by rw [hDdsLen p3 hp3Lt]; split_ifs <;> omega)
    set z0 := (st (idx p0)).vR; set z1 := (st (idx p1)).vR
    set z2 := (st (idx p2)).vR; set z3 := (st (idx p3)).vR
    have hL1 : (st (idx p1)).vL = z0 := by
      have h := (hRun0 (p1 - p0) le_rfl).2; rw [ite_eq_left (by omega : 0 < p1 - p0)] at h
      have hEq : (⟨(s0 + (p0 + (p1 - p0)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p1 :=
        Fin.ext (show (s0 + (p0 + (p1 - p0)) % K) % C.length = (s0 + p1 % K) % C.length by
          rw [show p0 + (p1 - p0) = p1 by omega])
      exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
    have hL2 : (st (idx p2)).vL = z1 := by
      have h := (hRun1 (p2 - p1) le_rfl).2; rw [ite_eq_left (by omega : 0 < p2 - p1)] at h
      have hEq : (⟨(s0 + (p1 + (p2 - p1)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p2 :=
        Fin.ext (show (s0 + (p1 + (p2 - p1)) % K) % C.length = (s0 + p2 % K) % C.length by
          rw [show p1 + (p2 - p1) = p2 by omega])
      exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
    have hL3 : (st (idx p3)).vL = z2 := by
      have h := (hRun2 (p3 - p2) le_rfl).2; rw [ite_eq_left (by omega : 0 < p3 - p2)] at h
      have hEq : (⟨(s0 + (p2 + (p3 - p2)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p3 :=
        Fin.ext (show (s0 + (p2 + (p3 - p2)) % K) % C.length = (s0 + p3 % K) % C.length by
          rw [show p2 + (p3 - p2) = p3 by omega])
      exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
    have hL0 : (st (idx p0)).vL = z3 := by
      have h := (hRun3 (p0 + K - p3) le_rfl).2; rw [ite_eq_left (by omega : 0 < p0 + K - p3)] at h
      have hM : (p3 + (p0 + K - p3)) % K = p0 % K := by
        rw [show p3 + (p0 + K - p3) = p0 + K by omega, Nat.add_mod_right]
      have hEq : (⟨(s0 + (p3 + (p0 + K - p3)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p0 :=
        Fin.ext (show (s0 + (p3 + (p0 + K - p3)) % K) % C.length = (s0 + p0 % K) % C.length by rw [hM])
      exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
    rw [hL0] at hdD0 hne0; rw [hL1] at hdD1 hne1; rw [hL2] at hdD2 hne2; rw [hL3] at hdD3 hne3
    have hVR_at (j : Nat) (hj : j < K) :
        (st (idx j)).vR =
          if p0 ≤ j ∧ j < p1 then z0
          else if p1 ≤ j ∧ j < p2 then z1
          else if p2 ≤ j ∧ j < p3 then z2 else z3 := by
      by_cases c0 : p0 ≤ j ∧ j < p1
      · rw [ite_eq_left c0]; have h := (hRun0 (j - p0) (by omega)).1
        rw [ite_eq_left (by omega : j - p0 < p1 - p0)] at h
        have hEq : (⟨(s0 + (p0 + (j - p0)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
          Fin.ext (show (s0 + (p0 + (j - p0)) % K) % C.length = (s0 + j % K) % C.length by
            rw [show p0 + (j - p0) = j by omega])
        exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
      · rw [ite_eq_right c0]; by_cases c1 : p1 ≤ j ∧ j < p2
        · rw [ite_eq_left c1]; have : j = p1 := by omega
          subst this; rfl
        · rw [ite_eq_right c1]; by_cases c2 : p2 ≤ j ∧ j < p3
          · rw [ite_eq_left c2]; have h := (hRun2 (j - p2) (by omega)).1
            rw [ite_eq_left (by omega : j - p2 < p3 - p2)] at h
            have hEq : (⟨(s0 + (p2 + (j - p2)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
              Fin.ext (show (s0 + (p2 + (j - p2)) % K) % C.length = (s0 + j % K) % C.length by
                rw [show p2 + (j - p2) = j by omega])
            exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
          · rw [ite_eq_right c2]; have : j = p3 := by omega
            subst this; rfl
    have hAllSub : DeepSites D ⊆ {z0, z1, z2, z3} := fun z hz => by
      obtain ⟨i', hi'⟩ := deep_mem_some_ddsV D (by omega) hCShell hNext hDssImg hDdsUniq hz
      obtain ⟨j', hj'Lt, rfl⟩ := idx_surj hKPos s0 hCLen i'
      have hle1 : (st (idx j')).ddsF.length ≤ 1 := by rw [hDdsLen j' hj'Lt]; split_ifs <;> omega
      rcases ddsV_subset_ends (st (idx j')) hle1 hi' with hL | hR
      · rw [hL]
        have hPrev : (st (idx j')).vL = (st (idx ((j' + K - 1) % K))).vR := by
          have hS := hVRL (idx ((j' + K - 1) % K))
          rw [hIdxRot, show ((j' + K - 1) % K + 1) % K = j' by
            rw [Nat.mod_add_mod, show j' + K - 1 + 1 = j' + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj'Lt]] at hS
          exact hS.symm
        rw [hPrev, hVR_at _ (Nat.mod_lt _ hKPos)]; split_ifs <;> simp
      · rw [hR, hVR_at j' hj'Lt]; split_ifs <;> simp
    have hDdsEq : ddsFaces D = {fD0, fD1, fD2, fD3} := by
      apply (Finset.eq_of_subset_of_card_le (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption) ?_).symm
      have hShNe (a b : Nat) (ha : a < K) (hb : b < K) (hab : a ≠ b) :
          C.vertex (idx a) ≠ C.vertex (idx b) := fun e => by
        have hv := congrArg Fin.val (C.vertex_injective e)
        dsimp [idx] at hv; rw [hCLen, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
        have h1 : s0 % K < K := Nat.mod_lt _ hKPos
        have h2 : s0 - s0 % K = K * (s0 / K) := by have := Nat.div_add_mod s0 K; omega
        have h3 : s0 % K ≤ s0 := Nat.mod_le _ _
        have hmod : (s0 + a) % K = (s0 + b) % K := by
          simpa only [Nat.mod_mod] using hv
        have ha' : ((s0 + a) % K + (K - s0 % K)) % K = a := by
          rw [Nat.mod_add_mod, show s0 + a + (K - s0 % K) = a + (s0 - s0 % K) + K by omega,
            Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hb' : ((s0 + b) % K + (K - s0 % K)) % K = b := by
          rw [Nat.mod_add_mod, show s0 + b + (K - s0 % K) = b + (s0 - s0 % K) + K by omega,
            Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
        exact hab (by rw [← ha', ← hb', hmod])
      have hNotD (a : Nat) (z : Fin D.m) (hz : z ∈ DeepSites D) : C.vertex (idx a) ≠ z :=
        fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e ▸ hCShell _) hz
      have f01 : fD0 ≠ fD1 := fun e => by
        have hm : C.vertex (idx p0) ∈ fD1.val := by rw [← e, face_val_of_dir hdD0]; simp
        rw [face_val_of_dir hdD1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p0 p1 hp0Lt hp1Lt (by omega) h
        · exact hNotD p0 _ (st (idx p1)).vR_mem h
        · exact hNotD p0 _ (st (idx p0)).vR_mem h
      have f02 : fD0 ≠ fD2 := fun e => by
        have hm : C.vertex (idx p0) ∈ fD2.val := by rw [← e, face_val_of_dir hdD0]; simp
        rw [face_val_of_dir hdD2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p0 p2 hp0Lt hp2Lt (by omega) h
        · exact hNotD p0 _ (st (idx p2)).vR_mem h
        · exact hNotD p0 _ (st (idx p1)).vR_mem h
      have f03 : fD0 ≠ fD3 := fun e => by
        have hm : C.vertex (idx p0) ∈ fD3.val := by rw [← e, face_val_of_dir hdD0]; simp
        rw [face_val_of_dir hdD3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p0 p3 hp0Lt hp3Lt (by omega) h
        · exact hNotD p0 _ (st (idx p3)).vR_mem h
        · exact hNotD p0 _ (st (idx p2)).vR_mem h
      have f12 : fD1 ≠ fD2 := fun e => by
        have hm : C.vertex (idx p1) ∈ fD2.val := by rw [← e, face_val_of_dir hdD1]; simp
        rw [face_val_of_dir hdD2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p1 p2 hp1Lt hp2Lt (by omega) h
        · exact hNotD p1 _ (st (idx p2)).vR_mem h
        · exact hNotD p1 _ (st (idx p1)).vR_mem h
      have f13 : fD1 ≠ fD3 := fun e => by
        have hm : C.vertex (idx p1) ∈ fD3.val := by rw [← e, face_val_of_dir hdD1]; simp
        rw [face_val_of_dir hdD3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p1 p3 hp1Lt hp3Lt (by omega) h
        · exact hNotD p1 _ (st (idx p3)).vR_mem h
        · exact hNotD p1 _ (st (idx p2)).vR_mem h
      have f23 : fD2 ≠ fD3 := fun e => by
        have hm : C.vertex (idx p2) ∈ fD3.val := by rw [← e, face_val_of_dir hdD2]; simp
        rw [face_val_of_dir hdD3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hShNe p2 p3 hp2Lt hp3Lt (by omega) h
        · exact hNotD p2 _ (st (idx p3)).vR_mem h
        · exact hNotD p2 _ (st (idx p2)).vR_mem h
      rw [Finset.card_insert_of_notMem (by simp [f01, f02, f03]),
          Finset.card_insert_of_notMem (by simp [f12, f13]),
          Finset.card_insert_of_notMem (by simp [f23]), Finset.card_singleton, hDds4]
    -- Pigeonhole on `{z0, z1, z2, z3}` covering 3-element `DeepSites D`: `z0 = z2 ∨ z1 = z3`.
    -- `z0 = z2` forces `siteDegree z1 ≤ 3 < 4` (contradicting `interior_degree_ge_four`!).
    have hz13 : z1 = z3 ∧ z0 ≠ z2 := by
      have hOr : z0 = z2 ∨ z1 = z3 := by
        by_contra hBoth; push Not at hBoth
        have hCard4 : ({z0, z1, z2, z3} : Finset (Fin D.m)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hne1, hBoth.1, hne0.symm]),
              Finset.card_insert_of_notMem (by simp [hne2, hBoth.2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        have hLe := Finset.card_le_card (show ({z0, z1, z2, z3} : Finset (Fin D.m)) ⊆ DeepSites D from
          fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact (st (idx p0)).vR_mem
            · exact (st (idx p1)).vR_mem
            · exact (st (idx p2)).vR_mem
            · exact (st (idx p3)).vR_mem)
        rw [hCard4, DeepSites_card, hD3] at hLe; omega
      rcases hOr with h02 | h13
      · exfalso
        have hDeg := interior_degree_ge_four D (DeepSites_subset_interior D (st (idx p1)).vR_mem)
        have hSub : neighbors D.center z1 ⊆ {C.vertex (idx p1), C.vertex (idx p2), z0} := fun x hx => by
          have hadj := mem_neighbors.mp hx
          obtain ⟨f, hzF, hxF⟩ := face_of_adjacent D hadj
          have hne3 : (f.val ∩ DeepSites D).card ≠ 3 := fun h3 => by
            have hm : f ∈ dddFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
            rw [Finset.card_eq_zero.mp hDdd0] at hm; exact Finset.notMem_empty _ hm
          have hge1 : 1 ≤ (f.val ∩ DeepSites D).card :=
            Finset.card_pos.mpr ⟨z1, Finset.mem_inter.mpr ⟨hzF, (st (idx p1)).vR_mem⟩⟩
          have hle2 : (f.val ∩ DeepSites D).card ≤ 2 := by
            have hle3 : (f.val ∩ DeepSites D).card ≤ 3 :=
              (Finset.card_le_card (Finset.inter_subset_left (s₂ := DeepSites D))).trans f.card.le
            omega
          have h1_ne_3 : z1 ≠ z3 := fun e => by
            have hSub2 : DeepSites D ⊆ {z0, z1} := fun z hz => by
              have := hAllSub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact Or.inl h02.symm
              · exact Or.inr e.symm
            have hLe := Finset.card_le_card hSub2
            have hC2 := Finset.card_le_two (a := z0) (b := z1)
            rw [DeepSites_card, hD3] at hLe; omega
          interval_cases hc : (f.val ∩ DeepSites D).card
          · have hDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
            rw [← hDssImg] at hDss; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hDss
            have hV := (st i).fOut_val; rw [← hNext i, hi] at hV
            rw [hV] at hzF hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF hxF
            rcases hzF with hzR | hzS1 | hzS2
            · obtain ⟨j, hjLt, rfl⟩ := idx_surj hKPos s0 hCLen i
              have hA := hVR_at j hjLt; rw [← hzR] at hA
              have hjp1 : j = p1 := by
                split_ifs at hA
                · exact absurd hA hne1.symm
                · omega
                · exact absurd (hA.trans h02.symm) hne1.symm
                · exact absurd hA h1_ne_3
              rw [hjp1] at hzR hxF
              rcases hxF with hxR | hxS1 | hxS2
              · exact absurd (hxR.trans hzR.symm) hadj.1.symm
              · exact Finset.mem_insert.mpr (Or.inl hxS1)
              · have hR1 : finRotate C.length (idx p1) = idx p2 := by
                  rw [hIdxRot p1, show (p1 + 1) % K = p2 by rw [show p1 + 1 = p2 by omega, Nat.mod_eq_of_lt hp2Lt]]
                rw [hR1] at hxS2
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hxS2)))
            · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (show z1 ∈ ShellSites D by rw [hzS1]; exact hCShell _) (st (idx p1)).vR_mem).elim
            · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (show z1 ∈ ShellSites D by rw [hzS2]; exact hCShell _) (st (idx p1)).vR_mem).elim
          · have hDds : f ∈ ddsFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
            rw [hDdsEq] at hDds; simp only [Finset.mem_insert, Finset.mem_singleton] at hDds
            rcases hDds with rfl | rfl | rfl | rfl
            · rw [face_val_of_dir hdD0] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
              rcases hzF with h | h | h
              · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (show z1 ∈ ShellSites D by rw [h]; exact hCShell _) (st (idx p1)).vR_mem).elim
              · exact absurd h hne1.symm
              · exact absurd h h1_ne_3
            · rw [face_val_of_dir hdD1] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
              rcases hxF with h | h | h
              · simp [h]
              · exact absurd h.symm hadj.1
              · simp [h]
            · rw [face_val_of_dir hdD2] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
              rcases hxF with h | h | h
              · simp [h]
              · simp [h, h02.symm]
              · exact absurd h.symm hadj.1
            · rw [face_val_of_dir hdD3] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
              rcases hzF with h | h | h
              · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (show z1 ∈ ShellSites D by rw [h]; exact hCShell _) (st (idx p1)).vR_mem).elim
              · exact absurd h h1_ne_3
              · exact absurd (h.trans h02.symm) hne1.symm
        have hLe := Finset.card_le_card hSub
        have hC3 : ({C.vertex (idx p1), C.vertex (idx p2), z0} : Finset (Fin D.m)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        change 4 ≤ (neighbors D.center z1).card at hDeg; omega
      · refine ⟨h13, fun h02 => ?_⟩
        have hSub2 : DeepSites D ⊆ {z0, z1} := fun z hz => by
          have := hAllSub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl h02.symm
          · exact Or.inr h13.symm
        have hLe := Finset.card_le_card hSub2
        have hC2 := Finset.card_le_two (a := z0) (b := z1)
        rw [DeepSites_card, hD3] at hLe; omega
    obtain ⟨h13, h02⟩ := hz13
    let deepMap := deepMap3Of D hD3 z0 z3 z2 (st (idx p0)).vR_mem (st (idx p3)).vR_mem (st (idx p2)).vR_mem
      (h13 ▸ hne1) (h13 ▸ hne2) h02
    let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
    let vK1 := k1VertexEquiv D P deepMap rot
    have hVK1_sh (i : Nat) (hi : i < K) : vK1 ⟨D.B + i, by omega⟩ = C.vertex (idx i) := by
      have h1 := k1VertexEquiv_shell D P deepMap rot ⟨i, by rw [hPeq]; exact hi⟩ (by omega)
      exact h1.trans (hPVtx i hi)
    have hVK1_dp (r : Nat) (hr : r < 3) :
        vK1 ⟨D.B + (K + r), by omega⟩ = match r with | 0 => z0 | 1 => z3 | _ => z2 := by
      have h1 := k1VertexEquiv_deep D P deepMap rot ⟨r, by omega⟩ (by omega)
      have hFin : (⟨D.B + P.size + r, by omega⟩ : Fin D.m) = ⟨D.B + (K + r), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hFin] at h1
      exact h1.trans (deepMap3Of_val D hD3 z0 z3 z2 _ _ _ (h13 ▸ hne1) (h13 ▸ hne2) h02 r hr)
    let zOf (i : Nat) : Nat :=
      if p0 ≤ i && i < p1 then K + 0 else if p1 ≤ i && i < p2 then K + 1
      else if p2 ≤ i && i < p3 then K + 2 else K + 1
    let ddsL : List TriFace := [(p0, K + 0, K + 1), (p1, K + 1, K + 0), (p2, K + 2, K + 1), (p3, K + 1, K + 2)]
    let allExp := d3f0Template44 K p0 p1 p2 p3
    have hExpDir : ∀ ef ∈ allExp,
        ∃ (ha : D.B + ef.1 < D.m) (hb : D.B + ef.2.1 < D.m) (hc : D.B + ef.2.2 < D.m)
          (df : D.Face), df ∈ centralFaces D ∧
          directedEdges (positiveTriangle df) =
            {(vK1 ⟨D.B + ef.1, ha⟩, vK1 ⟨D.B + ef.2.1, hb⟩),
             (vK1 ⟨D.B + ef.2.1, hb⟩, vK1 ⟨D.B + ef.2.2, hc⟩),
             (vK1 ⟨D.B + ef.2.2, hc⟩, vK1 ⟨D.B + ef.1, ha⟩)} := by
      intro ef hef
      rcases List.mem_append.mp hef with hD | hS'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl | rfl
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD0, dds_mem_central D _ hfD0, ?_⟩
          rw [hVK1_sh p0 hp0Lt, hVK1_dp 0 (by decide), hVK1_dp 1 (by decide)]; exact hdD0
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD1, dds_mem_central D _ hfD1, ?_⟩
          rw [hVK1_sh p1 hp1Lt, hVK1_dp 1 (by decide), hVK1_dp 0 (by decide)]; rw [← h13]; exact hdD1
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD2, dds_mem_central D _ hfD2, ?_⟩
          rw [hVK1_sh p2 hp2Lt, hVK1_dp 2 (by decide), hVK1_dp 1 (by decide)]; rw [← h13]; exact hdD2
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD3, dds_mem_central D _ hfD3, ?_⟩
          rw [hVK1_sh p3 hp3Lt, hVK1_dp 1 (by decide), hVK1_dp 2 (by decide)]; exact hdD3
      · obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hS'
        have hi : i < K := List.mem_range.mp hiR
        have hni : (i + 1) % K < K := Nat.mod_lt _ hKPos
        have hzLt : D.B + (if p0 ≤ i && i < p1 then K + 0 else if p1 ≤ i && i < p2 then K + 1
            else if p2 ≤ i && i < p3 then K + 2 else K + 1) < D.m := by split_ifs <;> omega
        refine ⟨by dsimp only; omega, by dsimp only; omega, hzLt, (st (idx i)).fOut, dss_mem_central D _ (st (idx i)).fOut_dss, ?_⟩
        have hd := fOut_dir_of_star D hCShell hNext (idx i); rw [hIdxRot i] at hd
        have hzEq : vK1 ⟨D.B + (if p0 ≤ i && i < p1 then K + 0 else if p1 ≤ i && i < p2 then K + 1
            else if p2 ≤ i && i < p3 then K + 2 else K + 1), hzLt⟩ = (st (idx i)).vR := by
          rw [hVR_at i hi]
          by_cases c0 : p0 ≤ i ∧ i < p1
          · rw [ite_eq_left c0]
            simp only [c0, decide_true, Bool.and_self, ↓reduceIte]; exact hVK1_dp 0 (by decide)
          · rw [ite_eq_right c0]
            by_cases c1 : p1 ≤ i ∧ i < p2
            · rw [ite_eq_left c1]
              simp only [show (decide (p0 ≤ i) && decide (i < p1)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  Bool.false_eq_true, ↓reduceIte, c1, decide_true, Bool.and_self]
              exact (hVK1_dp 1 (by decide)).trans h13.symm
            · rw [ite_eq_right c1]
              by_cases c2 : p2 ≤ i ∧ i < p3
              · rw [ite_eq_left c2]
                simp only [show (decide (p0 ≤ i) && decide (i < p1)) = false by
                      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                    show (decide (p1 ≤ i) && decide (i < p2)) = false by
                      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                    Bool.false_eq_true, ↓reduceIte, c2, decide_true, Bool.and_self]
                exact hVK1_dp 2 (by decide)
              · rw [ite_eq_right c2]
                simp only [show (decide (p0 ≤ i) && decide (i < p1)) = false by
                      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                    show (decide (p1 ≤ i) && decide (i < p2)) = false by
                      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                    show (decide (p2 ≤ i) && decide (i < p3)) = false by
                      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                    Bool.false_eq_true, ↓reduceIte]
                exact hVK1_dp 1 (by decide)
        rw [hVK1_sh i hi, hVK1_sh ((i + 1) % K) hni, hzEq]; exact hd
    have hNoCyc := noCyc_4dds_Kdss hKPos ddsL rfl
      (fun t ht => by
        simp only [ddsL, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      (fun i j h1 _ => ddsL4_d3b44_inj K p0 p1 p2 p3 hp01 hp12 hp23 i j h1)
      zOf (fun i => by dsimp [zOf]; split_ifs <;> omega)
    exact centralCore_of_exp_match D hT ha0 hK sh deepMap allExp cFaces
      (by simp [allExp, d3f0Template44, hCentPart, hDds4, hDdd0]) hExpDir hNoCyc hAllExp hAllCf

/-- **Unconditional `d = 3, f = 0` (`P_3`) Central-Core Reconstruction**:
requires **ZERO** `deepMap`, **ZERO** `hDDD0`, and **ZERO** chord premise. -/
theorem d3_f0_centralCore_realized_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅)
    (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (cFaces : Array TriFace)
    (hForm : checkD3F0CentralForm K (canonicalDihedralHShell D hT ha0 hK sh false).toList cFaces = true) :
    CentralCoreRealized D hT ha0 hK sh cFaces := by
  unfold checkD3F0CentralForm at hForm
  simp only [Bool.and_eq_true, beq_iff_eq] at hForm
  obtain ⟨⟨⟨hSLen, hHS⟩, hCent⟩, hMatch⟩ := hForm
  generalize hfives : (List.range K).filter (fun i =>
    (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 5) = fives at hMatch
  generalize hfours : (List.range K).filter (fun i =>
    (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 4) = fours at hMatch
  split at hMatch
  · rename_i q p0 p2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hMatch
    obtain ⟨⟨hp0q, hqp2⟩, hAllExp, hAllCf⟩ := hMatch
    exact d3_f0_branch5 D hT ha0 hm30 hPureEmpty hClean hD3 hK sh cFaces q p0 p2
      hCent hSLen hHS hfives hfours hp0q hqp2 hAllExp hAllCf
  · rename_i p0 p1 p2 p3
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    obtain ⟨⟨hGap1, hGap3⟩, hAllExp, hAllCf⟩ := hMatch
    exact d3_f0_branch44 D hT ha0 hm30 hPureEmpty hClean hD3 hK sh cFaces p0 p1 p2 p3
      hCent hSLen hHS hfives hfours hGap1 hGap3 hAllExp hAllCf
  · simp at hMatch

/-! ## Section 2: `d = 4, cSS = 0, f = 2` (`K_4 - e`) Chord Dichotomy & Reconstruction -/

/-- Canonical `d = 4, cSS = 0, f = 2` (`K_4 - e`) central face list with chord `(K+0, K+2)`
for four `4`-positions `p0 < p1 < p2 < p3` (`[p_r..p_{r+1}) → K + r`). -/
def d4f2Template (K p0 p1 p2 p3 : Nat) : List TriFace :=
  let zOf (i : Nat) : Nat :=
    if p0 ≤ i && i < p1 then K + 0
    else if p1 ≤ i && i < p2 then K + 1
    else if p2 ≤ i && i < p3 then K + 2
    else K + 3
  [(K + 0, K + 1, K + 2), (K + 0, K + 2, K + 3),
   (p0, K + 0, K + 3), (p1, K + 1, K + 0), (p2, K + 2, K + 1), (p3, K + 3, K + 2)] ++
    (List.range K).map fun i => (i, (i + 1) % K, zOf i)

/-- Exact cyclic-orientation checker for a clean `d = 4, cSS = 0, f = 2` (`K_4 - e`)
central triangulation with chord `(K+0, K+2)`. -/
def checkD4CSS0F2CentralForm (K : Nat) (hS : List Nat) (cFaces : Array TriFace) : Bool :=
  let ps := (List.range K).filter fun i => hS.getD i 0 == 4
  (hS.length == K) &&
  hS.all (fun x => x == 3 || x == 4) &&
  (ps.length == 4) &&
  (cFaces.size == K + 6) &&
  match ps with
  | [p0, p1, p2, p3] =>
    let exp := d4f2Template K p0 p1 p2 p3
    exp.all (fun ef => cFaces.toList.any (sameCycTriB ef)) &&
    cFaces.toList.all (fun cf => exp.any (sameCycTriB cf))
  | _ => false

/-- Intrinsic geometric predicate: in `D` rotated by `sh`, the deep vertex incident to
rim edge `(a0, b0)` is Voronoi-adjacent to the deep vertex incident to rim edge `(a2, b2)`. -/
def D4EdgeChord (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sh : Nat) (a0 b0 a2 b2 : Nat) : Prop :=
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  ∃ (z0 z2 : Fin D.m) (f0 f2 : D.Face),
    z0 ∈ DeepSites D ∧ z2 ∈ DeepSites D ∧
    f0 ∈ dssFaces D ∧ f2 ∈ dssFaces D ∧
    P.vertex ⟨a0 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f0.val ∧
    P.vertex ⟨b0 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f0.val ∧
    z0 ∈ f0.val ∧
    P.vertex ⟨a2 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f2.val ∧
    P.vertex ⟨b2 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f2.val ∧
    z2 ∈ f2.val ∧
    VoronoiAdjacent D.center z0 z2

set_option maxHeartbeats 800000 in
/-- **Unconditional `d = 4, cSS = 0, f = 2` (`K_4 - e`) Chord Dichotomy**:
for ANY clean cover `D` with `deepCount D = 4` whose `hShell` at shift `sh` has four `4`s
at `p0 < p1 < p2 < p3` and `K - 4` `3`s, proves `dds = 4`, `ddd = 2`, 4 distinct deep
vertices `(z0, z1, z2, z3)`, and the exact mutually-exclusive chord dichotomy:
- **Case `(0, 2)`**: `D4EdgeChord D hT ha0 sh p0 (p0+1) p2 (p2+1)` ∧ `¬ D4EdgeChord ... p1 (p1+1) p3 (p3+1)` ∧
  `CentralCoreRealized D hT ha0 hK sh (d4f2Template K p0 p1 p2 p3).toArray`
- **Case `(1, 3)`**: `D4EdgeChord D hT ha0 sh p1 (p1+1) p3 (p3+1)` ∧ `¬ D4EdgeChord ... p0 (p0+1) p2 (p2+1)` ∧
  `CentralCoreRealized D hT ha0 hK (sh + p1) (d4f2Template K 0 (p2 - p1) (p3 - p1) (p0 + K - p1)).toArray`
  (matching the chord-flipped twin skeleton!). -/
theorem d4_cSS0_f2_centralCore_realized_dichotomy
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅)
    (hClean : oooBoundaryEdges D = ∅)
    (hD4 : deepCount D = 4)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {p0 p1 p2 p3 : Nat}
    (hp : (List.range K).filter (fun i =>
      (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 4) = [p0, p1, p2, p3])
    (h34 : (canonicalDihedralHShell D hT ha0 hK sh false).toList.all (fun x => x == 3 || x == 4) = true) :
    (D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1) ∧
      ¬ D4EdgeChord D hT ha0 sh p1 (p1 + 1) p3 (p3 + 1) ∧
      CentralCoreRealized D hT ha0 hK sh (d4f2Template K p0 p1 p2 p3).toArray) ∨
    (D4EdgeChord D hT ha0 sh p1 (p1 + 1) p3 (p3 + 1) ∧
      ¬ D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1) ∧
      CentralCoreRealized D hT ha0 hK (sh + p1)
        (d4f2Template K 0 (p2 - p1) (p3 - p1) (p0 + K - p1)).toArray) := by
  set hS := (canonicalDihedralHShell D hT ha0 hK sh false).toList
  obtain ⟨C, hCLen, st, s0, hCShell, hNext, hVRL, hDssImg, hDdsUniq, hPVtx, hDegAt, hSumDds, hEulerD, hCentPart, _⟩ :=
    deepRing_clean_align D hT ha0 hm30 hPureEmpty hClean hK sh
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hPeq : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  let idx (i : Nat) : Fin C.length := ⟨(s0 + i % K) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hIdxRot (i : Nat) : finRotate C.length (idx i) = idx ((i + 1) % K) :=
    Fin.ext (by rw [finRotate_val]; exact idx_rot_eq s0 K C.length i hCLen)
  have hM30 : D.B + K + 4 = D.m := by
    have hSD := site_decomposition D; rw [hK, hD4] at hSD; omega
  have hSLen : hS.length = K := by
    change (canonicalDihedralHShell D hT ha0 hK sh false).toList.length = K
    rw [Array.length_toList]; exact DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_size D _
  have hPw : [p0, p1, p2, p3].Pairwise (· < ·) := by
    rw [← hp]; exact (List.pairwise_lt_range (n := K)).filter _
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
  have hp01 : p0 < p1 := hPw.1 p1 (Or.inl rfl)
  have hp12 : p1 < p2 := hPw.2.1 p2 (Or.inl rfl)
  have hp23 : p2 < p3 := hPw.2.2.1 p3 rfl
  have hMem4 (x : Nat) (hx : x ∈ [p0, p1, p2, p3]) : x < K ∧ hS.getD x 0 = 4 := by
    have : x ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) := by rw [hp]; exact hx
    simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
  have hp0Lt := (hMem4 p0 (by simp)).1; have hp1Lt := (hMem4 p1 (by simp)).1
  have hp2Lt := (hMem4 p2 (by simp)).1; have hp3Lt := (hMem4 p3 (by simp)).1
  have hKPos : 0 < K := by omega
  have hDdsLen (i : Nat) (hi : i < K) :
      (st (idx i)).ddsF.length = if i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3 then 1 else 0 := by
    have hd : 3 + (st (idx i)).ddsF.length = hS.getD i 0 := hDegAt i hi
    by_cases h4 : i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3
    · rw [ite_eq_left h4]; rw [(hMem4 i (by simpa using h4)).2] at hd; omega
    · rw [ite_eq_right h4]
      have hne4 : hS.getD i 0 ≠ 4 := fun h4' => h4 (by
        have : i ∈ (List.range K).filter (fun j => hS.getD j 0 == 4) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h4'⟩
        rw [hp] at this; simpa using this)
      have hL : i < hS.length := by omega
      have h3or4 := List.all_eq_true.mp h34 _ (List.getElem_mem hL)
      have hGet : hS.getD i 0 = hS[i]'hL := by simp [List.getD, hL]
      rw [hGet] at hne4 hd
      simp only [Bool.or_eq_true, beq_iff_eq] at h3or4
      have h3 := h3or4.resolve_right hne4; rw [h3] at hd; omega
  have hDds4 : (ddsFaces D).card = 4 := by
    rw [← hSumDds, ← sum_ddsF_over_range hCLen st s0]
    have hFn : ((List.range K).map fun i => (st (idx i)).ddsF.length) =
        (List.range K).map fun i =>
          (if i = p0 then 1 else 0) + (if i = p1 then 1 else 0) +
          (if i = p2 then 1 else 0) + (if i = p3 then 1 else 0) :=
      List.map_congr_left fun i hi => by rw [hDdsLen i (List.mem_range.mp hi)]; split_ifs <;> omega
    rw [hFn, sum_range_ite4 K p0 p1 p2 p3]; split_ifs; omega
  have hDdd2 : (dddFaces D).card = 2 := by omega
  have hRun0 := ring_run_const D hCLen hKPos hVRL s0 p0 (p1 - p0) fun j h1 h2 => by
    have hlt : p0 + j < K := by omega
    change (st ⟨(s0 + (p0 + j) % K) % C.length, _⟩).ddsF.length = 0
    rw [show (⟨(s0 + (p0 + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (p0 + j) from rfl,
      hDdsLen _ hlt]; split_ifs <;> omega
  have hRun1 := ring_run_const D hCLen hKPos hVRL s0 p1 (p2 - p1) fun j h1 h2 => by
    have hlt : p1 + j < K := by omega
    change (st ⟨(s0 + (p1 + j) % K) % C.length, _⟩).ddsF.length = 0
    rw [show (⟨(s0 + (p1 + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (p1 + j) from rfl,
      hDdsLen _ hlt]; split_ifs <;> omega
  have hRun2 := ring_run_const D hCLen hKPos hVRL s0 p2 (p3 - p2) fun j h1 h2 => by
    have hlt : p2 + j < K := by omega
    change (st ⟨(s0 + (p2 + j) % K) % C.length, _⟩).ddsF.length = 0
    rw [show (⟨(s0 + (p2 + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (p2 + j) from rfl,
      hDdsLen _ hlt]; split_ifs <;> omega
  have hRun3 := ring_run_const D hCLen hKPos hVRL s0 p3 (p0 + K - p3) fun j h1 h2 => by
    have hNe : (p3 + j) % K ≠ p0 ∧ (p3 + j) % K ≠ p1 ∧ (p3 + j) % K ≠ p2 ∧ (p3 + j) % K ≠ p3 := by
      by_cases c : p3 + j < K
      · rw [Nat.mod_eq_of_lt c]; omega
      · rw [show p3 + j = (p3 + j - K) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    change (st ⟨(s0 + (p3 + j) % K) % C.length, _⟩).ddsF.length = 0
    have hEqI : (⟨(s0 + (p3 + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx ((p3 + j) % K) :=
      Fin.ext (by simp [idx])
    rw [hEqI, hDdsLen _ (Nat.mod_lt _ hKPos)]; split_ifs <;> omega
  obtain ⟨fD0, hfD0, hne0, hdD0⟩ := ddsFace_of_len1 (hCShell (idx p0)) (st (idx p0))
    (by rw [hDdsLen p0 hp0Lt]; split_ifs <;> omega)
  obtain ⟨fD1, hfD1, hne1, hdD1⟩ := ddsFace_of_len1 (hCShell (idx p1)) (st (idx p1))
    (by rw [hDdsLen p1 hp1Lt]; split_ifs <;> omega)
  obtain ⟨fD2, hfD2, hne2, hdD2⟩ := ddsFace_of_len1 (hCShell (idx p2)) (st (idx p2))
    (by rw [hDdsLen p2 hp2Lt]; split_ifs <;> omega)
  obtain ⟨fD3, hfD3, hne3, hdD3⟩ := ddsFace_of_len1 (hCShell (idx p3)) (st (idx p3))
    (by rw [hDdsLen p3 hp3Lt]; split_ifs <;> omega)
  set z0 := (st (idx p0)).vR; set z1 := (st (idx p1)).vR
  set z2 := (st (idx p2)).vR; set z3 := (st (idx p3)).vR
  have hL1 : (st (idx p1)).vL = z0 := by
    have h := (hRun0 (p1 - p0) le_rfl).2; rw [ite_eq_left (by omega : 0 < p1 - p0)] at h
    have hEq : (⟨(s0 + (p0 + (p1 - p0)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p1 :=
      Fin.ext (by simp [idx, show p0 + (p1 - p0) = p1 by omega])
    exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
  have hL2 : (st (idx p2)).vL = z1 := by
    have h := (hRun1 (p2 - p1) le_rfl).2; rw [ite_eq_left (by omega : 0 < p2 - p1)] at h
    have hEq : (⟨(s0 + (p1 + (p2 - p1)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p2 :=
      Fin.ext (by simp [idx, show p1 + (p2 - p1) = p2 by omega])
    exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
  have hL3 : (st (idx p3)).vL = z2 := by
    have h := (hRun2 (p3 - p2) le_rfl).2; rw [ite_eq_left (by omega : 0 < p3 - p2)] at h
    have hEq : (⟨(s0 + (p2 + (p3 - p2)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p3 :=
      Fin.ext (by simp [idx, show p2 + (p3 - p2) = p3 by omega])
    exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
  have hL0 : (st (idx p0)).vL = z3 := by
    have h := (hRun3 (p0 + K - p3) le_rfl).2; rw [ite_eq_left (by omega : 0 < p0 + K - p3)] at h
    have hM : (p3 + (p0 + K - p3)) % K = p0 % K := by
      rw [show p3 + (p0 + K - p3) = p0 + K by omega, Nat.add_mod_right]
    have hEq : (⟨(s0 + (p3 + (p0 + K - p3)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p0 :=
      Fin.ext (by simp [idx, hM])
    exact (congrArg (fun x => (st x).vL) hEq.symm).trans h
  rw [hL0] at hdD0 hne0; rw [hL1] at hdD1 hne1; rw [hL2] at hdD2 hne2; rw [hL3] at hdD3 hne3
  have hVR_at (j : Nat) (hj : j < K) :
      (st (idx j)).vR =
        if p0 ≤ j ∧ j < p1 then z0
        else if p1 ≤ j ∧ j < p2 then z1
        else if p2 ≤ j ∧ j < p3 then z2 else z3 := by
    by_cases c0 : p0 ≤ j ∧ j < p1
    · rw [ite_eq_left c0]; have h := (hRun0 (j - p0) (by omega)).1
      rw [ite_eq_left (by omega : j - p0 < p1 - p0)] at h
      have hEq : (⟨(s0 + (p0 + (j - p0)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
        Fin.ext (by simp [idx, show p0 + (j - p0) = j by omega])
      exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
    · rw [ite_eq_right c0]; by_cases c1 : p1 ≤ j ∧ j < p2
      · rw [ite_eq_left c1]; have h := (hRun1 (j - p1) (by omega)).1
        rw [ite_eq_left (by omega : j - p1 < p2 - p1)] at h
        have hEq : (⟨(s0 + (p1 + (j - p1)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
          Fin.ext (by simp [idx, show p1 + (j - p1) = j by omega])
        exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
      · rw [ite_eq_right c1]; by_cases c2 : p2 ≤ j ∧ j < p3
        · rw [ite_eq_left c2]; have h := (hRun2 (j - p2) (by omega)).1
          rw [ite_eq_left (by omega : j - p2 < p3 - p2)] at h
          have hEq : (⟨(s0 + (p2 + (j - p2)) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
            Fin.ext (by simp [idx, show p2 + (j - p2) = j by omega])
          exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
        · rw [ite_eq_right c2]
          let jj := (j + K - p3) % K
          have hjjLt : jj < p0 + K - p3 := by
            dsimp [jj]; by_cases hge : p3 ≤ j
            · rw [show j + K - p3 = (j - p3) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hM : (p3 + jj) % K = j % K := by
            dsimp [jj]; rw [Nat.add_mod_mod, show p3 + (j + K - p3) = j + K by omega, Nat.add_mod_right]
          have h := (hRun3 jj (by omega)).1; rw [ite_eq_left hjjLt] at h
          have hEq : (⟨(s0 + (p3 + jj) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx j :=
            Fin.ext (by simp [idx, hM])
          exact (congrArg (fun x => (st x).vR) hEq.symm).trans h
  have hAllSub : DeepSites D ⊆ {z0, z1, z2, z3} := fun z hz => by
    obtain ⟨i', hi'⟩ := deep_mem_some_ddsV D (by omega) hCShell hNext hDssImg hDdsUniq hz
    obtain ⟨j', hj'Lt, rfl⟩ := idx_surj hKPos s0 hCLen i'
    have hle1 : (st (idx j')).ddsF.length ≤ 1 := by rw [hDdsLen j' hj'Lt]; split_ifs <;> omega
    rcases ddsV_subset_ends (st (idx j')) hle1 hi' with hL | hR
    · rw [hL]
      have hPrev : (st (idx j')).vL = (st (idx ((j' + K - 1) % K))).vR := by
        have hS := hVRL (idx ((j' + K - 1) % K))
        rw [hIdxRot, show ((j' + K - 1) % K + 1) % K = j' by
          rw [Nat.mod_add_mod, show j' + K - 1 + 1 = j' + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj'Lt]] at hS
        exact hS.symm
      rw [hPrev, hVR_at _ (Nat.mod_lt _ hKPos)]; split_ifs <;> simp
    · rw [hR, hVR_at j' hj'Lt]; split_ifs <;> simp
  have hPairDis : z0 ≠ z1 ∧ z0 ≠ z2 ∧ z0 ≠ z3 ∧ z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 := by
    have hEqC : ({z0, z1, z2, z3} : Finset (Fin D.m)).card = 4 :=
      le_antisymm
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))))
        (by rw [← hD4, ← DeepSites_card]; exact Finset.card_le_card hAllSub)
    have hNo (S : Finset (Fin D.m)) (hSub : ({z0, z1, z2, z3} : Finset (Fin D.m)) ⊆ S)
        (hLe : S.card ≤ 3) : False := by
      have := Finset.card_le_card hSub; omega
    refine ⟨hne1, fun e => hNo {z0, z1, z3} (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl e.symm
        · exact Or.inr (Or.inr rfl))
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)),
      hne0.symm, hne2, fun e => hNo {z0, z1, z2} (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl e.symm))
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)),
      hne3⟩
  obtain ⟨n01, n02, n03, n12, n13, n23⟩ := hPairDis
  -- Bridge `D4EdgeChord` to `VoronoiAdjacent` on `(z0, z2)` and `(z1, z3)`.
  have hEdgeUniq (a : Nat) (ha : a < K) (z : Fin D.m) (f : D.Face)
      (hf : f ∈ dssFaces D) (hzD : z ∈ DeepSites D)
      (h1 : P.vertex ⟨a % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f.val)
      (h2 : P.vertex ⟨(a + 1) % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f.val)
      (h3 : z ∈ f.val) : z = (st (idx a)).vR := by
    rw [← hDssImg] at hf; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hf
    have hV := (st i).fOut_val; rw [← hNext i, hi] at hV
    have hP1 : P.vertex ⟨a % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx a) := by
      have hM : a % P.size = a := by rw [hPeq, Nat.mod_eq_of_lt ha]
      exact (congrArg P.vertex (Fin.ext hM)).trans (hPVtx a ha)
    have hP2 : P.vertex ⟨(a + 1) % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx ((a + 1) % K)) := by
      have hM : (a + 1) % P.size = (a + 1) % K := by rw [hPeq]
      exact (congrArg P.vertex (Fin.ext hM)).trans (hPVtx ((a + 1) % K) (Nat.mod_lt _ hKPos))
    rw [hP1, hV] at h1; rw [hP2, hV] at h2; rw [hV] at h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    have hNotS (w : Fin D.m) (hw : w ∈ ShellSites D) : w ≠ (st i).vR :=
      fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hw (e ▸ (st i).vR_mem)
    have h1' := h1.resolve_left (hNotS _ (hCShell _))
    have h2' := h2.resolve_left (hNotS _ (hCShell _))
    have h3' := h3.resolve_right (by rintro (e | e)
                                     · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (e ▸ hCShell _) hzD
                                     · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (e ▸ hCShell _) hzD)
    rcases h1' with hA | hA
    · have := C.vertex_injective hA; rw [← this] at h3'; exact h3'
    · rcases h2' with hB | hB
      · exfalso
        have hBad : idx a = finRotate C.length (idx ((a + 1) % K)) := by
          rw [C.vertex_injective hA, C.vertex_injective hB]
        have : (idx ((a + 1) % K)) = finRotate C.length (finRotate C.length (idx ((a + 1) % K))) := by
          calc idx ((a + 1) % K) = finRotate C.length (idx a) := (hIdxRot a).symm
            _ = _ := congrArg (finRotate C.length) hBad
        have hv := congrArg Fin.val this; simp only [finRotate_val] at hv
        have hCLt := (idx ((a + 1) % K)).isLt
        have hCGe4 : 4 ≤ C.length := by omega
        by_cases c1 : (idx ((a + 1) % K)).val + 1 < C.length
        · rw [Nat.mod_eq_of_lt c1] at hv
          by_cases c2 : (idx ((a + 1) % K)).val + 2 < C.length
          · rw [Nat.mod_eq_of_lt c2] at hv; omega
          · rw [show (idx ((a + 1) % K)).val + 1 + 1 = C.length by omega, Nat.mod_self] at hv; omega
        · have h1lt : 1 < C.length := Nat.lt_of_lt_of_le (by decide) hCGe4
          rw [show (idx ((a + 1) % K)).val + 1 = C.length by omega, Nat.mod_self,
            Nat.zero_add, Nat.mod_eq_of_lt h1lt] at hv; omega
      · exfalso
        have hEq12 : C.vertex (idx a) = C.vertex (idx ((a + 1) % K)) := hA.trans hB.symm
        have hBad : idx a = finRotate C.length (idx a) := by
          rw [hIdxRot a]; exact C.vertex_injective hEq12
        have hv := congrArg Fin.val hBad; rw [finRotate_val] at hv
        have hCLt := (idx a).isLt
        by_cases c1 : (idx a).val + 1 < C.length
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show (idx a).val + 1 = C.length by omega, Nat.mod_self] at hv; omega
  have hChordIff (a b : Nat) (ha : a < K) (hb : b < K) :
      D4EdgeChord D hT ha0 sh a (a + 1) b (b + 1) ↔
      VoronoiAdjacent D.center (st (idx a)).vR (st (idx b)).vR := by
    constructor
    · rintro ⟨za, zb, fa, fb, hzaD, hzbD, hfa, hfb, ha1, ha2, ha3, hb1, hb2, hb3, hVA⟩
      rw [hEdgeUniq a ha za fa hfa hzaD ha1 ha2 ha3,
          hEdgeUniq b hb zb fb hfb hzbD hb1 hb2 hb3] at hVA
      exact hVA
    · intro hVA
      have hP_a : P.vertex ⟨a % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx a) :=
        (congrArg P.vertex (Fin.ext (show a % P.size = a by rw [hPeq, Nat.mod_eq_of_lt ha]))).trans (hPVtx a ha)
      have hP_a1 : P.vertex ⟨(a + 1) % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx ((a + 1) % K)) :=
        (congrArg P.vertex (Fin.ext (show (a + 1) % P.size = (a + 1) % K by rw [hPeq]))).trans (hPVtx ((a + 1) % K) (Nat.mod_lt _ hKPos))
      have hP_b : P.vertex ⟨b % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx b) :=
        (congrArg P.vertex (Fin.ext (show b % P.size = b by rw [hPeq, Nat.mod_eq_of_lt hb]))).trans (hPVtx b hb)
      have hP_b1 : P.vertex ⟨(b + 1) % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx ((b + 1) % K)) :=
        (congrArg P.vertex (Fin.ext (show (b + 1) % P.size = (b + 1) % K by rw [hPeq]))).trans (hPVtx ((b + 1) % K) (Nat.mod_lt _ hKPos))
      have hFa := (st (idx a)).fOut_val; rw [← hNext (idx a), hIdxRot a] at hFa
      have hFb := (st (idx b)).fOut_val; rw [← hNext (idx b), hIdxRot b] at hFb
      exact ⟨(st (idx a)).vR, (st (idx b)).vR, (st (idx a)).fOut, (st (idx b)).fOut,
        (st (idx a)).vR_mem, (st (idx b)).vR_mem, (st (idx a)).fOut_dss, (st (idx b)).fOut_dss,
        by rw [hP_a, hFa]; simp, by rw [hP_a1, hFa]; simp, by rw [hFa]; simp,
        by rw [hP_b, hFb]; simp, by rw [hP_b1, hFb]; simp, by rw [hFb]; simp, hVA⟩
  rcases d4_ddd_dichotomy D hD4 hDds4 hDdd2 z0 z1 z2 z3
      (C.vertex (idx p0)) (C.vertex (idx p1)) (C.vertex (idx p2)) (C.vertex (idx p3))
      (st (idx p0)).vR_mem (st (idx p1)).vR_mem (st (idx p2)).vR_mem (st (idx p3)).vR_mem
      (hCShell _) (hCShell _) (hCShell _) (hCShell _)
      n01 n02 n03 n12 n13 n23 fD0 fD1 fD2 fD3 hfD0 hfD1 hfD2 hfD3
      hdD0 hdD1 hdD2 hdD3 with ⟨hVA, hNVA, fA, hfA, fB, hfB, hdA, hdB⟩ | ⟨hVA, hNVA, fA, hfA, fB, hfB, hdA, hdB⟩
  · left
    refine ⟨(hChordIff p0 p2 hp0Lt hp2Lt).mpr hVA, fun h => hNVA ((hChordIff p1 p3 hp1Lt hp3Lt).mp h), ?_⟩
    let deepMap := deepMap4Of D hD4 z0 z1 z2 z3
      (st (idx p0)).vR_mem (st (idx p1)).vR_mem (st (idx p2)).vR_mem (st (idx p3)).vR_mem
      n01 n02 n03 n12 n13 n23
    let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
    let vK1 := k1VertexEquiv D P deepMap rot
    have hVK1_sh (i : Nat) (hi : i < K) : vK1 ⟨D.B + i, by omega⟩ = C.vertex (idx i) := by
      have h1 := k1VertexEquiv_shell D P deepMap rot ⟨i, by rw [hPeq]; exact hi⟩ (by omega)
      exact h1.trans (hPVtx i hi)
    have hVK1_dp (r : Nat) (hr : r < 4) :
        vK1 ⟨D.B + (K + r), by omega⟩ = match r with | 0 => z0 | 1 => z1 | 2 => z2 | _ => z3 := by
      have h1 := k1VertexEquiv_deep D P deepMap rot ⟨r, by omega⟩ (by omega)
      have hFin : (⟨D.B + P.size + r, by omega⟩ : Fin D.m) = ⟨D.B + (K + r), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hFin] at h1
      exact h1.trans (deepMap4Of_val D hD4 z0 z1 z2 z3 _ _ _ _ n01 n02 n03 n12 n13 n23 r hr)
    let dddL : List TriFace := [(K + 0, K + 1, K + 2), (K + 0, K + 2, K + 3)]
    let ddsL : List TriFace := [(p0, K + 0, K + 3), (p1, K + 1, K + 0), (p2, K + 2, K + 1), (p3, K + 3, K + 2)]
    let dssL : List TriFace := (List.range K).map fun i =>
      (i, (i + 1) % K, if p0 ≤ i && i < p1 then K + 0 else if p1 ≤ i && i < p2 then K + 1
        else if p2 ≤ i && i < p3 then K + 2 else K + 3)
    let allExp := d4f2Template K p0 p1 p2 p3
    have hExpDir : ∀ ef ∈ allExp,
        ∃ (ha : D.B + ef.1 < D.m) (hb : D.B + ef.2.1 < D.m) (hc : D.B + ef.2.2 < D.m)
          (df : D.Face), df ∈ centralFaces D ∧
          directedEdges (positiveTriangle df) =
            {(vK1 ⟨D.B + ef.1, ha⟩, vK1 ⟨D.B + ef.2.1, hb⟩),
             (vK1 ⟨D.B + ef.2.1, hb⟩, vK1 ⟨D.B + ef.2.2, hc⟩),
             (vK1 ⟨D.B + ef.2.2, hc⟩, vK1 ⟨D.B + ef.1, ha⟩)} := by
      intro ef hef
      rcases List.mem_append.mp hef with hDD | hS'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hDD
        rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fA, ddd_mem_central D _ hfA, ?_⟩
          rw [hVK1_dp 0 (by decide), hVK1_dp 1 (by decide), hVK1_dp 2 (by decide)]; exact hdA
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fB, ddd_mem_central D _ hfB, ?_⟩
          rw [hVK1_dp 0 (by decide), hVK1_dp 2 (by decide), hVK1_dp 3 (by decide)]; exact hdB
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD0, dds_mem_central D _ hfD0, ?_⟩
          rw [hVK1_sh p0 hp0Lt, hVK1_dp 0 (by decide), hVK1_dp 3 (by decide)]; exact hdD0
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD1, dds_mem_central D _ hfD1, ?_⟩
          rw [hVK1_sh p1 hp1Lt, hVK1_dp 1 (by decide), hVK1_dp 0 (by decide)]; exact hdD1
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD2, dds_mem_central D _ hfD2, ?_⟩
          rw [hVK1_sh p2 hp2Lt, hVK1_dp 2 (by decide), hVK1_dp 1 (by decide)]; exact hdD2
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD3, dds_mem_central D _ hfD3, ?_⟩
          rw [hVK1_sh p3 hp3Lt, hVK1_dp 3 (by decide), hVK1_dp 2 (by decide)]; exact hdD3
      · obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hS'
        have hi : i < K := List.mem_range.mp hiR
        have hni : (i + 1) % K < K := Nat.mod_lt _ hKPos
        have hzLt : D.B + (if p0 ≤ i && i < p1 then K + 0 else if p1 ≤ i && i < p2 then K + 1
            else if p2 ≤ i && i < p3 then K + 2 else K + 3) < D.m := by split_ifs <;> omega
        refine ⟨by dsimp only; omega, by dsimp only; omega, hzLt, (st (idx i)).fOut, dss_mem_central D _ (st (idx i)).fOut_dss, ?_⟩
        have hd := fOut_dir_of_star D hCShell hNext (idx i); rw [hIdxRot i] at hd
        have hzEq : vK1 ⟨D.B + (if p0 ≤ i && i < p1 then K + 0 else if p1 ≤ i && i < p2 then K + 1
            else if p2 ≤ i && i < p3 then K + 2 else K + 3), hzLt⟩ = (st (idx i)).vR := by
          rw [hVR_at i hi]
          by_cases c0 : p0 ≤ i && i < p1
          · simp only [c0]; simp only [Bool.and_eq_true, decide_eq_true_eq] at c0
            rw [ite_eq_left c0]; exact hVK1_dp 0 (by decide)
          · simp only [c0]
            have hc0 : ¬ (p0 ≤ i ∧ i < p1) := by simpa [Bool.and_eq_true] using c0
            rw [ite_eq_right hc0]
            by_cases c1 : p1 ≤ i && i < p2
            · simp only [c1]; simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
              rw [ite_eq_left c1]; exact hVK1_dp 1 (by decide)
            · simp only [c1]
              have hc1 : ¬ (p1 ≤ i ∧ i < p2) := by simpa [Bool.and_eq_true] using c1
              rw [ite_eq_right hc1]
              by_cases c2 : p2 ≤ i && i < p3
              · simp only [c2]; simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
                rw [ite_eq_left c2]; exact hVK1_dp 2 (by decide)
              · simp only [c2]
                have hc2 : ¬ (p2 ≤ i ∧ i < p3) := by simpa [Bool.and_eq_true] using c2
                rw [ite_eq_right hc2]; exact hVK1_dp 3 (by decide)
        rw [hVK1_sh i hi, hVK1_sh ((i + 1) % K) hni, hzEq]; exact hd
    have hEqL : allExp = ([] : List TriFace) ++ dddL ++ ddsL ++ dssL := rfl
    have hNoCyc := noCyc_2ddd_4dds_Kdss hKPos dddL rfl
      (fun t ht => by
        simp only [dddL, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩)
      (by intro h; simp only [dddL, List.getElem_cons_zero, List.getElem_cons_succ] at h
          have hm : K + 1 ∈ ({K + 0, K + 2, K + 3} : Finset Nat) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
      ddsL rfl
      (fun t ht => by
        simp only [ddsL, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩)
      (ddsL4_d4_inj K p0 p1 p2 p3 hp01 hp12 hp23)
      dssL
      (fun t ht => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        have hiK := List.mem_range.mp hi
        dsimp only; exact ⟨hiK, Nat.mod_lt _ hKPos, by split_ifs <;> omega⟩)
      (fun i j h => by
        have h1 : (dssL[i.val]'i.isLt).1 = i.val := by simp [dssL]
        have h2 : (dssL[j.val]'j.isLt).1 = j.val := by simp [dssL]
        exact Fin.ext (by omega))
      [] (by simp) (by simp)
    refine centralCore_of_exp_match D hT ha0 hK sh deepMap allExp allExp.toArray
      (by simp [allExp, d4f2Template, hCentPart, hDds4, hDdd2]) hExpDir
      (fun i j h => Fin.ext (congrArg Fin.val (hNoCyc ⟨i.val, by simpa [hEqL] using i.isLt⟩
        ⟨j.val, by simpa [hEqL] using j.isLt⟩ (by simpa [hEqL] using h))))
      (List.all_eq_true.mpr fun ef hef => List.any_eq_true.mpr ⟨ef, by simpa using hef, by unfold sameCycTriB; simp⟩)
      (List.all_eq_true.mpr fun cf hcf => List.any_eq_true.mpr ⟨cf, by simpa using hcf, by unfold sameCycTriB; simp⟩)
  · right
    refine ⟨(hChordIff p1 p3 hp1Lt hp3Lt).mpr hVA, fun h => hNVA ((hChordIff p0 p2 hp0Lt hp2Lt).mp h), ?_⟩
    -- Shift by `p1` so `(z1, z2, z3, z0)` becomes `(K+0, K+1, K+2, K+3)` at positions
    -- `q0 = 0 < q1 = p2 - p1 < q2 = p3 - p1 < q3 = p0 + K - p1`.
    set q1 := p2 - p1; set q2 := p3 - p1; set q3 := p0 + K - p1
    let P' := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) (sh + p1)
    have hP'eq : P'.size = K := (centralPatch_size_eq_shellCount P').trans hK
    have hP'Vtx (i : Nat) (hi : i < K) : P'.vertex ⟨i, by omega⟩ = C.vertex (idx ((p1 + i) % K)) := by
      have h1 := shellRing_rotatePatch_eq_dihedral D hT ha0 hK (sh + p1) ⟨i, hi⟩
      have h2 := shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨(p1 + i) % K, Nat.mod_lt _ hKPos⟩
      have hEqSh : shellRing P' ((⟨i, hi⟩ : Fin K).cast hK.symm) =
          shellRing P ((⟨(p1 + i) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) := by
        rw [h1, h2]
        unfold DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; apply Fin.ext; simp only [Fin.val_cast]; rw [Nat.add_mod_mod]
        exact congrArg (· % K) (Nat.add_assoc sh p1 i)
      have hLHS : P'.vertex ⟨i, by omega⟩ = shellRing P' ((⟨i, hi⟩ : Fin K).cast hK.symm) := by
        unfold shellRing; exact congrArg P'.vertex (Fin.ext rfl)
      have hRHS : P.vertex ⟨(p1 + i) % K, by rw [hPeq]; exact Nat.mod_lt _ hKPos⟩ =
          shellRing P ((⟨(p1 + i) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) := by
        unfold shellRing; exact congrArg P.vertex (Fin.ext rfl)
      rw [hLHS, hEqSh, ← hRHS, hPVtx _ (Nat.mod_lt _ hKPos)]
    let deepMap := deepMap4Of D hD4 z1 z2 z3 z0
      (st (idx p1)).vR_mem (st (idx p2)).vR_mem (st (idx p3)).vR_mem (st (idx p0)).vR_mem
      n12 n13 n01.symm n23 n02.symm n03.symm
    let rot' := (supIdx P' ⟨P'.size - 1, by have := centralPatch_size_pos D hT P'; omega⟩).val
    let vK1' := k1VertexEquiv D P' deepMap rot'
    have hVK1_sh (i : Nat) (hi : i < K) : vK1' ⟨D.B + i, by omega⟩ = C.vertex (idx ((p1 + i) % K)) := by
      have h1 := k1VertexEquiv_shell D P' deepMap rot' ⟨i, by rw [hP'eq]; exact hi⟩ (by omega)
      exact h1.trans (hP'Vtx i hi)
    have hVK1_dp (r : Nat) (hr : r < 4) :
        vK1' ⟨D.B + (K + r), by omega⟩ = match r with | 0 => z1 | 1 => z2 | 2 => z3 | _ => z0 := by
      have h1 := k1VertexEquiv_deep D P' deepMap rot' ⟨r, by omega⟩ (by omega)
      have hFin : (⟨D.B + P'.size + r, by omega⟩ : Fin D.m) = ⟨D.B + (K + r), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hFin] at h1
      exact h1.trans (deepMap4Of_val D hD4 z1 z2 z3 z0 _ _ _ _ n12 n13 n01.symm n23 n02.symm n03.symm r hr)
    let dddL : List TriFace := [(K + 0, K + 1, K + 2), (K + 0, K + 2, K + 3)]
    let ddsL : List TriFace := [(0, K + 0, K + 3), (q1, K + 1, K + 0), (q2, K + 2, K + 1), (q3, K + 3, K + 2)]
    let dssL : List TriFace := (List.range K).map fun i =>
      (i, (i + 1) % K, if 0 ≤ i && i < q1 then K + 0 else if q1 ≤ i && i < q2 then K + 1
        else if q2 ≤ i && i < q3 then K + 2 else K + 3)
    let allExp := d4f2Template K 0 q1 q2 q3
    have hExpDir : ∀ ef ∈ allExp,
        ∃ (ha : D.B + ef.1 < D.m) (hb : D.B + ef.2.1 < D.m) (hc : D.B + ef.2.2 < D.m)
          (df : D.Face), df ∈ centralFaces D ∧
          directedEdges (positiveTriangle df) =
            {(vK1' ⟨D.B + ef.1, ha⟩, vK1' ⟨D.B + ef.2.1, hb⟩),
             (vK1' ⟨D.B + ef.2.1, hb⟩, vK1' ⟨D.B + ef.2.2, hc⟩),
             (vK1' ⟨D.B + ef.2.2, hc⟩, vK1' ⟨D.B + ef.1, ha⟩)} := by
      intro ef hef
      rcases List.mem_append.mp hef with hDD | hS'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hDD
        rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fA, ddd_mem_central D _ hfA, ?_⟩
          rw [hVK1_dp 0 (by decide), hVK1_dp 1 (by decide), hVK1_dp 2 (by decide)]; exact hdA
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fB, ddd_mem_central D _ hfB, ?_⟩
          rw [hVK1_dp 0 (by decide), hVK1_dp 2 (by decide), hVK1_dp 3 (by decide)]; exact hdB
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD1, dds_mem_central D _ hfD1, ?_⟩
          rw [hVK1_sh 0 hKPos, hVK1_dp 0 (by decide), hVK1_dp 3 (by decide)]
          have hM : (p1 + 0) % K = p1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt hp1Lt]
          rw [hM]; exact hdD1
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD2, dds_mem_central D _ hfD2, ?_⟩
          rw [hVK1_sh q1 (by omega), hVK1_dp 1 (by decide), hVK1_dp 0 (by decide)]
          have hM : (p1 + q1) % K = p2 := by rw [show p1 + q1 = p2 by omega, Nat.mod_eq_of_lt hp2Lt]
          rw [hM]; exact hdD2
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD3, dds_mem_central D _ hfD3, ?_⟩
          rw [hVK1_sh q2 (by omega), hVK1_dp 2 (by decide), hVK1_dp 1 (by decide)]
          have hM : (p1 + q2) % K = p3 := by rw [show p1 + q2 = p3 by omega, Nat.mod_eq_of_lt hp3Lt]
          rw [hM]; exact hdD3
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD0, dds_mem_central D _ hfD0, ?_⟩
          rw [hVK1_sh q3 (by omega), hVK1_dp 3 (by decide), hVK1_dp 2 (by decide)]
          have hM : (p1 + q3) % K = p0 := by
            rw [show p1 + q3 = p0 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp0Lt]
          rw [hM]; exact hdD0
      · obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hS'
        have hi : i < K := List.mem_range.mp hiR
        have hni : (i + 1) % K < K := Nat.mod_lt _ hKPos
        have hzLt : D.B + (if 0 ≤ i && i < q1 then K + 0 else if q1 ≤ i && i < q2 then K + 1
            else if q2 ≤ i && i < q3 then K + 2 else K + 3) < D.m := by split_ifs <;> omega
        let j := (p1 + i) % K
        have hjLt : j < K := Nat.mod_lt _ hKPos
        refine ⟨by dsimp only; omega, by dsimp only; omega, hzLt, (st (idx j)).fOut, dss_mem_central D _ (st (idx j)).fOut_dss, ?_⟩
        have hd := fOut_dir_of_star D hCShell hNext (idx j)
        have hRotJ : finRotate C.length (idx j) = idx ((p1 + (i + 1) % K) % K) := by
          rw [hIdxRot j]; congr 1; dsimp [j]
          rw [Nat.mod_add_mod, Nat.add_mod_mod, show p1 + i + 1 = p1 + (i + 1) by omega]
        rw [hRotJ] at hd
        have hzEq : vK1' ⟨D.B + (if 0 ≤ i && i < q1 then K + 0 else if q1 ≤ i && i < q2 then K + 1
            else if q2 ≤ i && i < q3 then K + 2 else K + 3), hzLt⟩ = (st (idx j)).vR := by
          rw [hVR_at j hjLt]
          by_cases c0 : i < q1
          · have hj : j = p1 + i := Nat.mod_eq_of_lt (by omega)
            simp only [Nat.zero_le, c0, decide_true, Bool.and_self, ↓reduceIte]
            rw [ite_eq_right (by omega : ¬ (p0 ≤ j ∧ j < p1)), ite_eq_left (by omega : p1 ≤ j ∧ j < p2)]
            exact hVK1_dp 0 (by decide)
          · by_cases c1 : i < q2
            · have hj : j = p1 + i := Nat.mod_eq_of_lt (by omega)
              simp only [show (decide (0 ≤ i) && decide (i < q1)) = false by simp; omega,
                Bool.false_eq_true, ↓reduceIte, show q1 ≤ i by omega, c1, decide_true, Bool.and_self]
              rw [ite_eq_right (by omega : ¬ (p0 ≤ j ∧ j < p1)),
                  ite_eq_right (by omega : ¬ (p1 ≤ j ∧ j < p2)),
                  ite_eq_left (by omega : p2 ≤ j ∧ j < p3)]
              exact hVK1_dp 1 (by decide)
            · by_cases c2 : i < q3
              · simp only [show (decide (0 ≤ i) && decide (i < q1)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  show (decide (q1 ≤ i) && decide (i < q2)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  Bool.false_eq_true, ↓reduceIte, show q2 ≤ i by omega, c2, decide_true, Bool.and_self]
                have hjCase : p3 ≤ j ∨ j < p0 := by
                  dsimp [j]
                  by_cases hw : p1 + i < K
                  · left; rw [Nat.mod_eq_of_lt hw]; omega
                  · right; rw [show p1 + i = (p1 + i - K) + K by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]; omega
                rw [ite_eq_right (show ¬ (p0 ≤ j ∧ j < p1) by rcases hjCase with h | h <;> intro ⟨a, b⟩ <;> omega),
                    ite_eq_right (show ¬ (p1 ≤ j ∧ j < p2) by rcases hjCase with h | h <;> intro ⟨a, b⟩ <;> omega),
                    ite_eq_right (show ¬ (p2 ≤ j ∧ j < p3) by rcases hjCase with h | h <;> intro ⟨a, b⟩ <;> omega)]
                exact hVK1_dp 2 (by decide)
              · have hj : j = p1 + i - K := by
                  have hGe : K ≤ p1 + i := by omega
                  have hLt : p1 + i - K < K := by omega
                  show (p1 + i) % K = p1 + i - K
                  rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hLt]
                simp only [show (decide (0 ≤ i) && decide (i < q1)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  show (decide (q1 ≤ i) && decide (i < q2)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  show (decide (q2 ≤ i) && decide (i < q3)) = false by
                    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                  Bool.false_eq_true, ↓reduceIte]
                rw [ite_eq_left (⟨by omega, by omega⟩ : p0 ≤ j ∧ j < p1)]
                exact hVK1_dp 3 (by decide)
        rw [hVK1_sh i hi, hVK1_sh ((i + 1) % K) hni, hzEq]; exact hd
    have hEqL : allExp = ([] : List TriFace) ++ dddL ++ ddsL ++ dssL := rfl
    have hNoCyc := noCyc_2ddd_4dds_Kdss hKPos dddL rfl
      (fun t ht => by
        simp only [dddL, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩)
      (by intro h; simp only [dddL, List.getElem_cons_zero, List.getElem_cons_succ] at h
          have hm : K + 1 ∈ ({K + 0, K + 2, K + 3} : Finset Nat) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
      ddsL rfl
      (fun t ht => by
        simp only [ddsL, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩)
      (ddsL4_d4_inj K 0 q1 q2 q3 (by omega) (by omega) (by omega))
      dssL
      (fun t ht => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        have hiK := List.mem_range.mp hi
        dsimp only; exact ⟨hiK, Nat.mod_lt _ hKPos, by split_ifs <;> omega⟩)
      (fun i j h => by
        have h1 : (dssL[i.val]'i.isLt).1 = i.val := by simp [dssL]
        have h2 : (dssL[j.val]'j.isLt).1 = j.val := by simp [dssL]
        exact Fin.ext (by omega))
      [] (by simp) (by simp)
    refine centralCore_of_exp_match D hT ha0 hK (sh + p1) deepMap allExp allExp.toArray
      (by simp [allExp, d4f2Template, hCentPart, hDds4, hDdd2]) hExpDir
      (fun i j h => Fin.ext (congrArg Fin.val (hNoCyc ⟨i.val, by simpa [hEqL] using i.isLt⟩
        ⟨j.val, by simpa [hEqL] using j.isLt⟩ (by simpa [hEqL] using h))))
      (List.all_eq_true.mpr fun ef hef => List.any_eq_true.mpr ⟨ef, by simpa using hef, by unfold sameCycTriB; simp⟩)
      (List.all_eq_true.mpr fun cf hcf => List.any_eq_true.mpr ⟨cf, by simpa using hcf, by unfold sameCycTriB; simp⟩)

/-- Convenience corollary matching any certificate `cFaces` passing `checkD4CSS0F2CentralForm`. -/
theorem d4_cSS0_f2_centralCore_realized_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅)
    (hClean : oooBoundaryEdges D = ∅)
    (hD4 : deepCount D = 4)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (cFaces : Array TriFace)
    (hForm : checkD4CSS0F2CentralForm K (canonicalDihedralHShell D hT ha0 hK sh false).toList cFaces = true)
    (hChord02 : ∀ p0 p1 p2 p3,
      (List.range K).filter (fun i =>
        (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 4) = [p0, p1, p2, p3] →
      D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1)) :
    CentralCoreRealized D hT ha0 hK sh cFaces := by
  unfold checkD4CSS0F2CentralForm at hForm
  simp only [Bool.and_eq_true, beq_iff_eq] at hForm
  obtain ⟨⟨⟨⟨_, h34⟩, hPsLen⟩, _⟩, hMatch⟩ := hForm
  generalize hp : (List.range K).filter (fun i =>
    (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 == 4) = ps at hPsLen hMatch
  match ps with
  | [p0, p1, p2, p3] =>
    simp only [Bool.and_eq_true] at hMatch
    have hD := d4_cSS0_f2_centralCore_realized_dichotomy D hT ha0 hm30 hPureEmpty hClean hD4 hK sh hp h34
    have hCore0 : CentralCoreRealized D hT ha0 hK sh (d4f2Template K p0 p1 p2 p3).toArray :=
      hD.elim (fun h => h.2.2) (fun h => absurd (hChord02 p0 p1 p2 p3 hp) h.2.1)
    obtain ⟨deepMap, hFwd0, hCov0⟩ := hCore0.realized
    let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
    let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
    let vK1 := k1VertexEquiv D P deepMap rot
    refine ⟨⟨deepMap, ?_, ?_⟩⟩
    · intro cf hcf ha hb hc
      obtain ⟨ef, hef, hcyc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hMatch.2 cf hcf)
      have hef' : ef ∈ (d4f2Template K p0 p1 p2 p3).toArray.toList := by simpa using hef
      rcases sameCycTriB_spec hcyc with h | h | h
      · rw [h] at hef'; exact hFwd0 cf hef' ha hb hc
      · rw [h] at hef'; obtain ⟨df, h1, h2, h3, ho⟩ := hFwd0 _ hef' hb hc ha
        exact ⟨df, h3, h1, h2, by rw [DiskCovering.Geometry.Rod.orient_cyclic]; exact ho⟩
      · rw [h] at hef'; obtain ⟨df, h1, h2, h3, ho⟩ := hFwd0 _ hef' hc ha hb
        exact ⟨df, h2, h3, h1, by
          rw [DiskCovering.Geometry.Rod.orient_cyclic, DiskCovering.Geometry.Rod.orient_cyclic]; exact ho⟩
    · intro df hdf
      obtain ⟨ef, hef, ha, hb, hc, hVal⟩ := hCov0 df hdf
      have hef' : ef ∈ d4f2Template K p0 p1 p2 p3 := by simpa using hef
      obtain ⟨cf, hcf, hcyc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hMatch.1 ef hef')
      rcases sameCycTriB_spec hcyc with h | h | h
      · exact ⟨cf, hcf, by simp only [h]; exact ha, by simp only [h]; exact hb,
          by simp only [h]; exact hc, by simp only [h]; exact hVal⟩
      · exact ⟨cf, hcf, by simp only [h]; exact hb, by simp only [h]; exact hc,
          by simp only [h]; exact ha, by simp only [h]; rw [hVal, ← (cyc_val_eq _ _ _).1]⟩
      · exact ⟨cf, hcf, by simp only [h]; exact hc, by simp only [h]; exact ha,
          by simp only [h]; exact hb, by simp only [h]; rw [hVal, ← (cyc_val_eq _ _ _).2]⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hPsLen

/-! ## Section 3: `d = 4, cSS = 1, f = 2` (`cand11[11..15]`) Ear Contraction & Reconstruction -/

/-- Canonical `d = 4, cSS = 1, f = 2` central face list with ear vertex `e` (`hS[e] = 2`),
contracted `4`-positions `q0 < q1 < q2 < q3` in `keep = (range K).filter (· ≠ e)`,
and chord `(K+0, K+2)`. -/
def d4cSS1F2Template (K e q0 q1 q2 q3 : Nat) : List TriFace :=
  let keep := (List.range K).filter (· != e)
  let v (r : Nat) : Nat := keep.getD r 0
  let zOf (r : Nat) : Nat :=
    if q0 ≤ r && r < q1 then K + 0
    else if q1 ≤ r && r < q2 then K + 1
    else if q2 ≤ r && r < q3 then K + 2
    else K + 3
  [((e + K - 1) % K, e, (e + 1) % K),
   (K + 0, K + 1, K + 2), (K + 0, K + 2, K + 3),
   (v q0, K + 0, K + 3), (v q1, K + 1, K + 0), (v q2, K + 2, K + 1), (v q3, K + 3, K + 2)] ++
    (List.range (K - 1)).map fun r => (v r, v ((r + 1) % (K - 1)), zOf r)

/-- Exact cyclic-orientation checker for a `cSS = 1, d = 4, f = 2` central triangulation
(`cand11[11..15]`: `sid = 1452, 1454, 1485, 1487, 1489`). -/
def checkD4CSS1F2CentralForm (K : Nat) (hS : List Nat) (cFaces : Array TriFace) : Bool :=
  let twos := (List.range K).filter fun i => hS.getD i 0 == 2
  match twos with
  | [e] =>
    let keep := (List.range K).filter (· != e)
    let hS' := keep.map fun i =>
      if i == (e + K - 1) % K || i == (e + 1) % K then hS.getD i 0 - 1 else hS.getD i 0
    let qs := (List.range (K - 1)).filter fun r => hS'.getD r 0 == 4
    (hS.length == K) && (3 ≤ K) &&
    hS'.all (fun x => x == 3 || x == 4) &&
    (qs.length == 4) &&
    (cFaces.size == K + 6) &&
    match qs with
    | [q0, q1, q2, q3] =>
      let exp := d4cSS1F2Template K e q0 q1 q2 q3
      exp.all (fun ef => cFaces.toList.any (sameCycTriB ef)) &&
      cFaces.toList.all (fun cf => exp.any (sameCycTriB cf))
    | _ => false
  | _ => false

set_option maxHeartbeats 1200000 in
/-- Helper: `d = 4, cSS = 1` ear-contraction ring alignment (mirrors `d3_ear1_hShell_mem_addOneEar`
for general `d = 4`). -/
private theorem d4_cSS1_f2_centralCore_realized_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hClean : oooBoundaryEdges D = ∅)
    (hD4 : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (cFaces : Array TriFace)
    (hForm : checkD4CSS1F2CentralForm K (canonicalDihedralHShell D hT ha0 hK sh false).toList cFaces = true)
    (hChord02 : ∀ e q0 q1 q2 q3,
      let hS := (canonicalDihedralHShell D hT ha0 hK sh false).toList
      let keep := (List.range K).filter (· != e)
      let hS' := keep.map fun i =>
        if i == (e + K - 1) % K || i == (e + 1) % K then hS.getD i 0 - 1 else hS.getD i 0
      (List.range K).filter (fun i => hS.getD i 0 == 2) = [e] →
      (List.range (K - 1)).filter (fun r => hS'.getD r 0 == 4) = [q0, q1, q2, q3] →
      D4EdgeChord D hT ha0 sh (keep.getD q0 0) (keep.getD ((q0 + 1) % (K - 1)) 0)
        (keep.getD q2 0) (keep.getD ((q2 + 1) % (K - 1)) 0)) :
    CentralCoreRealized D hT ha0 hK sh cFaces := by
  set hS := (canonicalDihedralHShell D hT ha0 hK sh false).toList
  have hPure1 : (pureShellSites D).card = 1 := by
    have := pureShell_pocket_conservation_of_cover D hT hm30; omega
  obtain ⟨sEar, hPureEq⟩ := Finset.card_eq_one.mp hPure1
  have hEarMemP : sEar ∈ pureShellSites D := by rw [hPureEq]; simp
  have hEarShell : sEar ∈ ShellSites D := (Finset.mem_filter.mp hEarMemP).1
  have hEarNoDeep : ∀ v ∈ DeepSites D, ¬ VoronoiAdjacent D.center sEar v :=
    (Finset.mem_filter.mp hEarMemP).2
  obtain ⟨C, hDS, st, hImgDS, hCLenDS, hGe4, hNext, hPrev, hVRL, hFOutInj, hDdsUniq, hSumDds, hEulerD⟩ :=
    deepRing_base_props' D hT hm30
  have hDSSdiff : deepShellSites D = (ShellSites D).erase sEar := by
    ext s; simp only [Finset.mem_erase]
    constructor
    · intro hs; refine ⟨fun h => ?_, (Finset.mem_filter.mp hs).1⟩
      subst h; obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; exact hEarNoDeep z hz ha
    · rintro ⟨hne, hsS⟩; by_contra hN
      have hP : s ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩
      rw [hPureEq, Finset.mem_singleton] at hP; exact hne hP
  have hCLen : C.length = K - 1 := by
    rw [hCLenDS, hDSSdiff, Finset.card_erase_of_mem hEarShell, ShellSites_card, hK]
  have hCShell (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hShRot (idxP : Fin (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)).size) :
      ∃ idxR : Fin P.size,
        P.vertex idxR = (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)).vertex idxP ∧
        P.vertex (finRotate P.size idxR) =
          (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)).vertex
            (finRotate (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)).size idxP) := by
    let P0 := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
    refine ⟨(DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotFin P0.size sh).symm idxP, ?_, ?_⟩
    · change P0.vertex (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotFin P0.size sh
        ((DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotFin P0.size sh).symm idxP)) = P0.vertex idxP
      simp only [Equiv.apply_symm_apply]
    · change P0.vertex (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotFin P0.size sh
        (finRotate P0.size ((DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotFin P0.size sh).symm idxP))) =
        P0.vertex (finRotate P0.size idxP)
      rw [DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotFin_finRotate, Equiv.apply_symm_apply]
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hKPos : 0 < K := by omega
  have hLPos : 0 < K - 1 := by omega
  have hCC := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0)
    (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
  have hPart := centralFaces_card_partition' D
  have hDssGe : K - 1 ≤ (dssFaces D).card := by
    have hc := Finset.card_le_card (show Finset.univ.image (fun i : Fin C.length => (st i).fOut) ⊆ dssFaces D from
      fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  -- Locate `sEar` on `P`
  have hEarIdx : ∃ tEar : Fin K, P.vertex (tEar.cast hSzP.symm) = sEar := by
    have hEarP : sEar ∈ Finset.univ.image P.vertex := by
      rw [P.vertex_image]; exact Finset.mem_inter.mpr ⟨ShellSites_subset_interior D hEarShell, hEarShell⟩
    obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hEarP
    exact ⟨idxP.cast hSzP, congrArg P.vertex (Fin.ext rfl)⟩
  obtain ⟨tEar, htEar⟩ := hEarIdx
  have hInEarF : P.insideFace (tEar.cast hSzP.symm) ∈ sssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
    obtain ⟨hzF, hzD⟩ := Finset.mem_inter.mp hz
    have hEarF : sEar ∈ (P.insideFace (tEar.cast hSzP.symm)).val := by
      obtain ⟨_, _, hv, _, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (tEar.cast hSzP.symm))
      rwa [htEar] at hv
    exact hEarNoDeep z hzD (adjacent_of_face D _ (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) hzD) hEarF hzF)
  let fEar := P.insideFace (tEar.cast hSzP.symm)
  have hSssEq1 : (sssFaces D).card = 1 :=
    le_antisymm (by omega) (Finset.card_pos.mpr ⟨fEar, hInEarF⟩)
  have hSssEq : sssFaces D = {fEar} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hInEarF)
      (by rw [hSssEq1, Finset.card_singleton])).symm
  have hDssEqK1 : (dssFaces D).card = K - 1 := by omega
  have hDssImg : Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen, hDssEqK1])
  let tPrev : Fin K := ⟨(tEar.val + K - 1) % K, Nat.mod_lt _ hKPos⟩
  let tNext : Fin K := ⟨(tEar.val + 1) % K, Nat.mod_lt _ hKPos⟩
  let vP := P.vertex (tPrev.cast hSzP.symm)
  let vN := P.vertex (tNext.cast hSzP.symm)
  have hRotP : finRotate P.size (tPrev.cast hSzP.symm) = tEar.cast hSzP.symm := by
    apply Fin.ext; rw [finRotate_val]; dsimp [tPrev]; rw [hSzP]
    rw [Nat.add_mod ((tEar.val + K - 1) % K), Nat.mod_mod, ← Nat.add_mod,
      show tEar.val + K - 1 + 1 = tEar.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt tEar.isLt]
  have hRotN : finRotate P.size (tEar.cast hSzP.symm) = tNext.cast hSzP.symm := by
    apply Fin.ext; rw [finRotate_val]; dsimp [tNext]; simp [hSzP]
  have hF2 : P.insideFace (tPrev.cast hSzP.symm) = fEar := by
    have hS2 : sEar ∈ (P.insideFace (tPrev.cast hSzP.symm)).val := by
      obtain ⟨_, _, _, hw, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (tPrev.cast hSzP.symm))
      rw [hRotP] at hw; exact htEar ▸ hw
    have hD0 : ((P.insideFace (tPrev.cast hSzP.symm)).val ∩ DeepSites D).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
      exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D _
        (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2)
        hS2 (Finset.mem_inter.mp hz).1)
    have hIn : P.insideFace (tPrev.cast hSzP.symm) ∈ sssFaces D :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩, hD0⟩
    rw [hSssEq, Finset.mem_singleton] at hIn; exact hIn
  have hEarDir : directedEdges (positiveTriangle fEar) = {(vP, sEar), (sEar, vN), (vN, vP)} := by
    have h1 : (sEar, vN) ∈ directedEdges (positiveTriangle fEar) := by
      have := P.inside_edge (tEar.cast hSzP.symm); rwa [htEar, hRotN] at this
    have h2 : (vP, sEar) ∈ directedEdges (positiveTriangle fEar) := by
      have := P.inside_edge (tPrev.cast hSzP.symm); rwa [hF2, hRotP, htEar] at this
    obtain ⟨_, _, hvP, _, hPE, _⟩ := directed_edge_owners D.normalizedCover fEar h2
    have hNP : vP ≠ vN := fun heq => by
      have hi := congrArg Fin.val (P.vertex.injective heq); dsimp [tPrev, tNext] at hi
      have := tEar.isLt; by_cases c1 : tEar.val = 0
      · rw [c1] at hi; rw [show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hi; omega
      · by_cases c2 : tEar.val + 1 = K
        · rw [c2, Nat.mod_self, show tEar.val + K - 1 = (tEar.val - 1) + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hi; omega
        · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hi; omega
    have hEq := dir_of_two_verts D fEar h1 hvP hPE hNP
    rcases dirSet_cyc vP sEar vN with ⟨hCyc1, _⟩
    exact hEq.trans hCyc1
  have hEarVal : fEar.val = {vP, sEar, vN} := face_val_of_dir hEarDir
  have hVP_S : vP ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem (tPrev.cast hSzP.symm))).2
  have hVN_S : vN ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem (tNext.cast hSzP.symm))).2
  have hPE : vP ≠ sEar := by
    have hm : (vP, sEar) ∈ directedEdges (positiveTriangle fEar) := by rw [hEarDir]; simp
    obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover fEar hm; exact hne
  have hNE : vN ≠ sEar := by
    have hm : (sEar, vN) ∈ directedEdges (positiveTriangle fEar) := by rw [hEarDir]; simp
    obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover fEar hm; exact hne.symm
  have hPN : vP ≠ vN := by
    have hm : (vN, vP) ∈ directedEdges (positiveTriangle fEar) := by rw [hEarDir]; simp
    obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover fEar hm; exact hne.symm
  -- Exact degree `2` of `sEar` (matching `PartitionTree.SkeletonExtract.d3_ear1_degEar`)
  have hDegEar : interiorNeighborCount D sEar = 2 := by
    have hRev : neighbors D.center sEar ∩ D.interiorSites ⊆ {vP, vN} := fun w hw => by
      obtain ⟨hwN, hwI⟩ := Finset.mem_inter.mp hw; have hadj := mem_neighbors.mp hwN
      have hwS : w ∈ ShellSites D := by
        rw [← shell_union_deep_eq_interior D] at hwI
        exact (Finset.mem_union.mp hwI).resolve_right fun hwD => hEarNoDeep w hwD hadj
      obtain ⟨f, hfE, hfW⟩ := face_of_adjacent D hadj
      rcases mem_central_or_sso_of_two_shell' D hT ha0 hClean hEarShell hwS hadj.1 hfE hfW with hfC | hfSSO
      · have hD0 : (f.val ∩ DeepSites D).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
          exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D f
            (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2) hfE (Finset.mem_inter.mp hz).1)
        have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, hD0⟩
        rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfW ⊢
        exact hfW.elim Or.inl (fun h => h.elim (fun he => (hadj.1 he.symm).elim) Or.inr)
      · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hfSSO
        let P0 := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
        have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
        rw [hOv] at hfE hfW
        obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP
        rw [← hR1, ← hR2] at hfE hfW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfE hfW ⊢
        rcases hfE with h1 | h1 | hB
        · rcases hfW with h2 | h2 | hB2
          · exact (hadj.1 (h1.trans h2.symm)).elim
          · have hi := P.vertex.injective (h1.symm.trans htEar.symm); rw [hi, hRotN] at h2; exact Or.inr h2
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
        · rcases hfW with h2 | h2 | hB2
          · have hi : idxR = tPrev.cast hSzP.symm :=
              (finRotate P.size).injective ((P.vertex.injective (h1.symm.trans htEar.symm)).trans hRotP.symm)
            rw [hi] at h2; exact Or.inl h2
          · exact (hadj.1 (h1.trans h2.symm)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hEarShell).elim
    have hSub : ({vP, vN} : Finset _) ⊆ neighbors D.center sEar ∩ D.interiorSites := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar hPE.symm (by rw [hEarVal]; simp) (by rw [hEarVal]; simp)),
          ShellSites_subset_interior D hVP_S⟩
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar hNE.symm (by rw [hEarVal]; simp) (by rw [hEarVal]; simp)),
          ShellSites_subset_interior D hVN_S⟩
    unfold interiorNeighborCount
    rw [Finset.eq_of_subset_of_card_le hRev (Finset.card_le_card hSub), Finset.card_pair hPN]
  -- Locate `vP, vN` on `C` and match every non-ear rim edge of `P` to `C`.
  have hVP_DS : vP ∈ deepShellSites D := by rw [hDSSdiff]; exact Finset.mem_erase.mpr ⟨hPE, hVP_S⟩
  have hVN_DS : vN ∈ deepShellSites D := by rw [hDSSdiff]; exact Finset.mem_erase.mpr ⟨hNE, hVN_S⟩
  rw [← hImgDS] at hVP_DS hVN_DS
  obtain ⟨iEar, _, hiEar⟩ := Finset.mem_image.mp hVP_DS
  obtain ⟨iNxt, _, hiNxt⟩ := Finset.mem_image.mp hVN_DS
  have hRimMatch (t : Fin K) (h1 : t ≠ tPrev) (h2 : t ≠ tEar) :
      ∃ j : Fin C.length, P.vertex (t.cast hSzP.symm) = C.vertex j ∧
        P.vertex (finRotate P.size (t.cast hSzP.symm)) = C.vertex (finRotate C.length j) := by
    let f := P.insideFace (t.cast hSzP.symm)
    have hfNotEar : f ≠ fEar := fun e => by
      have hSE : sEar ∈ f.val → False := fun hsF => by
        obtain ⟨_, _, hv, hw, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f (P.inside_edge (t.cast hSzP.symm))
        have hD0 : (f.val ∩ DeepSites D).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
          exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D f
            (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2) hsF (Finset.mem_inter.mp hz).1)
        have hIn : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩, hD0⟩
        rw [hSssEq, Finset.mem_singleton] at hIn
        have hIn' : P.insideFace (t.cast hSzP.symm) = fEar := hIn
        have hEd := P.inside_edge (t.cast hSzP.symm); rw [hIn'] at hEd
        have hMem : (P.vertex (t.cast hSzP.symm), P.vertex (finRotate P.size (t.cast hSzP.symm))) ∈
            ({(vP, sEar), (sEar, vN), (vN, vP)} : Finset _) := by rwa [← hEarDir]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨_, hB⟩ | ⟨hA, _⟩ | ⟨hA, hB⟩
        · exact h1 (Fin.ext (congrArg (fun x : Fin P.size => x.val)
            ((finRotate P.size).injective ((P.vertex.injective (hB.trans htEar.symm)).trans hRotP.symm))))
        · exact h2 (Fin.ext (congrArg (fun x : Fin P.size => x.val) (P.vertex.injective (hA.trans htEar.symm))))
        · have hi : t.cast hSzP.symm = tNext.cast hSzP.symm := P.vertex.injective hA
          have hj : finRotate P.size (t.cast hSzP.symm) = tPrev.cast hSzP.symm := P.vertex.injective hB
          rw [hi] at hj
          have hv := congrArg Fin.val hj
          rw [finRotate_val] at hv
          change ((tEar.val + 1) % K + 1) % P.size = (tEar.val + K - 1) % K at hv
          rw [hSzP] at hv; have h5 : 5 ≤ K := by omega
          have hStep : ((tEar.val + 1) % K + 1) % K = (tEar.val + 2) % K := by
            rw [Nat.mod_add_mod]
          rw [hStep] at hv
          have hBad : False := by
            by_cases c1 : tEar.val + 2 < K
            · rw [Nat.mod_eq_of_lt c1] at hv
              by_cases c2 : tEar.val = 0
              · rw [c2] at hv; simp [show (K - 1) % K = K - 1 from Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hv; omega
            · rw [show tEar.val + 2 = (tEar.val + 2 - K) + K by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), show tEar.val + K - 1 = (tEar.val - 1) + K by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          exact hBad.elim
      exact hSE (by rw [e, hEarVal]; simp)
    have hfDss : f ∈ dssFaces D := by
      have hC : f ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset (t.cast hSzP.symm)⟩
      have hNot0 : (f.val ∩ DeepSites D).card ≠ 0 := fun h0 =>
        hfNotEar (Finset.mem_singleton.mp (hSssEq ▸ Finset.mem_filter.mpr ⟨hC, h0⟩))
      obtain ⟨_, _, hv, hw, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover f (P.inside_edge (t.cast hSzP.symm))
      have hvS : P.vertex (t.cast hSzP.symm) ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
      have hwS : P.vertex (finRotate P.size (t.cast hSzP.symm)) ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
      have hle1 : (f.val ∩ DeepSites D).card ≤ 1 := by
        have hSub : f.val ∩ DeepSites D ⊆ f.val \ {P.vertex (t.cast hSzP.symm), P.vertex (finRotate P.size (t.cast hSzP.symm))} :=
          fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hvS (Finset.mem_inter.mp hz).2
            · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (Finset.mem_inter.mp hz).2⟩
        have hc := Finset.card_le_card hSub
        rw [Finset.card_sdiff_of_subset (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
          f.card, Finset.card_pair hne] at hc; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← hDssImg] at hfDss; obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hfDss
    have hV := (st j).fOut_val; rw [← hNext j, hjEq] at hV
    obtain ⟨_, _, hv, hw, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover f (P.inside_edge (t.cast hSzP.symm))
    have hvS := (Finset.mem_inter.mp (P.vertex_mem (t.cast hSzP.symm))).2
    have hwS := (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size (t.cast hSzP.symm)))).2
    have hvE : P.vertex (t.cast hSzP.symm) = C.vertex j ∨ P.vertex (t.cast hSzP.symm) = C.vertex (finRotate C.length j) := by
      have hm := hV ▸ hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun hD => (Finset.disjoint_left.mp (disjoint_shell_deep D) hvS (hD ▸ (st j).vR_mem)).elim) id
    have hwE : P.vertex (finRotate P.size (t.cast hSzP.symm)) = C.vertex j ∨
        P.vertex (finRotate P.size (t.cast hSzP.symm)) = C.vertex (finRotate C.length j) := by
      have hm := hV ▸ hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun hD => (Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim) id
    rcases hvE with hv1 | hv2 <;> rcases hwE with hw1 | hw2
    · exact absurd (hv1.trans hw1.symm) hne
    · exact ⟨j, hv1, hw2⟩
    · exfalso
      have h1 := P.inside_edge (t.cast hSzP.symm)
      have hjEq' : (st j).fOut = P.insideFace (t.cast hSzP.symm) := hjEq
      rw [hv2, hw1, ← hjEq'] at h1
      have h2 := (st j).fOut_dir; rw [← hNext j] at h2
      exact positive_no_reverse D.normalizedCover _ h2 h1
    · exact absurd (hv2.trans hw2.symm) hne
  have hIEarNext : iNxt = finRotate C.length iEar := by
    have hEdgeF : (vN, vP) ∈ directedEdges (positiveTriangle fEar) := by rw [hEarDir]; simp
    obtain ⟨_, _, hvN_e, hvP_e, hNP_e, _⟩ := directed_edge_owners D.normalizedCover fEar hEdgeF
    obtain ⟨g, hgNeEar, hvNg, hvPg⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_edge_second_face_of_mem D
      (ShellSites_subset_interior D hVN_S) fEar hvN_e hvP_e hNP_e
    have hvg : vP ∈ g.val := hvPg
    have hwg : vN ∈ g.val := hvNg
    have hgC : g ∈ centralFaces D := by
      rcases mem_central_or_sso_of_two_shell' D hT ha0 hClean hVP_S hVN_S hPN hvg hwg with hc | hsso
      · exact hc
      · exfalso
        obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hsso
        let P0 := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
        have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
        rw [hOv] at hvg hwg
        obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP; rw [← hR1, ← hR2] at hvg hwg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvg hwg
        rcases hvg with h1 | h1 | hB
        · rcases hwg with h2 | h2 | hB2
          · exact absurd (h1.trans h2.symm) hPN
          · have hi1 : idxR = tPrev.cast hSzP.symm := P.vertex.injective h1.symm
            have hi2 : finRotate P.size idxR = tNext.cast hSzP.symm := P.vertex.injective h2.symm
            rw [hi1, hRotP] at hi2
            exact hNE (by have hEq := congrArg P.vertex hi2; rw [htEar] at hEq; exact hEq.symm)
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S).elim
        · rcases hwg with h2 | h2 | hB2
          · have hi1 : finRotate P.size idxR = tPrev.cast hSzP.symm := P.vertex.injective h1.symm
            have hi2 : idxR = tNext.cast hSzP.symm := P.vertex.injective h2.symm
            rw [hi2] at hi1
            have hv := congrArg Fin.val hi1; rw [finRotate_val] at hv; dsimp [tPrev, tNext] at hv
            rw [hSzP] at hv; have := tEar.isLt
            have hK3 : 3 ≤ K := by have := P.size_ge_three; omega
            have hMod2 : ((tEar.val + 1) % K + 1) % K = (tEar.val + 2) % K := by rw [Nat.mod_add_mod]
            rw [hMod2] at hv
            by_cases c1 : tEar.val = 0
            · rw [c1, show (0 + 2) % K = 2 from Nat.mod_eq_of_lt (by omega),
                show (0 + K - 1) % K = K - 1 by rw [show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega)]] at hv
              omega
            · have hPrevEq : (tEar.val + K - 1) % K = tEar.val - 1 := by
                rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hPrevEq] at hv
              by_cases c2 : tEar.val + 2 < K
              · rw [Nat.mod_eq_of_lt c2] at hv; omega
              · rw [show tEar.val + 2 = (tEar.val + 2 - K) + K by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hv; omega
          · exact absurd (h1.trans h2.symm) hPN
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S).elim
    have hgNot0 : (g.val ∩ DeepSites D).card ≠ 0 := fun h0 =>
      hgNeEar (Finset.mem_singleton.mp (hSssEq ▸ Finset.mem_filter.mpr ⟨hgC, h0⟩))
    have hgLe1 : (g.val ∩ DeepSites D).card ≤ 1 := by
      have hSubF : g.val ∩ DeepSites D ⊆ g.val \ {vP, vN} := fun z hz =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hVP_S (Finset.mem_inter.mp hz).2
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hVN_S (Finset.mem_inter.mp hz).2⟩
      have hc := Finset.card_le_card hSubF
      rw [Finset.card_sdiff_of_subset (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
        g.card, Finset.card_pair hPN] at hc; omega
    have hgDss : g ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← hDssImg] at hgDss; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hgDss
    have hdJ := fOut_dir_of_star D hCShell hNext j
    have hValJ := face_val_of_dir hdJ
    rw [hValJ] at hvPg hvNg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvPg hvNg
    rcases hvPg with hP1 | hP2 | hP3
    · rcases hvNg with hN1 | hN2 | hN3
      · exact absurd (hP1.trans hN1.symm) hPN
      · have hj : j = iEar := C.vertex_injective (hP1.symm.trans hiEar.symm)
        rw [hj] at hN2; exact C.vertex_injective (hiNxt.trans hN2)
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hVN_S (hN3 ▸ (st j).vR_mem)).elim
    · rcases hvNg with hN1 | hN2 | hN3
      · exfalso
        have hEdgeG : (vN, vP) ∈ directedEdges (positiveTriangle (st j).fOut) := by
          rw [hdJ]; rw [hN1, hP2]; exact Finset.mem_insert_self _ _
        exact hgNeEar (directed_edge_unique D.normalizedCover (st j).fOut fEar (vN, vP) hEdgeG hEdgeF)
      · exact absurd (hP2.trans hN2.symm) hPN
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hVN_S (hN3 ▸ (st j).vR_mem)).elim
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hVP_S (hP3 ▸ (st j).vR_mem)).elim
  have hIntDegC (i : Fin C.length) :
      interiorNeighborCount D (C.vertex i) = 3 + (st i).ddsF.length +
        (if i = iEar ∨ i = finRotate C.length iEar then 1 else 0) := by
    have hSplit : interiorNeighborCount D (C.vertex i) =
        shellNeighborDegree D (C.vertex i) + deepDegree D (C.vertex i) := by
      unfold interiorNeighborCount shellNeighborDegree deepDegree
      have hU : neighbors D.center (C.vertex i) ∩ D.interiorSites =
          (neighbors D.center (C.vertex i) ∩ ShellSites D) ∪ (neighbors D.center (C.vertex i) ∩ DeepSites D) := by
        rw [← Finset.inter_union_distrib_left, shell_union_deep_eq_interior D]
      rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_shell_deep D)))]
    let base : Finset (Fin D.m) := {(st i).sPrev, (st i).sNext}
    let exp : Finset (Fin D.m) := if i = iEar ∨ i = finRotate C.length iEar then insert sEar base else base
    have hPNc : (st i).sPrev ≠ (st i).sNext := by
      rw [← hPrev i, ← hNext i]; intro heq
      have hv := congrArg Fin.val (congrArg (finRotate C.length) (C.vertex_injective heq))
      rw [(finRotate C.length).apply_symm_apply, finRotate_val, finRotate_val] at hv
      have := i.isLt
      by_cases c1 : i.val + 1 < C.length
      · rw [Nat.mod_eq_of_lt c1] at hv
        by_cases c2 : i.val + 2 < C.length
        · rw [Nat.mod_eq_of_lt c2] at hv; omega
        · rw [show i.val + 1 + 1 = C.length by omega, Nat.mod_self] at hv; omega
      · rw [show i.val + 1 = C.length by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hEarNotBase : sEar ∉ base := fun hm => by
      simp only [base, Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h
      · have hS1 := hPrev i ▸ hDS ((finRotate C.length).symm i)
        rw [hDSSdiff, Finset.mem_erase] at hS1; exact hS1.1 h.symm
      · have hS1 := hNext i ▸ hDS (finRotate C.length i)
        rw [hDSSdiff, Finset.mem_erase] at hS1; exact hS1.1 h.symm
    have hSub : exp ⊆ neighbors D.center (C.vertex i) ∩ ShellSites D := fun w hw => by
      by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
      · simp only [exp, hIs, ↓reduceIte, Finset.mem_insert] at hw
        rcases hw with rfl | hwB
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar
            (fun h => by have hd := hDS i; rw [hDSSdiff, Finset.mem_erase] at hd; exact hd.1 h)
            (by rw [hEarVal]; rcases hIs with h1 | h2
                · rw [h1, hiEar]; simp
                · rw [h2, ← hIEarNext, hiNxt]; simp)
            (by rw [hEarVal]; simp)), hEarShell⟩
        · simp only [base, Finset.mem_insert, Finset.mem_singleton] at hwB
          rcases hwB with rfl | rfl
          · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir
            rw [← hPrev i] at h1 hne ⊢
            exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne.symm h2 h1), hCShell _⟩
          · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
            rw [← hNext i] at h2 hne ⊢
            exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne h1 h2), hCShell _⟩
      · simp only [exp, hIs, ↓reduceIte, base, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir
          rw [← hPrev i] at h1 hne ⊢
          exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne.symm h2 h1), hCShell _⟩
        · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
          rw [← hNext i] at h2 hne ⊢
          exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne h1 h2), hCShell _⟩
    have hRev : neighbors D.center (C.vertex i) ∩ ShellSites D ⊆ exp := fun w hw => by
      obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hw; have hadj := mem_neighbors.mp hwN
      by_cases hwEar : w = sEar
      · subst hwEar; obtain ⟨f, hfS, hfE⟩ := face_of_adjacent D hadj
        have hD0 : (f.val ∩ DeepSites D).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
          exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D f
            (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2) hfE (Finset.mem_inter.mp hz).1)
        have hC := mem_central_or_sso_of_two_shell' D hT ha0 hClean (hCShell i) hEarShell hadj.1 hfS hfE
        rcases hC with hfC | hfSSO
        · have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, hD0⟩
          rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hfS
          have hIs : i = iEar ∨ i = finRotate C.length iEar := by
            rcases hfS with h | h | h
            · exact Or.inl (C.vertex_injective (h.trans hiEar.symm))
            · exact absurd h (by have hd := hDS i; rw [hDSSdiff, Finset.mem_erase] at hd; exact hd.1)
            · exact Or.inr (C.vertex_injective (h.trans (by rw [← hIEarNext, hiNxt])))
          have hE : exp = insert w base := by simp only [exp, hIs, ↓reduceIte]
          rw [hE]; exact Finset.mem_insert_self _ _
        · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hfSSO
          let P0 := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
          have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
          rw [hOv] at hfS hfE
          obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP; rw [← hR1, ← hR2] at hfS hfE
          simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfE
          have hIs : i = iEar ∨ i = finRotate C.length iEar := by
            rcases hfE with hE | hE | hB
            · rcases hfS with hS' | hS' | hB2
              · exact absurd (hS'.trans hE.symm) hadj.1
              · have hi := P.vertex.injective (hE.symm.trans htEar.symm); rw [hi, hRotN] at hS'
                exact Or.inr (C.vertex_injective (hS'.trans (by rw [← hIEarNext, hiNxt])))
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) (hCShell i)).elim
            · rcases hfS with hS' | hS' | hB2
              · have hi : idxR = tPrev.cast hSzP.symm :=
                  (finRotate P.size).injective ((P.vertex.injective (hE.symm.trans htEar.symm)).trans hRotP.symm)
                rw [hi] at hS'; exact Or.inl (C.vertex_injective (hS'.trans hiEar.symm))
              · exact absurd (hS'.trans hE.symm) hadj.1
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) (hCShell i)).elim
            · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hEarShell).elim
          have hE : exp = insert w base := by simp only [exp, hIs, ↓reduceIte]
          rw [hE]; exact Finset.mem_insert_self _ _
      · obtain ⟨f, hfS, hfW⟩ := face_of_adjacent D hadj
        have hBase : w ∈ base := by
          rcases mem_central_or_sso_of_two_shell' D hT ha0 hClean (hCShell i) hwS hadj.1 hfS hfW with hfC | hfSSO
          · have hle1 : (f.val ∩ DeepSites D).card ≤ 1 := by
              have hSubF : f.val ∩ DeepSites D ⊆ f.val \ {C.vertex i, w} := fun z hz =>
                Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hCShell i) (Finset.mem_inter.mp hz).2
                  · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (Finset.mem_inter.mp hz).2⟩
              have hc := Finset.card_le_card hSubF
              rw [Finset.card_sdiff_of_subset (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
                f.card, Finset.card_pair hadj.1] at hc; omega
            by_cases h0 : (f.val ∩ DeepSites D).card = 0
            · have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, h0⟩
              rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfS hfW
              simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfW
              have hNeEar : C.vertex i ≠ sEar := by
                have hd := hDS i; rw [hDSSdiff, Finset.mem_erase] at hd; exact hd.1
              rcases hfS with h1 | h1 | h1
              · rcases hfW with h2 | h2 | h2
                · exact absurd (h1.trans h2.symm) hadj.1
                · exact absurd h2 hwEar
                · have hiEq : i = iEar := C.vertex_injective (h1.trans hiEar.symm)
                  subst hiEq; rw [h2]; dsimp only [base]; rw [← hNext i, ← hIEarNext, hiNxt]; simp
              · exact absurd h1 hNeEar
              · rcases hfW with h2 | h2 | h2
                · have hiEq : i = finRotate C.length iEar :=
                    C.vertex_injective (h1.trans (by rw [← hIEarNext, hiNxt]))
                  subst hiEq; rw [h2]; dsimp only [base]; rw [← hPrev _, Equiv.symm_apply_apply, hiEar]; simp
                · exact absurd h2 hwEar
                · exact absurd (h1.trans h2.symm) hadj.1
            · have hDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              rw [← hDssImg] at hDss; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hDss
              have hV := (st j).fOut_val; rw [← hNext j] at hV; rw [hV] at hfS hfW
              simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfW
              rcases hfS with hD | h1 | h1
              · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hCShell i) (hD ▸ (st j).vR_mem)).elim
              · rcases hfW with hD | h2 | h2
                · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim
                · exact absurd (h1.trans h2.symm) hadj.1
                · have := C.vertex_injective h1; subst this; simp [base, ← hNext i, h2]
              · rcases hfW with hD | h2 | h2
                · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim
                · have := C.vertex_injective h1; subst this
                  have hP := hPrev (finRotate C.length j); rw [(finRotate C.length).symm_apply_apply] at hP
                  simp [base, ← hP, h2]
                · exact absurd (h1.trans h2.symm) hadj.1
          · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hfSSO
            let P0 := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
            have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
            rw [hOv] at hfS hfW
            obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP; rw [← hR1, ← hR2] at hfS hfW
            simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfW
            rcases hfS with h1 | h1 | hB
            · rcases hfW with h2 | h2 | hB2
              · exact absurd (h1.trans h2.symm) hadj.1
              · let tR : Fin K := idxR.cast hSzP
                have hneP : tR ≠ tPrev := fun e => hwEar (by
                  have hi : idxR = tPrev.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                  rw [hi, hRotP] at h2; exact h2.trans htEar)
                have hneE : tR ≠ tEar := fun e => by
                  have hi : idxR = tEar.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                  rw [hi] at h1; have hd := hDS i; rw [hDSSdiff, Finset.mem_erase] at hd
                  exact hd.1 (h1.trans htEar)
                obtain ⟨j, hj1, hj2⟩ := hRimMatch tR hneP hneE
                have hiJ : i = j := C.vertex_injective (h1.trans hj1)
                subst hiJ; simp [base, ← hNext i, h2.trans hj2]
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
            · rcases hfW with h2 | h2 | hB2
              · let tR : Fin K := idxR.cast hSzP
                have hneP : tR ≠ tPrev := fun e => by
                  have hi : idxR = tPrev.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                  rw [hi, hRotP] at h1; have hd := hDS i; rw [hDSSdiff, Finset.mem_erase] at hd
                  exact hd.1 (h1.trans htEar)
                have hneE : tR ≠ tEar := fun e => hwEar (by
                  have hi : idxR = tEar.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                  rw [hi] at h2; exact h2.trans htEar)
                obtain ⟨j, hj1, hj2⟩ := hRimMatch tR hneP hneE
                have hiJ : i = finRotate C.length j := C.vertex_injective (h1.trans hj2)
                subst hiJ
                have hP := hPrev (finRotate C.length j); rw [(finRotate C.length).symm_apply_apply] at hP
                simp [base, ← hP, h2.trans hj1]
              · exact absurd (h1.trans h2.symm) hadj.1
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
            · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) (hCShell i)).elim
        by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
        · dsimp only [exp]; rw [ite_eq_left hIs]; exact Finset.mem_insert_of_mem hBase
        · dsimp only [exp]; rw [ite_eq_right hIs]; exact hBase
    have hEq := Finset.eq_of_subset_of_card_le hRev (Finset.card_le_card hSub)
    rw [hSplit]
    unfold shellNeighborDegree
    have hBaseCard : base.card = 2 := by
      have hB := show base = {C.vertex ((finRotate C.length).symm i), C.vertex (finRotate C.length i)} by
        simp [base, ← hPrev i, ← hNext i]
      rw [hB]; exact Finset.card_pair (by rw [hPrev i, hNext i]; exact hPNc)
    have hCardExp : exp.card = 2 + if i = iEar ∨ i = finRotate C.length iEar then 1 else 0 := by
      by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
      · rw [ite_eq_left hIs]
        have hE : exp = insert sEar base := by simp only [exp, hIs, ↓reduceIte]
        rw [hE, Finset.card_insert_of_notMem hEarNotBase, hBaseCard]
      · rw [ite_eq_right hIs]
        have hE : exp = base := by simp only [exp, hIs, ↓reduceIte]
        rw [hE, hBaseCard]
    rw [hEq, hCardExp]
    change (2 + _) + deepDegree D (C.vertex i) = _
    rw [← (st i).ddsLen_eq]; omega
  -- Unpack `checkD4CSS1F2CentralForm` and identify `e = tEar.val`.
  unfold checkD4CSS1F2CentralForm at hForm
  generalize htwos : (List.range K).filter (fun i => hS.getD i 0 == 2) = twos at hForm
  match twos with
  | [e] =>
    dsimp only at hForm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hForm
    obtain ⟨⟨⟨⟨⟨hSLen, hK3⟩, h34'⟩, hQsLen⟩, _⟩, hMatch⟩ := hForm
    generalize hqs : (List.range (K - 1)).filter (fun r =>
      (((List.range K).filter (· != e)).map (fun i =>
        if i == (e + K - 1) % K || i == (e + 1) % K then hS.getD i 0 - 1 else hS.getD i 0)).getD r 0 == 4) = qs at hQsLen hMatch
    match qs with
    | [q0, q1, q2, q3] =>
      simp only [Bool.and_eq_true] at hMatch
      have heMem : e < K ∧ hS.getD e 0 = 2 := by
        have : e ∈ (List.range K).filter (fun i => hS.getD i 0 == 2) := by rw [htwos]; simp
        simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
      have hDegAtP (i : Nat) (hi : i < K) :
          interiorNeighborCount D (P.vertex ⟨i, by omega⟩) = hS.getD i 0 := by
        have hHSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = K :=
          DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_size D _
        have hGet : hS.getD i 0 = (canonicalDihedralHShell D hT ha0 hK sh false).getD i 0 := by
          simp [hS, Array.getD, List.getD, hHSz, hi]
        rw [hGet, ← extractedHShell_rotatePatch_eq D hT ha0 hK sh,
          DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_getD D (shellRing P) (by omega : i < shellCount D) 0]
        unfold shellRing; congr 1
      have hEtEar : tEar.val = e := by
        have h2 : hS.getD tEar.val 0 = 2 := by
          rw [← hDegAtP tEar.val tEar.isLt,
            show P.vertex ⟨tEar.val, by omega⟩ = sEar from htEar, hDegEar]
        have hm : tEar.val ∈ (List.range K).filter (fun i => hS.getD i 0 == 2) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr tEar.isLt, beq_iff_eq.mpr h2⟩
        rw [htwos] at hm; simpa using hm
      set keep := (List.range K).filter (· != e)
      have hKeepEqErase : keep = (List.range K).erase e := by
        have hNodup : ∀ (l : List Nat), l.Nodup → l.filter (· != e) = l.erase e := fun l hnd => by
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            rw [List.nodup_cons] at hnd
            by_cases h : hd = e
            · subst h; rw [List.filter_cons_of_neg (by simp), List.erase_cons_head]
              exact List.filter_eq_self.mpr fun x hx => by simp [show x ≠ hd from fun he => hnd.1 (he ▸ hx)]
            · rw [List.filter_cons_of_pos (by simp [h]), List.erase_cons_tail (by simp [h]), ih hnd.2]
        exact hNodup (List.range K) List.nodup_range
      have hKeepLen : keep.length = K - 1 := by
        rw [hKeepEqErase, List.length_erase_of_mem (List.mem_range.mpr heMem.1), List.length_range]
      have hKeepGet (r : Nat) (hr : r < K - 1) :
          keep.getD r 0 = if r < e then r else r + 1 := by
        have hL : r < keep.length := by omega
        rw [List.getD_eq_getElem _ _ hL]
        have hEq0 : keep[r]'hL = ((List.range K).erase e)[r]'(hKeepEqErase ▸ hL) := by
          simp [hKeepEqErase]
        rw [hEq0]
        have hRange : List.range K = List.range e ++ (e :: (List.range (K - e - 1)).map (· + (e + 1))) := by
          have h1 : K = e + (1 + (K - e - 1)) := by omega
          conv_lhs => rw [h1, List.range_add]
          rw [List.range_add, List.range_one]
          simp [List.map_map, Function.comp_def, show ∀ x, e + (1 + x) = x + (e + 1) by omega]
        have hEraseEq : (List.range K).erase e = List.range e ++ (List.range (K - e - 1)).map (· + (e + 1)) := by
          rw [hRange, List.erase_append_right _ (by simp [List.mem_range]), List.erase_cons_head]
        have hL' : r < (List.range e ++ (List.range (K - e - 1)).map (· + (e + 1))).length := by
          rw [← hEraseEq, ← hKeepEqErase]; exact hL
        have hEqG : ((List.range K).erase e)[r]'(hEraseEq ▸ hL') =
            (List.range e ++ (List.range (K - e - 1)).map (· + (e + 1)))[r]'hL' := by
          simp [hEraseEq]
        rw [hEqG]
        by_cases hre : r < e
        · rw [ite_eq_left hre, List.getElem_append_left (by simp [hre])]; simp
        · rw [ite_eq_right hre, List.getElem_append_right (by simp; omega)]; simp; omega
      have hKeepLt (r : Nat) (hr : r < K - 1) : keep.getD r 0 < K ∧ keep.getD r 0 ≠ e := by
        rw [hKeepGet r hr]; split_ifs <;> omega
      -- Locate `i0: Fin C.length` corresponding to `keep[0]` and align ALL `r < K - 1`.
      have hK0Lt : keep.getD 0 0 < K := (hKeepLt 0 hLPos).1
      have hK0Ne : keep.getD 0 0 ≠ e := (hKeepLt 0 hLPos).2
      have hK0DS : P.vertex ⟨keep.getD 0 0, by omega⟩ ∈ deepShellSites D := by
        rw [hDSSdiff]; exact Finset.mem_erase.mpr ⟨fun he =>
          hK0Ne (by have := congrArg Fin.val (P.vertex.injective (he.trans htEar.symm)); dsimp at this; omega),
          (Finset.mem_inter.mp (P.vertex_mem _)).2⟩
      rw [← hImgDS] at hK0DS
      obtain ⟨i0Fin, _, hi0Eq⟩ := Finset.mem_image.mp hK0DS
      let s0 := i0Fin.val
      let idx (r : Nat) : Fin C.length := ⟨(s0 + r % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩
      have hIdxRot (r : Nat) : finRotate C.length (idx r) = idx ((r + 1) % (K - 1)) :=
        Fin.ext (by rw [finRotate_val]; exact idx_rot_eq s0 (K - 1) C.length r hCLen)
      have hPVtxKeep (r : Nat) (hr : r < K - 1) :
          P.vertex ⟨keep.getD r 0, by have := (hKeepLt r hr).1; omega⟩ = C.vertex (idx r) := by
        induction r with
        | zero =>
          have h0 : idx 0 = i0Fin := Fin.ext (by dsimp [idx, s0]; exact Nat.mod_eq_of_lt i0Fin.isLt)
          rw [h0]; exact hi0Eq.symm
        | succ m ih =>
          have hm : m < K - 1 := by omega
          have ihm := ih hm
          have hKm := hKeepGet m hm; have hKm1 := hKeepGet (m + 1) hr
          have hStep : C.vertex (idx (m + 1)) = P.vertex ⟨keep.getD (m + 1) 0, by have := (hKeepLt (m + 1) hr).1; omega⟩ := by
            rw [show idx (m + 1) = finRotate C.length (idx m) by
              rw [hIdxRot m, Nat.mod_eq_of_lt hr]]
            by_cases hPrevCase : keep.getD m 0 = tPrev.val
            · -- `m` is `tPrev`, so `m + 1` is `tNext`.
              have hEm : C.vertex (idx m) = vP := by
                rw [← ihm]; exact congrArg P.vertex (Fin.ext (by dsimp; omega))
              have hIdxEq : idx m = iEar := C.vertex_injective (hEm.trans hiEar.symm)
              rw [hIdxEq, ← hIEarNext, hiNxt]
              have hNextVal : keep.getD (m + 1) 0 = tNext.val := by
                dsimp [tPrev, tNext] at hPrevCase ⊢
                rw [hEtEar] at hPrevCase ⊢
                rw [hKm] at hPrevCase; rw [hKm1]
                by_cases h1 : m < e
                · rw [ite_eq_left h1] at hPrevCase
                  have hePos : 0 < e := by omega
                  rw [show e + K - 1 = (e - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hPrevCase
                  rw [ite_eq_right (by omega), show m + 1 = e by omega, Nat.mod_eq_of_lt (by omega)]
                · rw [ite_eq_right h1] at hPrevCase
                  have he0 : e = 0 := by
                    by_contra hne0
                    rw [show e + K - 1 = (e - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hPrevCase
                    omega
                  rw [he0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K)] at hPrevCase
                  omega
              exact congrArg P.vertex (Fin.ext (by dsimp; omega))
            · have htNeP : (⟨keep.getD m 0, (hKeepLt m hm).1⟩ : Fin K) ≠ tPrev :=
                fun e' => hPrevCase (congrArg Fin.val e')
              have htNeE : (⟨keep.getD m 0, (hKeepLt m hm).1⟩ : Fin K) ≠ tEar :=
                fun e' => (hKeepLt m hm).2 ((congrArg Fin.val e').trans hEtEar)
              obtain ⟨j, hj1, hj2⟩ := hRimMatch ⟨keep.getD m 0, (hKeepLt m hm).1⟩ htNeP htNeE
              have hEqJ : j = idx m := C.vertex_injective (hj1.symm.trans (by
                exact (congrArg P.vertex (Fin.ext rfl)).trans ihm))
              rw [← hEqJ, ← hj2]
              have hRotV : (finRotate P.size ((⟨keep.getD m 0, (hKeepLt m hm).1⟩ : Fin K).cast hSzP.symm)).val =
                  keep.getD (m + 1) 0 := by
                rw [finRotate_val]; dsimp; rw [hSzP]
                dsimp [tPrev] at hPrevCase; rw [hEtEar] at hPrevCase
                rw [hKm] at hPrevCase ⊢; rw [hKm1]
                by_cases h1 : m < e
                · rw [ite_eq_left h1] at hPrevCase ⊢
                  have hm1Lt : m + 1 < e := by
                    by_contra hge
                    have : m + 1 = e := by omega
                    apply hPrevCase
                    rw [show e + K - 1 = (e - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [ite_eq_left hm1Lt, Nat.mod_eq_of_lt (by omega)]
                · rw [ite_eq_right h1] at hPrevCase ⊢
                  rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
              exact congrArg P.vertex (Fin.ext hRotV)
          exact hStep.symm
      set hS' := keep.map fun i =>
        if i == (e + K - 1) % K || i == (e + 1) % K then hS.getD i 0 - 1 else hS.getD i 0
      have hS'Len : hS'.length = K - 1 := by simp [hS', hKeepLen]
      have hDegAt' (r : Nat) (hr : r < K - 1) :
          3 + (st (idx r)).ddsF.length = hS'.getD r 0 := by
        have hI := hIntDegC (idx r)
        have hKLt := (hKeepLt r hr).1
        have hD := hDegAtP (keep.getD r 0) hKLt
        rw [hPVtxKeep r hr] at hD
        have hAtS' : hS'.getD r 0 =
            if keep.getD r 0 == (e + K - 1) % K || keep.getD r 0 == (e + 1) % K
            then hS.getD (keep.getD r 0) 0 - 1 else hS.getD (keep.getD r 0) 0 := by
          have hL : r < keep.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp [hS', hL]), List.getD_eq_getElem _ _ hL]
          simp [hS']
        have hIsEar : (idx r = iEar ∨ idx r = finRotate C.length iEar) ↔
            (keep.getD r 0 == (e + K - 1) % K || keep.getD r 0 == (e + 1) % K) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (h | h)
            · left; have := congrArg Fin.val (P.vertex.injective ((hPVtxKeep r hr).trans (by rw [h, hiEar])))
              dsimp [tPrev] at this; rw [hEtEar] at this; exact this
            · right; have := congrArg Fin.val (P.vertex.injective ((hPVtxKeep r hr).trans (by rw [h, ← hIEarNext, hiNxt])))
              dsimp [tNext] at this; rw [hEtEar] at this; exact this
          · rintro (h | h)
            · left; apply C.vertex_injective; rw [← hPVtxKeep r hr, hiEar]
              exact congrArg P.vertex (Fin.ext (by dsimp [tPrev]; rw [hEtEar]; exact h))
            · right; apply C.vertex_injective; rw [← hPVtxKeep r hr, ← hIEarNext, hiNxt]
              exact congrArg P.vertex (Fin.ext (by dsimp [tNext]; rw [hEtEar]; exact h))
        rw [hAtS']; by_cases hC : idx r = iEar ∨ idx r = finRotate C.length iEar
        · rw [ite_eq_left hC] at hI; rw [ite_eq_left (hIsEar.mp hC)]; omega
        · rw [ite_eq_right hC] at hI; rw [ite_eq_right (fun ht => hC (hIsEar.mpr ht))]; omega
      -- Now run the Exact same 4-event `d = 4, f = 2` ring reconstruction on `idx` of length `K - 1`.
      set L := K - 1
      have hPw : [q0, q1, q2, q3].Pairwise (· < ·) := by
        rw [← hqs]; exact (List.pairwise_lt_range (n := L)).filter _
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
      have hq01 : q0 < q1 := hPw.1 q1 (Or.inl rfl)
      have hq12 : q1 < q2 := hPw.2.1 q2 (Or.inl rfl)
      have hq23 : q2 < q3 := hPw.2.2.1 q3 rfl
      have hMem4 (x : Nat) (hx : x ∈ [q0, q1, q2, q3]) : x < L ∧ hS'.getD x 0 = 4 := by
        have : x ∈ (List.range L).filter (fun r => hS'.getD r 0 == 4) := by rw [hqs]; exact hx
        simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
      have hq0Lt := (hMem4 q0 (by simp)).1; have hq1Lt := (hMem4 q1 (by simp)).1
      have hq2Lt := (hMem4 q2 (by simp)).1; have hq3Lt := (hMem4 q3 (by simp)).1
      have hDdsLen (r : Nat) (hr : r < L) :
          (st (idx r)).ddsF.length = if r = q0 ∨ r = q1 ∨ r = q2 ∨ r = q3 then 1 else 0 := by
        have hd := hDegAt' r hr
        by_cases h4 : r = q0 ∨ r = q1 ∨ r = q2 ∨ r = q3
        · rw [ite_eq_left h4]; have := (hMem4 r (by simpa using h4)).2; omega
        · rw [ite_eq_right h4]
          have hne4 : hS'.getD r 0 ≠ 4 := fun h4' => h4 (by
            have : r ∈ (List.range L).filter (fun j => hS'.getD j 0 == 4) :=
              List.mem_filter.mpr ⟨List.mem_range.mpr hr, beq_iff_eq.mpr h4'⟩
            rw [hqs] at this; simpa using this)
          have hLr : r < hS'.length := by omega
          have h34r := List.all_eq_true.mp h34' _ (List.getElem_mem hLr)
          rw [show hS'.getD r 0 = hS'[r]'hLr by simp [List.getD, hLr]] at hne4 hd
          simp only [Bool.or_eq_true, beq_iff_eq] at h34r
          have h3 := h34r.resolve_right hne4; omega
      have hDds4 : (ddsFaces D).card = 4 := by
        rw [← hSumDds, ← sum_ddsF_over_range hCLen st s0]
        have hFn : ((List.range L).map fun r => (st (idx r)).ddsF.length) =
            (List.range L).map fun r =>
              (if r = q0 then 1 else 0) + (if r = q1 then 1 else 0) +
              (if r = q2 then 1 else 0) + (if r = q3 then 1 else 0) :=
          List.map_congr_left fun r hr => by rw [hDdsLen r (List.mem_range.mp hr)]; split_ifs <;> omega
        rw [hFn, sum_range_ite4 L q0 q1 q2 q3]; split_ifs; omega
      have hDdd2 : (dddFaces D).card = 2 := by omega
      have hRun0 := ring_run_const D hCLen hLPos hVRL s0 q0 (q1 - q0) fun j h1 h2 => by
        have hlt : q0 + j < L := by omega
        have hEq : (⟨(s0 + (q0 + j) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (q0 + j) := rfl
        rw [hEq, hDdsLen _ hlt, ite_eq_right (by omega)]
      have hRun1 := ring_run_const D hCLen hLPos hVRL s0 q1 (q2 - q1) fun j h1 h2 => by
        have hlt : q1 + j < L := by omega
        have hEq : (⟨(s0 + (q1 + j) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (q1 + j) := rfl
        rw [hEq, hDdsLen _ hlt, ite_eq_right (by omega)]
      have hRun2 := ring_run_const D hCLen hLPos hVRL s0 q2 (q3 - q2) fun j h1 h2 => by
        have hlt : q2 + j < L := by omega
        have hEq : (⟨(s0 + (q2 + j) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (q2 + j) := rfl
        rw [hEq, hDdsLen _ hlt, ite_eq_right (by omega)]
      have hRun3 := ring_run_const D hCLen hLPos hVRL s0 q3 (q0 + L - q3) fun j h1 h2 => by
        have hNe : (q3 + j) % L ≠ q0 ∧ (q3 + j) % L ≠ q1 ∧ (q3 + j) % L ≠ q2 ∧ (q3 + j) % L ≠ q3 := by
          by_cases c : q3 + j < L
          · rw [Nat.mod_eq_of_lt c]; omega
          · rw [show q3 + j = (q3 + j - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hEq : (⟨(s0 + (q3 + j) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx ((q3 + j) % L) :=
          Fin.ext (by dsimp [idx, L]; rw [Nat.mod_mod])
        rw [hEq, hDdsLen _ (Nat.mod_lt _ hLPos), ite_eq_right (by omega)]
      obtain ⟨fD0, hfD0, hne0, hdD0⟩ := ddsFace_of_len1 (hCShell (idx q0)) (st (idx q0))
        (by rw [hDdsLen q0 hq0Lt, ite_eq_left (Or.inl rfl)])
      obtain ⟨fD1, hfD1, hne1, hdD1⟩ := ddsFace_of_len1 (hCShell (idx q1)) (st (idx q1))
        (by rw [hDdsLen q1 hq1Lt, ite_eq_left (Or.inr (Or.inl rfl))])
      obtain ⟨fD2, hfD2, hne2, hdD2⟩ := ddsFace_of_len1 (hCShell (idx q2)) (st (idx q2))
        (by rw [hDdsLen q2 hq2Lt, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))])
      obtain ⟨fD3, hfD3, hne3, hdD3⟩ := ddsFace_of_len1 (hCShell (idx q3)) (st (idx q3))
        (by rw [hDdsLen q3 hq3Lt, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))])
      set z0 := (st (idx q0)).vR; set z1 := (st (idx q1)).vR
      set z2 := (st (idx q2)).vR; set z3 := (st (idx q3)).vR
      have hL1 : (st (idx q1)).vL = z0 := by
        have h := (hRun0 (q1 - q0) le_rfl).2; rw [ite_eq_left (by omega : 0 < q1 - q0)] at h
        have hEq : (⟨(s0 + (q0 + (q1 - q0)) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx q1 :=
          Fin.ext (by dsimp [idx]; rw [show q0 + (q1 - q0) = q1 by omega])
        exact (congrArg (fun x => (st x).vL) hEq).symm.trans h
      have hL2 : (st (idx q2)).vL = z1 := by
        have h := (hRun1 (q2 - q1) le_rfl).2; rw [ite_eq_left (by omega : 0 < q2 - q1)] at h
        have hEq : (⟨(s0 + (q1 + (q2 - q1)) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx q2 :=
          Fin.ext (by dsimp [idx]; rw [show q1 + (q2 - q1) = q2 by omega])
        exact (congrArg (fun x => (st x).vL) hEq).symm.trans h
      have hL3 : (st (idx q3)).vL = z2 := by
        have h := (hRun2 (q3 - q2) le_rfl).2; rw [ite_eq_left (by omega : 0 < q3 - q2)] at h
        have hEq : (⟨(s0 + (q2 + (q3 - q2)) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx q3 :=
          Fin.ext (by dsimp [idx]; rw [show q2 + (q3 - q2) = q3 by omega])
        exact (congrArg (fun x => (st x).vL) hEq).symm.trans h
      have hL0 : (st (idx q0)).vL = z3 := by
        have h := (hRun3 (q0 + L - q3) le_rfl).2; rw [ite_eq_left (by omega : 0 < q0 + L - q3)] at h
        have hM : (q3 + (q0 + L - q3)) % (K - 1) = q0 % (K - 1) := by
          dsimp [L] at *; rw [show q3 + (q0 + (K - 1) - q3) = q0 + (K - 1) by omega, Nat.add_mod_right]
        have hEq : (⟨(s0 + (q3 + (q0 + L - q3)) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx q0 :=
          Fin.ext (by dsimp [idx]; rw [hM])
        exact (congrArg (fun x => (st x).vL) hEq).symm.trans h
      rw [hL0] at hdD0 hne0; rw [hL1] at hdD1 hne1; rw [hL2] at hdD2 hne2; rw [hL3] at hdD3 hne3
      have hVR_at (r : Nat) (hr : r < L) :
          (st (idx r)).vR =
            if q0 ≤ r ∧ r < q1 then z0
            else if q1 ≤ r ∧ r < q2 then z1
            else if q2 ≤ r ∧ r < q3 then z2 else z3 := by
        by_cases c0 : q0 ≤ r ∧ r < q1
        · rw [ite_eq_left c0]; have h := (hRun0 (r - q0) (by omega)).1
          rw [ite_eq_left (by omega : r - q0 < q1 - q0)] at h
          have hEq : (⟨(s0 + (q0 + (r - q0)) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx r :=
            Fin.ext (by dsimp [idx]; rw [show q0 + (r - q0) = r by omega])
          exact (congrArg (fun x => (st x).vR) hEq).symm.trans h
        · rw [ite_eq_right c0]; by_cases c1 : q1 ≤ r ∧ r < q2
          · rw [ite_eq_left c1]; have h := (hRun1 (r - q1) (by omega)).1
            rw [ite_eq_left (by omega : r - q1 < q2 - q1)] at h
            have hEq : (⟨(s0 + (q1 + (r - q1)) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx r :=
              Fin.ext (by dsimp [idx]; rw [show q1 + (r - q1) = r by omega])
            exact (congrArg (fun x => (st x).vR) hEq).symm.trans h
          · rw [ite_eq_right c1]; by_cases c2 : q2 ≤ r ∧ r < q3
            · rw [ite_eq_left c2]; have h := (hRun2 (r - q2) (by omega)).1
              rw [ite_eq_left (by omega : r - q2 < q3 - q2)] at h
              have hEq : (⟨(s0 + (q2 + (r - q2)) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx r :=
                Fin.ext (by dsimp [idx]; rw [show q2 + (r - q2) = r by omega])
              exact (congrArg (fun x => (st x).vR) hEq).symm.trans h
            · rw [ite_eq_right c2]
              let jj := (r + L - q3) % L
              have hjjLt : jj < q0 + L - q3 := by
                dsimp [jj]; by_cases hge : q3 ≤ r
                · rw [show r + L - q3 = (r - q3) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hM : (q3 + jj) % (K - 1) = r % (K - 1) := by
                dsimp [jj, L] at *; rw [Nat.add_mod_mod, show q3 + (r + (K - 1) - q3) = r + (K - 1) by omega,
                  Nat.add_mod_right]
              have h := (hRun3 jj (by omega)).1; rw [ite_eq_left hjjLt] at h
              have hEq : (⟨(s0 + (q3 + jj) % (K - 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx r :=
                Fin.ext (by dsimp [idx]; rw [hM])
              exact (congrArg (fun x => (st x).vR) hEq).symm.trans h
      have hAllSub : DeepSites D ⊆ {z0, z1, z2, z3} := fun z hz => by
        obtain ⟨i', hi'⟩ := deep_mem_some_ddsV D (by omega) hCShell hNext hDssImg hDdsUniq hz
        obtain ⟨r', hr'Lt, rfl⟩ := idx_surj hLPos s0 hCLen i'
        have hle1 : (st (idx r')).ddsF.length ≤ 1 := by rw [hDdsLen r' hr'Lt]; split_ifs <;> omega
        rcases ddsV_subset_ends (st (idx r')) hle1 hi' with hL | hR
        · rw [hL]
          have hPrv : (st (idx r')).vL = (st (idx ((r' + L - 1) % L))).vR := by
            have hSt := hVRL (idx ((r' + L - 1) % L))
            rw [hIdxRot, show ((r' + L - 1) % L + 1) % L = r' by
              rw [Nat.mod_add_mod, show r' + L - 1 + 1 = r' + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hr'Lt]] at hSt
            exact hSt.symm
          rw [hPrv, hVR_at _ (Nat.mod_lt _ hLPos)]; split_ifs <;> simp
        · rw [hR, hVR_at r' hr'Lt]; split_ifs <;> simp
      have hEqC4 : ({z0, z1, z2, z3} : Finset (Fin D.m)).card = 4 :=
        le_antisymm
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))))
          (by rw [← hD4, ← DeepSites_card]; exact Finset.card_le_card hAllSub)
      have hNo (S : Finset (Fin D.m)) (hEqS : ({z0, z1, z2, z3} : Finset (Fin D.m)) = S)
          (hLe : S.card ≤ 3) : False := by rw [hEqS] at hEqC4; omega
      have n01 : z0 ≠ z1 := hne1
      have n02 : z0 ≠ z2 := fun e' => hNo {z0, z1, z3} (by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl e'.symm
                  · exact Or.inr (Or.inr rfl),
               by rintro (rfl | rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inr rfl))⟩)
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
      have n03 : z0 ≠ z3 := hne0.symm
      have n12 : z1 ≠ z2 := hne2
      have n13 : z1 ≠ z3 := fun e' => hNo {z0, z1, z2} (by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inr (Or.inl e'.symm),
               by rintro (rfl | rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))⟩)
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
      have n23 : z2 ≠ z3 := hne3
      -- Extract `VoronoiAdjacent D.center z0 z2` from `hChord02`.
      have hCh := hChord02 e q0 q1 q2 q3 htwos hqs
      have hVA02 : VoronoiAdjacent D.center z0 z2 := by
        obtain ⟨za, zb, fa, fb, hzaD, hzbD, hfa, hfb, ha1, ha2, ha3, hb1, hb2, hb3, hVA⟩ := hCh
        have hUniq (r : Nat) (hr : r < L) (z : Fin D.m) (f : D.Face) (hf : f ∈ dssFaces D) (hzD : z ∈ DeepSites D)
            (h1 : P.vertex ⟨keep.getD r 0 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f.val)
            (h2 : P.vertex ⟨keep.getD ((r + 1) % L) 0 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f.val)
            (h3 : z ∈ f.val) : z = (st (idx r)).vR := by
          rw [← hDssImg] at hf; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hf
          have hV := (st i).fOut_val; rw [← hNext i, hi] at hV
          have hP1 : P.vertex ⟨keep.getD r 0 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx r) :=
            (congrArg P.vertex (Fin.ext (by dsimp only; rw [hSzP, Nat.mod_eq_of_lt (hKeepLt r hr).1]))).trans (hPVtxKeep r hr)
          have hP2 : P.vertex ⟨keep.getD ((r + 1) % L) 0 % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx ((r + 1) % L)) :=
            (congrArg P.vertex (Fin.ext (by dsimp only; rw [hSzP, Nat.mod_eq_of_lt (hKeepLt _ (Nat.mod_lt _ hLPos)).1]))).trans
              (hPVtxKeep ((r + 1) % L) (Nat.mod_lt _ hLPos))
          rw [hP1, hV] at h1; rw [hP2, hV] at h2; rw [hV] at h3
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
          have h1' := h1.resolve_left (fun e' => Finset.disjoint_left.mp (disjoint_shell_deep D) (hCShell _) (e' ▸ (st i).vR_mem))
          have h2' := h2.resolve_left (fun e' => Finset.disjoint_left.mp (disjoint_shell_deep D) (hCShell _) (e' ▸ (st i).vR_mem))
          have h3' := h3.resolve_right (by rintro (e' | e') <;> exact Finset.disjoint_left.mp (disjoint_shell_deep D) (e' ▸ hCShell _) hzD)
          rcases h1' with hA | hA
          · rw [← C.vertex_injective hA] at h3'; exact h3'
          · rcases h2' with hB | hB
            · exfalso
              have hBad : idx r = finRotate C.length (idx ((r + 1) % L)) := by
                rw [C.vertex_injective hA, C.vertex_injective hB]
              have hSq : idx ((r + 1) % L) = finRotate C.length (finRotate C.length (idx ((r + 1) % L))) :=
                (hIdxRot r).symm.trans (congrArg (finRotate C.length) hBad)
              have hv := congrArg Fin.val hSq; simp only [finRotate_val] at hv
              have hCLt := (idx ((r + 1) % L)).isLt
              have hCGe4 : 4 ≤ C.length := by omega
              by_cases c1 : (idx ((r + 1) % L)).val + 1 < C.length
              · rw [Nat.mod_eq_of_lt c1] at hv
                by_cases c2 : (idx ((r + 1) % L)).val + 2 < C.length
                · rw [Nat.mod_eq_of_lt c2] at hv; omega
                · rw [show (idx ((r + 1) % L)).val + 1 + 1 = C.length by omega, Nat.mod_self] at hv; omega
              · have h1lt : 1 < C.length := Nat.lt_of_lt_of_le (by decide) hCGe4
                rw [show (idx ((r + 1) % L)).val + 1 = C.length by omega, Nat.mod_self, Nat.zero_add,
                  Nat.mod_eq_of_lt h1lt] at hv; omega
            · exfalso
              have hBad : idx r = finRotate C.length (idx r) := by
                rw [hIdxRot r]; exact C.vertex_injective (hA.trans hB.symm)
              have hv := congrArg Fin.val hBad; rw [finRotate_val] at hv
              have hCLt := (idx r).isLt
              by_cases c1 : (idx r).val + 1 < C.length
              · rw [Nat.mod_eq_of_lt c1] at hv; omega
              · rw [show (idx r).val + 1 = C.length by omega, Nat.mod_self] at hv; omega
        rw [hUniq q0 hq0Lt za fa hfa hzaD ha1 ha2 ha3, hUniq q2 hq2Lt zb fb hfb hzbD hb1 hb2 hb3] at hVA
        exact hVA
      have hDic := d4_ddd_dichotomy D hD4 hDds4 hDdd2 z0 z1 z2 z3
        (C.vertex (idx q0)) (C.vertex (idx q1)) (C.vertex (idx q2)) (C.vertex (idx q3))
        (st (idx q0)).vR_mem (st (idx q1)).vR_mem (st (idx q2)).vR_mem (st (idx q3)).vR_mem
        (hCShell _) (hCShell _) (hCShell _) (hCShell _) n01 n02 n03 n12 n13 n23
        fD0 fD1 fD2 fD3 hfD0 hfD1 hfD2 hfD3 hdD0 hdD1 hdD2 hdD3
      obtain ⟨_, _, fA, hfA, fB, hfB, hdA, hdB⟩ := hDic.resolve_right (fun h => h.2.1 hVA02)
      have hM30 : D.B + K + 4 = D.m := by
        have hSD := site_decomposition D; rw [hK, hD4] at hSD; omega
      let deepMap := deepMap4Of D hD4 z0 z1 z2 z3
        (st (idx q0)).vR_mem (st (idx q1)).vR_mem (st (idx q2)).vR_mem (st (idx q3)).vR_mem
        n01 n02 n03 n12 n13 n23
      let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      have hVK1_sh (i : Nat) (hi : i < K) : vK1 ⟨D.B + i, by omega⟩ = P.vertex ⟨i, by omega⟩ :=
        k1VertexEquiv_shell D P deepMap rot ⟨i, by rw [hSzP]; exact hi⟩ (by omega)
      have hVK1_k (r : Nat) (hr : r < L) : vK1 ⟨D.B + keep.getD r 0, by have := (hKeepLt r hr).1; omega⟩ = C.vertex (idx r) :=
        (hVK1_sh _ (hKeepLt r hr).1).trans (hPVtxKeep r hr)
      have hVK1_dp (r : Nat) (hr : r < 4) :
          vK1 ⟨D.B + (K + r), by omega⟩ = match r with | 0 => z0 | 1 => z1 | 2 => z2 | _ => z3 := by
        have h1 := k1VertexEquiv_deep D P deepMap rot ⟨r, by omega⟩ (by omega)
        have hFin : (⟨D.B + P.size + r, by omega⟩ : Fin D.m) = ⟨D.B + (K + r), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hFin] at h1
        exact h1.trans (deepMap4Of_val D hD4 z0 z1 z2 z3 _ _ _ _ n01 n02 n03 n12 n13 n23 r hr)
      let sssL : List TriFace := [((e + K - 1) % K, e, (e + 1) % K)]
      let dddL : List TriFace := [(K + 0, K + 1, K + 2), (K + 0, K + 2, K + 3)]
      let ddsL : List TriFace := [(keep.getD q0 0, K + 0, K + 3), (keep.getD q1 0, K + 1, K + 0),
        (keep.getD q2 0, K + 2, K + 1), (keep.getD q3 0, K + 3, K + 2)]
      let dssL : List TriFace := (List.range L).map fun r =>
        (keep.getD r 0, keep.getD ((r + 1) % L) 0,
         if q0 ≤ r && r < q1 then K + 0 else if q1 ≤ r && r < q2 then K + 1
         else if q2 ≤ r && r < q3 then K + 2 else K + 3)
      let allExp := d4cSS1F2Template K e q0 q1 q2 q3
      have hExpDir : ∀ ef ∈ allExp,
          ∃ (ha : D.B + ef.1 < D.m) (hb : D.B + ef.2.1 < D.m) (hc : D.B + ef.2.2 < D.m)
            (df : D.Face), df ∈ centralFaces D ∧
            directedEdges (positiveTriangle df) =
              {(vK1 ⟨D.B + ef.1, ha⟩, vK1 ⟨D.B + ef.2.1, hb⟩),
               (vK1 ⟨D.B + ef.2.1, hb⟩, vK1 ⟨D.B + ef.2.2, hc⟩),
               (vK1 ⟨D.B + ef.2.2, hc⟩, vK1 ⟨D.B + ef.1, ha⟩)} := by
        intro ef hef
        rcases List.mem_append.mp hef with hHead | hS'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hHead
          rcases hHead with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hm1 : (e + K - 1) % K < K := Nat.mod_lt _ hKPos
            have hm2 : (e + 1) % K < K := Nat.mod_lt _ hKPos
            refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fEar,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩, ?_⟩
            rw [hVK1_sh _ hm1, hVK1_sh e heMem.1, hVK1_sh _ hm2]
            have hP1 : P.vertex ⟨(e + K - 1) % K, by omega⟩ = vP := congrArg P.vertex (Fin.ext (by dsimp [tPrev]; rw [hEtEar]))
            have hP2 : P.vertex ⟨e, by omega⟩ = sEar := (congrArg P.vertex (Fin.ext (by dsimp; rw [hEtEar]))).trans htEar
            have hP3 : P.vertex ⟨(e + 1) % K, by omega⟩ = vN := congrArg P.vertex (Fin.ext (by dsimp [tNext]; rw [hEtEar]))
            rw [hP1, hP2, hP3]; exact hEarDir
          · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fA, ddd_mem_central D _ hfA, ?_⟩
            rw [hVK1_dp 0 (by decide), hVK1_dp 1 (by decide), hVK1_dp 2 (by decide)]; exact hdA
          · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fB, ddd_mem_central D _ hfB, ?_⟩
            rw [hVK1_dp 0 (by decide), hVK1_dp 2 (by decide), hVK1_dp 3 (by decide)]; exact hdB
          · refine ⟨show D.B + keep.getD q0 0 < D.m by have := (hKeepLt q0 hq0Lt).1; omega,
              show D.B + (K + 0) < D.m by omega, show D.B + (K + 3) < D.m by omega,
              fD0, dds_mem_central D _ hfD0, ?_⟩
            rw [hVK1_k q0 hq0Lt, hVK1_dp 0 (by decide), hVK1_dp 3 (by decide)]; exact hdD0
          · refine ⟨show D.B + keep.getD q1 0 < D.m by have := (hKeepLt q1 hq1Lt).1; omega,
              show D.B + (K + 1) < D.m by omega, show D.B + (K + 0) < D.m by omega,
              fD1, dds_mem_central D _ hfD1, ?_⟩
            rw [hVK1_k q1 hq1Lt, hVK1_dp 1 (by decide), hVK1_dp 0 (by decide)]; exact hdD1
          · refine ⟨show D.B + keep.getD q2 0 < D.m by have := (hKeepLt q2 hq2Lt).1; omega,
              show D.B + (K + 2) < D.m by omega, show D.B + (K + 1) < D.m by omega,
              fD2, dds_mem_central D _ hfD2, ?_⟩
            rw [hVK1_k q2 hq2Lt, hVK1_dp 2 (by decide), hVK1_dp 1 (by decide)]; exact hdD2
          · refine ⟨show D.B + keep.getD q3 0 < D.m by have := (hKeepLt q3 hq3Lt).1; omega,
              show D.B + (K + 3) < D.m by omega, show D.B + (K + 2) < D.m by omega,
              fD3, dds_mem_central D _ hfD3, ?_⟩
            rw [hVK1_k q3 hq3Lt, hVK1_dp 3 (by decide), hVK1_dp 2 (by decide)]; exact hdD3
        · obtain ⟨r, hrR, rfl⟩ := List.mem_map.mp hS'
          have hr : r < L := List.mem_range.mp hrR
          have hnr : (r + 1) % L < L := Nat.mod_lt _ hLPos
          have hzLt : D.B + (if q0 ≤ r && r < q1 then K + 0 else if q1 ≤ r && r < q2 then K + 1
              else if q2 ≤ r && r < q3 then K + 2 else K + 3) < D.m := by
            by_cases c0 : q0 ≤ r && r < q1
            · rw [ite_eq_left c0]; omega
            · rw [ite_eq_right c0]
              by_cases c1 : q1 ≤ r && r < q2
              · rw [ite_eq_left c1]; omega
              · rw [ite_eq_right c1]
                by_cases c2 : q2 ≤ r && r < q3
                · rw [ite_eq_left c2]; omega
                · rw [ite_eq_right c2]; omega
          refine ⟨show D.B + keep.getD r 0 < D.m by have := (hKeepLt r hr).1; omega,
            show D.B + keep.getD ((r + 1) % L) 0 < D.m by have := (hKeepLt _ hnr).1; omega, hzLt,
            (st (idx r)).fOut, dss_mem_central D _ (st (idx r)).fOut_dss, ?_⟩
          have hd := fOut_dir_of_star D hCShell hNext (idx r); rw [hIdxRot r] at hd
          have hzEq : vK1 ⟨D.B + (if q0 ≤ r && r < q1 then K + 0 else if q1 ≤ r && r < q2 then K + 1
              else if q2 ≤ r && r < q3 then K + 2 else K + 3), hzLt⟩ = (st (idx r)).vR := by
            rw [hVR_at r hr]
            by_cases c0 : q0 ≤ r ∧ r < q1
            · rw [ite_eq_left c0]
              simp only [c0, decide_true, Bool.and_self, ↓reduceIte]; exact hVK1_dp 0 (by decide)
            · rw [ite_eq_right c0]
              by_cases c1 : q1 ≤ r ∧ r < q2
              · rw [ite_eq_left c1]
                simp only [show (decide (q0 ≤ r) && decide (r < q1)) = false by
                      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                    Bool.false_eq_true, ↓reduceIte, c1, decide_true, Bool.and_self]
                exact hVK1_dp 1 (by decide)
              · rw [ite_eq_right c1]
                by_cases c2 : q2 ≤ r ∧ r < q3
                · rw [ite_eq_left c2]
                  simp only [show (decide (q0 ≤ r) && decide (r < q1)) = false by
                        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                      show (decide (q1 ≤ r) && decide (r < q2)) = false by
                        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                      Bool.false_eq_true, ↓reduceIte, c2, decide_true, Bool.and_self]
                  exact hVK1_dp 2 (by decide)
                · rw [ite_eq_right c2]
                  simp only [show (decide (q0 ≤ r) && decide (r < q1)) = false by
                        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                      show (decide (q1 ≤ r) && decide (r < q2)) = false by
                        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                      show (decide (q2 ≤ r) && decide (r < q3)) = false by
                        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega,
                      Bool.false_eq_true, ↓reduceIte]
                  exact hVK1_dp 3 (by decide)
          rw [hVK1_k r hr, hVK1_k ((r + 1) % L) hnr, hzEq]; exact hd
      have hKeepInj (a b : Nat) (ha : a < L) (hb : b < L) (hab : keep.getD a 0 = keep.getD b 0) : a = b := by
        rw [hKeepGet a ha, hKeepGet b hb] at hab; split_ifs at hab <;> omega
      have hNoCyc := noCyc_2ddd_4dds_Kdss hKPos dddL rfl
        (fun t ht => by
          simp only [dddL, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩)
        (by intro h; simp only [dddL, List.getElem_cons_zero, List.getElem_cons_succ] at h
            have hm : K + 1 ∈ ({K + 0, K + 2, K + 3} : Finset Nat) := by rw [← h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
        ddsL rfl
        (fun t ht => by
          simp only [ddsL, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> dsimp only
          · exact ⟨(hKeepLt q0 hq0Lt).1, by omega, by omega⟩
          · exact ⟨(hKeepLt q1 hq1Lt).1, by omega, by omega⟩
          · exact ⟨(hKeepLt q2 hq2Lt).1, by omega, by omega⟩
          · exact ⟨(hKeepLt q3 hq3Lt).1, by omega, by omega⟩)
        (fun i j h => by
          rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
          change iv < 4 at hi; change jv < 4 at hj
          match iv, hi, jv, hj with
          | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
          | 0, _, 1, _ => have := hKeepInj q0 q1 hq0Lt hq1Lt h; omega
          | 0, _, 2, _ => have := hKeepInj q0 q2 hq0Lt hq2Lt h; omega
          | 0, _, 3, _ => have := hKeepInj q0 q3 hq0Lt hq3Lt h; omega
          | 1, _, 0, _ => have := hKeepInj q1 q0 hq1Lt hq0Lt h; omega
          | 1, _, 2, _ => have := hKeepInj q1 q2 hq1Lt hq2Lt h; omega
          | 1, _, 3, _ => have := hKeepInj q1 q3 hq1Lt hq3Lt h; omega
          | 2, _, 0, _ => have := hKeepInj q2 q0 hq2Lt hq0Lt h; omega
          | 2, _, 1, _ => have := hKeepInj q2 q1 hq2Lt hq1Lt h; omega
          | 2, _, 3, _ => have := hKeepInj q2 q3 hq2Lt hq3Lt h; omega
          | 3, _, 0, _ => have := hKeepInj q3 q0 hq3Lt hq0Lt h; omega
          | 3, _, 1, _ => have := hKeepInj q3 q1 hq3Lt hq1Lt h; omega
          | 3, _, 2, _ => have := hKeepInj q3 q2 hq3Lt hq2Lt h; omega)
        dssL
        (fun t ht => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
          have hrL := List.mem_range.mp hr
          dsimp only
          exact ⟨(hKeepLt r hrL).1, (hKeepLt _ (Nat.mod_lt _ hLPos)).1, by split_ifs <;> omega⟩)
        (fun i j h => by
          have hLen : dssL.length = L := by simp only [dssL, List.length_map, List.length_range]
          have hiL : i.val < L := hLen ▸ i.isLt
          have hjL : j.val < L := hLen ▸ j.isLt
          have h1 : (dssL[i.val]'i.isLt).1 = keep.getD i.val 0 := by
            simp only [dssL, List.getElem_map, List.getElem_range]
          have h2 : (dssL[j.val]'j.isLt).1 = keep.getD j.val 0 := by
            simp only [dssL, List.getElem_map, List.getElem_range]
          rw [h1, h2] at h; exact Fin.ext (hKeepInj i.val j.val hiL hjL h))
        sssL (by simp only [sssL, List.length_singleton]; exact Nat.le_refl 1)
        (fun t ht => by
          simp only [sssL, List.mem_singleton] at ht; subst ht; dsimp only
          exact ⟨Nat.mod_lt _ hKPos, heMem.1, Nat.mod_lt _ hKPos⟩)
      have hEqL : allExp = sssL ++ dddL ++ ddsL ++ dssL := rfl
      exact centralCore_of_exp_match D hT ha0 hK sh deepMap allExp cFaces
        (by simp [allExp, d4cSS1F2Template, hPart, hSssEq1, hDssEqK1, hDds4, hDdd2]; omega)
        hExpDir (fun i j h => Fin.ext (congrArg Fin.val (hNoCyc ⟨i.val, hEqL ▸ i.isLt⟩
          ⟨j.val, hEqL ▸ j.isLt⟩ (by simpa [hEqL] using h)))) hMatch.1 hMatch.2
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hQsLen
  | [] | _ :: _ :: _ => simp at hForm

/-! ## Section 4: Verified Core-Form & Chord-Twin Tables (`native_decide`) -/

/-- **Table A (`PhysPart00`, `7/7`, `206/206` triangulations)**:
- `j ∈ {0, 1, 2}` (`46` tris): `checkD4CSS0F2CentralForm = true`.
- `j ∈ {3, 4, 5, 6}` (`160` tris): `checkD3F1CentralForm = true`. -/
def checkPhysPart00All7CoreForm : Bool :=
  (List.range 7).all fun j =>
    match physPart00Owners[j]?, PhysPart00.payloads[j]?.bind decodePhysLeafBundleFromPayload with
    | some (_, _, expB, expK), some cert =>
      cert.words.toList.all fun tri =>
        let fs := triFacesOfPhys tri
        let hS := hShellOfFaces expB expK fs
        let cfs := centralFacesOfTri expB fs
        if j < 3 then checkD4CSS0F2CentralForm expK hS cfs
        else checkD3F1CentralForm expK hS cfs
    | _, _ => false

theorem physPart00_all7_coreForm_ok : checkPhysPart00All7CoreForm = true := by
  native_decide

/-- **Table B (`cand11`, `21/21` `FAM_07` leaves incl. `cSS = 1`)**:
every `candidateLeaf k` (`k: Fin 21`) matches `d4f2Template` (`cSS = 0`, `16/21`) or
`d4cSS1F2Template` (`cSS = 1`, `5/21`) AND passes `checkFacesEdgesInCandidateLeafIso`
at `candShift = 0, idMap`. -/
def candLeafCentralFaces (lf : CandidateLeaf) : Array TriFace :=
  let es := lf.edges.toList
  let hasE (u v : Nat) := es.any fun (a, b) => (a == u && b == v) || (a == v && b == u)
  let cVerts := (List.range 14).map (· + 16)
  (cVerts.flatMap fun a =>
    cVerts.flatMap fun b =>
      cVerts.filterMap fun c =>
        if a < b && b < c && hasE a b && hasE b c && hasE a c then
          some (a - 16, b - 16, c - 16)
        else none).toArray

def candLeafHShell (lf : CandidateLeaf) : List Nat :=
  let es := lf.edges.toList
  (List.range 10).map fun i =>
    let v := 16 + i
    (es.flatMap fun (a, b) => if a == v then [b] else if b == v then [a] else []).filter (· ≥ 16) |>.length

def checkCand11All21CoreForm : Bool :=
  let id30 := (List.range 30).toArray
  (List.finRange 21).all fun k =>
    let lf := candidateLeaf k
    let hS := candLeafHShell lf
    let w := (candLeafWord lf).map (· - 1)
    if lf.cSS == 0 then
      let ps := (List.range 10).filter fun i => hS.getD i 0 == 4
      match ps with
      | [p0, p1, p2, p3] =>
        let cfs := (d4f2Template 10 p0 p1 p2 p3).toArray
        checkD4CSS0F2CentralForm 10 hS cfs &&
        checkFacesEdgesInCandidateLeafIso k (k1FullFaces 16 10 cfs w) 0 id30 id30
      | _ => false
    else
      let twos := (List.range 10).filter fun i => hS.getD i 0 == 2
      match twos with
      | [e] =>
        let keep := (List.range 10).filter (· != e)
        let hS' := keep.map fun i =>
          if i == (e + 9) % 10 || i == (e + 1) % 10 then hS.getD i 0 - 1 else hS.getD i 0
        let qs := (List.range 9).filter fun r => hS'.getD r 0 == 4
        match qs with
        | [q0, q1, q2, q3] =>
          let cfs := (d4cSS1F2Template 10 e q0 q1 q2 q3).toArray
          checkD4CSS1F2CentralForm 10 hS cfs &&
          checkFacesEdgesInCandidateLeafIso k (k1FullFaces 16 10 cfs w) 0 id30 id30
        | _ => false
      | _ => false

theorem cand11_all21_coreForm_and_edges_ok : checkCand11All21CoreForm = true := by
  native_decide

/-- **Table C (`candB17`, `md[70]`, `369/369` pairs)**:
all `7` `physLeaf[5,6,7,8,9,12,13]` AND `H[14]` (`B = 17`) AND `H[17]` (`B = 17`)
satisfy `checkD4CSS0F2CentralForm 9 hS cfs = true`. -/
def checkCandB17All369CoreForm : Bool :=
  let physOk := candB17PhysLeafIdxsFixed.all fun j =>
    match PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload with
    | none => false
    | some cert => cert.words.toList.all fun tri =>
        let fs := triFacesOfPhys tri
        checkD4CSS0F2CentralForm 9 (hShellOfFaces 17 9 fs) (centralFacesOfTri 17 fs)
  let hOk := ([14, 17] : List Nat).all fun i =>
    match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
    | none => false
    | some arr => arr.toList.all fun c =>
        (c.B != 17) ||
        ((c.k1Faces == c.faces) &&
         checkD4CSS0F2CentralForm 9 (hShellOfFaces 17 9 c.k1Faces.toList) (centralFacesOfTri 17 c.k1Faces.toList) &&
         checkK1FaceIsoId 17 9 c.word.toList c.k1Faces)
  physOk && hOk

theorem candB17_all369_coreForm_ok : checkCandB17All369CoreForm = true := by
  native_decide

/-- **Table D (`k5Nine`, `H[0..17]` + `S[0..2]`, `335/335` pairs)**:
every single certificate in `globalOracleAllHermitianPayloads` (`18`) and
`GlobalOracle.schurPayloads` (`3`) satisfies:
- `d = 3, f = 0`: `checkD3F0CentralForm`,
- `d = 3, f = 1`: `checkD3F1CentralForm`,
- `d = 4, f = 2`: `checkD4CSS0F2CentralForm`,
AND `checkK1FaceIsoId` (exact identity-permutation cyclic-face isomorphism!). -/
def checkK5NineAll335CoreForm : Bool :=
  let checkEntry (B K : Nat) (w : List Nat) (fs : Array TriFace) : Bool :=
    let hS := hShellOfFaces B K fs.toList
    let cfs := centralFacesOfTri B fs.toList
    let d := 30 - B - K
    let dddCnt := (cfs.toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
    let coreOk :=
      if d == 3 && dddCnt == 0 then checkD3F0CentralForm K hS cfs
      else if d == 3 && dddCnt == 1 then checkD3F1CentralForm K hS cfs
      else if d == 4 && dddCnt == 2 then checkD4CSS0F2CentralForm K hS cfs
      else false
    coreOk && checkK1FaceIsoId B K w fs
  let hOk := (List.range globalOracleAllHermitianPayloads.size).all fun i =>
    match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
    | none => false
    | some arr => arr.toList.all fun c => (c.k1Faces == c.faces) && checkEntry c.B c.K c.word.toList c.k1Faces
  let sOk := (List.range GlobalOracle.schurPayloads.size).all fun i =>
    match GlobalOracle.schurPayloads[i]?.bind decodeSchurPayload with
    | none => false
    | some arr => arr.toList.all fun c => checkEntry c.B c.K (wordOfFaces c.B c.K c.faces) c.faces
  hOk && sOk

theorem k5Nine_all335_coreForm_ok : checkK5NineAll335CoreForm = true := by
  native_decide

/-- **Table E (`d = 4` chord-flip twin pairing)**:
documents the exact `d = 4, cSS = 0, f = 2` twin pairing under shifting `p1 → 0`
(`311↔313`, `314↔318`, `303↔316`, `304↔315`, `305↔319`, `312↔mirror(312)`, `183↔184`, `178↔185`). -/
def checkD4ChordTwinPairs : Bool :=
  let canon02 (K : Nat) (hS : List Nat) (chord : Nat) : List Nat :=
    match (List.range K).filter (fun i => hS.getD i 0 == 4) with
    | [p0, p1, p2, p3] =>
      let lens := [p1 - p0, p2 - p1, p3 - p2, p0 + K - p3]
      let base := if chord == 0 then lens else lens.rotateLeft 1
      let cands := [base, base.rotateLeft 2, base.reverse.rotateLeft 1, base.reverse.rotateLeft 3]
      cands.foldl (fun a b => if b.toString < a.toString then b else a) base
    | _ => []
  let pairs : List (Nat × List Nat × List Nat) :=
    [(10, [4,3,4,3,4,3,4,3,3,3], [4,3,4,3,4,3,3,3,4,3]), -- 311 ↔ 313
     (10, [4,3,4,3,3,4,3,4,3,3], [4,3,3,4,3,4,3,3,4,3]), -- 314 ↔ 318
     (10, [4,3,4,3,4,3,3,4,3,3], [4,3,4,3,4,3,3,4,3,3]), -- 312 ↔ mirror(312)
     (10, [4,4,3,3,4,3,4,3,3,3], [4,3,3,4,4,3,3,3,4,3]), -- 303 ↔ 316
     (10, [4,4,3,3,4,3,3,4,3,3], [4,3,3,4,4,3,3,4,3,3]), -- 304 ↔ 315
     (10, [4,4,3,3,3,4,4,3,3,3], [4,3,3,3,4,4,3,3,3,4]), -- 305 ↔ 319
     (9,  [4,3,4,3,4,3,4,3,3],   [4,3,4,3,4,3,3,4,3])]   -- 183 ↔ 184
  pairs.all fun (K, hA, hB) =>
    (canon02 K hA 1 == canon02 K hB 0) && (canon02 K hB 1 == canon02 K hA 0)

theorem d4_chord_twin_pairs_ok : checkD4ChordTwinPairs = true := by
  native_decide

/-! ## Section 5: Top-Level Unconditional Exclusions for All 4 Families -/

/-- Helper: extract `(mir, sh)` with `mir = false` for `checkPairedDihMatch hS w hS' w' = true`
(Wait: `dihWords` includes mirrors; for `mir = true`, `optReflectCover true D` reverses both
`hShell` and `word`, so we expose `hDihAlign` directly from the caller's paired-dihedral match). -/
def PairedDihAligned (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (_hK : shellCount D = K) (hS' w' : List Nat) : Prop :=
  ∃ (mir : Bool) (sh : Nat) (hK' : shellCount (optReflectCover mir D) = K),
    (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList = hS' ∧
    canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false = w'

/-- **Family 1 (`hPhys7`, all `7/7` `PhysPart00` leaves / `206/206` triangulations)**:
- For `j ∈ {3, 4, 5, 6}` (`d = 3, f = 1`, `160/206`): **ZERO** chord premise.
- For `j ∈ {0, 1, 2}` (`d = 4, cSS = 0, f = 2`, `46/206`): uses `hChord02` (the cover
  realizes `tri.sid`'s chord `(0, 2)`, NOT its chord-flipped twin `313 / mirror(312) / 318`). -/
theorem physPart00_all7_excluded_unconditional
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hPure : ∀ mir : Bool, pureShellSites (optReflectCover mir D) = ∅)
    {ptIdx lid : Nat} (hPtLt : ptIdx < 64)
    (hOwn : (ptIdx, lid) ∈ physPart00OwnerPairs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    {skMeta : SkelMeta} {word : List Nat}
    (hwin : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation b.dom skMeta skMeta.sid word ob = true)
    (hSkMem : skMeta ∈ b.skels.toList)
    (hAlign : ∀ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert) (tri : PhysWordTri),
      decodePhysLeafBundleFromPayload
        (PhysPart00.payloads[j]'(by rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; omega)) = some cert →
      tri ∈ cert.words.toList → tri.sid = skMeta.sid → tri.word = word →
      ∃ (mir : Bool) (sh : Nat) (hK : shellCount (optReflectCover mir D) = b.dom.K),
        (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false).toList =
          hShellOfFaces b.dom.B b.dom.K (triFacesOfPhys tri) ∧
        canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false = tri.word ∧
        (deepCount D = 4 →
          ∀ p0 p1 p2 p3,
            (List.range b.dom.K).filter (fun i =>
              (hShellOfFaces b.dom.B b.dom.K (triFacesOfPhys tri)).getD i 0 == 4) = [p0, p1, p2, p3] →
            D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
              ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p0 (p0 + 1) p2 (p2 + 1)) ∧
        (deepCount D = 3 → (dddFaces (optReflectCover mir D)).card = 1)) :
    False := by
  obtain ⟨j, hj7, cert, tri, hCert, hN, hCB, hTriMem, hSid, hWord, hInc⟩ :=
    physPart00_all7_find_tri hPtLt hOwn hPtDec hVal hobMem hkind hwin hSkMem
  obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
  have hwiSz : wi < cert.words.size := by simpa using hwiLt
  have hTriGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwiSz, Option.getD_some]
    exact (Array.getElem_toList hwiSz).symm.trans hwiEq
  obtain ⟨mir, sh, hK, hHSEq, hWordEq, hChord, hDDD1⟩ := hAlign j hj7 cert tri hCert hTriMem hSid hWord
  have hCF := physPart00_all7_coreForm_ok
  unfold checkPhysPart00All7CoreForm at hCF
  have hAt := List.all_eq_true.mp hCF j (List.mem_range.mpr hj7)
  have hSzP : j < PhysPart00.payloads.size := by
    rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
  rw [Array.getElem?_eq_getElem hSzP, Option.bind_some, hCert] at hAt
  cases hOw : physPart00Owners[j]? with
  | none => rw [hOw] at hAt; cases hAt
  | some tuple =>
    rcases tuple with ⟨pi', lid', expB, expK⟩
    rw [hOw] at hAt; dsimp only at hAt
    have hRow := List.all_eq_true.mp hAt tri hTriMem
    have hTab := physPart00_all7_paired_k1_ok
    unfold checkPhysPart00All7PairedK1 at hTab
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hTab
    have hPAt := hTab.2 j hj7
    rw [Array.getElem?_eq_getElem hSzP, Option.bind_some, hCert, hOw] at hPAt; dsimp only at hPAt
    have hPairs : expB = b.dom.B ∧ expK = b.dom.K ∧
        checkPhysTriMatchesK1Faces tri (k1FullFaces expB expK (centralFacesOfTri expB (triFacesOfPhys tri)) tri.word) = true :=
      match hPO : PartitionTree.ptreePayloads[pi']?.bind decodePartitionTreeBundleFromPayload with
      | none => False.elim (by rw [hPO] at hPAt; simp at hPAt)
      | some b' => by
        rw [hPO] at hPAt; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPAt
        have hTR := hPAt.2 tri hTriMem
        cases hSkF : findSkelBySid b'.skels tri.sid with
        | none => rw [hSkF] at hTR; cases hTR
        | some sk' =>
          rw [hSkF] at hTR; simp only [Bool.and_eq_true, beq_iff_eq] at hTR
          have hWLen := (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation_props hwin).2.1
          have hSumLen : (wordOfFaces expB expK (triFacesOfPhys tri).toArray).length = expK := by
            simp [wordOfFaces]
          exact ⟨hPAt.1.2.symm.trans hCB, by rw [← hSumLen, hTR.1.1.2, hWord, hWLen], hTR.2⟩
    obtain ⟨hExpB, hExpK, hK1Row⟩ := hPairs
    rw [hExpB, hExpK] at hRow hK1Row
    have hSD := site_decomposition (optReflectCover mir D)
    rw [optReflectCover_m, hM, optReflectCover_B, hB, hK] at hSD
    have hCoreR : CentralCoreRealized (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh
        (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) := by
      by_cases hj3 : j < 3
      · rw [ite_eq_left hj3] at hRow
        have hD4 : deepCount (optReflectCover mir D) = 4 := by
          have hB16 : b.dom.B = 16 ∧ b.dom.K = 10 := by
            have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases this with rfl | rfl | rfl <;>
              (simp only [physPart00Owners, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq, Prod.mk.injEq] at hOw; omega)
          omega
        exact d4_cSS0_f2_centralCore_realized_of_hShell
          (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_m mir D).trans hM) (hPure mir)
          (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK sh
          (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) (by rwa [hHSEq])
          (fun p0 p1 p2 p3 hp => hChord ((optReflectCover_deepCount mir D).symm.trans hD4)
            p0 p1 p2 p3 (by rwa [← hHSEq]))
      · rw [ite_eq_right hj3] at hRow
        have hD3 : deepCount (optReflectCover mir D) = 3 := by
          have hBK : (b.dom.B = 17 ∧ b.dom.K = 10) ∨ (b.dom.B = 18 ∧ b.dom.K = 9) := by
            have : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl <;>
              (simp only [physPart00Owners, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq, Prod.mk.injEq] at hOw; omega)
          omega
        exact d3_f1_centralCore_realized_of_hShell
          (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_m mir D).trans hM) (hPure mir)
          (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD3
          (hDDD1 ((optReflectCover_deepCount mir D).symm.trans hD3)) hK sh
          (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) (by rwa [hHSEq])
    exact physLeaf_onlineSum_excluded_of_rotatedPatch hK2
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
      hK sh (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) hCoreR
      (PhysPart00.payloads[j]'hSzP) hCert
      (by rw [optReflectCover_m, hM]; exact hN)
      (by rw [optReflectCover_B, hB]; exact hCB)
      (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.physLeafTolDefault7 j).1
      (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.physLeafTolDefault7 j).2
      (DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_default7_all j hj7)
      wi hwiSz (hTriGet.symm ▸ hInc)
      (hTriGet.symm ▸ (by unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hK1Row))

/-- **Family 2 (`hCand11Find21`, all `11/11` `B = 16` bundles / `21/21` `FAM_07` leaves,
both `cSS = 0` (`16/21`) and `cSS = 1` (`5/21`))**: closes `False` directly from `D` +
paired `(hShell, word)` alignment to `candidateLeaf k` + `hChord02`. -/
theorem cand11_all21_excluded_unconditional
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hM : D.m = 30) (hB : D.B = 16)
    (k : Fin 21) (mir : Bool) (sh : Nat)
    (hK : shellCount (optReflectCover mir D) = 10)
    (hHSEq : (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false).toList =
      candLeafHShell (candidateLeaf k))
    (hWordEq : canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false =
      (candLeafWord (candidateLeaf k)).map (· - 1))
    (hC0 : (candidateLeaf k).cSS = 0 →
      pureShellSites (optReflectCover mir D) = ∅ ∧
      ∀ p0 p1 p2 p3,
        (List.range 10).filter (fun i =>
          (candLeafHShell (candidateLeaf k)).getD i 0 == 4) = [p0, p1, p2, p3] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p0 (p0 + 1) p2 (p2 + 1))
    (hC1 : (candidateLeaf k).cSS = 1 →
      singlePocketCount D = 1 ∧ doublePocketCount D = 0 ∧
      ∀ e q0 q1 q2 q3,
        let hS := candLeafHShell (candidateLeaf k)
        let keep := (List.range 10).filter (· != e)
        let hS' := keep.map fun i =>
          if i == (e + 9) % 10 || i == (e + 1) % 10 then hS.getD i 0 - 1 else hS.getD i 0
        (List.range 10).filter (fun i => hS.getD i 0 == 2) = [e] →
        (List.range 9).filter (fun r => hS'.getD r 0 == 4) = [q0, q1, q2, q3] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh
          (keep.getD q0 0) (keep.getD ((q0 + 1) % 9) 0)
          (keep.getD q2 0) (keep.getD ((q2 + 1) % 9) 0)) :
    False := by
  have hD4 : deepCount (optReflectCover mir D) = 4 := by
    have hSD := site_decomposition (optReflectCover mir D)
    rw [optReflectCover_m, hM, optReflectCover_B, hB, hK] at hSD; omega
  have hTab := List.all_eq_true.mp cand11_all21_coreForm_and_edges_ok k (List.mem_finRange k)
  set lf := candidateLeaf k; set hS := candLeafHShell lf; set w := (candLeafWord lf).map (· - 1)
  let id30 := (List.range 30).toArray
  by_cases hc : lf.cSS = 0
  · simp only [hc, beq_self_eq_true, ↓reduceIte] at hTab
    generalize hps : (List.range 10).filter (fun i => hS.getD i 0 == 4) = ps at hTab
    match ps with
    | [p0, p1, p2, p3] =>
      simp only [Bool.and_eq_true] at hTab
      obtain ⟨hPure, hCh⟩ := hC0 hc
      have hCore := d4_cSS0_f2_centralCore_realized_of_hShell
        (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_m mir D).trans hM) hPure
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK sh
        (d4f2Template 10 p0 p1 p2 p3).toArray
        (by rw [hHSEq]; exact hTab.1)
        (fun a b c d h => by rw [hHSEq] at h; exact hCh a b c d h)
      exact cand11_all21_excluded_of_core_iso D hT ha0 he1 hq0 hM hB mir sh hK
        (d4f2Template 10 p0 p1 p2 p3).toArray hCore k 0 id30 id30
        (by unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hTab.2)
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hTab
  · have hc1 : lf.cSS = 1 := by
      have hB : lf.cSS = 0 ∨ lf.cSS = 1 := by
        have : k ∈ List.finRange 21 := List.mem_finRange k
        fin_cases k <;> decide
      exact hB.resolve_left hc
    simp only [hc1, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hTab
    generalize htwos : (List.range 10).filter (fun i => hS.getD i 0 == 2) = twos at hTab
    match twos with
    | [e] =>
      dsimp only at hTab
      generalize hqs : (List.range 9).filter (fun r =>
        (((List.range 10).filter (· != e)).map fun i =>
          if i == (e + 9) % 10 || i == (e + 1) % 10 then hS.getD i 0 - 1 else hS.getD i 0).getD r 0 == 4) = qs at hTab
      match qs with
      | [q0, q1, q2, q3] =>
        simp only [Bool.and_eq_true] at hTab
        obtain ⟨hSP1, hDP0, hCh⟩ := hC1 hc1
        have hCore := d4_cSS1_f2_centralCore_realized_of_hShell
          (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_m mir D).trans hM)
          (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4
          ((optReflectCover_singlePocketCount mir D).trans hSP1)
          ((optReflectCover_doublePocketCount mir D).trans hDP0)
          hK sh (d4cSS1F2Template 10 e q0 q1 q2 q3).toArray
          (by rw [hHSEq]; exact hTab.1)
          (fun a b c d f' ht hq => by rw [hHSEq] at ht hq; exact hCh a b c d f' ht hq)
        exact cand11_all21_excluded_of_core_iso D hT ha0 he1 hq0 hM hB mir sh hK
          (d4cSS1F2Template 10 e q0 q1 q2 q3).toArray hCore k 0 id30 id30
          (by unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hTab.2)
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hTab
    | [] | _ :: _ :: _ => simp at hTab

/-- **Family 3 (`hCandB17Exit`, `369/369` `md[70]`)**:
routes every `(ptIdx ∈ [42,43,46], sid, hShell, word)` pair to `physLeaf[5,6,7,8,9,12,13]`,
`H[14]`, or `H[17]`, reconstructs `CentralCoreRealized` via `d4_cSS0_f2_centralCore_realized_of_hShell`,
and closes `False` unconditionally modulo only `hChord02`. -/
theorem candB17_all369_excluded_unconditional
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hM : D.m = 30) (hB : D.B = 17)
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hCandB17 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    {sid : Nat} (hSidMem : sid ∈ ob.sids)
    {sk : SkelMeta} (hSkFind : findSkelBySid b.skels sid = some sk)
    {w : List Nat} (hw : w ∈ obPosWords ob)
    (hAlign : ∀ (ohS ow : List Nat), checkPairedDihMatch sk.hShell.toList w ohS ow = true →
      ∃ (mir : Bool) (sh : Nat) (hK : shellCount (optReflectCover mir D) = 9),
        pureShellSites (optReflectCover mir D) = ∅ ∧
        (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false).toList = ohS ∧
        canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false = ow ∧
        (∀ p0 p1 p2 p3,
          (List.range 9).filter (fun i => ohS.getD i 0 == 4) = [p0, p1, p2, p3] →
          D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p0 (p0 + 1) p2 (p2 + 1))) :
    False := by
  have hCoreTab := candB17_all369_coreForm_ok
  unfold checkCandB17All369CoreForm at hCoreTab
  simp only [Bool.and_eq_true] at hCoreTab
  rcases candB17_all369_find_paired hPtLt hCandB17 hPtDec hVal hobMem hkind hSidMem hSkFind hw with
    ⟨j, hj, cert, wi, hwi, hjMem, hDec, hN, hCB, _, hInc, _, hDih, _, hK1M⟩ |
    ⟨i, hi, certs, cert, hi1417, hDec, hMem, hN, hCB, hCK, hU, _, hDih, _⟩
  · obtain ⟨mir, sh, hK, hPure, hHSEq, hWordEq, hCh⟩ := hAlign _ _ hDih
    set tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    have hD4 : deepCount (optReflectCover mir D) = 4 := by
      have hSD := site_decomposition (optReflectCover mir D)
      rw [optReflectCover_m, hM, optReflectCover_B, hB, hK] at hSD; omega
    have hForm : checkD4CSS0F2CentralForm 9 (hShellOfFaces 17 9 (triFacesOfPhys tri))
        (centralFacesOfTri 17 (triFacesOfPhys tri)) = true := by
      have hJ := List.all_eq_true.mp hCoreTab.1 j hjMem
      rw [Array.getElem?_eq_getElem hj, Option.bind_some, hDec] at hJ
      exact List.all_eq_true.mp hJ tri (by
        have : tri = cert.words[wi]'hwi := by simp [tri, Array.getD_eq_getD_getElem?, hwi]
        rw [this]; exact Array.getElem_mem_toList hwi)
    have hCore := d4_cSS0_f2_centralCore_realized_of_hShell
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      ((optReflectCover_m mir D).trans hM) hPure
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK sh
      (centralFacesOfTri 17 (triFacesOfPhys tri)) (by rwa [hHSEq])
      (fun a b c d hp => hCh a b c d (by rwa [← hHSEq]))
    exact candB17_excluded_of_physLeaf5_13_or_H14_H17 hK2
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK sh
      (centralFacesOfTri 17 (triFacesOfPhys tri)) hCore
      (Or.inl ⟨j, hj, cert, wi, hwi, hjMem, hDec,
        by rw [optReflectCover_m, hM]; exact hN,
        by rw [optReflectCover_B, hB]; exact hCB, hInc,
        by unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hK1M⟩)
  · obtain ⟨mir, sh, hK, hPure, hHSEq, hWordEq, hCh⟩ := hAlign _ _ hDih
    have hD4 : deepCount (optReflectCover mir D) = 4 := by
      have hSD := site_decomposition (optReflectCover mir D)
      rw [optReflectCover_m, hM, optReflectCover_B, hB, hK] at hSD; omega
    have hHRow : cert.k1Faces = cert.faces ∧
        checkD4CSS0F2CentralForm 9 (hShellOfFaces 17 9 cert.k1Faces.toList)
          (centralFacesOfTri 17 cert.k1Faces.toList) = true ∧
        checkK1FaceIsoId 17 9 cert.word.toList cert.k1Faces = true := by
      have hI := List.all_eq_true.mp hCoreTab.2 i (by rcases hi1417 with rfl | rfl <;> simp)
      rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hI
      have hC := List.all_eq_true.mp hI cert hMem
      simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hCB, bne_self_eq_false,
        Bool.false_eq_true, false_or, and_assoc] using hC
    have hCore := d4_cSS0_f2_centralCore_realized_of_hShell
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      ((optReflectCover_m mir D).trans hM) hPure
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK sh
      (centralFacesOfTri 17 cert.k1Faces.toList) (by rw [hHSEq]; exact hHRow.2.1)
      (fun a b c d hp => hCh a b c d (by rwa [← hHSEq]))
    let id30 := (List.range 30).toArray
    exact k5_hermitian_iso_excluded_of_rotatedPatch
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK sh
      (centralFacesOfTri 17 cert.k1Faces.toList) hCore i hi certs hDec cert hMem
      (by rw [optReflectCover_m, hM]; exact hN)
      (by rw [optReflectCover_B, hB]; exact hCB) hU 0 false id30 id30
      (by rw [hN, hCB, ← hHRow.1]; unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hHRow.2.2)

/-- **Family 4 (`hK5NineMatch`, all `9/9` K5 bundles / `335/335` pairs)**:
- `d = 3, f = 0` (`pt ∈ {27, 28, 34, 35}`): **ZERO** chord premise.
- `d = 3, f = 1` (`pt ∈ {31, 37, 38}`): **ZERO** chord premise.
- `d = 4, cSS = 0, f = 2` (`pt ∈ {6, 8}`): uses `hChord02`. -/
theorem k5Nine_all335_excluded_unconditional
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hM : D.m = 30)
    {B K : Nat} (hB : D.B = B)
    (hO :
      (∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
          (certs : Array HermitianCert) (cert : HermitianCert),
        decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
        cert ∈ certs.toList ∧ cert.B = B ∧ cert.K = K ∧
        ∃ (mir : Bool) (sh : Nat) (hK : shellCount (optReflectCover mir D) = K),
          pureShellSites (optReflectCover mir D) = ∅ ∧
          (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false).toList =
            hShellOfFaces B K cert.k1Faces.toList ∧
          canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false = cert.word.toList ∧
          (deepCount D = 3 → (dddFaces (optReflectCover mir D)).card =
            ((centralFacesOfTri B cert.k1Faces.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length) ∧
          (deepCount D = 4 → ∀ p0 p1 p2 p3,
            (List.range K).filter (fun r => (hShellOfFaces B K cert.k1Faces.toList).getD r 0 == 4) = [p0, p1, p2, p3] →
            D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
              ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p0 (p0 + 1) p2 (p2 + 1))) ∨
      (∃ (i : Nat) (hi : i < GlobalOracle.schurPayloads.size)
          (certs : Array SchurRLTCert) (cert : SchurRLTCert),
        decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) = some certs ∧
        cert ∈ certs.toList ∧ cert.B = B ∧ cert.K = K ∧
        ∃ (mir : Bool) (sh : Nat) (hK : shellCount (optReflectCover mir D) = K),
          pureShellSites (optReflectCover mir D) = ∅ ∧
          (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false).toList =
            hShellOfFaces B K cert.faces.toList ∧
          canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false = wordOfFaces B K cert.faces ∧
          (deepCount D = 3 → (dddFaces (optReflectCover mir D)).card =
            ((centralFacesOfTri B cert.faces.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length) ∧
          (deepCount D = 4 → ∀ p0 p1 p2 p3,
            (List.range K).filter (fun r => (hShellOfFaces B K cert.faces.toList).getD r 0 == 4) = [p0, p1, p2, p3] →
            D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
              ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p0 (p0 + 1) p2 (p2 + 1)))) :
    False := by
  have hMeta := Bool.and_eq_true _ _ |>.mp k5Nine_all335_paired_k1_ok
  have hMeta1 := Bool.and_eq_true _ _ |>.mp hMeta.1
  have hCF := Bool.and_eq_true _ _ |>.mp k5Nine_all335_coreForm_ok
  let id30 := (List.range 30).toArray
  have hBuildCore (mir : Bool) (sh : Nat) (hK : shellCount (optReflectCover mir D) = K)
      (hPure : pureShellSites (optReflectCover mir D) = ∅) (fs : Array TriFace)
      (hHSEq : (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false).toList =
        hShellOfFaces B K fs.toList)
      (hDDD : deepCount D = 3 → (dddFaces (optReflectCover mir D)).card =
        ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length)
      (hCh : deepCount D = 4 → ∀ p0 p1 p2 p3,
        (List.range K).filter (fun r => (hShellOfFaces B K fs.toList).getD r 0 == 4) = [p0, p1, p2, p3] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p0 (p0 + 1) p2 (p2 + 1))
      (hCoreOk :
        (let d := 30 - B - K
         let dddCnt := ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
         if d == 3 && dddCnt == 0 then checkD3F0CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
         else if d == 3 && dddCnt == 1 then checkD3F1CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
         else if d == 4 && dddCnt == 2 then checkD4CSS0F2CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
         else false) = true) :
      CentralCoreRealized (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh (centralFacesOfTri B fs.toList) := by
    have hD : deepCount (optReflectCover mir D) = 30 - B - K := by
      have hSD := site_decomposition (optReflectCover mir D)
      rw [optReflectCover_m, hM, optReflectCover_B, hB, hK] at hSD; omega
    set dddCnt := ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
    by_cases c1 : 30 - B - K = 3 ∧ dddCnt = 0
    · simp only [c1.1, c1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hCoreOk
      exact d3_f0_centralCore_realized_of_hShell
        (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_m mir D).trans hM) hPure
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) (by omega) hK sh
        (centralFacesOfTri B fs.toList) (by rwa [hHSEq])
    · by_cases c2 : 30 - B - K = 3 ∧ dddCnt = 1
      · simp only [c2.1, c2.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hCoreOk
        have hD3 : deepCount D = 3 := by rw [← optReflectCover_deepCount mir D]; omega
        exact d3_f1_centralCore_realized_of_hShell
          (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_m mir D).trans hM) hPure
          (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) (by omega)
          ((hDDD hD3).trans c2.2) hK sh
          (centralFacesOfTri B fs.toList) (by rwa [hHSEq])
      · by_cases c3 : 30 - B - K = 4 ∧ dddCnt = 2
        · simp only [c3.1, c3.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hCoreOk
          have hD4 : deepCount D = 4 := by rw [← optReflectCover_deepCount mir D]; omega
          exact d4_cSS0_f2_centralCore_realized_of_hShell
            (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
            ((optReflectCover_m mir D).trans hM) hPure
            (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) (by omega) hK sh
            (centralFacesOfTri B fs.toList) (by rwa [hHSEq])
            (fun a b c d hp => hCh hD4 a b c d (by rwa [← hHSEq]))
        · simp only [show ((30 - B - K == 3) && (dddCnt == 0)) = false by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact not_and_or.mp c1,
            show ((30 - B - K == 3) && (dddCnt == 1)) = false by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact not_and_or.mp c2,
            show ((30 - B - K == 4) && (dddCnt == 2)) = false by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact not_and_or.mp c3,
            Bool.false_eq_true, ↓reduceIte] at hCoreOk
  rcases hO with ⟨i, hi, certs, cert, hDec, hMem, hCB, hCK, mir, sh, hK, hPure, hHSEq, hWordEq, hDDD, hCh⟩ |
      ⟨i, hi, certs, cert, hDec, hMem, hCB, hCK, mir, sh, hK, hPure, hHSEq, hWordEq, hDDD, hCh⟩
  · have hRow := List.all_eq_true.mp hCF.1 i (List.mem_range.mpr hi)
    rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRow
    have hCR0 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hRow cert hMem)
    have hKF : cert.k1Faces = cert.faces := beq_iff_eq.mp hCR0.1
    have hCR := Bool.and_eq_true _ _ |>.mp hCR0.2
    rw [hCB, hCK] at hCR
    have hCore := hBuildCore mir sh hK hPure cert.k1Faces hHSEq hDDD hCh hCR.1
    have hNU : cert.n = 30 ∧ upperRadiusQ ≤ cert.U := by
      have hM0 := List.all_eq_true.mp hMeta1.1
      have hMemE : (cert.n, cert.B, cert.K, decide (upperRadiusQ ≤ cert.U), cert.k1Faces == cert.faces,
          isK1FullForm cert.B cert.K cert.word.toList cert.k1Faces.toList,
          hShellOfFaces cert.B cert.K cert.k1Faces.toList,
          sortedDeepDegsOfFaces 30 cert.B cert.K cert.k1Faces.toList, cert.word.toList) ∈
          ((List.range globalOracleAllHermitianPayloads.size).flatMap (fun i' =>
            match globalOracleAllHermitianPayloads[i']?.bind decodeHermitianPayload with
            | none => []
            | some arr => arr.toList.map fun c =>
                (c.n, c.B, c.K, decide (upperRadiusQ ≤ c.U), c.k1Faces == c.faces,
                 isK1FullForm c.B c.K c.word.toList c.k1Faces.toList,
                 hShellOfFaces c.B c.K c.k1Faces.toList,
                 sortedDeepDegsOfFaces 30 c.B c.K c.k1Faces.toList, c.word.toList)) ++
           (List.range GlobalOracle.schurPayloads.size).flatMap (fun i' =>
            match GlobalOracle.schurPayloads[i']?.bind decodeSchurPayload with
            | none => []
            | some arr => arr.toList.map fun c =>
                let w := wordOfFaces c.B c.K c.faces
                (c.n, c.B, c.K, decide (upperRadiusQ ≤ c.U), true,
                 isK1FullForm c.B c.K w c.faces.toList,
                 hShellOfFaces c.B c.K c.faces.toList,
                 sortedDeepDegsOfFaces 30 c.B c.K c.faces.toList, w))) :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by
          rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec]
          exact List.mem_map.mpr ⟨cert, hMem, rfl⟩⟩)
      have hOk := hM0 _ hMemE
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
      exact ⟨hOk.1.1.1, hOk.1.1.2⟩
    exact k5_hermitian_iso_excluded_of_rotatedPatch
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK sh
      (centralFacesOfTri B cert.k1Faces.toList) hCore i hi certs hDec cert hMem
      (by rw [optReflectCover_m, hM]; exact hNU.1)
      (by rw [optReflectCover_B, hB]; exact hCB) hNU.2 0 false id30 id30
      (by rw [hNU.1, hCB, ← hKF]; unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hCR.2)
  · have hRow := List.all_eq_true.mp hCF.2 i (List.mem_range.mpr hi)
    rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRow
    have hCR := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hRow cert hMem)
    rw [hCB, hCK] at hCR
    have hCore := hBuildCore mir sh hK hPure cert.faces hHSEq hDDD hCh hCR.1
    have hNU : cert.n = 30 ∧ upperRadiusQ ≤ cert.U := by
      have hM0 := List.all_eq_true.mp hMeta1.1
      have hMemE : (cert.n, cert.B, cert.K, decide (upperRadiusQ ≤ cert.U), true,
          isK1FullForm cert.B cert.K (wordOfFaces cert.B cert.K cert.faces) cert.faces.toList,
          hShellOfFaces cert.B cert.K cert.faces.toList,
          sortedDeepDegsOfFaces 30 cert.B cert.K cert.faces.toList,
          wordOfFaces cert.B cert.K cert.faces) ∈
          ((List.range globalOracleAllHermitianPayloads.size).flatMap (fun i' =>
            match globalOracleAllHermitianPayloads[i']?.bind decodeHermitianPayload with
            | none => []
            | some arr => arr.toList.map fun c =>
                (c.n, c.B, c.K, decide (upperRadiusQ ≤ c.U), c.k1Faces == c.faces,
                 isK1FullForm c.B c.K c.word.toList c.k1Faces.toList,
                 hShellOfFaces c.B c.K c.k1Faces.toList,
                 sortedDeepDegsOfFaces 30 c.B c.K c.k1Faces.toList, c.word.toList)) ++
           (List.range GlobalOracle.schurPayloads.size).flatMap (fun i' =>
            match GlobalOracle.schurPayloads[i']?.bind decodeSchurPayload with
            | none => []
            | some arr => arr.toList.map fun c =>
                let w := wordOfFaces c.B c.K c.faces
                (c.n, c.B, c.K, decide (upperRadiusQ ≤ c.U), true,
                 isK1FullForm c.B c.K w c.faces.toList,
                 hShellOfFaces c.B c.K c.faces.toList,
                 sortedDeepDegsOfFaces 30 c.B c.K c.faces.toList, w))) :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by
          rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec]
          exact List.mem_map.mpr ⟨cert, hMem, rfl⟩⟩)
      have hOk := hM0 _ hMemE
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
      exact ⟨hOk.1.1.1, hOk.1.1.2⟩
    exact k5_schur_excluded_of_rotatedPatch
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK sh
      (centralFacesOfTri B cert.faces.toList) hCore i hi certs hDec cert hMem
      (by rw [optReflectCover_m, hM]; exact hNU.1)
      (by rw [optReflectCover_B, hB]; exact hCB) hNU.2 0 false id30 id30
      (by rw [hNU.1, hCB]; unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hCR.2)

end

end DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
