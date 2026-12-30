module

public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
public import DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
import Mathlib.Tactic

@[expose] public section

/-!
Physical realization bridges directly on any prepared strict 30-disk Voronoi
competitor `D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`) from
`VoronoiGraphExtraction`, `Oracles.PhysicalBridge`, and `RealizationBridge` into
`FixedSkeletonDP`:

1. **Physical Deep Skeleton & Shell-Word Extraction (`d ∈ {3, 4, 5}` and general `d ≥ 2`)**:
   - Concrete shell-ring extraction of the boundary-fan word `extractedShellWord D ring`
     and interior-degree vector `extractedHShell D ring` directly from `D`'s clipped
     Voronoi dual (`BoundarySites`, `ShellSites`, `DeepSites`, `fanDegree`,
     `zeroFanCount`, `maxFanDegree`, `singleEarCount`, `quadCapCount`,
     `attachedLeafCount`, `singlePocketCount`, `doublePocketCount`).
   - Exact geometric semantics of all nine partition-tree predicates (including
     `WordPred.posGe`) on `extractedShellWord D ring`.
   - Exact excised single-ear (`e_1 = 1`) geometric conservation theorem
     (`excised_ear_telescoping_conservation` and `excised_ear_telescoping_nonneg`),
     proving exact area, polar-gap, vertex-angle, edge-flux, radial-potential,
     and 6-state cut-endpoint footprint cancellation (`edgeMoves6`) directly on `D`.
   - Certified boundary-, face-, cut-, and leaf-pad oracle bindings from
     `Oracles.PhysicalBridge` directly into `FixedSkeletonDP.FixedSkeletonDPRealization`
     (covering single-table `oPort`/`pos` with `g_bounds`/`cutEp`/`e1`/`c2` AND
     multi-table Pareto cyclic DP), yielding `fixed_skeleton_physical_excluded`.

2. **Partition-Tree Physical Dispatch (`partition_tree_physical_excluded`)**:
   - Proves `wordInBaseDomain` directly from a concrete shell-ring embedding of `D`,
     automatically discharges `EMPTY` leaves, dispatches `CAND` leaves directly to
     `RealizationBridge.candidate_edge_subset_excluded` (and shifted rotations via
     `RealizationBridge.candidate_graph_iso_shifted_excluded`), dispatches `K5`
     leaves cleanly via the explicit hook `hK5`, and dispatches active leaves to
     either fixed-skeleton cyclic DP or direct physical-price leaves.

3. **Direct Physical-Price Leaf Realization (`phys_leaf_physical_excluded`)**:
   - Proves exact physical-edge-first cancellation directly from
     `FixedSkeletonDP.checkPhysEdgeBalance = true` for arbitrary real edge-length
     and squared-edge-length weights (`checkPhysEdgeBalance_exact_cancellation`).
   - Combines edge-flux cancellation with Voronoi area telescoping, boundary polar
     sum, interior and boundary-owner angle conservation, radial-potential
     telescoping, and certified `Oracles.PhysicalBridge` bounds to discharge
     `FixedSkeletonDP.checkPhysLeaf = true` directly on `D`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget rho_lt_upperRadius rho_pos upperRadius_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff site_decomposition face_count_euler
   adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter scaledNormRadius
   scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea
   scaledSectorArea_eq_half_cross lemma_B4_ccw_order lemma_B5_area_telescoping
   starAngleLeft starAngleRight angle_smul_of_pos cross_smul)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (BoxTree)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec checkBoundaryTree autoCheckBoundary alphaMax)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec PadSpec checkFaceTree autoCheckFace checkPadTree autoCheckPad)
open DiskCovering.N30.Lower.Candidate.Stress (Anchor)
open DiskCovering.N30.Lower.Candidate.Angles (boundarySite boundaryIndex)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces
   BoundarySites_card ShellSites_card DeepSites_card
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   site_partition_card extracted_core_invariants
   boundaryPrev boundaryNext_prev boundaryPrev_next seven_le_boundary
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique isRawOOOEars rawOOOEars_face_val
   oooBoundaryEdges fanDegree zeroFanSites zeroFanCount maxFanDegree
   fanDegree_le_maxFanDegree fanDegree_sum_add_ooo_eq_B
   singleEarCount quadCapCount attachedLeafCount singlePocketCount doublePocketCount
   ear_cap_leaf_le_B pocket_counts_le_shell
   extractK1GraphParams extractK1GraphParams_valid)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 alphaMax_Q0_eq alphaMax_Q0_nonneg scaledFootprintHalfAngle_mem
   star_angle_sum_eq_pi scaled_voronoiAdjacent_sqDist_lt scaled_two_step_sqDist_lt
   physicalBoundaryWeight boundaryEdgeWeight physicalBoundaryWeight_eq_boundaryObj
   ownerStep chain_polar_span_eq ordinary_boundary_domain cut_chord_boundary_domain
   dcut_boundary_domain ce2_boundary_domain cleaf_boundary_domain
   ordinary_boundary_le_of_checkTree ordinary_boundary_le_of_autoCheck
   cut_chord_le_of_checkTree cut_chord_le_of_autoCheck
   physicalTriangleWeight physicalFaceWeight IsSymmetricFaceSpec
   physicalFaceWeight_le_of_checkTree physicalFaceWeight_le_of_autoCheck
   physicalPadWeight physicalPadWeight_le_of_checkTree physicalPadWeight_le_of_autoCheck
   ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext sum_ownerNext sum_ownerPrev
   faceVertexAngle sum_faceVertexAngle_over_faces sum_faceVertexAngle_over_vertices
   boundary_owner_angle_sum GlobalDualWeights dualFaceWeight dualBoundaryWeight
   global_telescoping_conservation global_telescoping_nonneg
   n30_ordinary_boundary_le_of_checkTree n30_physicalFaceWeight_le_of_checkTree
   n30_physicalPadWeight_le_of_checkTree)
open DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
  (leafEdgeImage matchesCandidateLeaf_of_edge_subset candidate_edge_subset_excluded
   candidate_graph_iso_shifted_excluded full_diagram_edge_telescoping
   interior_star_angle_sum_two_pi boundary_owner_potential_telescoping)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PsiMode PsiPhase PsiMove edgeMoves6 proxCharge edgeMoves6_invariant
   psi_eq17_cycle_balance maxplus_2x2_exact_once
   Schema301Mode RegimeKind DPSchemaMode DPFilterSpec DPState TableTermSpec
   DPTransEdge FixedSkeletonDPCert checkFixedSkeletonDP
   K3OracleValid evalTableTermReal FixedSkeletonDPRealization
   fixed_skeleton_dp_excluded
   WordPred evalWordPred PartitionTree SkelMeta DomainSpec wordInBaseDomain
   LeafKind LeafObligation wordInObligation validatePartitionTree
   checkAllEmptyLeaves partition_tree_covers partition_tree_excluded
   PhysWordTri PhysLeafCert checkPhysEdgeBalance decodePhysVecs checkPhysWord
   checkPhysLeaf PhysLeafRealization phys_leaf_excluded)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outer_edge_face)
open DiskCovering.Geometry.Basic
  (cross length length_vsub_swap sqDist_eq vsub)
open DiskCovering.Geometry.Basic.VectorAngle
  (angle angle_symm angle_pos_lt_pi_of_cross_pos angle_add_of_cross_pos)
open DiskCovering.Geometry.Basic.TriangleChordAngles (triangle_angle_sum)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Concrete Shell-Ring & Deep-Skeleton Extraction on `D` -/

/-- Number of interior Voronoi neighbors of site `s` in `D` (its skeleton degree
inside `ShellSites D ∪ DeepSites D`). -/
def interiorNeighborCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (s : Fin D.m) : ℕ :=
  (neighbors D.center s ∩ D.interiorSites).card

/-- Shell boundary-fan word `[g(ring 0)..., g(ring (K - 1))]` extracted directly
from `D`'s Voronoi dual along a cyclic shell-ring ordering `ring: Fin K → Fin D.m`. -/
def extractedShellWord {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {K : ℕ}
    (ring : Fin K → Fin D.m) : List Nat :=
  (List.finRange K).map fun t => fanDegree D (ring t)

/-- Interior-degree profile `hShell` extracted directly from `D`'s Voronoi dual along
a cyclic shell-ring ordering `ring: Fin K → Fin D.m`. -/
def extractedHShell {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {K : ℕ}
    (ring : Fin K → Fin D.m) : Array Nat :=
  ((List.finRange K).map fun t => interiorNeighborCount D (ring t)).toArray

theorem extractedShellWord_length {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {K : ℕ} (ring : Fin K → Fin D.m) :
    (extractedShellWord D ring).length = K := by
  simp [extractedShellWord]

theorem extractedHShell_size {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {K : ℕ} (ring : Fin K → Fin D.m) :
    (extractedHShell D ring).size = K := by
  simp [extractedHShell]

theorem extractedShellWord_getD {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {K : ℕ} (ring : Fin K → Fin D.m) {i : ℕ} (hi : i < K) (dflt : ℕ) :
    (extractedShellWord D ring).getD i dflt = fanDegree D (ring ⟨i, hi⟩) := by
  unfold extractedShellWord
  have hlt : i < ((List.finRange K).map fun t => fanDegree D (ring t)).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
  rfl

theorem extractedHShell_getD {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {K : ℕ} (ring : Fin K → Fin D.m) {i : ℕ} (hi : i < K) (dflt : ℕ) :
    (extractedHShell D ring).getD i dflt = interiorNeighborCount D (ring ⟨i, hi⟩) := by
  unfold extractedHShell
  simp [Array.getD, hi]

theorem extractedShellWord_sum_eq_finset {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {K : ℕ} (ring : Fin K → Fin D.m) :
    (extractedShellWord D ring).sum = ∑ t : Fin K, fanDegree D (ring t) := by
  unfold extractedShellWord
  rw [← Fin.sum_univ_def]

/-- For any injective bijection `ring: Fin K → ShellSites D`, the sum of the
extracted shell word plus `|oooBoundaryEdges D|` equals `D.B` identically. -/
theorem extractedShellWord_sum_add_ooo_eq_B {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m)
    (hinj : Function.Injective ring)
    (hsurj : Finset.univ.image ring = ShellSites D) :
    (extractedShellWord D ring).sum + (oooBoundaryEdges D).card = D.B := by
  rw [extractedShellWord_sum_eq_finset]
  have hsum : (∑ t : Fin K, fanDegree D (ring t)) = ∑ s ∈ ShellSites D, fanDegree D s := by
    rw [← hsurj, Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hsum]
  exact fanDegree_sum_add_ooo_eq_B D

/-- On a clean boundary (`oooBoundaryEdges D = ∅`), the extracted shell word sums
identically to `D.B`. -/
theorem extractedShellWord_sum_eq_B_of_clean {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m)
    (hinj : Function.Injective ring)
    (hsurj : Finset.univ.image ring = ShellSites D)
    (hclean : oooBoundaryEdges D = ∅) :
    (extractedShellWord D ring).sum = D.B := by
  have h := extractedShellWord_sum_add_ooo_eq_B D ring hinj hsurj
  rw [hclean, Finset.card_empty, add_zero] at h
  exact h

/-- Every letter of `extractedShellWord D ring` is bounded above by `maxFanDegree D`. -/
theorem extractedShellWord_all_le_maxFan {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m)
    (hmem : ∀ t : Fin K, ring t ∈ ShellSites D) {gCap : ℕ}
    (hcap : maxFanDegree D ≤ gCap) :
    (extractedShellWord D ring).all (fun g => decide (g ≤ gCap)) = true := by
  rw [List.all_eq_true]
  intro g hg
  simp only [extractedShellWord, List.mem_map] at hg
  obtain ⟨t, _, rfl⟩ := hg
  exact decide_eq_true ((fanDegree_le_maxFanDegree D (hmem t)).trans hcap)

/-- `0` appears in `extractedShellWord D ring` iff `0 < zeroFanCount D`. -/
theorem extractedShellWord_contains_zero_iff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m)
    (hsurj : Finset.univ.image ring = ShellSites D) :
    (extractedShellWord D ring).contains 0 = true ↔ 0 < zeroFanCount D := by
  rw [List.contains_eq_mem, decide_eq_true_eq]
  unfold extractedShellWord zeroFanCount zeroFanSites
  rw [Finset.card_pos]
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := List.mem_map.mp h
    refine ⟨ring t, Finset.mem_filter.mpr ⟨?_, ht⟩⟩
    rw [← hsurj]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
  · rintro ⟨s, hs⟩
    obtain ⟨hsShell, hsZero⟩ := Finset.mem_filter.mp hs
    rw [← hsurj] at hsShell
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hsShell
    exact List.mem_map.mpr ⟨t, List.mem_finRange t, hsZero⟩

/-- Direct combinatorial invariants for any residual cover `D` with `d ∈ {3, 4, 5}`. -/
theorem deep_skeleton_counts_d345 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd3 : 3 ≤ deepCount D) (hd5 : deepCount D ≤ 5) :
    D.m = D.B + shellCount D + deepCount D ∧
    7 ≤ shellCount D ∧
    (D.m = 29 ∨ D.m = 30) ∧
    D.faces.card + D.B + 2 = 2 * D.m ∧
    (voronoiEdges D.center).card + D.B + 3 = 3 * D.m ∧
    2 * singleEarCount D + 3 * quadCapCount D + attachedLeafCount D ≤ D.B ∧
    singlePocketCount D + 2 * doublePocketCount D ≤ shellCount D ∧
    (∀ s ∈ ShellSites D, fanDegree D s ≤ maxFanDegree D) ∧
    3 ≤ deepCount D ∧ deepCount D ≤ 5 := by
  have hcore := extracted_core_invariants D hT
  have hp := pocket_counts_le_shell D
  refine ⟨site_decomposition D, hcore.2.2.1, hT.2.2.1, face_count_euler D,
    hcore.2.2.2.2.2.2.2, ear_cap_leaf_le_B D, hp.1.trans hp.2,
    fun s hs => fanDegree_le_maxFanDegree D hs, hd3, hd5⟩

/-- Exact geometric semantics of `WordPred.hasZero` on `extractedShellWord D ring`. -/
theorem evalWordPred_hasZero_extracted {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m) (sid : Nat) :
    evalWordPred .hasZero (extractedHShell D ring) sid (extractedShellWord D ring) = true ↔
      ∃ t : Fin K, fanDegree D (ring t) = 0 := by
  simp only [evalWordPred, List.contains_eq_mem, decide_eq_true_eq, extractedShellWord,
    List.mem_map, List.mem_finRange, true_and]

/-- Exact geometric semantics of `WordPred.degS5` on `extractedShellWord D ring`. -/
theorem evalWordPred_degS5_extracted {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m) (sid : Nat) :
    evalWordPred .degS5 (extractedHShell D ring) sid (extractedShellWord D ring) = true ↔
      ∃ t : Fin K, interiorNeighborCount D (ring t) = 3 ∧ fanDegree D (ring t) = 1 := by
  simp only [evalWordPred, extractedShellWord_length, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, hh, hg⟩
    rw [extractedHShell_getD D ring hi] at hh
    rw [extractedShellWord_getD D ring hi] at hg
    exact ⟨⟨i, hi⟩, hh, hg⟩
  · rintro ⟨t, hh, hg⟩
    refine ⟨t.val, t.isLt, ?_, ?_⟩
    · rw [extractedHShell_getD D ring t.isLt]; exact hh
    · rw [extractedShellWord_getD D ring t.isLt]; exact hg

/-- Exact geometric semantics of `WordPred.hasNonportZ` on `extractedShellWord D ring`. -/
theorem evalWordPred_hasNonportZ_extracted {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m) (sid : Nat) :
    evalWordPred .hasNonportZ (extractedHShell D ring) sid (extractedShellWord D ring) = true ↔
      ∃ t : Fin K, interiorNeighborCount D (ring t) = 3 ∧ fanDegree D (ring t) = 0 := by
  simp only [evalWordPred, extractedShellWord_length, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, hh, hg⟩
    rw [extractedHShell_getD D ring hi] at hh
    rw [extractedShellWord_getD D ring hi] at hg
    exact ⟨⟨i, hi⟩, hh, hg⟩
  · rintro ⟨t, hh, hg⟩
    refine ⟨t.val, t.isLt, ?_, ?_⟩
    · rw [extractedHShell_getD D ring t.isLt]; exact hh
    · rw [extractedShellWord_getD D ring t.isLt]; exact hg

/-- Exact geometric semantics of `WordPred.br1MaxG2` on `extractedShellWord D ring`. -/
theorem evalWordPred_br1MaxG2_extracted {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m) (sid : Nat) :
    evalWordPred .br1MaxG2 (extractedHShell D ring) sid (extractedShellWord D ring) = true ↔
      ∀ t : Fin K, fanDegree D (ring t) ≤ 2 := by
  simp only [evalWordPred, List.all_eq_true, decide_eq_true_eq, extractedShellWord,
    List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h t; exact h (fanDegree D (ring t)) ⟨t, rfl⟩
  · rintro h g ⟨t, rfl⟩; exact h t

/-- Exact geometric semantics of `WordPred.posGe` (`PRED_POS_GE = 9`) on
`extractedShellWord D ring`. -/
theorem evalWordPred_posGe_extracted {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (ring : Fin K → Fin D.m)
    (sid : Nat) {pos thr : Nat} (hpos : pos < K) :
    evalWordPred (.posGe pos thr) (extractedHShell D ring) sid (extractedShellWord D ring) = true ↔
      thr ≤ fanDegree D (ring ⟨pos, hpos⟩) := by
  simp only [evalWordPred, decide_eq_true_eq, extractedShellWord_getD D ring hpos]

/-! ### Section 2: Excised Single-Ear (`e_1 = 1`, `D_cut`, 6-State `cutEp`) Conservation on `D` -/

/-- Exact identity between `VoronoiGraphExtraction.boundaryPrev` and
`Oracles.PhysicalBridge.ownerPrev`. -/
theorem boundaryPrev_eq_ownerPrev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    boundaryPrev D k = ownerPrev D k :=
  D.boundary.next_injective (by rw [boundaryNext_prev, ownerNext_ownerPrev])

theorem ownerStep_two_ownerPrev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    ownerStep D 2 (ownerPrev D k) = D.boundary.next k := by
  change D.boundary.next (D.boundary.next (ownerPrev D k)) = D.boundary.next k
  rw [ownerNext_ownerPrev]

private theorem ear_three_indices_distinct {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (kEar : Fin D.B) :
    let kPrev := ownerPrev D kEar
    let kNext := D.boundary.next kEar
    kPrev ≠ kEar ∧ kEar ≠ kNext ∧ kPrev ≠ kNext := by
  have h7 := seven_le_boundary D
  intro kPrev kNext
  have hne1 : kPrev ≠ kEar := by
    intro h
    have h1 : D.boundary.next kEar = kEar := by
      conv_lhs => rw [← h]
      exact ownerNext_ownerPrev D kEar
    have hval := congrArg Fin.val h1
    change (kEar.val + 1) % D.B = kEar.val at hval
    have hk := kEar.isLt
    by_cases hlt : kEar.val + 1 < D.B
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : kEar.val + 1 = D.B := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hne2 : kEar ≠ kNext := by
    intro h
    have hval := congrArg Fin.val h.symm
    change (kEar.val + 1) % D.B = kEar.val at hval
    have hk := kEar.isLt
    by_cases hlt : kEar.val + 1 < D.B
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : kEar.val + 1 = D.B := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hne3 : kPrev ≠ kNext := by
    intro h
    have h2 : D.boundary.next (D.boundary.next kPrev) = kPrev := by
      rw [ownerNext_ownerPrev]; exact h.symm
    have hval := congrArg Fin.val h2
    change ((kPrev.val + 1) % D.B + 1) % D.B = kPrev.val at hval
    rw [Nat.mod_add_mod] at hval
    have hk := kPrev.isLt
    by_cases hlt : kPrev.val + 2 < D.B
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : (kPrev.val + 2) % D.B = kPrev.val + 2 - D.B := by
        rw [← Nat.mod_eq_of_lt (show kPrev.val + 2 - D.B < D.B by omega),
          ← Nat.add_mod_right (kPrev.val + 2 - D.B) D.B,
          show kPrev.val + 2 - D.B + D.B = kPrev.val + 2 by omega]
      rw [hsub] at hval; omega
  exact ⟨hne1, hne2, hne3⟩

/-- For any raw `OOO` boundary ear at `kEar`, its unique ear face `fEar` has exact
directed edges `{(O_{kPrev}, O_{kEar}), (O_{kEar}, O_{kNext}), (O_{kNext}, O_{kPrev})}`,
positive orientation `0 < orient (c O_{kPrev}) (c O_{kEar}) (c O_{kNext})`, and
cut-chord adjacency `VoronoiAdjacent D.center O_{kPrev} O_{kNext}`. -/
theorem ear_face_structure {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar) :
    let kPrev := ownerPrev D kEar
    let kNext := D.boundary.next kEar
    let fEar := boundaryEdgeFace D kEar
    let iPrev := D.boundary.owner kPrev
    let iEar := D.boundary.owner kEar
    let iNext := D.boundary.owner kNext
    directedEdges (positiveTriangle fEar) =
      {(iPrev, iEar), (iEar, iNext), (iNext, iPrev)} ∧
    0 < orient (D.center iPrev) (D.center iEar) (D.center iNext) ∧
    VoronoiAdjacent D.center iPrev iNext := by
  intro kPrev kNext fEar iPrev iEar iNext
  obtain ⟨h12, h23, h13⟩ := ear_three_indices_distinct D kEar
  have hi12 : iPrev ≠ iEar := D.owner_injective.ne h12
  have hi23 : iEar ≠ iNext := D.owner_injective.ne h23
  have hi13 : iPrev ≠ iNext := D.owner_injective.ne h13
  obtain ⟨f1, hf1⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half kEar
  obtain ⟨_, _, h1a, h1b, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f1 hf1
  have hf1_eq : f1 = fEar := boundaryEdgeFace_unique D kEar h1a h1b
  rw [hf1_eq] at hf1
  obtain ⟨f2, hf2⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half kPrev
  obtain ⟨_, _, h2a, h2b, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f2 hf2
  have hf2_eq : f2 = fEar := by
    have htmp := boundaryEdgeFace_unique D kPrev h2a h2b
    rw [htmp]
    dsimp only [kPrev, fEar]
    rw [← boundaryPrev_eq_ownerPrev D kEar]
    exact hEar
  rw [hf2_eq, ownerNext_ownerPrev] at hf2
  have hpos := positiveTriangle_positive D.normalizedCover fEar
  have ht := positiveTriangle_valid D.normalizedCover fEar
  set t := positiveTriangle fEar
  have hmem1 : (iPrev, iEar) ∈ ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) := hf2
  have hmem2 : (iEar, iNext) ∈ ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) := hf1
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem1 hmem2
  have hdir_and_or :
      directedEdges t = {(iPrev, iEar), (iEar, iNext), (iNext, iPrev)} ∧
      0 < orient (D.center iPrev) (D.center iEar) (D.center iNext) := by
    rcases hmem1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hmem2 with ⟨h3, _⟩ | ⟨_, h4⟩ | ⟨h3, _⟩
      · exact (ht.1.1 (h3.symm.trans h2)).elim
      · rw [h1, h2, h4]; exact ⟨rfl, hpos⟩
      · exact (ht.2.1.1 (h2.symm.trans h3)).elim
    · rcases hmem2 with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
      · exact (ht.2.2.1 (h2.symm.trans h3)).elim
      · exact (ht.2.1.1 (h3.symm.trans h2)).elim
      · rw [h1, h2, h4]
        refine ⟨?_, ?_⟩
        · ext x; simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [orient_rotate]; exact hpos
    · rcases hmem2 with ⟨_, h4⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
      · rw [h1, h2, h4]
        refine ⟨?_, ?_⟩
        · ext x; simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [orient_rotate (D.center t.b), orient_rotate (D.center t.a)]; exact hpos
      · exact (ht.1.1 (h2.symm.trans h3)).elim
      · exact (ht.2.2.1 (h3.symm.trans h2)).elim
  have hmemPrev : iPrev ∈ fEar.val := by
    rw [rawOOOEars_face_val D hEar, boundaryPrev_eq_ownerPrev]; simp [iPrev, kPrev]
  have hmemNext : iNext ∈ fEar.val := by
    rw [rawOOOEars_face_val D hEar]; simp [iNext, kNext]
  exact ⟨hdir_and_or.1, hdir_and_or.2, adjacent_of_face D fEar hi13 hmemPrev hmemNext⟩

/-- Exact area, polar-gap, and vertex-angle identities for excising a single raw `OOO`
boundary ear `fEar = boundaryEdgeFace D kEar`. -/
theorem ear_excision_geometric_identities {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar) :
    let kPrev := ownerPrev D kEar
    let kNext := D.boundary.next kEar
    let fEar := boundaryEdgeFace D kEar
    let iPrev := D.boundary.owner kPrev
    let iEar := D.boundary.owner kEar
    let iNext := D.boundary.owner kNext
    let A := scaledCenter D iPrev
    let C := scaledCenter D iNext
    let ηCutL := angle (vsub (0, 0) A) (vsub C A)
    let ηCutR := angle (vsub A C) (vsub (0, 0) C)
    scaledFaceArea D fEar - (scaledSectorArea D kPrev + scaledSectorArea D kEar) =
      -(cross A C / 2) ∧
    Geometry.Basic.SignedAngle.value A C =
      scaledPolarGap D kPrev + scaledPolarGap D kEar ∧
    faceVertexAngle fEar iPrev + ηCutL = starAngleLeft D kPrev ∧
    ηCutR + faceVertexAngle fEar iNext = starAngleRight D kEar ∧
    faceVertexAngle fEar iEar = starAngleLeft D kEar + starAngleRight D kPrev := by
  intro kPrev kNext fEar iPrev iEar iNext A C ηCutL ηCutR
  let B := scaledCenter D iEar
  obtain ⟨h12, h23, h13⟩ := ear_three_indices_distinct D kEar
  have hi12 : iPrev ≠ iEar := D.owner_injective.ne h12
  have hi23 : iEar ≠ iNext := D.owner_injective.ne h23
  have hi13 : iPrev ≠ iNext := D.owner_injective.ne h13
  obtain ⟨hdir, hor_unsc, _⟩ := ear_face_structure D hEar
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hor_sc : 0 < orient A B C := by
    have hs1 : vsub B A = scaleFactor D.rho • vsub (D.center iEar) (D.center iPrev) := by
      ext <;> dsimp [A, B, scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub C A = scaleFactor D.rho • vsub (D.center iNext) (D.center iPrev) := by
      ext <;> dsimp [A, C, scaledCenter, vsub, Prod.smul_mk] <;> ring
    change 0 < cross (vsub B A) (vsub C A)
    rw [hs1, hs2, cross_smul]
    exact mul_pos (sq_pos_of_pos hlam) hor_unsc
  have hchain := chain_polar_span_eq D hU kPrev (r := 2) (by omega) (by omega)
  have hstep2 : ownerStep D 2 kPrev = kNext := ownerStep_two_ownerPrev D kEar
  rw [hstep2] at hchain
  have hcrAC : 0 < cross A C := hchain.1
  have hvalAC : Geometry.Basic.SignedAngle.value A C =
      scaledPolarGap D kPrev + scaledPolarGap D kEar := by
    have hval := hchain.2.1
    change Geometry.Basic.SignedAngle.value A C =
      ∑ t : Fin 2, scaledPolarGap D (ownerStep D t.val kPrev) at hval
    rw [Fin.sum_univ_two] at hval
    simp only [Fin.val_zero, Fin.val_one] at hval
    have hs0 : ownerStep D 0 kPrev = kPrev := rfl
    have hs1 : ownerStep D 1 kPrev = kEar := by
      change D.boundary.next kPrev = kEar
      exact ownerNext_ownerPrev D kEar
    rw [hs0, hs1] at hval
    exact hval
  have hB4 := lemma_B4_ccw_order D hU
  have hcrAB : 0 < cross A B := by
    have h := hB4.2.1 kPrev
    rwa [ownerNext_ownerPrev] at h
  have hcrBC : 0 < cross B C := hB4.2.1 kEar
  -- 1. Area identity
  have hArea : scaledFaceArea D fEar - (scaledSectorArea D kPrev + scaledSectorArea D kEar) =
      -(cross A C / 2) := by
    have he1 : (iPrev, iEar) ≠ (iEar, iNext) := fun h => hi12 (congrArg Prod.fst h)
    have he2 : (iPrev, iEar) ≠ (iNext, iPrev) := fun h => hi13 (congrArg Prod.fst h)
    have he3 : (iEar, iNext) ≠ (iNext, iPrev) := fun h => hi23 (congrArg Prod.fst h)
    unfold scaledFaceArea
    rw [hdir]
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hi12 h
        · exact hi13 h),
      Finset.sum_insert (by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        rintro ⟨h, _⟩
        exact hi23 h),
      Finset.sum_singleton]
    rw [scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross, ownerNext_ownerPrev]
    change (cross A B + (cross B C + cross C A)) / 2 - (cross A B / 2 + cross B C / 2) =
      -(cross A C / 2)
    dsimp [cross]; ring
  -- Helper: compute faceVertexAngle on scaled centers for `fEar`
  have hfVal : fEar.val = {iPrev, iEar, iNext} := by
    rw [rawOOOEars_face_val D hEar, boundaryPrev_eq_ownerPrev]
  have hmemP : iPrev ∈ fEar.val := by rw [hfVal]; simp
  have hmemE : iEar ∈ fEar.val := by rw [hfVal]; simp
  have hmemN : iNext ∈ fEar.val := by rw [hfVal]; simp
  have hang_scale (x y z : Fin D.m) :
      angle (vsub (D.center y) (D.center x)) (vsub (D.center z) (D.center x)) =
      angle (vsub (scaledCenter D y) (scaledCenter D x))
        (vsub (scaledCenter D z) (scaledCenter D x)) := by
    have hs1 : vsub (scaledCenter D y) (scaledCenter D x) =
        scaleFactor D.rho • vsub (D.center y) (D.center x) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub (scaledCenter D z) (scaledCenter D x) =
        scaleFactor D.rho • vsub (D.center z) (D.center x) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    rw [hs1, hs2, angle_smul_of_pos hlam]
  have hfaP : faceVertexAngle fEar iPrev = angle (vsub B A) (vsub C A) := by
    simp only [faceVertexAngle, hmemP, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨fEar, hmemP⟩ hi12.symm hi13.symm hi23 hfVal]
    exact hang_scale iPrev iEar iNext
  have hfaE : faceVertexAngle fEar iEar = angle (vsub C B) (vsub A B) := by
    simp only [faceVertexAngle, hmemE, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨fEar, hmemE⟩ hi23.symm hi12 hi13.symm (by rw [hfVal]; ext x; simp; tauto)]
    exact hang_scale iEar iNext iPrev
  have hfaN : faceVertexAngle fEar iNext = angle (vsub A C) (vsub B C) := by
    simp only [faceVertexAngle, hmemN, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨fEar, hmemN⟩ hi13 hi23 hi12 (by rw [hfVal]; ext x; simp; tauto)]
    exact hang_scale iNext iPrev iEar
  -- 2. Left cut-vertex angle identity at A
  have hAngL : faceVertexAngle fEar iPrev + ηCutL = starAngleLeft D kPrev := by
    have hc1 : 0 < cross (vsub B A) (vsub C A) := hor_sc
    have hc2 : 0 < cross (vsub C A) (vsub (0, 0) A) := by
      have hid : cross (vsub C A) (vsub (0, 0) A) = cross A C := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hc3 : 0 < cross (vsub B A) (vsub (0, 0) A) := by
      have hid : cross (vsub B A) (vsub (0, 0) A) = cross A B := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hadd := angle_add_of_cross_pos hc1 hc2 hc3
    rw [hfaP]
    have hsym1 : angle (vsub C A) (vsub (0, 0) A) = ηCutL := angle_symm _ _
    have hsym2 : angle (vsub B A) (vsub (0, 0) A) = starAngleLeft D kPrev := by
      unfold starAngleLeft; rw [ownerNext_ownerPrev]; exact angle_symm _ _
    linarith
  -- 3. Right cut-vertex angle identity at C
  have hAngR : ηCutR + faceVertexAngle fEar iNext = starAngleRight D kEar := by
    have hc1 : 0 < cross (vsub (0, 0) C) (vsub A C) := by
      have hid : cross (vsub (0, 0) C) (vsub A C) = cross A C := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hc2 : 0 < cross (vsub A C) (vsub B C) := by
      have hid : cross (vsub A C) (vsub B C) = orient A B C := by
        dsimp [orient, cross, vsub]; ring
      rwa [hid]
    have hc3 : 0 < cross (vsub (0, 0) C) (vsub B C) := by
      have hid : cross (vsub (0, 0) C) (vsub B C) = cross B C := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hadd := angle_add_of_cross_pos hc1 hc2 hc3
    rw [hfaN]
    have hsym1 : angle (vsub (0, 0) C) (vsub A C) = ηCutR := angle_symm _ _
    have hsym2 : angle (vsub (0, 0) C) (vsub B C) = starAngleRight D kEar := by
      unfold starAngleRight; exact angle_symm _ _
    linarith
  -- 4. Ear-tip angle identity at B
  have hAngE : faceVertexAngle fEar iEar = starAngleLeft D kEar + starAngleRight D kPrev := by
    have htri : faceVertexAngle fEar iPrev + faceVertexAngle fEar iEar + faceVertexAngle fEar iNext =
        Real.pi := by
      rw [hfaP, hfaE, hfaN]
      exact triangle_angle_sum (ne_of_gt hor_sc)
    have hpos_sq (p q : Point) (hcr : 0 < cross p q) : 0 < sqDist p q := by
      by_contra! h0
      have hz : sqDist p q = 0 := le_antisymm h0 (by dsimp [sqDist]; positivity)
      have heq : p = q := by apply Prod.ext <;> dsimp [sqDist] at hz <;> nlinarith
      rw [heq] at hcr; dsimp [cross] at hcr; linarith
    have hlenA : 0 < length A := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU kPrev
    have hlenB : 0 < length B := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU kEar
    have hlenC : 0 < length C := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU kNext
    have hsAB := star_angle_sum_eq_pi hlenA hlenB (hpos_sq A B hcrAB)
    have hsBC := star_angle_sum_eq_pi hlenB hlenC (hpos_sq B C hcrBC)
    have hsAC := star_angle_sum_eq_pi hlenA hlenC (hpos_sq A C hcrAC)
    have hgapAB : angle A B = scaledPolarGap D kPrev := by
      unfold scaledPolarGap Geometry.Basic.SignedAngle.value
      rw [ownerNext_ownerPrev]; simp [A, B, iPrev, iEar, hcrAB.le]
    have hgapBC : angle B C = scaledPolarGap D kEar := by
      unfold scaledPolarGap Geometry.Basic.SignedAngle.value
      dsimp only [B, C, iEar, iNext, kNext]
      rw [ite_eq_left hcrBC.le]
    have hgapAC : angle A C = Geometry.Basic.SignedAngle.value A C := by
      unfold Geometry.Basic.SignedAngle.value; simp [hcrAC.le]
    have hηLAB : angle (vsub (0, 0) A) (vsub B A) = starAngleLeft D kPrev := by
      unfold starAngleLeft; rw [ownerNext_ownerPrev]
    have hηRAB : angle (vsub A B) (vsub (0, 0) B) = starAngleRight D kPrev := by
      unfold starAngleRight; rw [ownerNext_ownerPrev]
    have hηLBC : angle (vsub (0, 0) B) (vsub C B) = starAngleLeft D kEar := rfl
    have hηRBC : angle (vsub B C) (vsub (0, 0) C) = starAngleRight D kEar := rfl
    linarith
  exact ⟨hArea, hvalAC, hAngL, hAngR, hAngE⟩

/-- Dual cut-chord boundary weight for a 1-skip ear cut `(O_{kPrev}, O_{kNext})`
under global dual weights `W` and explicit cut-chord footprint weights `(wCutL, wCutR)`. -/
def dualCutBoundaryWeight {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (kPrev : Fin D.B) (wCutL wCutR : ℝ) : ℝ :=
  let i := D.boundary.owner kPrev
  let j := D.boundary.owner (ownerStep D 2 kPrev)
  let p := scaledCenter D i
  let q := scaledCenter D j
  let si := scaledNormRadius D i
  let sj := scaledNormRadius D j
  let δ := Geometry.Basic.SignedAngle.value p q
  let ηi := angle (vsub (0, 0) p) (vsub q p)
  let ηj := angle (vsub p q) (vsub (0, 0) q)
  let area := cross p q / (2 * upperRadius ^ 2)
  let ang := W.L * δ - W.p i * ηi - W.p j * ηj
  let edge := W.lx (i, j) * (sqDist p q / (4 * upperRadius ^ 2)) +
    W.le (i, j) * (length (vsub q p) / (2 * upperRadius))
  let phiI := W.phi1 i * si + W.phi2 i * si ^ 2
  let phiJ := W.phi1 j * sj + W.phi2 j * sj ^ 2
  let psiI := wCutL * (scaledFootprintHalfAngle D i - alphaMax Q0)
  let psiJ := wCutR * (scaledFootprintHalfAngle D j - alphaMax Q0)
  ((ang - area - edge) + (phiI - phiJ)) + (psiI + psiJ)

/-- Exact identification of `dualCutBoundaryWeight W kPrev wCutL wCutR` with
`Oracles.PhysicalBridge.boundaryEdgeWeight sp D kPrev (ownerStep D 2 kPrev)`. -/
theorem dualCutBoundaryWeight_eq_boundaryEdgeWeight {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (kPrev : Fin D.B) (wCutL wCutR : ℝ) (sp : BoundarySpec)
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner kPrev))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (ownerStep D 2 kPrev)))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner kPrev, D.boundary.owner (ownerStep D 2 kPrev)))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner kPrev, D.boundary.owner (ownerStep D 2 kPrev)))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner kPrev))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (ownerStep D 2 kPrev)))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner kPrev))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (ownerStep D 2 kPrev)))
    (hwi : (sp.wi : ℝ) = wCutL) (hwj : (sp.wj : ℝ) = wCutR) :
    dualCutBoundaryWeight W kPrev wCutL wCutR =
      boundaryEdgeWeight sp D kPrev (ownerStep D 2 kPrev) := by
  unfold dualCutBoundaryWeight boundaryEdgeWeight physicalBoundaryWeight
  rw [alphaMax_Q0_eq, hL, hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, hwi, hwj]
  rfl

/-- Effective footprint-excess coefficient at each surviving boundary owner `k ≠ kEar`
after excising the single ear at `kEar` and inserting cut chord `(kPrev, kNext)`. -/
def excisedPsiCoeff {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (kEar : Fin D.B) (wCutL wCutR : ℝ) (k : Fin D.B) : ℝ :=
  if k = ownerPrev D kEar then wCutL + W.wR (ownerPrev D k)
  else if k = D.boundary.next kEar then W.wL k + wCutR
  else W.wL k + W.wR (ownerPrev D k)

/-- **Master Excised Single-Ear (`e_1 = 1`) Telescoping Conservation Identity on `D`**:
excising `fEar = boundaryEdgeFace D kEar` and its two outer edges `(kPrev, kEar)`
and `(kEar, kNext)` and inserting the single cut chord `(kPrev, kNext)` preserves
exact global conservation of area, polar gaps, interior and boundary-owner angles,
antisymmetric edge fluxes, and boundary-owner radial potentials. -/
theorem excised_ear_telescoping_conservation {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ) :
    let kPrev := ownerPrev D kEar
    let fEar := boundaryEdgeFace D kEar
    let sExc := (Finset.univ : Finset D.Face).erase fEar
    let bOrd := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev
    (∑ f ∈ sExc, dualFaceWeight W f) +
    (∑ k ∈ bOrd, dualBoundaryWeight W k) +
    dualCutBoundaryWeight W kPrev wCutL wCutR =
      2 * Real.pi * W.L +
      2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
      ∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase kEar,
        excisedPsiCoeff W kEar wCutL wCutR k *
          (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) := by
  intro kPrev fEar sExc bOrd
  let kNext := D.boundary.next kEar
  let iPrev := D.boundary.owner kPrev
  let iEar := D.boundary.owner kEar
  let iNext := D.boundary.owner kNext
  obtain ⟨h12, h23, h13⟩ := ear_three_indices_distinct D kEar
  have hi12 : iPrev ≠ iEar := D.owner_injective.ne h12
  have hi23 : iEar ≠ iNext := D.owner_injective.ne h23
  have hi13 : iPrev ≠ iNext := D.owner_injective.ne h13
  obtain ⟨hdir, _, _⟩ := ear_face_structure D hEar
  obtain ⟨hArea, hGap, hAngL, hAngR, hAngE⟩ := ear_excision_geometric_identities D hU hEar
  have hstep2 : ownerStep D 2 kPrev = kNext := ownerStep_two_ownerPrev D kEar
  have hglob := global_telescoping_conservation D hU W
  -- Split face sum at `fEar`
  have hFaceSplit : (∑ f : D.Face, dualFaceWeight W f) =
      dualFaceWeight W fEar + ∑ f ∈ sExc, dualFaceWeight W f :=
    (Finset.add_sum_erase Finset.univ (dualFaceWeight W) (Finset.mem_univ fEar)).symm
  -- Split boundary sum at `kEar` and `kPrev`
  have hBndSplit : (∑ k : Fin D.B, dualBoundaryWeight W k) =
      dualBoundaryWeight W kEar + dualBoundaryWeight W kPrev +
      ∑ k ∈ bOrd, dualBoundaryWeight W k := by
    have h1 := (Finset.add_sum_erase Finset.univ (dualBoundaryWeight W)
      (Finset.mem_univ kEar)).symm
    have hkPrevIn : kPrev ∈ (Finset.univ : Finset (Fin D.B)).erase kEar :=
      Finset.mem_erase.mpr ⟨h12, Finset.mem_univ kPrev⟩
    have h2 := (Finset.add_sum_erase ((Finset.univ : Finset (Fin D.B)).erase kEar)
      (dualBoundaryWeight W) hkPrevIn).symm
    linarith
  -- Compute exact difference `dualCut - (dualFace fEar + dualBnd kPrev + dualBnd kEar)`
  let flux : Fin D.m × Fin D.m → ℝ := fun e =>
    W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
    W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius))
  have hflux_anti : flux (iNext, iPrev) = -flux (iPrev, iNext) := by
    dsimp [flux]
    have hlx := W.lx_antisymm (iPrev, iNext)
    have hle := W.le_antisymm (iPrev, iNext)
    dsimp [Prod.swap] at hlx hle
    rw [hlx, hle, sqDist_swap, length_vsub_swap]
    ring
  have hFaceEar_flux : (∑ e ∈ directedEdges (positiveTriangle fEar), flux e) =
      flux (iPrev, iEar) + flux (iEar, iNext) - flux (iPrev, iNext) := by
    have he1 : (iPrev, iEar) ≠ (iEar, iNext) := fun h => hi12 (congrArg Prod.fst h)
    have he2 : (iPrev, iEar) ≠ (iNext, iPrev) := fun h => hi13 (congrArg Prod.fst h)
    have he3 : (iEar, iNext) ≠ (iNext, iPrev) := fun h => hi23 (congrArg Prod.fst h)
    rw [hdir]
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hi12 h
        · exact hi13 h),
      Finset.sum_insert (by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        rintro ⟨h, _⟩
        exact hi23 h),
      Finset.sum_singleton]
    linarith [hflux_anti]
  have hFaceEar_ang : (∑ v : Fin D.m, W.p v * faceVertexAngle fEar v) =
      W.p iPrev * faceVertexAngle fEar iPrev +
      W.p iEar * faceVertexAngle fEar iEar +
      W.p iNext * faceVertexAngle fEar iNext := by
    have hfVal : fEar.val = {iPrev, iEar, iNext} := by
      rw [rawOOOEars_face_val D hEar, boundaryPrev_eq_ownerPrev]
    have hsub : (∑ v : Fin D.m, W.p v * faceVertexAngle fEar v) =
        ∑ v ∈ ({iPrev, iEar, iNext} : Finset (Fin D.m)), W.p v * faceVertexAngle fEar v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      rw [← hfVal] at hv
      simp [faceVertexAngle, hv]
    rw [hsub]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hi12, hi13, hi23, or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  let exc (k : Fin D.B) : ℝ := scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0
  have hDiff :
      dualCutBoundaryWeight W kPrev wCutL wCutR -
        (dualFaceWeight W fEar + dualBoundaryWeight W kPrev + dualBoundaryWeight W kEar) =
      (wCutL - W.wL kPrev) * exc kPrev +
      (wCutR - W.wR kEar) * exc kNext -
      (W.wL kEar + W.wR kPrev) * exc kEar := by
    unfold dualCutBoundaryWeight dualFaceWeight dualBoundaryWeight
    have hnp : D.boundary.next kPrev = kEar := ownerNext_ownerPrev D kEar
    rw [hstep2, hFaceEar_ang, hFaceEar_flux, hnp]
    have hAreaDiv : scaledFaceArea D fEar / upperRadius ^ 2 -
        (scaledSectorArea D kPrev / upperRadius ^ 2 + scaledSectorArea D kEar / upperRadius ^ 2) =
        -(cross (scaledCenter D iPrev) (scaledCenter D iNext) / (2 * upperRadius ^ 2)) := by
      have h1 : (scaledFaceArea D fEar - (scaledSectorArea D kPrev + scaledSectorArea D kEar)) /
          upperRadius ^ 2 = -(cross (scaledCenter D iPrev) (scaledCenter D iNext) / 2) /
          upperRadius ^ 2 := by rw [hArea]
      rw [sub_div, add_div] at h1
      have h2 : -(cross (scaledCenter D iPrev) (scaledCenter D iNext) / 2) / upperRadius ^ 2 =
          -(cross (scaledCenter D iPrev) (scaledCenter D iNext) / (2 * upperRadius ^ 2)) := by ring
      linarith
    dsimp only [flux, exc, iPrev, iEar, iNext, kNext] at hAreaDiv hGap hAngL hAngR hAngE ⊢
    linear_combination
      W.L * hGap - W.p (D.boundary.owner kPrev) * hAngL -
      W.p (D.boundary.owner kEar) * hAngE - W.p (D.boundary.owner (D.boundary.next kEar)) * hAngR -
      hAreaDiv
  -- Compute exact difference in the `psi` footprint-excess sum
  have hPsiDiff :
      (∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase kEar,
        excisedPsiCoeff W kEar wCutL wCutR k * exc k) -
      (∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) * exc k) =
      (wCutL - W.wL kPrev) * exc kPrev +
      (wCutR - W.wR kEar) * exc kNext -
      (W.wL kEar + W.wR kPrev) * exc kEar := by
    have hFull : (∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) * exc k) =
        (W.wL kEar + W.wR kPrev) * exc kEar +
        ∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase kEar,
          (W.wL k + W.wR (ownerPrev D k)) * exc k :=
      (Finset.add_sum_erase Finset.univ (fun k => (W.wL k + W.wR (ownerPrev D k)) * exc k)
        (Finset.mem_univ kEar)).symm
    rw [hFull]
    have hSub :
        (∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase kEar,
          excisedPsiCoeff W kEar wCutL wCutR k * exc k) -
        (∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase kEar,
          (W.wL k + W.wR (ownerPrev D k)) * exc k) =
        ∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase kEar,
          (excisedPsiCoeff W kEar wCutL wCutR k - (W.wL k + W.wR (ownerPrev D k))) * exc k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hkPrevIn : kPrev ∈ (Finset.univ : Finset (Fin D.B)).erase kEar :=
      Finset.mem_erase.mpr ⟨h12, Finset.mem_univ kPrev⟩
    have hkNextIn : kNext ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev :=
      Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_univ kNext⟩⟩
    have hRest : ∑ k ∈ (((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev).erase kNext,
        (excisedPsiCoeff W kEar wCutL wCutR k - (W.wL k + W.wR (ownerPrev D k))) * exc k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hneN : k ≠ kNext := (Finset.mem_erase.mp hk).1
      have hneP : k ≠ kPrev := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      unfold excisedPsiCoeff
      simp [hneP, hneN, kPrev, kNext]
    have hSplit1 := (Finset.add_sum_erase ((Finset.univ : Finset (Fin D.B)).erase kEar)
      (fun k => (excisedPsiCoeff W kEar wCutL wCutR k - (W.wL k + W.wR (ownerPrev D k))) * exc k)
      hkPrevIn).symm
    have hSplit2 := (Finset.add_sum_erase (((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev)
      (fun k => (excisedPsiCoeff W kEar wCutL wCutR k - (W.wL k + W.wR (ownerPrev D k))) * exc k)
      hkNextIn).symm
    have hAtP : excisedPsiCoeff W kEar wCutL wCutR kPrev - (W.wL kPrev + W.wR (ownerPrev D kPrev)) =
        wCutL - W.wL kPrev := by
      unfold excisedPsiCoeff
      simp only [kPrev, ↓reduceIte]
      ring
    have hAtN : excisedPsiCoeff W kEar wCutL wCutR kNext - (W.wL kNext + W.wR (ownerPrev D kNext)) =
        wCutR - W.wR kEar := by
      unfold excisedPsiCoeff
      have hne : kNext ≠ kPrev := h13.symm
      have hpN : ownerPrev D kNext = kEar := ownerPrev_ownerNext D kEar
      simp only [hne, ↓reduceIte, hpN, kPrev, kNext]
      ring
    rw [hSplit2, hRest, add_zero] at hSplit1
    rw [hAtP, hAtN] at hSplit1
    linarith
  linarith

/-- **Nonnegative Excised Single-Ear Conservation Corollary**:
whenever `excisedPsiCoeff W kEar wCutL wCutR k ≤ 0` at every surviving boundary owner
`k ≠ kEar` (for instance `= 0` pointwise in both `psiMode = .off` and any valid 6-state
`edgeMoves6` cycle!), the excised face + ordinary-boundary + cut-chord sum is `≥ 0`
relative to `2π(W.L + ∑_{v ∈ D.interiorSites} W.p v)`. -/
theorem excised_ear_telescoping_nonneg {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (hpsi : ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0) :
    let kPrev := ownerPrev D kEar
    let fEar := boundaryEdgeFace D kEar
    let sExc := (Finset.univ : Finset D.Face).erase fEar
    let bOrd := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev
    0 ≤ (∑ f ∈ sExc, dualFaceWeight W f) +
      (∑ k ∈ bOrd, dualBoundaryWeight W k) +
      dualCutBoundaryWeight W kPrev wCutL wCutR -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
  intro kPrev fEar sExc bOrd
  have h := excised_ear_telescoping_conservation D hU hEar W wCutL wCutR
  have hnn : 0 ≤ ∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase kEar,
      excisedPsiCoeff W kEar wCutL wCutR k *
        (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) := by
    refine Finset.sum_nonneg fun k hk => ?_
    exact mul_nonneg_of_nonpos_of_nonpos (hpsi k (Finset.mem_erase.mp hk).1)
      (sub_nonpos.mpr (scaledFootprintHalfAngle_mem D hU k).2)
  linarith

/-- Pointwise cancellation of 6-state cut-endpoint footprint weights (`edgeMoves6`):
along any valid cyclic `edgeMoves6` trace (`psStart = (false, p0) → psEnd = (true, p0)`)
on the surviving `(B - 1)` boundary edges, the incoming weight `wj` plus outgoing
weight `wi` cancels to `0` at EVERY surviving boundary vertex. -/
theorem edgeMoves6_pointwise_cancel {moves : List PsiMove} {p0 : Nat}
    (hNe : 0 < moves.length)
    (hValid : ∀ (i : Nat) (hi : i < moves.length),
      let cur : PsiPhase := if i = 0 then ⟨false, p0⟩ else moves[i - 1]!.next
      moves[i] ∈ edgeMoves6 cur)
    (hEnd : (match moves.getLast? with
      | none => (⟨false, p0⟩ : PsiPhase)
      | some m => m.next) = (⟨true, p0⟩ : PsiPhase)) :
    ∀ (i : Nat) (hi : i < moves.length),
      moves[i].wi + (moves[if i = 0 then moves.length - 1 else i - 1]'(by split_ifs <;> omega)).wj = 0 := by
  intro i hi
  have hcur := edgeMoves6_invariant (hValid i hi)
  by_cases hi0 : i = 0
  · subst hi0
    have hLastLt : moves.length - 1 < moves.length := by omega
    have hLastEq : moves.getLast? = some (moves[moves.length - 1]'hLastLt) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getElem?_eq_getElem hLastLt]
    rw [hLastEq] at hEnd
    have hprev := edgeMoves6_invariant (hValid (moves.length - 1) hLastLt)
    have hwi : moves[0].wi + proxCharge p0 = 0 := by simpa using hcur.1
    have hwj : (moves[moves.length - 1]'hLastLt).wj = proxCharge p0 := by
      have h2 := hprev.2.1
      dsimp only at hEnd
      rw [hEnd] at h2
      exact h2
    simp only [↓reduceIte]
    omega
  · have hpLt : i - 1 < moves.length := by omega
    have hprev := edgeMoves6_invariant (hValid (i - 1) hpLt)
    have hget : moves[i - 1]! = moves[i - 1]'hpLt := getElem!_pos moves (i - 1) hpLt
    have hwi : moves[i].wi + proxCharge (moves[i - 1]'hpLt).next.prox = 0 := by
      simpa [hi0, hget] using hcur.1
    have hwj : (moves[i - 1]'hpLt).wj = proxCharge (moves[i - 1]'hpLt).next.prox := hprev.2.1
    simp only [hi0, ↓reduceIte]
    omega

/-- **Direct 6-State `cutEp` Cycle Balance on the Excised Ear Complex**:
if a valid cyclic `edgeMoves6` sequence `moves` of length `L > 0` (`(false, p0) → (true, p0)`)
assigns scaled footprint weights `psiScale * wi` / `psiScale * wj` along the surviving
`(B - 1)` boundary edges indexed by `idx: Fin D.B → Nat` (with `kPrev` at `idx kPrev`
carrying `(wCutL, wCutR)` and every `k ≠ kEar` preceding `k` at the previous cyclic index),
then `excisedPsiCoeff W kEar wCutL wCutR k = 0` pointwise for EVERY `k ≠ kEar`. -/
theorem excisedPsiCoeff_zero_of_edgeMoves6 {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {kEar : Fin D.B}
    (W : GlobalDualWeights D) (wCutL wCutR psiScale : ℝ)
    {moves : List PsiMove} {p0 : Nat}
    (hNe : 0 < moves.length)
    (hValid : ∀ (i : Nat) (hi : i < moves.length),
      let cur : PsiPhase := if i = 0 then ⟨false, p0⟩ else moves[i - 1]!.next
      moves[i] ∈ edgeMoves6 cur)
    (hEnd : (match moves.getLast? with
      | none => (⟨false, p0⟩ : PsiPhase)
      | some m => m.next) = (⟨true, p0⟩ : PsiPhase))
    (idx : Fin D.B → Nat)
    (hIdxLt : ∀ k : Fin D.B, k ≠ kEar → idx k < moves.length)
    (hOut : ∀ (k : Fin D.B) (hk : k ≠ kEar),
      (if k = ownerPrev D kEar then wCutL else W.wL k) =
        psiScale * ((moves[idx k]'(hIdxLt k hk)).wi : ℝ))
    (hIn : ∀ (k : Fin D.B) (hk : k ≠ kEar),
      (if k = D.boundary.next kEar then wCutR else W.wR (ownerPrev D k)) =
        psiScale * ((moves[if idx k = 0 then moves.length - 1 else idx k - 1]'(by
          have := hIdxLt k hk; split_ifs <;> omega)).wj : ℝ)) :
    ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k = 0 := by
  intro k hk
  have hcancel := edgeMoves6_pointwise_cancel hNe hValid hEnd (idx k) (hIdxLt k hk)
  have hcancelR : ((moves[idx k]'(hIdxLt k hk)).wi : ℝ) +
      ((moves[if idx k = 0 then moves.length - 1 else idx k - 1]'(by
        have := hIdxLt k hk; split_ifs <;> omega)).wj : ℝ) = 0 := by
    exact_mod_cast hcancel
  have ho := hOut k hk
  have hi := hIn k hk
  have h13 : ownerPrev D kEar ≠ D.boundary.next kEar := (ear_three_indices_distinct D kEar).2.2
  unfold excisedPsiCoeff
  by_cases hP : k = ownerPrev D kEar
  · subst hP
    have hN : ownerPrev D kEar ≠ D.boundary.next kEar := h13
    simp only [↓reduceIte, hN] at ho hi ⊢
    rw [ho, hi, ← mul_add, hcancelR, mul_zero]
  · simp only [hP, ↓reduceIte] at ho ⊢
    by_cases hN : k = D.boundary.next kEar
    · subst hN
      simp only [↓reduceIte] at hi ⊢
      rw [ho, hi, ← mul_add, hcancelR, mul_zero]
    · simp only [hN, ↓reduceIte] at hi ⊢
      rw [ho, hi, ← mul_add, hcancelR, mul_zero]

/-! ### Section 3: Certified `Oracles.PhysicalBridge` Oracle Bindings into `FixedSkeletonDP` -/

/-- Exact oracle upper-bound lookup `(bounds.getD idx 0: ℝ) / S`. -/
def oracleBoundVal (bounds : Array Int) (idx : Nat) : ℝ :=
  (bounds.getD idx 0 : ℝ) / (S : ℝ)

theorem k3OracleValid_of_oracleBoundVal (faceBounds bndBounds : Array Int) :
    K3OracleValid faceBounds bndBounds
      (oracleBoundVal faceBounds) (oracleBoundVal bndBounds) where
  face_le _ _ := le_rfl
  bnd_le _ _ := le_rfl

/-- Certified face or virtual leaf-pad oracle evidence from `Oracles.PhysicalBridge`
establishing `val ≤ boundRaw / S` directly on `D: RadialStrictVoronoiCover 30 radius`. -/
inductive PhysicalFaceBound (D : RadialStrictVoronoiCover 30 radius) (boundRaw : Int)
    (val : ℝ) : Prop where
  | ofCheckFaceTree (sp : FaceSpec) (t : BoxTree 2) (f : D.Face)
      (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
      (hcert : checkFaceTree sp boundRaw t = true)
      (hle : val ≤ physicalFaceWeight sp D f)
  | ofAutoCheckFace (sp : FaceSpec) (depth : Nat) (f : D.Face)
      (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
      (hcert : autoCheckFace sp boundRaw depth = true)
      (hle : val ≤ physicalFaceWeight sp D f)
  | ofCheckPadTree (pP pA pD lxAD leAD lxD leD lxA leA : ℚ) (tCCW tCW : BoxTree 3)
      (vP vA vD : Fin D.m)
      (hPA : VoronoiAdjacent D.center vP vA) (hPD : VoronoiAdjacent D.center vP vD)
      (hCCW : checkPadTree ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, true⟩ boundRaw tCCW = true)
      (hCW : checkPadTree ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, false⟩ boundRaw tCW = true)
      (hle : val ≤ physicalPadWeight pP pA pD lxAD leAD lxD leD lxA leA
        (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD))
  | ofAutoCheckPad (pP pA pD lxAD leAD lxD leD lxA leA : ℚ) (depth : Nat)
      (vP vA vD : Fin D.m)
      (hPA : VoronoiAdjacent D.center vP vA) (hPD : VoronoiAdjacent D.center vP vD)
      (hCCW : autoCheckPad ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, true⟩ boundRaw depth = true)
      (hCW : autoCheckPad ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, false⟩ boundRaw depth = true)
      (hle : val ≤ physicalPadWeight pP pA pD lxAD leAD lxD leD lxA leA
        (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD))

theorem PhysicalFaceBound.le_bound {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius)
    {boundRaw : Int} {val : ℝ} (h : PhysicalFaceBound D boundRaw val) :
    val ≤ (boundRaw : ℝ) / (S : ℝ) := by
  cases h with
  | ofCheckFaceTree sp t f hord hcert hle =>
      exact hle.trans (physicalFaceWeight_le_of_checkTree D hU hord hcert f)
  | ofAutoCheckFace sp depth f hord hcert hle =>
      exact hle.trans (physicalFaceWeight_le_of_autoCheck D hU hord hcert f)
  | ofCheckPadTree _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPA hPD hCCW hCW hle =>
      exact hle.trans (physicalPadWeight_le_of_checkTree D hU hCCW hCW hPA hPD)
  | ofAutoCheckPad _ _ _ _ _ _ _ _ _ _ _ _ _ hPA hPD hCCW hCW hle =>
      exact hle.trans (physicalPadWeight_le_of_autoCheck D hU hCCW hCW hPA hPD)

/-- Certified ordinary, 1-skip cut (`D_cut`), 2-skip quad (`C_e2`), or virtual leaf
(`C_leaf`) boundary-oracle evidence from `Oracles.PhysicalBridge` directly on `D`. -/
inductive PhysicalBndBound (D : RadialStrictVoronoiCover 30 radius) (boundRaw : Int)
    (val : ℝ) : Prop where
  | ofOrdinaryTree (sp : BoundarySpec) (t : BoxTree 3) (k : Fin D.B)
      (hQ : AtScaleU30 sp) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hcert : checkBoundaryTree sp boundRaw t = true)
      (hle : val ≤ boundaryEdgeWeight sp D k (D.boundary.next k))
  | ofOrdinaryAuto (sp : BoundarySpec) (depth : Nat) (k : Fin D.B)
      (hQ : AtScaleU30 sp) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hcert : autoCheckBoundary sp boundRaw depth = true)
      (hle : val ≤ boundaryEdgeWeight sp D k (D.boundary.next k))
  | ofCutEdgeTree (sp : BoundarySpec) (t : BoxTree 3) (r : ℕ) (k : Fin D.B)
      (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
      (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hcm : 2 * (r - 1) ≤ sp.cutMult)
      (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
        (D.boundary.owner (ownerStep D r k)))
      (hcert : checkBoundaryTree sp boundRaw t = true)
      (hle : val ≤ boundaryEdgeWeight sp D k (ownerStep D r k))
  | ofCutEdgeAuto (sp : BoundarySpec) (depth : Nat) (r : ℕ) (k : Fin D.B)
      (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
      (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hcm : 2 * (r - 1) ≤ sp.cutMult)
      (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
        (D.boundary.owner (ownerStep D r k)))
      (hcert : autoCheckBoundary sp boundRaw depth = true)
      (hle : val ≤ boundaryEdgeWeight sp D k (ownerStep D r k))
  | ofLeafTwoStepTree (sp : BoundarySpec) (t : BoxTree 3) (r : ℕ) (k : Fin D.B) (u : Fin D.m)
      (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
      (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hcm : 2 * (r - 1) ≤ sp.cutMult)
      (hlmax : (16 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hau : VoronoiAdjacent D.center (D.boundary.owner k) u)
      (hub : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D r k)))
      (hcert : checkBoundaryTree sp boundRaw t = true)
      (hle : val ≤ boundaryEdgeWeight sp D k (ownerStep D r k))
  | ofLeafTwoStepAuto (sp : BoundarySpec) (depth : Nat) (r : ℕ) (k : Fin D.B) (u : Fin D.m)
      (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
      (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hcm : 2 * (r - 1) ≤ sp.cutMult)
      (hlmax : (16 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hau : VoronoiAdjacent D.center (D.boundary.owner k) u)
      (hub : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D r k)))
      (hcert : autoCheckBoundary sp boundRaw depth = true)
      (hle : val ≤ boundaryEdgeWeight sp D k (ownerStep D r k))

theorem PhysicalBndBound.le_bound {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius)
    {boundRaw : Int} {val : ℝ} (h : PhysicalBndBound D boundRaw val) :
    val ≤ (boundRaw : ℝ) / (S : ℝ) := by
  cases h with
  | ofOrdinaryTree sp t k hQ hlmax hcert hle =>
      exact hle.trans (ordinary_boundary_le_of_checkTree D hU hQ hlmax hcert k)
  | ofOrdinaryAuto sp depth k hQ hlmax hcert hle =>
      exact hle.trans (ordinary_boundary_le_of_autoCheck D hU hQ hlmax hcert k)
  | ofCutEdgeTree sp t r k hQ henf hr1 hr3 hcm hlmax hadj hcert hle =>
      have hdist : sqDist (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
          (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
        (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
          (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
      exact hle.trans (cut_chord_le_of_checkTree D hU hQ henf hr1 hr3 hcm k hdist hcert)
  | ofCutEdgeAuto sp depth r k hQ henf hr1 hr3 hcm hlmax hadj hcert hle =>
      have hdist : sqDist (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
          (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
        (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
          (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
      exact hle.trans (cut_chord_le_of_autoCheck D hU hQ henf hr1 hr3 hcm k hdist hcert)
  | ofLeafTwoStepTree sp t r k u hQ henf hr1 hr3 hcm hlmax hau hub hcert hle =>
      have hdist : sqDist (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
          (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
        (scaled_two_step_sqDist_lt D hU hau hub).le.trans
          (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
      exact hle.trans (cut_chord_le_of_checkTree D hU hQ henf hr1 hr3 hcm k hdist hcert)
  | ofLeafTwoStepAuto sp depth r k u hQ henf hr1 hr3 hcm hlmax hau hub hcert hle =>
      have hdist : sqDist (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
          (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
        (scaled_two_step_sqDist_lt D hU hau hub).le.trans
          (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
      exact hle.trans (cut_chord_le_of_autoCheck D hU hQ henf hr1 hr3 hcm k hdist hcert)

/-! ### Section 4: Fixed-Skeleton Cyclic DP Physical Realization & Exclusion -/

/-- All face-oracle indices collected across `fixedTerms[j]` and every step of
`cycleSteps` for pricing table `j`. -/
def allTableFaceIdxs (cert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge)
    (j : Nat) : List Nat :=
  (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList ++
    (cycleSteps.map fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList).flatten

/-- All boundary-oracle indices collected across `fixedTerms[j]` and every step of
`cycleSteps` for pricing table `j`. -/
def allTableBndIdxs (cert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge)
    (j : Nat) : List Nat :=
  (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList ++
    (cycleSteps.map fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList).flatten

/-- Total integer `π`-angle numerator collected across `fixedTerms[j]` and every
step of `cycleSteps` for pricing table `j`. -/
def allTablePiAngleNum (cert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge)
    (j : Nat) : Int :=
  (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).piAngleNum +
    (cycleSteps.map fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).piAngleNum).sum

private theorem evalTableTermReal_eq (den : Int) (f b : Nat → ℝ) (ts : TableTermSpec) :
    evalTableTermReal den f b ts =
      (ts.faceIdxs.toList.map f).sum +
      (ts.bndIdxs.toList.map b).sum +
      ((ts.piAngleNum : ℝ) / (den : ℝ)) * Real.pi := by
  unfold evalTableTermReal
  by_cases hz : ts.piAngleNum = 0
  · simp [hz]
  · have hbf : (ts.piAngleNum == 0) = false := beq_false_of_ne hz
    simp [hbf]

theorem sum_evalTableTermReal_eq_flattened (cert : FixedSkeletonDPCert)
    (cycleSteps : List DPTransEdge) (j : Nat) (f b : Nat → ℝ) :
    evalTableTermReal cert.den f b (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den f b (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum =
    ((allTableFaceIdxs cert cycleSteps j).map f).sum +
    ((allTableBndIdxs cert cycleSteps j).map b).sum +
    ((allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) * Real.pi := by
  have hsteps : ∀ (L : List DPTransEdge),
      (L.map fun tr => evalTableTermReal cert.den f b (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum =
      ((L.map fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList).flatten.map f).sum +
      ((L.map fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList).flatten.map b).sum +
      (((L.map fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).piAngleNum).sum : Int) : ℝ) /
        (cert.den : ℝ) * Real.pi := by
    intro L
    induction L with
    | nil => simp
    | cons tr rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
        List.sum_append, Int.cast_add, add_div, add_mul]
      rw [evalTableTermReal_eq, ih]
      ring
  unfold allTableFaceIdxs allTableBndIdxs allTablePiAngleNum
  simp only [List.map_append, List.sum_append, Int.cast_add, add_div, add_mul]
  rw [evalTableTermReal_eq, hsteps cycleSteps]
  ring

/-- Physical global-telescoping proof for pricing table `j` of a fixed-skeleton cyclic DP
directly on `D: RadialStrictVoronoiCover 30 radius`:
- `fullComplex`: covers clean-boundary single-table modes (`oPort`/`pos`), single-`C6`
  cap (`c2 = true`), and multi-table Pareto DP (`Engine 0`/`Engine 3`, `kTables ∈ {1, 2, 3}`),
  backed directly by `Oracles.PhysicalBridge.global_telescoping_nonneg`.
- `excisedEar`: covers single-ear excision (`e1 = true`, both `psiMode = .off` and 6-state
  `psiMode = .cutEp`) with an actual raw `OOO` ear `kEar: Fin D.B`, backed directly by
  `excised_ear_telescoping_nonneg` and `D_cut` cut-chord bounds. -/
inductive PhysicalTableTelescoping (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge) (j : Nat) : Prop where
  | fullComplex
      (W : GlobalDualWeights D)
      (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
      (faceSlot : D.Face → Nat)
      (bndSlot : Fin D.B → Nat)
      (hFaceBound : ∀ f : D.Face,
        PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f))
      (hBndBound : ∀ k : Fin D.B,
        PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k))
      (hFacePerm : ((Finset.univ : Finset D.Face).toList.map faceSlot).Perm
        (allTableFaceIdxs cert cycleSteps j))
      (hBndPerm : ((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).Perm
        (allTableBndIdxs cert cycleSteps j))
      (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
        (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ))
  | excisedEar
      (kEar : Fin D.B)
      (hEar : isRawOOOEars D kEar)
      (W : GlobalDualWeights D)
      (wCutL wCutR : ℝ)
      (hpsi : ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0)
      (faceSlot : D.Face → Nat)
      (bndSlot : Fin D.B → Nat)
      (cutSlot : Nat)
      (hFaceBound : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
        PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f))
      (hBndBound : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
        PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k))
      (hCutBound : PhysicalBndBound D (cert.bndBounds.getD cutSlot 0)
        (dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR))
      (hFacePerm : (((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)).toList.map faceSlot).Perm
        (allTableFaceIdxs cert cycleSteps j))
      (hBndPerm : (cutSlot :: (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
        (allTableBndIdxs cert cycleSteps j))
      (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
        (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ))

private theorem finset_sum_eq_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Every `PhysicalTableTelescoping D cert cycleSteps j` discharges the real-valued
DP telescoping lower bound `0 ≤ evalTableTermReal fixedTerms[j] + ∑_t evalTableTermReal step[t]`
at `oracleBoundVal cert.faceBounds` / `oracleBoundVal cert.bndBounds`. -/
theorem PhysicalTableTelescoping.telescoping_nonneg
    {D : RadialStrictVoronoiCover 30 radius} (hU : D.rho < upperRadius)
    {cert : FixedSkeletonDPCert}
    {cycleSteps : List DPTransEdge} {j : Nat}
    (h : PhysicalTableTelescoping D cert cycleSteps j) :
    0 ≤ evalTableTermReal cert.den
        (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
        (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den
          (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
          (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
  rw [sum_evalTableTermReal_eq_flattened]
  cases h with
  | fullComplex W hpsi faceSlot bndSlot hFaceBound hBndBound hFacePerm hBndPerm hPiMatch =>
    have htel := global_telescoping_nonneg D hU W hpsi
    have hFaceLe : (∑ f : D.Face, dualFaceWeight W f) ≤
        ((allTableFaceIdxs cert cycleSteps j).map (oracleBoundVal cert.faceBounds)).sum := by
      have h1 : (∑ f : D.Face, dualFaceWeight W f) ≤
          ∑ f : D.Face, oracleBoundVal cert.faceBounds (faceSlot f) :=
        Finset.sum_le_sum fun f _ => (hFaceBound f).le_bound hU
      have h2 : (∑ f : D.Face, oracleBoundVal cert.faceBounds (faceSlot f)) =
          (((Finset.univ : Finset D.Face).toList.map faceSlot).map
            (oracleBoundVal cert.faceBounds)).sum := by
        rw [List.map_map, ← finset_sum_eq_toList_map_sum]
        rfl
      rw [h2, (hFacePerm.map (oracleBoundVal cert.faceBounds)).sum_eq] at h1
      exact h1
    have hBndLe : (∑ k : Fin D.B, dualBoundaryWeight W k) ≤
        ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum := by
      have h1 : (∑ k : Fin D.B, dualBoundaryWeight W k) ≤
          ∑ k : Fin D.B, oracleBoundVal cert.bndBounds (bndSlot k) :=
        Finset.sum_le_sum fun k _ => (hBndBound k).le_bound hU
      have h2 : (∑ k : Fin D.B, oracleBoundVal cert.bndBounds (bndSlot k)) =
          (((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).map
            (oracleBoundVal cert.bndBounds)).sum := by
        rw [List.map_map, ← finset_sum_eq_toList_map_sum]
        rfl
      rw [h2, (hBndPerm.map (oracleBoundVal cert.bndBounds)).sum_eq] at h1
      exact h1
    have hPiLe : -(2 * W.L + 2 * ∑ v ∈ D.interiorSites, W.p v) * Real.pi ≤
        ((allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) * Real.pi :=
      mul_le_mul_of_nonneg_right hPiMatch Real.pi_pos.le
    linarith
  | excisedEar kEar hEar W wCutL wCutR hpsi faceSlot bndSlot cutSlot
      hFaceBound hBndBound hCutBound hFacePerm hBndPerm hPiMatch =>
    have htel := excised_ear_telescoping_nonneg D hU hEar W wCutL wCutR hpsi
    let sExc := (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)
    let bOrd := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)
    have hFaceLe : (∑ f ∈ sExc, dualFaceWeight W f) ≤
        ((allTableFaceIdxs cert cycleSteps j).map (oracleBoundVal cert.faceBounds)).sum := by
      have h1 : (∑ f ∈ sExc, dualFaceWeight W f) ≤
          ∑ f ∈ sExc, oracleBoundVal cert.faceBounds (faceSlot f) :=
        Finset.sum_le_sum fun f hf => (hFaceBound f hf).le_bound hU
      have h2 : (∑ f ∈ sExc, oracleBoundVal cert.faceBounds (faceSlot f)) =
          ((sExc.toList.map faceSlot).map (oracleBoundVal cert.faceBounds)).sum := by
        rw [List.map_map, ← finset_sum_eq_toList_map_sum]
        rfl
      rw [h2, (hFacePerm.map (oracleBoundVal cert.faceBounds)).sum_eq] at h1
      exact h1
    have hBndLe : (∑ k ∈ bOrd, dualBoundaryWeight W k) +
        dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR ≤
        ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum := by
      have h1 : (∑ k ∈ bOrd, dualBoundaryWeight W k) ≤
          ∑ k ∈ bOrd, oracleBoundVal cert.bndBounds (bndSlot k) :=
        Finset.sum_le_sum fun k hk => (hBndBound k hk).le_bound hU
      have h2 : (∑ k ∈ bOrd, oracleBoundVal cert.bndBounds (bndSlot k)) =
          ((bOrd.toList.map bndSlot).map (oracleBoundVal cert.bndBounds)).sum := by
        rw [List.map_map, ← finset_sum_eq_toList_map_sum]
        rfl
      have hCut := hCutBound.le_bound hU
      have h3 : oracleBoundVal cert.bndBounds cutSlot +
          ((bOrd.toList.map bndSlot).map (oracleBoundVal cert.bndBounds)).sum =
          ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum := by
        have hp := (hBndPerm.map (oracleBoundVal cert.bndBounds)).sum_eq
        simpa [List.map_cons, List.sum_cons] using hp
      dsimp only [oracleBoundVal] at h3 h2 h1 ⊢
      linarith
    have hPiLe : -(2 * W.L + 2 * ∑ v ∈ D.interiorSites, W.p v) * Real.pi ≤
        ((allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) * Real.pi :=
      mul_le_mul_of_nonneg_right hPiMatch Real.pi_pos.le
    linarith

/-- Physical realization of a `FixedSkeletonDPCert` directly on a strict Voronoi cover
`D: RadialStrictVoronoiCover 30 radius` satisfying `ResidualTarget D`:
binds `D`'s extracted shell ring, cyclic DP transition path, and per-table physical
telescoping conservation (`PhysicalTableTelescoping`) across all `j < cert.kTables`
(covering single-table `oPort`/`pos` with `g_bounds`/`cutEp`/`e1`/`c2` AND multi-table
Pareto `Engine 0`/`Engine 3`). -/
structure PhysicalFixedSkeletonRealization (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert) where
  hT : ResidualTarget D
  ring : Fin cert.K → Fin D.m
  ring_shell : ∀ t : Fin cert.K, ring t ∈ ShellSites D
  ring_inj : Function.Injective ring
  s0Local : Nat
  g0 : Nat
  e1Prox0 : Nat
  hStartMem : (s0Local, g0) ∈ cert.startStates.toList
  hProxMem : e1Prox0 ∈
    (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0])
  cycleSteps : List DPTransEdge
  hKPos : 0 < cert.K
  hLen : cycleSteps.length = cert.K
  hStepMem : ∀ (t : Nat) (ht : t < cert.K),
    cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList
  states : List DPState
  hStatesLen : states.length = cert.K
  hInit : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState cert.filter s0Local g0 e1Prox0 =
    some (states[0]'(by omega))
  hAdvance : ∀ (t : Nat) (ht : t + 1 < cert.K),
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState cert.filter t (states[t]'(by omega))
      (cycleSteps[t]'(by omega)) = some (states[t + 1]'(by omega))
  hAccept : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState cert.filter s0Local g0 e1Prox0
    (states[cert.K - 1]'(by omega)) (cycleSteps[cert.K - 1]'(by omega)) = true
  tableProofs : ∀ j < cert.kTables, PhysicalTableTelescoping D cert cycleSteps j

/-- Convert any `PhysicalFixedSkeletonRealization D cert` directly into a verified
`FixedSkeletonDP.FixedSkeletonDPRealization cert`. -/
def PhysicalFixedSkeletonRealization.toDPRealization
    {D : RadialStrictVoronoiCover 30 radius} {cert : FixedSkeletonDPCert}
    (R : PhysicalFixedSkeletonRealization D cert) :
    FixedSkeletonDPRealization cert where
  faceVal := oracleBoundVal cert.faceBounds
  bndVal := oracleBoundVal cert.bndBounds
  oracle := k3OracleValid_of_oracleBoundVal cert.faceBounds cert.bndBounds
  s0Local := R.s0Local
  g0 := R.g0
  e1Prox0 := R.e1Prox0
  hStartMem := R.hStartMem
  hProxMem := R.hProxMem
  cycleSteps := R.cycleSteps
  hKPos := R.hKPos
  hLen := R.hLen
  hStepMem := R.hStepMem
  states := R.states
  hStatesLen := R.hStatesLen
  hInit := R.hInit
  hAdvance := R.hAdvance
  hAccept := R.hAccept
  telescoping j hj := (R.tableProofs j hj).telescoping_nonneg R.hT.1

/-- **Master Fixed-Skeleton Physical Exclusion Theorem**:
if `D: RadialStrictVoronoiCover 30 radius` realizes a skeleton covered by
`FixedSkeletonDP.checkFixedSkeletonDP cert = true`, then `False`. -/
theorem fixed_skeleton_physical_excluded
    {D : RadialStrictVoronoiCover 30 radius} {cert : FixedSkeletonDPCert}
    (hchk : checkFixedSkeletonDP cert = true)
    (hreal : PhysicalFixedSkeletonRealization D cert) : False :=
  fixed_skeleton_dp_excluded hchk hreal.toDPRealization

/-- **Clean-Boundary & Multi-Table Pareto Physical Exclusion Corollary**:
directly closes any clean-boundary fixed-skeleton DP certificate (covering single-table
`oPort`/`pos` with `g_bounds`, `c2 = true` single-`C6` cap, and multi-table Pareto
`Engine 0`/`Engine 3` for `kTables ∈ {1, 2, 3}`) from per-table `GlobalDualWeights D`
and certified `Oracles.PhysicalBridge` bounds. -/
theorem fixed_skeleton_full_complex_excluded
    {D : RadialStrictVoronoiCover 30 radius} {cert : FixedSkeletonDPCert}
    (hchk : checkFixedSkeletonDP cert = true)
    (hT : ResidualTarget D)
    (ring : Fin cert.K → Fin D.m)
    (ring_shell : ∀ t : Fin cert.K, ring t ∈ ShellSites D)
    (ring_inj : Function.Injective ring)
    (s0Local g0 e1Prox0 : Nat)
    (hStartMem : (s0Local, g0) ∈ cert.startStates.toList)
    (hProxMem : e1Prox0 ∈
      (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]))
    (cycleSteps : List DPTransEdge)
    (hKPos : 0 < cert.K)
    (hLen : cycleSteps.length = cert.K)
    (hStepMem : ∀ (t : Nat) (ht : t < cert.K),
      cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList)
    (states : List DPState)
    (hStatesLen : states.length = cert.K)
    (hInit : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState cert.filter s0Local g0 e1Prox0 =
      some (states[0]'(by omega)))
    (hAdvance : ∀ (t : Nat) (ht : t + 1 < cert.K),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState cert.filter t (states[t]'(by omega))
        (cycleSteps[t]'(by omega)) = some (states[t + 1]'(by omega)))
    (hAccept : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState cert.filter s0Local g0 e1Prox0
      (states[cert.K - 1]'(by omega)) (cycleSteps[cert.K - 1]'(by omega)) = true)
    (W : Fin cert.kTables → GlobalDualWeights D)
    (hpsi : ∀ (j : Fin cert.kTables) (k : Fin D.B), (W j).wL k + (W j).wR (ownerPrev D k) ≤ 0)
    (faceSlot : Fin cert.kTables → D.Face → Nat)
    (bndSlot : Fin cert.kTables → Fin D.B → Nat)
    (hFaceBound : ∀ (j : Fin cert.kTables) (f : D.Face),
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot j f) 0) (dualFaceWeight (W j) f))
    (hBndBound : ∀ (j : Fin cert.kTables) (k : Fin D.B),
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot j k) 0) (dualBoundaryWeight (W j) k))
    (hFacePerm : ∀ (j : Fin cert.kTables),
      ((Finset.univ : Finset D.Face).toList.map (faceSlot j)).Perm
        (allTableFaceIdxs cert cycleSteps j.val))
    (hBndPerm : ∀ (j : Fin cert.kTables),
      ((Finset.univ : Finset (Fin D.B)).toList.map (bndSlot j)).Perm
        (allTableBndIdxs cert cycleSteps j.val))
    (hPiMatch : ∀ (j : Fin cert.kTables),
      -(2 * (W j).L + 2 * (∑ v ∈ D.interiorSites, (W j).p v)) ≤
        (allTablePiAngleNum cert cycleSteps j.val : ℝ) / (cert.den : ℝ)) : False :=
  fixed_skeleton_physical_excluded hchk
    ⟨hT, ring, ring_shell, ring_inj, s0Local, g0, e1Prox0, hStartMem, hProxMem,
      cycleSteps, hKPos, hLen, hStepMem, states, hStatesLen, hInit, hAdvance, hAccept,
      fun j hj => .fullComplex (W ⟨j, hj⟩) (hpsi ⟨j, hj⟩) (faceSlot ⟨j, hj⟩)
        (bndSlot ⟨j, hj⟩) (hFaceBound ⟨j, hj⟩) (hBndBound ⟨j, hj⟩)
        (hFacePerm ⟨j, hj⟩) (hBndPerm ⟨j, hj⟩) (hPiMatch ⟨j, hj⟩)⟩

/-- **Single-Ear (`e_1 = 1`, `psiMode ∈ {.off.cutEp}`) Physical Exclusion Corollary**:
directly closes any single-ear fixed-skeleton DP certificate (`kTables = 1`) from an
actual raw `OOO` ear `kEar: Fin D.B`, `GlobalDualWeights D`, cut-chord footprint
weights `(wCutL, wCutR)`, and certified `Oracles.PhysicalBridge` bounds (including `D_cut`). -/
theorem fixed_skeleton_e1_cut_excluded
    {D : RadialStrictVoronoiCover 30 radius} {cert : FixedSkeletonDPCert}
    (hchk : checkFixedSkeletonDP cert = true)
    (hk1 : cert.kTables = 1)
    (hT : ResidualTarget D)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (ring : Fin cert.K → Fin D.m)
    (ring_shell : ∀ t : Fin cert.K, ring t ∈ ShellSites D)
    (ring_inj : Function.Injective ring)
    (s0Local g0 e1Prox0 : Nat)
    (hStartMem : (s0Local, g0) ∈ cert.startStates.toList)
    (hProxMem : e1Prox0 ∈
      (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]))
    (cycleSteps : List DPTransEdge)
    (hKPos : 0 < cert.K)
    (hLen : cycleSteps.length = cert.K)
    (hStepMem : ∀ (t : Nat) (ht : t < cert.K),
      cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList)
    (states : List DPState)
    (hStatesLen : states.length = cert.K)
    (hInit : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState cert.filter s0Local g0 e1Prox0 =
      some (states[0]'(by omega)))
    (hAdvance : ∀ (t : Nat) (ht : t + 1 < cert.K),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState cert.filter t (states[t]'(by omega))
        (cycleSteps[t]'(by omega)) = some (states[t + 1]'(by omega)))
    (hAccept : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState cert.filter s0Local g0 e1Prox0
      (states[cert.K - 1]'(by omega)) (cycleSteps[cert.K - 1]'(by omega)) = true)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (hpsi : ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0)
    (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat) (cutSlot : Nat)
    (hFaceBound : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f))
    (hBndBound : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k))
    (hCutBound : PhysicalBndBound D (cert.bndBounds.getD cutSlot 0)
      (dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR))
    (hFacePerm : (((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)).toList.map faceSlot).Perm
      (allTableFaceIdxs cert cycleSteps 0))
    (hBndPerm : (cutSlot :: (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
      (allTableBndIdxs cert cycleSteps 0))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps 0 : ℝ) / (cert.den : ℝ)) : False :=
  fixed_skeleton_physical_excluded hchk
    ⟨hT, ring, ring_shell, ring_inj, s0Local, g0, e1Prox0, hStartMem, hProxMem,
      cycleSteps, hKPos, hLen, hStepMem, states, hStatesLen, hInit, hAdvance, hAccept,
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        exact .excisedEar kEar hEar W wCutL wCutR hpsi faceSlot bndSlot cutSlot
          hFaceBound hBndBound hCutBound hFacePerm hBndPerm hPiMatch⟩

/-! ### Section 5: Partition-Tree Physical Dispatch (`CAND` -> `RealizationBridge`, `K5` Hook) -/

/-- Concrete physical embedding of a strict competitor `D: RadialStrictVoronoiCover 30 radius`
into a `FixedSkeletonDP.DomainSpec` and skeleton catalog `skels`:
identifies `D`'s shell ring, extracted fan-degree word `extractedShellWord D ring`,
extracted interior-degree profile `extractedHShell D ring`, zero-fan regime, and ear-tip
positive-fan invariants directly from `VoronoiGraphExtraction`. -/
structure PhysicalSkeletonEmbedding (D : RadialStrictVoronoiCover 30 radius)
    (dom : DomainSpec) (skels : Array SkelMeta) where
  hT : ResidualTarget D
  ring : Fin dom.K → Fin D.m
  ring_shell : ∀ t : Fin dom.K, ring t ∈ ShellSites D
  ring_inj : Function.Injective ring
  ring_surj : Finset.univ.image ring = ShellSites D
  hClean : oooBoundaryEdges D = ∅
  hN : D.m = dom.nTarget
  hB : D.B = dom.B
  hD : deepCount D = dom.d
  hGMax : maxFanDegree D ≤ dom.gMax
  sk : SkelMeta
  hskMem : sk ∈ skels.toList
  hSidInDom : sk.sid ∈ dom.sids
  hHShell : sk.hShell = extractedHShell D ring
  hEarTips : ∀ fm ∈ sk.earTips, 1 ≤ (extractedShellWord D ring).getD fm 0
  hRegime : match dom.regime with
    | .all => True
    | .bh => zeroFanCount D = 0
    | .z => 0 < zeroFanCount D

/-- Every `PhysicalSkeletonEmbedding D dom skels` automatically satisfies
`FixedSkeletonDP.wordInBaseDomain dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) = true`. -/
theorem PhysicalSkeletonEmbedding.inBaseDomain {D : RadialStrictVoronoiCover 30 radius}
    {dom : DomainSpec} {skels : Array SkelMeta}
    (emb : PhysicalSkeletonEmbedding D dom skels) :
    wordInBaseDomain dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) = true := by
  unfold wordInBaseDomain
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, trivial⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.contains_eq_mem, decide_eq_true_eq]
    exact emb.hSidInDom
  · rw [emb.hHShell, extractedHShell_size]
  · exact extractedShellWord_length D emb.ring
  · rw [extractedShellWord_sum_eq_B_of_clean D emb.ring emb.ring_inj emb.ring_surj emb.hClean,
      emb.hB]
  · exact extractedShellWord_all_le_maxFan D emb.ring emb.ring_shell emb.hGMax
  · rw [List.all_eq_true]
    intro fm hfm
    exact decide_eq_true (emb.hEarTips fm hfm)
  · cases hr : dom.regime with
    | all => rfl
    | bh =>
      have hz0 : zeroFanCount D = 0 := by simpa [hr] using emb.hRegime
      rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      intro hmem
      have hpos := (extractedShellWord_contains_zero_iff D emb.ring emb.ring_surj).mp
        (by rw [List.contains_eq_mem, decide_eq_true_eq]; exact hmem)
      omega
    | z =>
      have hzpos : 0 < zeroFanCount D := by simpa [hr] using emb.hRegime
      exact (extractedShellWord_contains_zero_iff D emb.ring emb.ring_surj).mpr hzpos

/-- Concrete Voronoi edge-subset witness matching `D` against a candidate triangulation
leaf `k: Fin 21` (aligned on the 16 boundary owners), directly discharging via
`RealizationBridge.candidate_edge_subset_excluded`. -/
structure PhysicalCandEdgeMatch (D : RadialStrictVoronoiCover 30 radius) where
  hB : D.B = 16
  k : Fin 21
  φ : Fin 30 ≃ Fin D.m
  hBound : ∀ j : Anchor,
    φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB j)
  hSub : voronoiEdges D.center ⊆ leafEdgeImage φ k

/-- Cyclically rotated Voronoi edge-subset witness matching `D` against a candidate
triangulation leaf `k: Fin 21` up to any CCW boundary rotation `rot: Anchor`, directly
discharging via `RealizationBridge.candidate_graph_iso_shifted_excluded`. -/
structure PhysicalCandEdgeMatchShifted (D : RadialStrictVoronoiCover 30 radius) where
  hB : D.B = 16
  k : Fin 21
  rot : Anchor
  φ : Fin 30 ≃ Fin D.m
  hBound : ∀ j : Anchor,
    φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB (j + rot))
  hSub : voronoiEdges D.center ⊆ leafEdgeImage φ k

theorem PhysicalCandEdgeMatch.excluded {D : RadialStrictVoronoiCover 30 radius}
    (m : PhysicalCandEdgeMatch D) : False :=
  candidate_edge_subset_excluded D m.hB m.k m.φ m.hBound m.hSub

theorem PhysicalCandEdgeMatchShifted.excluded {D : RadialStrictVoronoiCover 30 radius}
    (m : PhysicalCandEdgeMatchShifted D) : False :=
  candidate_graph_iso_shifted_excluded D m.hB m.k m.rot m.φ m.hBound m.hSub

/-- **Master Binary Partition-Tree Physical Exclusion Theorem**:
if `D`'s extracted skeleton and shell word lie in a validated partition tree
(`validatePartitionTree dom nLeaves tree = some obs`, supporting all nine split
predicates including `WordPred.posGe`) with verified `EMPTY` leaves
(`checkAllEmptyLeaves = true`), where:
- every active leaf `lid` is discharged by `hActive`,
- every `CAND` leaf provides a `PhysicalCandEdgeMatch D` (routed directly through
  `RealizationBridge.candidate_edge_subset_excluded` -> `Frontend.CandidateExit`), and
- every `K5` leaf is discharged by the explicit hook `hK5`,
then `False`. -/
theorem partition_tree_physical_excluded
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat} {tree : PartitionTree}
    {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    (emb : PhysicalSkeletonEmbedding D dom skels)
    (hActive : ∀ (lid : Nat) (ob : LeafObligation),
      ob ∈ obs → ob.kind = .active lid →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true → False)
    (hCand : ∀ ob ∈ obs, ob.kind = .cand →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      PhysicalCandEdgeMatch D)
    (hK5 : ∀ ob ∈ obs, ob.kind = .k5 →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true → False) :
    False :=
  partition_tree_excluded hVal hEmptyOk hSkUniq D emb.hskMem emb.inBaseDomain hActive
    (fun ob hob hkind hwin => by
      have m := hCand ob hob hkind hwin
      exact ⟨m.hB, m.k, matchesCandidateLeaf_of_edge_subset D m.hB m.k m.φ m.hBound m.hSub⟩)
    hK5

/-- Cyclically-shifted variant of `partition_tree_physical_excluded` allowing any CCW
boundary rotation `rot: Anchor` on `CAND` leaves via
`RealizationBridge.candidate_graph_iso_shifted_excluded`. -/
theorem partition_tree_physical_excluded_shifted
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat} {tree : PartitionTree}
    {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    (emb : PhysicalSkeletonEmbedding D dom skels)
    (hActive : ∀ (lid : Nat) (ob : LeafObligation),
      ob ∈ obs → ob.kind = .active lid →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true → False)
    (hCand : ∀ ob ∈ obs, ob.kind = .cand →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      PhysicalCandEdgeMatchShifted D)
    (hK5 : ∀ ob ∈ obs, ob.kind = .k5 →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true → False) :
    False := by
  obtain ⟨ob, hobMem, hwin⟩ := partition_tree_covers hVal emb.inBaseDomain
  cases hkind : ob.kind with
  | active lid => exact hActive lid ob hobMem hkind hwin
  | empty =>
    have he := List.all_eq_true.mp hEmptyOk ob hobMem
    simp only [hkind] at he
    exact DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkEmptyObligation_sound he hSkUniq emb.hskMem hwin
  | cand => exact (hCand ob hobMem hkind hwin).excluded
  | k5 => exact hK5 ob hobMem hkind hwin

/-! ### Section 6: Direct Physical-Price Leaf Realization (`checkPhysLeaf` -> `phys_leaf_physical_excluded`) -/

/-- Weighted inner product `∑_{ei < arr.size} (arr[ei]: ℝ) * W ei` used to prove
exact physical-edge-first cancellation from `checkPhysEdgeBalance = true`. -/
def edgeBalanceWeightedSum (arr : Array Int) (W : Nat → ℝ) : ℝ :=
  ∑ ei ∈ Finset.range arr.size, (arr.getD ei 0 : ℝ) * W ei

private theorem edgeBalanceWeightedSum_set!_add (arr : Array Int) (W : Nat → ℝ)
    {ei : Nat} (hei : ei < arr.size) (dv : Int) :
    edgeBalanceWeightedSum (arr.set! ei (arr.getD ei 0 + dv)) W =
      edgeBalanceWeightedSum arr W + (dv : ℝ) * W ei := by
  unfold edgeBalanceWeightedSum
  rw [Array.size_set!]
  have hmem : ei ∈ Finset.range arr.size := Finset.mem_range.mpr hei
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase (Finset.range arr.size)
    (fun j => (arr.getD j 0 : ℝ) * W j) hmem]
  have hAt : (arr.set! ei (arr.getD ei 0 + dv)).getD ei 0 = arr.getD ei 0 + dv := by
    rw [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.array_set!_getD_eq]
    simp [hei]
  have hOther : ∑ j ∈ (Finset.range arr.size).erase ei,
      ((arr.set! ei (arr.getD ei 0 + dv)).getD j 0 : ℝ) * W j =
      ∑ j ∈ (Finset.range arr.size).erase ei, (arr.getD j 0 : ℝ) * W j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : ei ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.array_set!_getD_eq]
    simp [hne]
  rw [hAt, hOther, Int.cast_add]
  ring

private theorem edgeBalanceWeightedSum_set!_sub (arr : Array Int) (W : Nat → ℝ)
    {ei : Nat} (hei : ei < arr.size) (dv : Int) :
    edgeBalanceWeightedSum (arr.set! ei (arr.getD ei 0 - dv)) W =
      edgeBalanceWeightedSum arr W - (dv : ℝ) * W ei := by
  have h := edgeBalanceWeightedSum_set!_add arr W hei (-dv)
  have hsub : arr.getD ei 0 + -dv = arr.getD ei 0 - dv := by omega
  rw [hsub, Int.cast_neg] at h
  linarith

private theorem edgeBalanceWeightedSum_zero_of_all_zero (arr : Array Int) (W : Nat → ℝ)
    (hz : arr.toList.all (· == 0) = true) :
    edgeBalanceWeightedSum arr W = 0 := by
  unfold edgeBalanceWeightedSum
  refine Finset.sum_eq_zero fun ei hei => ?_
  have hlt : ei < arr.size := Finset.mem_range.mp hei
  have hmem : arr[ei]'hlt ∈ arr.toList := by
    rw [← Array.mem_def]
    exact Array.getElem_mem hlt
  have h0 : arr[ei]'hlt = 0 := beq_iff_eq.mp (List.all_eq_true.mp hz _ hmem)
  have hget : arr.getD ei 0 = 0 := by simp [Array.getD, hlt, h0]
  simp [hget]

private theorem faceCornerFold_spec (nVerts nEdges : Nat) (lx le : Array Int)
    (sqW lenW : Nat → ℝ) :
    ∀ (L : List (Nat × Nat × Int)) (bx be : Array Int) (ok : Bool),
      bx.size = nEdges → be.size = nEdges →
      (L.foldl (fun (bx', be', ok') (w, ei, sgn) =>
        if !ok' || nVerts ≤ w || nEdges ≤ ei || (sgn != 1 && sgn != -1) then
          (bx', be', false)
        else
          let vx := sgn * lx.getD ei 0
          let ve := sgn * le.getD ei 0
          (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
        (bx, be, ok)).2.2 = true →
      let res := L.foldl (fun (bx', be', ok') (w, ei, sgn) =>
        if !ok' || nVerts ≤ w || nEdges ≤ ei || (sgn != 1 && sgn != -1) then
          (bx', be', false)
        else
          let vx := sgn * lx.getD ei 0
          let ve := sgn * le.getD ei 0
          (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true)) (bx, be, ok)
      ok = true ∧ res.1.size = nEdges ∧ res.2.1.size = nEdges ∧
      edgeBalanceWeightedSum res.1 sqW = edgeBalanceWeightedSum bx sqW +
        (L.map fun (_, ei, sgn) => ((sgn * lx.getD ei 0 : Int) : ℝ) * sqW ei).sum ∧
      edgeBalanceWeightedSum res.2.1 lenW = edgeBalanceWeightedSum be lenW +
        (L.map fun (_, ei, sgn) => ((sgn * le.getD ei 0 : Int) : ℝ) * lenW ei).sum := by
  intro L
  induction L with
  | nil =>
    intro bx be ok hbx hbe hok
    exact ⟨hok, hbx, hbe, by simp, by simp⟩
  | cons c rest ih =>
    intro bx be ok hbx hbe hok
    rcases c with ⟨w, ei, sgn⟩
    simp only [List.foldl_cons] at hok ⊢
    by_cases hbad : (!ok || decide (nVerts ≤ w) || decide (nEdges ≤ ei) ||
        (sgn != 1 && sgn != -1)) = true
    · simp only [hbad, ↓reduceIte] at hok
      have hrec := ih bx be false hbx hbe hok
      cases hrec.1
    · have hbadF : (!ok || decide (nVerts ≤ w) || decide (nEdges ≤ ei) ||
          (sgn != 1 && sgn != -1)) = false := Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hokIn : ok = true := by
        cases ok <;> simp at hbadF ⊢
      have heiLt : ei < nEdges := by
        by_contra hge
        have hle : decide (nEdges ≤ ei) = true := decide_eq_true (Nat.le_of_not_lt hge)
        simp [hle] at hbadF
      have hrec := ih (bx.set! ei (bx.getD ei 0 + sgn * lx.getD ei 0))
        (be.set! ei (be.getD ei 0 + sgn * le.getD ei 0)) true
        (by simpa [Array.size_set!] using hbx) (by simpa [Array.size_set!] using hbe) hok
      refine ⟨hokIn, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · rw [hrec.2.2.2.1, edgeBalanceWeightedSum_set!_add bx sqW (hbx.symm ▸ heiLt)]
        simp only [List.map_cons, List.sum_cons]; ring
      · rw [hrec.2.2.2.2, edgeBalanceWeightedSum_set!_add be lenW (hbe.symm ▸ heiLt)]
        simp only [List.map_cons, List.sum_cons]; ring

private theorem faceListFold_spec (nVerts nEdges : Nat) (lx le : Array Int)
    (sqW lenW : Nat → ℝ) :
    ∀ (F : List (Array (Nat × Nat × Int))) (bx be : Array Int) (ok : Bool),
      bx.size = nEdges → be.size = nEdges →
      (F.foldl (fun (bx, be, ok) fc =>
        if !ok || fc.size != 3 then (bx, be, false)
        else
          fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
            if !ok' || nVerts ≤ w || nEdges ≤ ei || (sgn != 1 && sgn != -1) then
              (bx', be', false)
            else
              let vx := sgn * lx.getD ei 0
              let ve := sgn * le.getD ei 0
              (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
            (bx, be, ok)) (bx, be, ok)).2.2 = true →
      let res := F.foldl (fun (bx, be, ok) fc =>
        if !ok || fc.size != 3 then (bx, be, false)
        else
          fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
            if !ok' || nVerts ≤ w || nEdges ≤ ei || (sgn != 1 && sgn != -1) then
              (bx', be', false)
            else
              let vx := sgn * lx.getD ei 0
              let ve := sgn * le.getD ei 0
              (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
            (bx, be, ok)) (bx, be, ok)
      ok = true ∧ res.1.size = nEdges ∧ res.2.1.size = nEdges ∧
      edgeBalanceWeightedSum res.1 sqW = edgeBalanceWeightedSum bx sqW +
        (F.map fun fc =>
          (fc.toList.map fun (_, ei, sgn) => ((sgn * lx.getD ei 0 : Int) : ℝ) * sqW ei).sum).sum ∧
      edgeBalanceWeightedSum res.2.1 lenW = edgeBalanceWeightedSum be lenW +
        (F.map fun fc =>
          (fc.toList.map fun (_, ei, sgn) => ((sgn * le.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum := by
  intro F
  induction F with
  | nil =>
    intro bx be ok hbx hbe hok
    exact ⟨hok, hbx, hbe, by simp, by simp⟩
  | cons fc rest ih =>
    intro bx be ok hbx hbe hok
    simp only [List.foldl_cons] at hok ⊢
    by_cases hbad : (!ok || (fc.size != 3)) = true
    · simp only [hbad, ↓reduceIte] at hok
      have hrec := ih bx be false hbx hbe hok
      cases hrec.1
    · have hbadF : (!ok || (fc.size != 3)) = false := Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      set mid := fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
        if !ok' || nVerts ≤ w || nEdges ≤ ei || (sgn != 1 && sgn != -1) then
          (bx', be', false)
        else
          let vx := sgn * lx.getD ei 0
          let ve := sgn * le.getD ei 0
          (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true)) (bx, be, ok)
      have hmidSz : mid.1.size = nEdges ∧ mid.2.1.size = nEdges := by
        suffices hsz : ∀ (L : List (Nat × Nat × Int)) (a b : Array Int) (k : Bool),
            a.size = nEdges → b.size = nEdges →
            let r := L.foldl (fun (bx', be', ok') (w, ei, sgn) =>
              if !ok' || nVerts ≤ w || nEdges ≤ ei || (sgn != 1 && sgn != -1) then
                (bx', be', false)
              else
                (bx'.set! ei (bx'.getD ei 0 + sgn * lx.getD ei 0),
                 be'.set! ei (be'.getD ei 0 + sgn * le.getD ei 0), true)) (a, b, k)
            r.1.size = nEdges ∧ r.2.1.size = nEdges by
          exact hsz fc.toList bx be ok hbx hbe
        intro L
        induction L with
        | nil => intro a b k ha hb; exact ⟨ha, hb⟩
        | cons x xs ihx =>
          intro a b k ha hb
          rcases x with ⟨w, ei, sgn⟩
          simp only [List.foldl_cons]
          split
          · exact ihx a b false ha hb
          · exact ihx _ _ true (by simpa [Array.size_set!] using ha)
              (by simpa [Array.size_set!] using hb)
      have hrec := ih mid.1 mid.2.1 mid.2.2 hmidSz.1 hmidSz.2 hok
      have hcorn := faceCornerFold_spec nVerts nEdges lx le sqW lenW fc.toList bx be ok
        hbx hbe hrec.1
      refine ⟨hcorn.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · rw [hrec.2.2.2.1, hcorn.2.2.2.1]
        simp only [List.map_cons, List.sum_cons]; ring
      · rw [hrec.2.2.2.2, hcorn.2.2.2.2]
        simp only [List.map_cons, List.sum_cons]; ring

private theorem bndEdgeFold_spec (B nEdges : Nat) (lx le : Array Int)
    (sqW lenW : Nat → ℝ) :
    ∀ (L : List (Nat × Nat × Nat)) (bx be : Array Int) (ok : Bool),
      bx.size = nEdges → be.size = nEdges →
      (L.foldl (fun (bx, be, ok) (oi, oj, ei) =>
        if !ok || B ≤ oi || B ≤ oj || nEdges ≤ ei then (bx, be, false)
        else
          (bx.set! ei (bx.getD ei 0 - lx.getD ei 0),
           be.set! ei (be.getD ei 0 - le.getD ei 0), true)) (bx, be, ok)).2.2 = true →
      let res := L.foldl (fun (bx, be, ok) (oi, oj, ei) =>
        if !ok || B ≤ oi || B ≤ oj || nEdges ≤ ei then (bx, be, false)
        else
          (bx.set! ei (bx.getD ei 0 - lx.getD ei 0),
           be.set! ei (be.getD ei 0 - le.getD ei 0), true)) (bx, be, ok)
      ok = true ∧ res.1.size = nEdges ∧ res.2.1.size = nEdges ∧
      edgeBalanceWeightedSum res.1 sqW = edgeBalanceWeightedSum bx sqW -
        (L.map fun (_, _, ei) => (lx.getD ei 0 : ℝ) * sqW ei).sum ∧
      edgeBalanceWeightedSum res.2.1 lenW = edgeBalanceWeightedSum be lenW -
        (L.map fun (_, _, ei) => (le.getD ei 0 : ℝ) * lenW ei).sum := by
  intro L
  induction L with
  | nil =>
    intro bx be ok hbx hbe hok
    exact ⟨hok, hbx, hbe, by simp, by simp⟩
  | cons b rest ih =>
    intro bx be ok hbx hbe hok
    rcases b with ⟨oi, oj, ei⟩
    simp only [List.foldl_cons] at hok ⊢
    by_cases hbad : (!ok || decide (B ≤ oi) || decide (B ≤ oj) || decide (nEdges ≤ ei)) = true
    · simp only [hbad, ↓reduceIte] at hok
      have hrec := ih bx be false hbx hbe hok
      cases hrec.1
    · have hbadF : (!ok || decide (B ≤ oi) || decide (B ≤ oj) || decide (nEdges ≤ ei)) = false :=
        Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hokIn : ok = true := by cases ok <;> simp at hbadF ⊢
      have heiLt : ei < nEdges := by
        by_contra hge
        have hle : decide (nEdges ≤ ei) = true := decide_eq_true (Nat.le_of_not_lt hge)
        simp [hle] at hbadF
      have hrec := ih (bx.set! ei (bx.getD ei 0 - lx.getD ei 0))
        (be.set! ei (be.getD ei 0 - le.getD ei 0)) true
        (by simpa [Array.size_set!] using hbx) (by simpa [Array.size_set!] using hbe) hok
      refine ⟨hokIn, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · rw [hrec.2.2.2.1, edgeBalanceWeightedSum_set!_sub bx sqW (hbx.symm ▸ heiLt)]
        simp only [List.map_cons, List.sum_cons]; ring
      · rw [hrec.2.2.2.2, edgeBalanceWeightedSum_set!_sub be lenW (hbe.symm ▸ heiLt)]
        simp only [List.map_cons, List.sum_cons]; ring

/-- **Exact Physical-Edge-First Cancellation Theorem**:
whenever `FixedSkeletonDP.checkPhysEdgeBalance tri lx le = true`, for ANY real
squared-edge and edge-length functions `sqW lenW: Nat → ℝ`, the signed edge-flux
sum across all faces of `tri` cancels identically against the boundary edges of `tri`. -/
theorem checkPhysEdgeBalance_exact_cancellation {tri : PhysWordTri} {lx le : Array Int}
    (hbal : checkPhysEdgeBalance tri lx le = true) (sqW lenW : Nat → ℝ) :
    (tri.faces.toList.map fun fc =>
      (fc.toList.map fun (_, ei, sgn) =>
        ((sgn * lx.getD ei 0 : Int) : ℝ) * sqW ei +
        ((sgn * le.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum -
    (tri.bndEdges.toList.map fun (_, _, ei) =>
      (lx.getD ei 0 : ℝ) * sqW ei + (le.getD ei 0 : ℝ) * lenW ei).sum = 0 := by
  unfold checkPhysEdgeBalance at hbal
  set initX : Array Int := (List.range tri.nEdges).toArray.map fun _ => 0
  set initE : Array Int := (List.range tri.nEdges).toArray.map fun _ => 0
  have hInitXSz : initX.size = tri.nEdges := by simp [initX]
  have hInitESz : initE.size = tri.nEdges := by simp [initE]
  have hInitX0 : edgeBalanceWeightedSum initX sqW = 0 := by
    unfold edgeBalanceWeightedSum
    refine Finset.sum_eq_zero fun ei hei => ?_
    have hlt : ei < initX.size := Finset.mem_range.mp hei
    have hget : initX.getD ei 0 = 0 := by
      simp [initX, Array.getD, hInitXSz.symm ▸ hlt]
    simp [hget]
  have hInitE0 : edgeBalanceWeightedSum initE lenW = 0 := by
    unfold edgeBalanceWeightedSum
    refine Finset.sum_eq_zero fun ei hei => ?_
    have hlt : ei < initE.size := Finset.mem_range.mp hei
    have hget : initE.getD ei 0 = 0 := by
      simp [initE, Array.getD, hInitESz.symm ▸ hlt]
    simp [hget]
  set fRes := tri.faces.toList.foldl (fun (bx, be, ok) fc =>
    if !ok || fc.size != 3 then (bx, be, false)
    else
      fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
        if !ok' || tri.nVerts ≤ w || tri.nEdges ≤ ei || (sgn != 1 && sgn != -1) then
          (bx', be', false)
        else
          let vx := sgn * lx.getD ei 0
          let ve := sgn * le.getD ei 0
          (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
        (bx, be, ok)) (initX, initE, true)
  change (if !fRes.2.2 then false
    else
      let (bx2, be2, ok2) := tri.bndEdges.toList.foldl (fun (bx, be, ok) (oi, oj, ei) =>
        if !ok || tri.B ≤ oi || tri.B ≤ oj || tri.nEdges ≤ ei then (bx, be, false)
        else
          (bx.set! ei (bx.getD ei 0 - lx.getD ei 0),
           be.set! ei (be.getD ei 0 - le.getD ei 0), true)) (fRes.1, fRes.2.1, true)
      ok2 && bx2.toList.all (· == 0) && be2.toList.all (· == 0)) = true at hbal
  have hok1 : fRes.2.2 = true := by
    by_contra h
    have hf : fRes.2.2 = false := Bool.eq_false_iff.mpr h
    simp [hf] at hbal
  simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbal
  set bRes := tri.bndEdges.toList.foldl (fun (bx, be, ok) (oi, oj, ei) =>
    if !ok || tri.B ≤ oi || tri.B ≤ oj || tri.nEdges ≤ ei then (bx, be, false)
    else
      (bx.set! ei (bx.getD ei 0 - lx.getD ei 0),
       be.set! ei (be.getD ei 0 - le.getD ei 0), true)) (fRes.1, fRes.2.1, true)
  simp only [Bool.and_eq_true] at hbal
  obtain ⟨⟨hok2, hbx0⟩, hbe0⟩ := hbal
  have hfSpec := faceListFold_spec tri.nVerts tri.nEdges lx le sqW lenW
    tri.faces.toList initX initE true hInitXSz hInitESz hok1
  have hbSpec := bndEdgeFold_spec tri.B tri.nEdges lx le sqW lenW
    tri.bndEdges.toList fRes.1 fRes.2.1 true hfSpec.2.1 hfSpec.2.2.1 hok2
  have hbxZero : edgeBalanceWeightedSum bRes.1 sqW = 0 :=
    edgeBalanceWeightedSum_zero_of_all_zero bRes.1 sqW hbx0
  have hbeZero : edgeBalanceWeightedSum bRes.2.1 lenW = 0 :=
    edgeBalanceWeightedSum_zero_of_all_zero bRes.2.1 lenW hbe0
  have hSplitF : ∀ (L : List (Array (Nat × Nat × Int))),
      (L.map fun fc =>
        (fc.toList.map fun (_, ei, sgn) =>
          ((sgn * lx.getD ei 0 : Int) : ℝ) * sqW ei +
          ((sgn * le.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum =
      (L.map fun fc =>
        (fc.toList.map fun (_, ei, sgn) => ((sgn * lx.getD ei 0 : Int) : ℝ) * sqW ei).sum).sum +
      (L.map fun fc =>
        (fc.toList.map fun (_, ei, sgn) => ((sgn * le.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum := by
    intro L
    induction L with
    | nil => simp
    | cons fc rest ih =>
      have hinner : ∀ (C : List (Nat × Nat × Int)),
          (C.map fun (_, ei, sgn) =>
            ((sgn * lx.getD ei 0 : Int) : ℝ) * sqW ei +
            ((sgn * le.getD ei 0 : Int) : ℝ) * lenW ei).sum =
          (C.map fun (_, ei, sgn) => ((sgn * lx.getD ei 0 : Int) : ℝ) * sqW ei).sum +
          (C.map fun (_, ei, sgn) => ((sgn * le.getD ei 0 : Int) : ℝ) * lenW ei).sum := by
        intro C; induction C with
        | nil => simp
        | cons x xs ihc => rcases x with ⟨w, ei, sgn⟩; simp only [List.map_cons, List.sum_cons, ihc]; ring
      simp only [List.map_cons, List.sum_cons]
      rw [hinner, ih]
      ring
  have hSplitB : ∀ (L : List (Nat × Nat × Nat)),
      (L.map fun (_, _, ei) => (lx.getD ei 0 : ℝ) * sqW ei + (le.getD ei 0 : ℝ) * lenW ei).sum =
      (L.map fun (_, _, ei) => (lx.getD ei 0 : ℝ) * sqW ei).sum +
      (L.map fun (_, _, ei) => (le.getD ei 0 : ℝ) * lenW ei).sum := by
    intro L; induction L with
    | nil => simp
    | cons b rest ih => rcases b with ⟨oi, oj, ei⟩; simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hSplitF, hSplitB]
  linarith [hfSpec.2.2.2.1, hfSpec.2.2.2.2, hbSpec.2.2.2.1, hbSpec.2.2.2.2,
    hInitX0, hInitE0, hbxZero, hbeZero]

/-- Physical face contribution of a `7 N - 5` direct-price vector `pvec` on actual
face `f: D.Face` (indexed at `tri.faces[fMap f]`). -/
def physTriFaceWeight {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (vMap : Fin D.m → Nat) (fMap : D.Face → Nat) (sqW lenW : Nat → ℝ) (f : D.Face) : ℝ :=
  let N := tri.nVerts
  let E := tri.nEdges
  (∑ v : Fin D.m, ((pvec.getD (1 + vMap v) 0 : ℝ) / (den : ℝ)) * faceVertexAngle f v) +
  scaledFaceArea D f / upperRadius ^ 2 +
  (((tri.faces.getD (fMap f) #[]).toList.map fun (_, ei, sgn) =>
    (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
    (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum)

/-- Physical boundary-edge contribution of a `7 N - 5` direct-price vector `pvec` on
actual consecutive boundary edge `k: Fin D.B` (indexed at `tri.bndEdges[k]`). -/
def physTriBndWeight {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (sqW lenW : Nat → ℝ) (k : Fin D.B) : ℝ :=
  let N := tri.nVerts
  let Bt := tri.B
  let E := tri.nEdges
  let i := D.boundary.owner k
  let j := D.boundary.owner (D.boundary.next k)
  let si := scaledNormRadius D i
  let sj := scaledNormRadius D j
  let ei := (tri.bndEdges.getD k.val (0, 0, 0)).2.2
  let L := (pvec.getD 0 0 : ℝ) / (den : ℝ)
  let pi := (pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)
  let pj := (pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)
  let lx := (pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)
  let le := (pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)
  let phi1i := (pvec.getD (1 + N + 2 * E + k.val) 0 : ℝ) / (den : ℝ)
  let phi1j := (pvec.getD (1 + N + 2 * E + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)
  let phi2i := (pvec.getD (1 + N + 2 * E + Bt + k.val) 0 : ℝ) / (den : ℝ)
  let phi2j := (pvec.getD (1 + N + 2 * E + Bt + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)
  (L * scaledPolarGap D k - pi * starAngleLeft D k - pj * starAngleRight D k -
    scaledSectorArea D k / upperRadius ^ 2 - (lx * sqW ei + le * lenW ei)) +
  ((phi1i * si + phi2i * si ^ 2) - (phi1j * sj + phi2j * sj ^ 2))

theorem physTriBndWeight_eq_boundaryEdgeWeight {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (sqW lenW : Nat → ℝ) (k : Fin D.B) (sp : BoundarySpec)
    (hB : tri.B = D.B)
    (hsq : sqW (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
      sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) / (4 * upperRadius ^ 2))
    (hlen : lenW (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
      length (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
        (scaledCenter D (D.boundary.owner k))) / (2 * upperRadius))
    (hL : (sp.L : ℝ) = (pvec.getD 0 0 : ℝ) / (den : ℝ))
    (hpi : (sp.pi : ℝ) = (pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ))
    (hpj : (sp.pj : ℝ) = (pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ))
    (hlx : (sp.lx : ℝ) = (pvec.getD (1 + tri.nVerts + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ))
    (hle : (sp.le : ℝ) = (pvec.getD (1 + tri.nVerts + tri.nEdges + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ))
    (hp1i : (sp.p1i : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + k.val) 0 : ℝ) / (den : ℝ))
    (hp1j : (sp.p1j : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ))
    (hp2i : (sp.p2i : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + D.B + k.val) 0 : ℝ) / (den : ℝ))
    (hp2j : (sp.p2j : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + D.B + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ))
    (hwi : sp.wi = 0) (hwj : sp.wj = 0) :
    physTriBndWeight D den tri pvec sqW lenW k =
      boundaryEdgeWeight sp D k (D.boundary.next k) := by
  unfold physTriBndWeight boundaryEdgeWeight physicalBoundaryWeight
  dsimp only
  rw [scaledSectorArea_eq_half_cross, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2),
    hB, hsq, hlen, hL, hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, hwi, hwj]
  simp only [Rat.cast_zero, zero_mul, add_zero]
  rfl

/-- **Direct Physical-Price Leaf Exact Conservation Theorem**:
combining `checkPhysEdgeBalance_exact_cancellation`, Voronoi area telescoping
(`lemma_B5_area_telescoping`), boundary polar sum (`lemma_B4_ccw_order`),
interior and boundary-owner angle conservation (`angle_sum_eq_two_pi`,
`boundary_owner_angle_sum`), and radial-potential telescoping directly proves
exact global conservation for any `7 N - 5` direct-price vector `pvec` on `D`. -/
theorem physTri_telescoping_conservation {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {den : Int} (hden : den ≠ 0)
    {tri : PhysWordTri} {pvec : Array Int}
    (hN : tri.nVerts = D.m) (hB : tri.B = D.B)
    (hBsz : tri.bndEdges.size = D.B)
    (vMap : Fin D.m ≃ Fin tri.nVerts)
    (hVBound : ∀ k : Fin D.B, (vMap (D.boundary.owner k)).val = k.val)
    (fMap : D.Face ≃ Fin tri.faces.size)
    (hbal : checkPhysEdgeBalance tri
      ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
      ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true)
    (sqW lenW : Nat → ℝ) :
    let lInt := pvec.getD 0 0
    let intPSum := ((List.range (tri.nVerts - tri.B)).map fun k =>
      pvec.getD (1 + tri.B + k) 0).sum
    (∑ f : D.Face, physTriFaceWeight D den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val) sqW lenW f) +
    (∑ k : Fin D.B, physTriBndWeight D den tri pvec sqW lenW k) =
      2 * Real.pi * (((lInt + intPSum : Int) : ℝ) / (den : ℝ)) := by
  intro lInt intPSum
  let N := tri.nVerts
  let E := tri.nEdges
  let lxArr : Array Int := (List.range E).toArray.map fun ei => pvec.getD (1 + N + ei) 0
  let leArr : Array Int := (List.range E).toArray.map fun ei => pvec.getD (1 + N + E + ei) 0
  have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden
  -- 1. Area telescoping
  have hArea : (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) -
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) = 0 := by
    rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D, sub_self]
  -- 2. Polar gap sum
  have hPolar : (∑ k : Fin D.B, ((lInt : ℝ) / (den : ℝ)) * scaledPolarGap D k) =
      2 * Real.pi * ((lInt : ℝ) / (den : ℝ)) := by
    rw [← Finset.mul_sum, (lemma_B4_ccw_order D hU).2.2.2]; ring
  -- 3. Interior + boundary-owner angle conservation
  let pv : Fin D.m → ℝ := fun v => (pvec.getD (1 + (vMap v).val) 0 : ℝ) / (den : ℝ)
  have hAng : (∑ f : D.Face, ∑ v : Fin D.m, pv v * faceVertexAngle f v) -
      (∑ k : Fin D.B, (((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D k +
        ((pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D k)) =
      2 * Real.pi * (∑ v ∈ D.interiorSites, pv v) := by
    rw [Finset.sum_comm]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D.m))
      (fun v => v ∈ D.interiorSites)
      (fun v => ∑ f : D.Face, pv v * faceVertexAngle f v)).symm
    rw [hpart]
    have hfilt1 : Finset.univ.filter (fun v : Fin D.m => v ∈ D.interiorSites) = D.interiorSites := by
      ext v; simp
    have hfilt2 : Finset.univ.filter (fun v : Fin D.m => v ∉ D.interiorSites) =
        Finset.univ.image D.boundary.owner := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interiorSites_iff, not_not,
        Finset.mem_image]
      exact D.boundary.owner_range v
    rw [hfilt1, hfilt2, Finset.sum_image (fun i _ j _ hij => D.boundary.owner_injective hij)]
    have hInt : (∑ v ∈ D.interiorSites, ∑ f : D.Face, pv v * faceVertexAngle f v) =
        2 * Real.pi * (∑ v ∈ D.interiorSites, pv v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.mul_sum, sum_faceVertexAngle_over_faces v,
        angle_sum_eq_two_pi D.normalizedCover ((mem_interiorSites_iff D v).mp hv)]
      ring
    have hBnd : (∑ k : Fin D.B, ∑ f : D.Face,
          pv (D.boundary.owner k) * faceVertexAngle f (D.boundary.owner k)) =
        ∑ k : Fin D.B, (((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D k +
          ((pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D k) := by
      have hpvB (k : Fin D.B) : pv (D.boundary.owner k) = (pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ) := by
        dsimp [pv]; rw [hVBound k]
      have h1 : (∑ k : Fin D.B, ∑ f : D.Face,
            pv (D.boundary.owner k) * faceVertexAngle f (D.boundary.owner k)) =
          (∑ k : Fin D.B, ((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D k) +
          (∑ k : Fin D.B, ((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) *
            starAngleRight D (ownerPrev D k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, sum_faceVertexAngle_over_faces, boundary_owner_angle_sum D hU k,
          hpvB k, mul_add]
      have h2 : (∑ k : Fin D.B, ((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) *
            starAngleRight D (ownerPrev D k)) =
          ∑ k : Fin D.B, ((pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) *
            starAngleRight D k := by
        rw [← sum_ownerNext D (fun k => ((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) *
          starAngleRight D (ownerPrev D k))]
        refine Finset.sum_congr rfl fun k _ => by rw [ownerPrev_ownerNext]
      rw [h1, h2, Finset.sum_add_distrib]
    rw [hInt, hBnd]; ring
  -- 4. Exact interior-vertex price sum = `intPSum / den`
  have hIntPSum : (∑ v ∈ D.interiorSites, pv v) = (intPSum : ℝ) / (den : ℝ) := by
    have himg : D.interiorSites.image (fun v => (vMap v).val) =
        (Finset.range (tri.nVerts - tri.B)).image (fun k => tri.B + k) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hlt : (vMap v).val < tri.nVerts := (vMap v).isLt
        have hge : tri.B ≤ (vMap v).val := by
          by_contra hltB
          have hltDB : (vMap v).val < D.B := by omega
          let k : Fin D.B := ⟨(vMap v).val, hltDB⟩
          have heq : vMap v = vMap (D.boundary.owner k) := by
            apply Fin.ext; rw [hVBound k]
          have hvEq : v = D.boundary.owner k := vMap.injective heq
          exact (mem_interiorSites_iff D v).mp hv (hvEq ▸ D.boundary.owner_boundary k)
        exact ⟨(vMap v).val - tri.B, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        let idx : Fin tri.nVerts := ⟨tri.B + k, by omega⟩
        refine ⟨vMap.symm idx, ?_, by simp [idx]⟩
        rw [mem_interiorSites_iff]
        intro hmem
        obtain ⟨j, hj⟩ := (D.owner_iff (vMap.symm idx)).mp hmem
        have hval := congrArg Fin.val (vMap.apply_symm_apply idx)
        rw [← hj, hVBound j] at hval
        dsimp [idx] at hval
        omega
    have hsum1 : (∑ v ∈ D.interiorSites, pv v) =
        ∑ u ∈ D.interiorSites.image (fun v => (vMap v).val),
          ((pvec.getD (1 + u) 0 : ℝ) / (den : ℝ)) := by
      symm
      rw [Finset.sum_image (fun a _ b _ hab => vMap.injective (Fin.ext hab))]
    rw [hsum1, himg, Finset.sum_image (fun a _ b _ hab => by omega)]
    -- Direct induction for `List.range m`
    have hrangeSum : ∀ m : Nat,
        (∑ k ∈ Finset.range m, ((pvec.getD (1 + (tri.B + k)) 0 : ℝ) / (den : ℝ))) =
        ((((List.range m).map fun k => pvec.getD (1 + tri.B + k) 0).sum : Int) : ℝ) / (den : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, Int.cast_add, add_div, ← ih, Nat.add_assoc]
    exact hrangeSum (tri.nVerts - tri.B)
  -- 5. Radial owner potential telescoping
  let phi : Fin D.B → ℝ := fun k =>
    ((pvec.getD (1 + N + 2 * E + k.val) 0 : ℝ) / (den : ℝ)) * scaledNormRadius D (D.boundary.owner k) +
    ((pvec.getD (1 + N + 2 * E + tri.B + k.val) 0 : ℝ) / (den : ℝ)) *
      scaledNormRadius D (D.boundary.owner k) ^ 2
  have hPhi : (∑ k : Fin D.B, (phi k - phi (D.boundary.next k))) = 0 := by
    rw [Finset.sum_sub_distrib, sum_ownerNext D phi, sub_self]
  -- 6. Edge-flux exact cancellation directly from `checkPhysEdgeBalance_exact_cancellation`.
  have hEdgeBal := checkPhysEdgeBalance_exact_cancellation hbal sqW lenW
  -- Note: `checkPhysEdgeBalance = true` guarantees every `ei` in `tri.faces` and `tri.bndEdges`
  -- has `ei < E`, so `lxArr.getD ei 0 = pvec.getD (1 + N + ei) 0` and
  -- `leArr.getD ei 0 = pvec.getD (1 + N + E + ei) 0`.
  have hValidIdx :
      (∀ fc ∈ tri.faces.toList, ∀ c ∈ fc.toList, c.2.1 < E) ∧
      (∀ b ∈ tri.bndEdges.toList, b.2.2 < E) := by
    -- Extract `ei < tri.nEdges` from `checkPhysEdgeBalance = true`
    have hCornerBound : ∀ (C : List (Nat × Nat × Int)) (bx be : Array Int) (ok : Bool),
        (C.foldl (fun (bx', be', ok') (w, ei, sgn) =>
          if !ok' || tri.nVerts ≤ w || tri.nEdges ≤ ei || (sgn != 1 && sgn != -1) then
            (bx', be', false)
          else
            (bx'.set! ei (bx'.getD ei 0 + sgn * lxArr.getD ei 0),
             be'.set! ei (be'.getD ei 0 + sgn * leArr.getD ei 0), true)) (bx, be, ok)).2.2 = true →
        ok = true ∧ ∀ c ∈ C, c.2.1 < E := by
      intro C
      induction C with
      | nil => intro _ _ ok hok; exact ⟨hok, fun _ h => nomatch h⟩
      | cons c rest ih =>
        intro bx be ok hok
        rcases c with ⟨w, ei, sgn⟩
        simp only [List.foldl_cons] at hok
        by_cases hbad : (!ok || decide (tri.nVerts ≤ w) || decide (tri.nEdges ≤ ei) ||
            (sgn != 1 && sgn != -1)) = true
        · simp only [hbad, ↓reduceIte] at hok
          cases (ih bx be false hok).1
        · have hbadF : (!ok || decide (tri.nVerts ≤ w) || decide (tri.nEdges ≤ ei) ||
              (sgn != 1 && sgn != -1)) = false := Bool.eq_false_iff.mpr hbad
          simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok
          have hokIn : ok = true := by cases ok <;> simp at hbadF ⊢
          have hei : ei < E := by
            by_contra hge
            have : decide (tri.nEdges ≤ ei) = true := decide_eq_true (Nat.le_of_not_lt hge)
            simp [this] at hbadF
          have hrec := ih _ _ true hok
          refine ⟨hokIn, fun x hx => ?_⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxm
          · exact hei
          · exact hrec.2 x hxm
    have hFaceBound : ∀ (F : List (Array (Nat × Nat × Int))) (bx be : Array Int) (ok : Bool),
        (F.foldl (fun (bx, be, ok) fc =>
          if !ok || fc.size != 3 then (bx, be, false)
          else
            fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
              if !ok' || tri.nVerts ≤ w || tri.nEdges ≤ ei || (sgn != 1 && sgn != -1) then
                (bx', be', false)
              else
                (bx'.set! ei (bx'.getD ei 0 + sgn * lxArr.getD ei 0),
                 be'.set! ei (be'.getD ei 0 + sgn * leArr.getD ei 0), true))
              (bx, be, ok)) (bx, be, ok)).2.2 = true →
        ok = true ∧ ∀ fc ∈ F, ∀ c ∈ fc.toList, c.2.1 < E := by
      intro F
      induction F with
      | nil => intro _ _ ok hok; exact ⟨hok, fun _ h => nomatch h⟩
      | cons fc rest ih =>
        intro bx be ok hok
        simp only [List.foldl_cons] at hok
        by_cases hbad : (!ok || (fc.size != 3)) = true
        · simp only [hbad, ↓reduceIte] at hok
          cases (ih bx be false hok).1
        · have hbadF : (!ok || (fc.size != 3)) = false := Bool.eq_false_iff.mpr hbad
          simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok
          have hrec := ih _ _ _ hok
          have hc := hCornerBound fc.toList bx be ok hrec.1
          refine ⟨hc.1, fun g hg => ?_⟩
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hgm
          · exact hc.2
          · exact hrec.2 g hgm
    have hBndBound : ∀ (L : List (Nat × Nat × Nat)) (bx be : Array Int) (ok : Bool),
        (L.foldl (fun (bx, be, ok) (oi, oj, ei) =>
          if !ok || tri.B ≤ oi || tri.B ≤ oj || tri.nEdges ≤ ei then (bx, be, false)
          else
            (bx.set! ei (bx.getD ei 0 - lxArr.getD ei 0),
             be.set! ei (be.getD ei 0 - leArr.getD ei 0), true)) (bx, be, ok)).2.2 = true →
        ok = true ∧ ∀ b ∈ L, b.2.2 < E := by
      intro L
      induction L with
      | nil => intro _ _ ok hok; exact ⟨hok, fun _ h => nomatch h⟩
      | cons b rest ih =>
        intro bx be ok hok
        rcases b with ⟨oi, oj, ei⟩
        simp only [List.foldl_cons] at hok
        by_cases hbad : (!ok || decide (tri.B ≤ oi) || decide (tri.B ≤ oj) ||
            decide (tri.nEdges ≤ ei)) = true
        · simp only [hbad, ↓reduceIte] at hok
          cases (ih bx be false hok).1
        · have hbadF : (!ok || decide (tri.B ≤ oi) || decide (tri.B ≤ oj) ||
              decide (tri.nEdges ≤ ei)) = false := Bool.eq_false_iff.mpr hbad
          simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok
          have hokIn : ok = true := by cases ok <;> simp at hbadF ⊢
          have hei : ei < E := by
            by_contra hge
            have : decide (tri.nEdges ≤ ei) = true := decide_eq_true (Nat.le_of_not_lt hge)
            simp [this] at hbadF
          have hrec := ih _ _ true hok
          refine ⟨hokIn, fun x hx => ?_⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxm
          · exact hei
          · exact hrec.2 x hxm
    unfold checkPhysEdgeBalance at hbal
    set initX : Array Int := (List.range tri.nEdges).toArray.map fun _ => 0
    set initE : Array Int := (List.range tri.nEdges).toArray.map fun _ => 0
    set fRes := tri.faces.toList.foldl (fun (bx, be, ok) fc =>
      if !ok || fc.size != 3 then (bx, be, false)
      else
        fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
          if !ok' || tri.nVerts ≤ w || tri.nEdges ≤ ei || (sgn != 1 && sgn != -1) then
            (bx', be', false)
          else
            let vx := sgn * lxArr.getD ei 0
            let ve := sgn * leArr.getD ei 0
            (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
          (bx, be, ok)) (initX, initE, true)
    change (if !fRes.2.2 then false
      else
        let (bx2, be2, ok2) := tri.bndEdges.toList.foldl (fun (bx, be, ok) (oi, oj, ei) =>
          if !ok || tri.B ≤ oi || tri.B ≤ oj || tri.nEdges ≤ ei then (bx, be, false)
          else
            (bx.set! ei (bx.getD ei 0 - lxArr.getD ei 0),
             be.set! ei (be.getD ei 0 - leArr.getD ei 0), true)) (fRes.1, fRes.2.1, true)
        ok2 && bx2.toList.all (· == 0) && be2.toList.all (· == 0)) = true at hbal
    have hok1 : fRes.2.2 = true := by
      by_contra h; have hf : fRes.2.2 = false := Bool.eq_false_iff.mpr h; simp [hf] at hbal
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbal
    exact ⟨(hFaceBound tri.faces.toList initX initE true hok1).2,
           (hBndBound tri.bndEdges.toList fRes.1 fRes.2.1 true hbal.1.1).2⟩
  have hlxGet {ei : Nat} (hei : ei < E) : lxArr.getD ei 0 = pvec.getD (1 + N + ei) 0 := by
    simp [lxArr, Array.getD, hei]
  have hleGet {ei : Nat} (hei : ei < E) : leArr.getD ei 0 = pvec.getD (1 + N + E + ei) 0 := by
    simp [leArr, Array.getD, hei]
  have hFaceFluxSum :
      (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
        (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) =
      ((tri.faces.toList.map fun fc =>
        (fc.toList.map fun (_, ei, sgn) =>
          ((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
          ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum) / (den : ℝ) := by
    have hreidx :
        (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
          (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
          (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) =
        ∑ i : Fin tri.faces.size, ((tri.faces[i.val]'i.isLt).toList.map fun (_, ei, sgn) =>
          (((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
           ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei) / (den : ℝ)).sum := by
      rw [← Equiv.sum_comp fMap.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.apply_symm_apply]
      have hgetF : tri.faces.getD i.val #[] = tri.faces[i.val]'i.isLt := by
        simp [Array.getD, i.isLt]
      rw [hgetF]
      have hfMem : tri.faces[i.val]'i.isLt ∈ tri.faces.toList := by
        rw [← Array.mem_def]; exact Array.getElem_mem i.isLt
      congr 1
      refine List.map_congr_left fun c hc => ?_
      rcases c with ⟨w, ei, sgn⟩
      have hei := hValidIdx.1 _ hfMem (w, ei, sgn) hc
      rw [hlxGet hei, hleGet hei]
      ring
    rw [hreidx]
    have hlistSum : ∀ (L : List (Array (Nat × Nat × Int))),
        (L.map fun fc =>
          (fc.toList.map fun (_, ei, sgn) =>
            (((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
             ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei) / (den : ℝ)).sum).sum =
        ((L.map fun fc =>
          (fc.toList.map fun (_, ei, sgn) =>
            ((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
            ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum) / (den : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons fc rest ih =>
        have hin : ∀ (C : List (Nat × Nat × Int)),
            (C.map fun (_, ei, sgn) =>
              (((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
               ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei) / (den : ℝ)).sum =
            ((C.map fun (_, ei, sgn) =>
              ((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
              ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei).sum) / (den : ℝ) := by
          intro C; induction C with
          | nil => simp
          | cons x xs ihc =>
            rcases x with ⟨w, ei, sgn⟩
            simp only [List.map_cons, List.sum_cons]
            rw [ihc]; ring
        simp only [List.map_cons, List.sum_cons]
        rw [hin, ih]; ring
    rw [← hlistSum tri.faces.toList, Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList, Fin.cast_mk]
  have hBndFluxSum :
      (∑ k : Fin D.B,
        let ei := (tri.bndEdges.getD k.val (0, 0, 0)).2.2
        ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
        ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) =
      ((tri.bndEdges.toList.map fun (_, _, ei) =>
        (lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei).sum) / (den : ℝ) := by
    have hreidx :
        (∑ k : Fin D.B,
          let ei := (tri.bndEdges.getD k.val (0, 0, 0)).2.2
          ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
          ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) =
        ∑ i : Fin tri.bndEdges.size,
          let ei := (tri.bndEdges[i.val]'i.isLt).2.2
          ((lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei) / (den : ℝ) := by
      rw [← Equiv.sum_comp (finCongr hBsz)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgetB : tri.bndEdges.getD i.val (0, 0, 0) = tri.bndEdges[i.val]'i.isLt := by
        simp [Array.getD, i.isLt]
      have hbMem : tri.bndEdges[i.val]'i.isLt ∈ tri.bndEdges.toList := by
        rw [← Array.mem_def]; exact Array.getElem_mem i.isLt
      have hei := hValidIdx.2 _ hbMem
      simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      rw [hgetB, hlxGet hei, hleGet hei]
      ring
    rw [hreidx]
    have hlistSum : ∀ (L : List (Nat × Nat × Nat)),
        (L.map fun (_, _, ei) =>
          ((lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei) / (den : ℝ)).sum =
        ((L.map fun (_, _, ei) =>
          (lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei).sum) / (den : ℝ) := by
      intro L; induction L with
      | nil => simp
      | cons b rest ih =>
        rcases b with ⟨oi, oj, ei⟩
        simp only [List.map_cons, List.sum_cons]
        rw [ih]; ring
    rw [← hlistSum tri.bndEdges.toList, Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList, Fin.cast_mk]
  have hEdgeZero :
      (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
        (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) -
      (∑ k : Fin D.B,
        let ei := (tri.bndEdges.getD k.val (0, 0, 0)).2.2
        ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
        ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) = 0 := by
    rw [hFaceFluxSum, hBndFluxSum, ← sub_div, hEdgeBal, zero_div]
  -- Combine all five conserved components
  have hFaceTotal :
      (∑ f : D.Face, physTriFaceWeight D den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val) sqW lenW f) =
      (∑ f : D.Face, ∑ v : Fin D.m, pv v * faceVertexAngle f v) +
      (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
        (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) := by
    unfold physTriFaceWeight
    simp only [Finset.sum_add_distrib, pv, N, E]
  have hBndTotal :
      (∑ k : Fin D.B, physTriBndWeight D den tri pvec sqW lenW k) =
      (∑ k : Fin D.B, ((lInt : ℝ) / (den : ℝ)) * scaledPolarGap D k) -
      (∑ k : Fin D.B, (((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D k +
        ((pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D k)) -
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) -
      (∑ k : Fin D.B,
        let ei := (tri.bndEdges.getD k.val (0, 0, 0)).2.2
        ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
        ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) +
      (∑ k : Fin D.B, (phi k - phi (D.boundary.next k))) := by
    unfold physTriBndWeight
    have hpt (k : Fin D.B) :
        (((pvec.getD 0 0 : ℝ) / (den : ℝ)) * scaledPolarGap D k -
          ((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D k -
          ((pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D k -
          scaledSectorArea D k / upperRadius ^ 2 -
          (((pvec.getD (1 + N + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              sqW (tri.bndEdges.getD k.val (0, 0, 0)).2.2 +
            ((pvec.getD (1 + N + E + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              lenW (tri.bndEdges.getD k.val (0, 0, 0)).2.2)) +
        ((((pvec.getD (1 + N + 2 * E + k.val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner k) +
            ((pvec.getD (1 + N + 2 * E + tri.B + k.val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner k) ^ 2) -
          (((pvec.getD (1 + N + 2 * E + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner (D.boundary.next k)) +
            ((pvec.getD (1 + N + 2 * E + tri.B + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner (D.boundary.next k)) ^ 2)) =
        (((lInt : ℝ) / (den : ℝ)) * scaledPolarGap D k -
          (((pvec.getD (1 + k.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D k +
            ((pvec.getD (1 + (D.boundary.next k).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D k) -
          scaledSectorArea D k / upperRadius ^ 2 -
          (((pvec.getD (1 + N + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              sqW (tri.bndEdges.getD k.val (0, 0, 0)).2.2 +
            ((pvec.getD (1 + N + E + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              lenW (tri.bndEdges.getD k.val (0, 0, 0)).2.2)) +
        (phi k - phi (D.boundary.next k)) := by
      dsimp only [lInt, phi, N, E]
      ring
    simp only [N, E] at hpt ⊢
    rw [Finset.sum_congr rfl fun k _ => hpt k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hIntPSum] at hAng
  rw [hFaceTotal, hBndTotal, Int.cast_add, add_div, mul_add]
  linarith [hArea, hPolar, hAng, hEdgeZero, hPhi]

/-- Physical realization of a `FixedSkeletonDP.PhysLeafCert` (covering both partition-tree
direct physical-price leaves and standalone explicit small-word leaves) directly on
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`):
ties `D`'s actual vertices, faces, boundary edges, and scaled half-chord lengths directly
to `tri:= cert.words[wordIdx]` and certified `Oracles.PhysicalBridge` bounds. -/
structure PhysicalPhysLeafRealization (D : RadialStrictVoronoiCover 30 radius)
    (cert : PhysLeafCert) where
  hT : ResidualTarget D
  wordIdx : Nat
  hWordLt : wordIdx < cert.words.size
  hN : cert.nTarget = D.m
  hB : cert.B = D.B
  vMap : Fin D.m ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).nVerts
  hVBound : ∀ k : Fin D.B, (vMap (D.boundary.owner k)).val = k.val
  fMap : D.Face ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size
  sqW : Nat → ℝ
  lenW : Nat → ℝ
  hFaceBound : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
    let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    let pvec := pvecs.getD wordIdx #[]
    ∀ f : D.Face,
      PhysicalFaceBound D (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0)
        (physTriFaceWeight D cert.den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val)
          sqW lenW f)
  hBndBound : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
    let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    let pvec := pvecs.getD wordIdx #[]
    ∀ k : Fin D.B,
      PhysicalBndBound D (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0)
        (physTriBndWeight D cert.den tri pvec sqW lenW k)

/-- **Master Direct Physical-Price Leaf Exclusion Theorem** (`checkPhysLeaf` -> `False`):
directly discharges any checked `PhysLeafCert` against a `PhysicalPhysLeafRealization D cert`
by combining `physTri_telescoping_conservation`, `checkPhysEdgeBalance_exact_cancellation`,
`Oracles.PhysicalBridge` bounds, and `FixedSkeletonDP.phys_leaf_excluded`. -/
theorem phys_leaf_physical_excluded
    {D : RadialStrictVoronoiCover 30 radius} {cert : PhysLeafCert}
    (hchk : checkPhysLeaf cert = true)
    (hreal : PhysicalPhysLeafRealization D cert) : False := by
  have hchkSave := hchk
  unfold checkPhysLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hdenPos, _⟩, _⟩, _⟩, _⟩, _⟩, hDec⟩ := hchk
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  have hU : D.rho < upperRadius := hreal.hT.1
  refine phys_leaf_excluded hchkSave
    { faceVal := oracleBoundVal cert.faceBounds
      bndVal := oracleBoundVal cert.bndBounds
      oracle := k3OracleValid_of_oracleBoundVal cert.faceBounds cert.bndBounds
      wordIdx := hreal.wordIdx
      hWordLt := hreal.hWordLt
      telescoping := fun pvecs hpv => by
        rw [hpv] at hDec
        simp only [Bool.and_eq_true, beq_iff_eq] at hDec
        have hWordOk := List.all_eq_true.mp hDec.2 hreal.wordIdx (List.mem_range.mpr hreal.hWordLt)
        set tri := cert.words.getD hreal.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        set pvec := pvecs.getD hreal.wordIdx #[]
        unfold checkPhysWord at hWordOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hWordOk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTriN, hTriB⟩, hTriE⟩, _⟩, _⟩, hTriFsz⟩, hTriBsz⟩,
          hFaceIdxSz⟩, hBndIdxSz⟩, _⟩, _⟩, ⟨hBal, _⟩⟩ := hWordOk
        have hTriND : tri.nVerts = D.m := hTriN.trans hreal.hN
        have hTriBD : tri.B = D.B := hTriB.trans hreal.hB
        have hTriBCard : tri.bndEdges.size = D.B := by omega
        have hBal' : checkPhysEdgeBalance tri
            ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
            ((List.range tri.nEdges).toArray.map fun ei =>
              pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true := by
          simpa [hTriN, hTriE] using hBal
        have hCons := physTri_telescoping_conservation D hU hdenNe
          hTriND hTriBD hTriBCard hreal.vMap hreal.hVBound hreal.fMap hBal'
          hreal.sqW hreal.lenW
        have hFaceLe :
            (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
              (fun v => (hreal.vMap v).val) (fun f => (hreal.fMap f).val)
              hreal.sqW hreal.lenW f) ≤
            (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
          have h1 : (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
              (fun v => (hreal.vMap v).val) (fun f => (hreal.fMap f).val)
              hreal.sqW hreal.lenW f) ≤
              ∑ f : D.Face, oracleBoundVal cert.faceBounds
                (tri.faceBoundIdxs.getD (hreal.fMap f).val 0) :=
            Finset.sum_le_sum fun f _ => (hreal.hFaceBound pvecs hpv f).le_bound hU
          have h2 : (∑ f : D.Face, oracleBoundVal cert.faceBounds
              (tri.faceBoundIdxs.getD (hreal.fMap f).val 0)) =
              (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
            rw [← Equiv.sum_comp hreal.fMap.symm]
            simp only [Equiv.apply_symm_apply]
            rw [← Equiv.sum_comp (finCongr hFaceIdxSz)]
            rw [Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk]
            have hlt : i < tri.faceBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hlt]
          linarith
        have hBndLe :
            (∑ k : Fin D.B, physTriBndWeight D cert.den tri pvec hreal.sqW hreal.lenW k) ≤
            (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
          have h1 : (∑ k : Fin D.B, physTriBndWeight D cert.den tri pvec hreal.sqW hreal.lenW k) ≤
              ∑ k : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD k.val 0) :=
            Finset.sum_le_sum fun k _ => (hreal.hBndBound pvecs hpv k).le_bound hU
          have h2 : (∑ k : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD k.val 0)) =
              (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
            have hBndEq : tri.bndBoundIdxs.size = D.B := hBndIdxSz.trans hreal.hB
            rw [← Equiv.sum_comp (finCongr hBndEq)]
            rw [Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk]
            have hlt : i < tri.bndBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hlt]
          linarith
        dsimp only at hCons ⊢
        have hIntSumEq :
            ((List.range (tri.nVerts - tri.B)).map fun k => pvec.getD (1 + tri.B + k) 0).sum =
            ((List.range (cert.nTarget - cert.B)).map fun k => pvec.getD (1 + cert.B + k) 0).sum := by
          rw [hTriN, hTriB]
        rw [hIntSumEq] at hCons
        have hNegEq :
            (((-2 * (pvec.getD 0 0 + ((List.range (cert.nTarget - cert.B)).map fun k =>
              pvec.getD (1 + cert.B + k) 0).sum) : Int) : ℝ) / (cert.den : ℝ)) * Real.pi =
            -(2 * Real.pi * (((pvec.getD 0 0 + ((List.range (cert.nTarget - cert.B)).map fun k =>
              pvec.getD (1 + cert.B + k) 0).sum : Int) : ℝ) / (cert.den : ℝ))) := by
          push_cast; ring
        rw [hNegEq]
        linarith }

/-! ### Section 7: Combined Partition-Tree Leaf Dispatch (`DP` + `PhysLeaf` + `CAND` + `K5`) -/

/-- Unified active-leaf physical discharge evidence on `D`: an active partition-tree leaf
is discharged either by a checked `FixedSkeletonDPCert` (`fixed_skeleton_physical_excluded`)
or by a checked `PhysLeafCert` (`phys_leaf_physical_excluded`). -/
inductive ActiveLeafPhysicalDischarge (D : RadialStrictVoronoiCover 30 radius) : Prop where
  | ofFixedSkeletonDP (cert : FixedSkeletonDPCert)
      (hchk : checkFixedSkeletonDP cert = true)
      (hreal : PhysicalFixedSkeletonRealization D cert)
  | ofPhysLeaf (cert : PhysLeafCert)
      (hchk : checkPhysLeaf cert = true)
      (hreal : PhysicalPhysLeafRealization D cert)

theorem ActiveLeafPhysicalDischarge.excluded {D : RadialStrictVoronoiCover 30 radius}
    (h : ActiveLeafPhysicalDischarge D) : False := by
  cases h with
  | ofFixedSkeletonDP _ hchk hreal => exact fixed_skeleton_physical_excluded hchk hreal
  | ofPhysLeaf _ hchk hreal => exact phys_leaf_physical_excluded hchk hreal

/-- **End-to-End Unified Partition-Tree Physical Refutation**:
combines `partition_tree_physical_excluded_shifted` with `ActiveLeafPhysicalDischarge`
so every active leaf discharges via `FixedSkeletonDP` or `PhysLeaf`, every `EMPTY`
leaf discharges automatically, every `CAND` leaf discharges via `RealizationBridge`
-> `Frontend.CandidateExit`, and every `K5` leaf discharges via the explicit `hK5` hook. -/
theorem partition_tree_unified_physical_excluded
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat} {tree : PartitionTree}
    {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    (emb : PhysicalSkeletonEmbedding D dom skels)
    (hActive : ∀ (lid : Nat) (ob : LeafObligation),
      ob ∈ obs → ob.kind = .active lid →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      ActiveLeafPhysicalDischarge D)
    (hCand : ∀ ob ∈ obs, ob.kind = .cand →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      PhysicalCandEdgeMatchShifted D)
    (hK5 : ∀ ob ∈ obs, ob.kind = .k5 →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true → False) :
    False :=
  partition_tree_physical_excluded_shifted hVal hEmptyOk hSkUniq D emb
    (fun lid ob hob hkind hwin => (hActive lid ob hob hkind hwin).excluded)
    hCand hK5

end
end DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
