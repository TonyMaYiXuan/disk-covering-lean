module

public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
public import DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
public import DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
public import DiskCovering.N30.Lower.Energy.HermitianObstruction
public import DiskCovering.N30.Lower.Energy.SchurRLT
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchSupport
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence
import Mathlib.Tactic

@[expose] public section

/-!
Forward geometric and combinatorial realization constructors directly from any
prepared strict 30-disk Voronoi competitor `D: RadialStrictVoronoiCover 30 radius`
(`ResidualTarget D`) into the skeleton, cyclic DP, direct physical-price leaf,
candidate-topology, and K5 triangulation backends:

1. **Outer-Chord Angular Bounds and `OOO` Frontier Closure**:
   - Proves exact multi-step CCW polar-angle additivity up to span `7`
     (`chain_polar_span_eq_le_seven`), binds every actual `OO` chord of span
     `r ≤ 7` to `2 * arcsin(1 / M0)`, connects raw `OOO` ears and quadrilateral
     caps directly to `Frontend.IntervalChecks.ooo_angle_frontier_excluded`, and
     proves `oooBoundaryEdges D = ∅` unconditionally for `D.B = 15` (and for
     `D.B = 16` whenever `singleEarCount D = 0`).
2. **Central-Patch Shell-Ring Extraction and Exact Annulus Partition**:
   - Extracts the CCW cyclic shell ring directly from
     `CentralPatchBoundary.of_normalizedCover` on the origin-rooted central
     block, proves the exact face partition `centralFaces ⊔ ssoFaces ⊔ sooFaces = univ`
     via Euler's formula, proves contiguous outer-fan progression around `Fin D.B`,
     derives the exact shell degree law `siteDegree = interiorNeighborCount + fanDegree + 1`,
     and proves `1 ≤ fanDegree` automatically at every `SSS` ear tip.
3. **Outerplanar Deep-Core Enumeration and `PhysicalSkeletonEmbedding`**:
   - Proves no deep 4-clique exists (`VoronoiNoFourClique`), proves every deep
     site touches `ShellSites D` for `d ≤ 4`, formalizes `c_SS ∈ {0, 1, 2}` ear
     and `c_2 = 1` cap excision, constructs `Frontend.SkeletonRealization.PhysicalSkeletonEmbedding`
     directly from raw `D` (including full dihedral shell-ring symmetry), and
     provides the generalized ear-excised embedding `ExcisedSkeletonEmbedding`.
4. **Forward `PhysicalTableTelescoping`, `PhysicalFixedSkeletonRealization`, and `PhysLeaf`**:
   - Constructs `GlobalDualWeights D`, certified `PhysicalFaceBound` /
     `PhysicalBndBound` / `D_cut` witnesses, slot-partition permutations,
     `PhysicalTableTelescoping` (both `fullComplex` and `excisedEar`),
     `PhysicalFixedSkeletonRealization`, and `PhysicalPhysLeafRealization`
     directly from raw `D` and `Oracles.PhysicalBridge` bounds.
5. **Forward `CAND` and K5-Leaf `K1` Triangulation Match**:
   - Builds the exact `K1` full triangulation `k1FullFaces` from `D`'s central
     faces and extracted shell word, proves exact positively oriented face match
     and cyclic boundary alignment (`ForwardK1TriangulationMatch`, field-matched
     to `K1` face isomorphism and `HermitianObstruction.k1FaceIso_sound`), and
     proves every actual Voronoi edge lies inside `k1FullFaces`, discharging
     `CAND` leaves directly via `RealizationBridge.candidate_graph_iso_shifted_excluded`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget rho_lt_upperRadius rho_pos upperRadius_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   site_decomposition face_count_euler)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter scaledNormRadius
   scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea
   lemma_B3_scaled lemma_B4_ccw_order angle_smul_of_pos cross_smul)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (BoxTree)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec checkBoundaryTree autoCheckBoundary)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec checkFaceTree autoCheckFace)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (alpha30Iv alpha30Iv_contains oooAngleFrontierRows ooo_angle_frontier_excluded)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (CandidateLeaf candidateLeaf MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Candidate.Stress (Anchor)
open DiskCovering.N30.Lower.Candidate.Angles (boundarySite boundaryIndex)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_partition_univ site_trichotomy
   siteDegree deepDegree shellNeighborDegree deep_site_degree_split
   deepDegree_lt_deepCount exists_origin_deep_site
   boundaryShift boundaryShift_zero boundaryPrev boundaryNext_prev boundaryPrev_next seven_le_boundary
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   boundaryEdgeApex_mem_boundary_or_shell isOOOBoundaryEdge oooBoundaryEdges
   shellBoundaryEdges fanDegree zeroFanSites zeroFanCount maxFanDegree
   fanDegree_le_maxFanDegree fanDegree_sum_add_ooo_eq_B
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   earOwnedEdges earOwnedEdges_card earOwnedEdges_pairwiseDisjoint
   rawOOOEars_face_val forwardQuadCap_face_val backwardQuadCap_face_val
   ear_cap_edges_le_ooo oo_chord_signedAngle_le)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 alphaMax_Q0_eq scaledFootprintHalfAngle_mem
   scaled_voronoiAdjacent_sqDist_lt
   ownerStep chainPolarSpan chainPolarSpan_upper ownerPrev
   ownerNext_ownerPrev ownerPrev_ownerNext
   boundaryEdgeWeight physicalFaceWeight IsSymmetricFaceSpec
   GlobalDualWeights dualFaceWeight dualBoundaryWeight
   dualFaceWeight_eq_physicalFaceWeight dualBoundaryWeight_eq_boundaryEdgeWeight)
open DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
  (leafEdgeImage matchesCandidateLeaf_of_edge_subset
   candidate_edge_subset_excluded candidate_graph_iso_shifted_excluded)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PsiMove DPState TableTermSpec DPTransEdge FixedSkeletonDPCert checkFixedSkeletonDP
   WordPred evalWordPred PartitionTree SkelMeta DomainSpec
   LeafObligation wordInObligation validatePartitionTree checkAllEmptyLeaves
   PhysWordTri PhysLeafCert decodePhysVecs checkPhysLeaf)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (interiorNeighborCount extractedShellWord extractedHShell
   extractedShellWord_length extractedShellWord_getD extractedHShell_getD
   boundaryPrev_eq_ownerPrev ear_face_structure dualCutBoundaryWeight
   dualCutBoundaryWeight_eq_boundaryEdgeWeight excisedPsiCoeff
   excisedPsiCoeff_zero_of_edgeMoves6
   PhysicalFaceBound PhysicalBndBound
   allTableFaceIdxs allTableBndIdxs allTablePiAngleNum
   PhysicalTableTelescoping PhysicalFixedSkeletonRealization
   fixed_skeleton_physical_excluded
   PhysicalSkeletonEmbedding PhysicalCandEdgeMatch PhysicalCandEdgeMatchShifted
   physTriFaceWeight physTriBndWeight physTriBndWeight_eq_boundaryEdgeWeight
   PhysicalPhysLeafRealization phys_leaf_physical_excluded)
open DiskCovering.N30.Lower.Energy.HermitianObstruction
  (TriFace canonFace checkK1FaceIso k1FaceIso_sound)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outer_edge_face)
open DiskCovering.Geometry.Basic
  (cross length length_vsub_swap sqDist_eq vsub)
open DiskCovering.Geometry.Basic.VectorAngle
  (angle angle_pos_lt_pi_of_cross_pos angle_add_of_cross_pos)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_positive
   positiveTriangle_vertices directedEdges directed_or_swap_iff
   directed_edge_owners directed_edge_unique face_vertices_of_three orient_rotate)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique (no_four_clique)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (shellSites deepSites)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
  (InteriorVertex originalBlock origin_mem originalBlock_subset
   deep_bypass block_deep_neighbors all_deep_in_originalBlock)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
  (faces rim Data of_normalizedCover rim_order_of_edge_eq)
open DiskCovering.Geometry.CentralPatch.CentralPatchEuler
  (face_count face_card)
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Multi-Step `OO`-Chord Polar Spans & `OOO` Frontier Closure on Raw `D` -/

/-- Every boundary edge of a strict cover below `upperRadius` has scaled polar
gap at most `2 * arcsin(upperRadius)`. -/
theorem scaledPolarGap_le_two_arcsin_upperRadius {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    scaledPolarGap D k ≤ 2 * Real.arcsin upperRadius := by
  have h1 := (lemma_B3_scaled D hU k).2
  have h2 := (scaledFootprintHalfAngle_mem D hU k).2
  have h3 := (scaledFootprintHalfAngle_mem D hU (D.boundary.next k)).2
  rw [alphaMax_Q0_eq] at h2 h3
  linarith

private theorem fourteen_mul_alpha30_lt_pi_int :
    (FixedIv.scaleInt 14 alpha30Iv).hi < FixedIv.pi.lo := by
  decide +kernel

/-- Exact numeric angular slack: `14 * arcsin(upperRadius) < π`. -/
theorem fourteen_mul_arcsin_upperRadius_lt_pi :
    14 * Real.arcsin upperRadius < Real.pi := by
  have h14 : (FixedIv.scaleInt 14 alpha30Iv).Contains (14 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 14 alpha30Iv_contains
  have hlt : ((FixedIv.scaleInt 14 alpha30Iv).hi : ℝ) / (S : ℝ) <
      (FixedIv.pi.lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast fourteen_mul_alpha30_lt_pi_int) S_pos_real
  exact lt_of_le_of_lt h14.2 (hlt.trans_le FixedIv.pi_contains.1)

/-- For any `r ≤ 7`, the cumulative CCW polar span of `r` consecutive boundary
edges is strictly less than `π`. -/
theorem chainPolarSpan_lt_pi_of_le_seven {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (k : Fin D.B) {r : ℕ} (hr7 : r ≤ 7) :
    chainPolarSpan D r k < Real.pi := by
  have hsum : chainPolarSpan D r k ≤ (r : ℝ) * (2 * Real.arcsin upperRadius) := by
    unfold chainPolarSpan
    calc
      (∑ t : Fin r, scaledPolarGap D (ownerStep D t.val k))
          ≤ ∑ _t : Fin r, (2 * Real.arcsin upperRadius) :=
            Finset.sum_le_sum fun t _ => scaledPolarGap_le_two_arcsin_upperRadius D hU _
      _ = (r : ℝ) * (2 * Real.arcsin upperRadius) := by simp
  have ha0 : 0 ≤ Real.arcsin upperRadius :=
    Real.arcsin_nonneg.mpr upperRadius_pos.le
  have hrR : (r : ℝ) ≤ 7 := by exact_mod_cast hr7
  have h14 := fourteen_mul_arcsin_upperRadius_lt_pi
  nlinarith

private theorem positive_chain_angle_add_aux :
    ∀ (r : ℕ) (p : ℕ → Point), 1 ≤ r →
      (∀ t < r, 0 < cross (p t) (p (t + 1))) →
      (∑ t : Fin r, angle (p t.val) (p (t.val + 1))) < Real.pi →
      0 < cross (p 0) (p r) ∧
      angle (p 0) (p r) = ∑ t : Fin r, angle (p t.val) (p (t.val + 1)) := by
  intro r
  induction r with
  | zero => intro _ h1; omega
  | succ m ih =>
    intro p _ hcr hsum
    cases m with
    | zero =>
      change 0 < cross (p 0) (p 1) ∧ angle (p 0) (p 1) = ∑ t : Fin 1, angle (p t.val) (p (t.val + 1))
      rw [Fin.sum_univ_one]
      exact ⟨hcr 0 (by omega), rfl⟩
    | succ k =>
      have hsplit : (∑ t : Fin (k + 2), angle (p t.val) (p (t.val + 1))) =
          (∑ t : Fin (k + 1), angle (p t.val) (p (t.val + 1))) +
          angle (p (k + 1)) (p (k + 2)) := Fin.sum_univ_castSucc _
      have hlast_pos : 0 < angle (p (k + 1)) (p (k + 2)) :=
        (angle_pos_lt_pi_of_cross_pos (hcr (k + 1) (by omega))).1
      have hsub_lt : (∑ t : Fin (k + 1), angle (p t.val) (p (t.val + 1))) < Real.pi := by
        linarith
      obtain ⟨hcr_prev, hang_prev⟩ :=
        ih p (by omega) (fun t ht => hcr t (by omega)) hsub_lt
      have hprev_pos : 0 < angle (p 0) (p (k + 1)) :=
        (angle_pos_lt_pi_of_cross_pos hcr_prev).1
      have htot_pos : 0 < angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2)) := by linarith
      have htot_lt : angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2)) < Real.pi := by
        linarith
      have hpos_len (a b : Point) (hc : 0 < cross a b) : 0 < length a ∧ 0 < length b := by
        constructor
        · by_contra! h0
          have hz : length a = 0 := le_antisymm h0 (Geometry.Basic.length_nonneg a)
          have hsq : Geometry.Basic.sqNorm a = 0 := by rw [← Geometry.Basic.length_sq, hz]; norm_num
          have ha : a = (0, 0) := by apply Prod.ext <;> dsimp [Geometry.Basic.sqNorm] at hsq <;> nlinarith
          rw [ha] at hc; dsimp [cross] at hc; linarith
        · by_contra! h0
          have hz : length b = 0 := le_antisymm h0 (Geometry.Basic.length_nonneg b)
          have hsq : Geometry.Basic.sqNorm b = 0 := by rw [← Geometry.Basic.length_sq, hz]; norm_num
          have hb : b = (0, 0) := by apply Prod.ext <;> dsimp [Geometry.Basic.sqNorm] at hsq <;> nlinarith
          rw [hb] at hc; dsimp [cross] at hc; linarith
      have hlen0 := (hpos_len _ _ hcr_prev).1
      have hlen1 := (hpos_len _ _ hcr_prev).2
      have hlen2 := (hpos_len _ _ (hcr (k + 1) (by omega))).2
      have hcr1 : cross (p 0) (p (k + 1)) =
          length (p 0) * length (p (k + 1)) * Real.sin (angle (p 0) (p (k + 1))) :=
        Geometry.Basic.VectorAngle.cross_eq_of_nonneg hcr_prev.le
      have hcr2 : cross (p (k + 1)) (p (k + 2)) =
          length (p (k + 1)) * length (p (k + 2)) * Real.sin (angle (p (k + 1)) (p (k + 2))) :=
        Geometry.Basic.VectorAngle.cross_eq_of_nonneg (hcr (k + 1) (by omega)).le
      have hdot1 : Geometry.Basic.dot (p 0) (p (k + 1)) =
          length (p 0) * length (p (k + 1)) * Real.cos (angle (p 0) (p (k + 1))) :=
        Geometry.Basic.VectorAngle.gram (p 0) (p (k + 1))
      have hdot2 : Geometry.Basic.dot (p (k + 1)) (p (k + 2)) =
          length (p (k + 1)) * length (p (k + 2)) * Real.cos (angle (p (k + 1)) (p (k + 2))) :=
        Geometry.Basic.VectorAngle.gram (p (k + 1)) (p (k + 2))
      have hlag : cross (p 0) (p (k + 2)) * Geometry.Basic.sqNorm (p (k + 1)) =
          cross (p 0) (p (k + 1)) * Geometry.Basic.dot (p (k + 1)) (p (k + 2)) +
          Geometry.Basic.dot (p 0) (p (k + 1)) * cross (p (k + 1)) (p (k + 2)) := by
        dsimp [cross, Geometry.Basic.dot, Geometry.Basic.sqNorm]; ring
      have hsin_eq : cross (p 0) (p (k + 2)) =
          length (p 0) * length (p (k + 2)) *
            Real.sin (angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2))) := by
        rw [Real.sin_add]
        have hsq1 : Geometry.Basic.sqNorm (p (k + 1)) = length (p (k + 1)) ^ 2 :=
          (Geometry.Basic.length_sq (p (k + 1))).symm
        have hmul : cross (p 0) (p (k + 2)) * length (p (k + 1)) ^ 2 =
            (length (p 0) * length (p (k + 2)) *
              (Real.sin (angle (p 0) (p (k + 1))) * Real.cos (angle (p (k + 1)) (p (k + 2))) +
               Real.cos (angle (p 0) (p (k + 1))) * Real.sin (angle (p (k + 1)) (p (k + 2))))) *
            length (p (k + 1)) ^ 2 := by
          rw [← hsq1, hlag, hcr1, hcr2, hdot1, hdot2, hsq1]; ring
        exact mul_right_cancel₀ (pow_ne_zero 2 hlen1.ne') hmul
      have hsin_pos : 0 < Real.sin (angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2))) :=
        Real.sin_pos_of_pos_of_lt_pi htot_pos htot_lt
      have hcr_new : 0 < cross (p 0) (p (k + 2)) := by rw [hsin_eq]; positivity
      have hang_new := angle_add_of_cross_pos hcr_prev (hcr (k + 1) (by omega)) hcr_new
      exact ⟨hcr_new, by linarith⟩

/-- Multi-step CCW boundary chain polar-angle additivity extended to all spans `1 ≤ r ≤ 7`. -/
theorem chain_polar_span_eq_le_seven {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    let p := scaledCenter D (D.boundary.owner k)
    let q := scaledCenter D (D.boundary.owner (ownerStep D r k))
    0 < cross p q ∧
    Geometry.Basic.SignedAngle.value p q = chainPolarSpan D r k ∧
    angle p q = chainPolarSpan D r k := by
  have hB4 := lemma_B4_ccw_order D hU
  let pts : ℕ → Point := fun t => scaledCenter D (D.boundary.owner (ownerStep D t k))
  have hstep_next (t : ℕ) : ownerStep D (t + 1) k = D.boundary.next (ownerStep D t k) :=
    Function.iterate_succ_apply' D.boundary.next t k
  have hcr : ∀ t < r, 0 < cross (pts t) (pts (t + 1)) := fun t _ => by
    dsimp [pts]; rw [hstep_next t]; exact hB4.2.1 _
  have hang_eq : ∀ t : Fin r, angle (pts t.val) (pts (t.val + 1)) =
      scaledPolarGap D (ownerStep D t.val k) := fun t => by
    dsimp [pts, scaledPolarGap, Geometry.Basic.SignedAngle.value]
    rw [hstep_next t.val]
    have hc := hB4.2.1 (ownerStep D t.val k)
    simp [hc.le]
  have hsum_eq : (∑ t : Fin r, angle (pts t.val) (pts (t.val + 1))) = chainPolarSpan D r k := by
    unfold chainPolarSpan
    exact Finset.sum_congr rfl fun t _ => hang_eq t
  have hlt := chainPolarSpan_lt_pi_of_le_seven D hU k hr7
  obtain ⟨hcr0, hang0⟩ := positive_chain_angle_add_aux r pts hr1 hcr (by rwa [hsum_eq])
  rw [hsum_eq] at hang0
  have hval : Geometry.Basic.SignedAngle.value (pts 0) (pts r) = angle (pts 0) (pts r) := by
    unfold Geometry.Basic.SignedAngle.value; simp [hcr0.le]
  exact ⟨hcr0, hval.trans hang0, hang0⟩

/-- Every actual `OO` Voronoi chord spanning `1 ≤ r ≤ 7` consecutive boundary edges
bounds the cumulative polar span of those `r` edges by `2 * arcsin(1 / M0)`. -/
theorem oo_chord_chainPolarSpan_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (k : Fin D.B) {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
      (D.boundary.owner (ownerStep D r k))) :
    chainPolarSpan D r k ≤ 2 * Real.arcsin (1 / M0) := by
  have hU := hT.1
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  obtain ⟨hcr, _, hang⟩ := chain_polar_span_eq_le_seven D hU k hr1 hr7
  have hcr_unsc : 0 < cross (D.center (D.boundary.owner k))
      (D.center (D.boundary.owner (ownerStep D r k))) := by
    change 0 < cross (scaleFactor D.rho • D.center (D.boundary.owner k))
      (scaleFactor D.rho • D.center (D.boundary.owner (ownerStep D r k))) at hcr
    rw [cross_smul] at hcr
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hlam)).mp hcr
  have hang_eq : angle (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) =
      Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner k))
        (D.center (D.boundary.owner (ownerStep D r k))) := by
    unfold scaledCenter Geometry.Basic.SignedAngle.value
    rw [angle_smul_of_pos hlam, ite_eq_left hcr_unsc.le]
  have hub := oo_chord_signedAngle_le D hT
    (D.boundary.owner_boundary k) (D.boundary.owner_boundary (ownerStep D r k)) hadj
  linarith

theorem ownerStep_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (r : ℕ) (k : Fin D.B) :
    (ownerStep D r k).val = (k.val + r) % D.B := by
  induction r with
  | zero =>
    simp [ownerStep, Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    unfold ownerStep
    rw [Function.iterate_succ_apply']
    change ((ownerStep D m k).val + 1) % D.B = (k.val + (m + 1)) % D.B
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem ownerStep_eq_boundaryShift {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (r : ℕ) (k : Fin D.B) :
    ownerStep D r k = boundaryShift D k r :=
  Fin.ext (ownerStep_val D r k)

theorem ownerStep_add {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (r s : ℕ) (k : Fin D.B) :
    ownerStep D s (ownerStep D r k) = ownerStep D (r + s) k := by
  apply Fin.ext
  rw [ownerStep_val, ownerStep_val, ownerStep_val, Nat.mod_add_mod, Nat.add_assoc]

theorem ownerStep_injOn {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) {r : ℕ} (hr : r ≤ D.B) :
    Function.Injective (fun t : Fin r => ownerStep D t.val k) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  rw [ownerStep_val, ownerStep_val] at hval
  have ha : a.val < D.B := lt_of_lt_of_le a.isLt hr
  have hb : b.val < D.B := lt_of_lt_of_le b.isLt hr
  have hsh : boundaryShift D k a.val = boundaryShift D k b.val := Fin.ext hval
  exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k ha hb).mp hsh)

/-- Exact polar-gap sum over the `2` or `3` boundary edges owned by any raw `OOO`
ear or quadrilateral cap `k` is bounded above by `2 * arcsin(1 / M0)`. -/
theorem earOwnedEdges_polar_sum_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {k : Fin D.B} (hk : isRawOOOEars D k) :
    (∑ j ∈ earOwnedEdges D k, scaledPolarGap D j) ≤ 2 * Real.arcsin (1 / M0) := by
  have h7 := seven_le_boundary D
  have hnext2 : D.boundary.next (D.boundary.next k) = ownerStep D 2 k := rfl
  have hprev_eq : boundaryPrev D k = ownerPrev D k := boundaryPrev_eq_ownerPrev D k
  unfold earOwnedEdges
  by_cases hf : isForwardQuadCap D k
  · simp only [hf, ↓reduceIte]
    have hstep3 : ownerStep D 3 (ownerPrev D k) = ownerStep D 2 k := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, ← ownerStep_add]
      change ownerStep D 2 (D.boundary.next (ownerPrev D k)) = ownerStep D 2 k
      rw [ownerNext_ownerPrev]
    have hmem1 : D.boundary.owner (ownerPrev D k) ∈
        (boundaryEdgeFace D (D.boundary.next k)).val := by
      rw [forwardQuadCap_face_val D hf, hprev_eq]; simp
    have hmem2 : D.boundary.owner (ownerStep D 2 k) ∈
        (boundaryEdgeFace D (D.boundary.next k)).val := by
      rw [forwardQuadCap_face_val D hf, ownerStep_eq_boundaryShift]; simp
    have hne : ownerPrev D k ≠ ownerStep D 2 k := by
      intro h
      have hsh : boundaryShift D (ownerPrev D k) 3 = boundaryShift D (ownerPrev D k) 0 := by
        rw [← ownerStep_eq_boundaryShift, hstep3, ← h, boundaryShift_zero]
      have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (ownerPrev D k)
        (by omega) (by omega)).mp hsh
      omega
    have hadj : VoronoiAdjacent D.center (D.boundary.owner (ownerPrev D k))
        (D.boundary.owner (ownerStep D 3 (ownerPrev D k))) := by
      rw [hstep3]
      exact adjacent_of_face D (boundaryEdgeFace D (D.boundary.next k))
        (D.owner_injective.ne hne) hmem1 hmem2
    have hspan := oo_chord_chainPolarSpan_le D hT (ownerPrev D k) (r := 3) (by decide) (by decide) hadj
    have hsum_eq : (∑ j ∈ ({boundaryPrev D k, k, D.boundary.next k} : Finset (Fin D.B)),
        scaledPolarGap D j) = chainPolarSpan D 3 (ownerPrev D k) := by
      have h0 : ownerStep D 0 (ownerPrev D k) = boundaryPrev D k := hprev_eq.symm
      have h1 : ownerStep D 1 (ownerPrev D k) = k := ownerNext_ownerPrev D k
      have h2 : ownerStep D 2 (ownerPrev D k) = D.boundary.next k := by
        change D.boundary.next (D.boundary.next (ownerPrev D k)) = D.boundary.next k
        rw [ownerNext_ownerPrev]
      have himg : ({boundaryPrev D k, k, D.boundary.next k} : Finset (Fin D.B)) =
          Finset.univ.image (fun t : Fin 3 => ownerStep D t.val (ownerPrev D k)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
        · rintro ⟨t, rfl⟩
          fin_cases t
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      rw [himg, Finset.sum_image (fun a _ b _ h => ownerStep_injOn D (ownerPrev D k) (by omega) h)]
      rfl
    rw [hsum_eq]; exact hspan
  · simp only [hf, ↓reduceIte]
    by_cases hb : isBackwardQuadCap D k
    · simp only [hb, ↓reduceIte]
      let p2 := boundaryPrev D (boundaryPrev D k)
      have hstep1 : ownerStep D 1 p2 = boundaryPrev D k := by
        change D.boundary.next (boundaryPrev D (boundaryPrev D k)) = boundaryPrev D k
        exact boundaryNext_prev D (boundaryPrev D k)
      have hstep2 : ownerStep D 2 p2 = k := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← ownerStep_add, hstep1]
        exact boundaryNext_prev D k
      have hstep3 : ownerStep D 3 p2 = D.boundary.next k := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, ← ownerStep_add, hstep2]; rfl
      have hmem1 : D.boundary.owner p2 ∈ (boundaryEdgeFace D p2).val :=
        boundaryEdgeFace_mem_left D p2
      have hmem2 : D.boundary.owner (D.boundary.next k) ∈ (boundaryEdgeFace D p2).val := hb.2
      have hne : p2 ≠ D.boundary.next k := by
        intro h
        have hsh : boundaryShift D p2 3 = boundaryShift D p2 0 := by
          rw [← ownerStep_eq_boundaryShift, hstep3, ← h, boundaryShift_zero]
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D p2 (by omega) (by omega)).mp hsh
        omega
      have hadj : VoronoiAdjacent D.center (D.boundary.owner p2)
          (D.boundary.owner (ownerStep D 3 p2)) := by
        rw [hstep3]
        exact adjacent_of_face D (boundaryEdgeFace D p2) (D.owner_injective.ne hne) hmem1 hmem2
      have hspan := oo_chord_chainPolarSpan_le D hT p2 (r := 3) (by decide) (by decide) hadj
      have hsum_eq : (∑ j ∈ ({p2, boundaryPrev D k, k} : Finset (Fin D.B)), scaledPolarGap D j) =
          chainPolarSpan D 3 p2 := by
        have h0 : ownerStep D 0 p2 = p2 := rfl
        have himg : ({p2, boundaryPrev D k, k} : Finset (Fin D.B)) =
            Finset.univ.image (fun t : Fin 3 => ownerStep D t.val p2) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, h0⟩
            · exact ⟨1, hstep1⟩
            · exact ⟨2, hstep2⟩
          · rintro ⟨t, rfl⟩
            fin_cases t
            · exact Or.inl h0
            · exact Or.inr (Or.inl hstep1)
            · exact Or.inr (Or.inr hstep2)
        rw [himg, Finset.sum_image (fun a _ b _ h => ownerStep_injOn D p2 (by omega) h)]
        rfl
      rw [hsum_eq]; exact hspan
    · simp only [hb, ↓reduceIte]
      have hadj := (ear_face_structure D hk).2.2
      have hstep2 : ownerStep D 2 (ownerPrev D k) = D.boundary.next k := by
        change D.boundary.next (D.boundary.next (ownerPrev D k)) = D.boundary.next k
        rw [ownerNext_ownerPrev]
      have hadj' : VoronoiAdjacent D.center (D.boundary.owner (ownerPrev D k))
          (D.boundary.owner (ownerStep D 2 (ownerPrev D k))) := by rwa [hstep2]
      have hspan := oo_chord_chainPolarSpan_le D hT (ownerPrev D k) (r := 2) (by decide) (by decide) hadj'
      have hsum_eq : (∑ j ∈ ({boundaryPrev D k, k} : Finset (Fin D.B)), scaledPolarGap D j) =
          chainPolarSpan D 2 (ownerPrev D k) := by
        have h0 : ownerStep D 0 (ownerPrev D k) = boundaryPrev D k := hprev_eq.symm
        have h1 : ownerStep D 1 (ownerPrev D k) = k := ownerNext_ownerPrev D k
        have himg : ({boundaryPrev D k, k} : Finset (Fin D.B)) =
            Finset.univ.image (fun t : Fin 2 => ownerStep D t.val (ownerPrev D k)) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨0, h0⟩
            · exact ⟨1, h1⟩
          · rintro ⟨t, rfl⟩
            fin_cases t
            · exact Or.inl h0
            · exact Or.inr h1
        rw [himg, Finset.sum_image (fun a _ b _ h => ownerStep_injOn D (ownerPrev D k) (by omega) h)]
        rfl
      rw [hsum_eq]; exact hspan

/-- **Unconditional Raw `OOO` Ear/Cap Polar-Sum Bound on `D`**:
combining `earOwnedEdges_pairwiseDisjoint` with `earOwnedEdges_polar_sum_le`
and `scaledPolarGap_le_two_arcsin_upperRadius` yields the exact upper bound
expected by `Frontend.IntervalChecks.ooo_angle_frontier_excluded`. -/
theorem total_polar_sum_le_of_rawOOOEars (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    let nCut := singleEarCount D + quadCapCount D
    let kSum := singleEarCount D + 2 * quadCapCount D
    (∑ k : Fin D.B, scaledPolarGap D k) ≤
      ((D.B - kSum - nCut : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) := by
  intro nCut kSum
  let U : Finset (Fin D.B) := (rawOOOEars D).biUnion (earOwnedEdges D)
  let R : Finset (Fin D.B) := Finset.univ \ U
  have hpart : (Finset.univ : Finset (Fin D.B)) = R ∪ U := by
    ext k; simp only [R, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    exact (Classical.em _).symm
  have hdisj : Disjoint R U := Finset.sdiff_disjoint
  have hU_card : U.card = 2 * singleEarCount D + 3 * quadCapCount D := by
    rw [Finset.card_biUnion (earOwnedEdges_pairwiseDisjoint D)]
    have hsplit : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
      ext k
      simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar, isQuadCap]
      constructor
      · intro hr
        by_cases hq : isForwardQuadCap D k ∨ isBackwardQuadCap D k
        · exact Or.inr hq
        · exact Or.inl ⟨hr, hq⟩
      · rintro (⟨hr, _⟩ | (⟨hr, _⟩ | ⟨hr, _⟩)) <;> exact hr
    have hdsj : Disjoint (singleEarIndices D) (quadCapIndices D) := by
      rw [Finset.disjoint_left]; intro k hs hq
      exact (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp hq).2
    rw [hsplit, Finset.sum_union hdsj]
    have hs1 : (∑ k ∈ singleEarIndices D, (earOwnedEdges D k).card) = 2 * singleEarCount D := by
      calc _ = ∑ _k ∈ singleEarIndices D, 2 :=
              Finset.sum_congr rfl fun k hk => by
                rw [earOwnedEdges_card D k, ite_eq_right (Finset.mem_filter.mp hk).2.2]
        _ = 2 * singleEarCount D := by simp [singleEarCount, Nat.mul_comm]
    have hs2 : (∑ k ∈ quadCapIndices D, (earOwnedEdges D k).card) = 3 * quadCapCount D := by
      calc _ = ∑ _k ∈ quadCapIndices D, 3 :=
              Finset.sum_congr rfl fun k hk => by
                rw [earOwnedEdges_card D k, ite_eq_left (Finset.mem_filter.mp hk).2]
        _ = 3 * quadCapCount D := by simp [quadCapCount, Nat.mul_comm]
    rw [hs1, hs2]
  have hRaw_card : (rawOOOEars D).card = nCut := by
    have hsplit : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
      ext k
      simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar, isQuadCap]
      constructor
      · intro hr
        by_cases hq : isForwardQuadCap D k ∨ isBackwardQuadCap D k
        · exact Or.inr hq
        · exact Or.inl ⟨hr, hq⟩
      · rintro (⟨hr, _⟩ | (⟨hr, _⟩ | ⟨hr, _⟩)) <;> exact hr
    have hdsj : Disjoint (singleEarIndices D) (quadCapIndices D) := by
      rw [Finset.disjoint_left]; intro k hs hq
      exact (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp hq).2
    rw [hsplit, Finset.card_union_of_disjoint hdsj]; rfl
  have hR_card : R.card = D.B - kSum - nCut := by
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simp only [Finset.card_univ, Fintype.card_fin] at hsub
    dsimp only [R, nCut, kSum]
    omega
  have hR_sum : (∑ k ∈ R, scaledPolarGap D k) ≤
      ((D.B - kSum - nCut : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by
    calc
      (∑ k ∈ R, scaledPolarGap D k)
          ≤ ∑ _k ∈ R, (2 * Real.arcsin upperRadius) :=
            Finset.sum_le_sum fun k _ => scaledPolarGap_le_two_arcsin_upperRadius D hT.1 k
      _ = (R.card : ℝ) * (2 * Real.arcsin upperRadius) := by simp
      _ = ((D.B - kSum - nCut : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by rw [hR_card]
  have hU_sum : (∑ k ∈ U, scaledPolarGap D k) ≤ (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) := by
    rw [Finset.sum_biUnion (earOwnedEdges_pairwiseDisjoint D)]
    calc
      (∑ k ∈ rawOOOEars D, ∑ j ∈ earOwnedEdges D k, scaledPolarGap D j)
          ≤ ∑ _k ∈ rawOOOEars D, (2 * Real.arcsin (1 / M0)) :=
            Finset.sum_le_sum fun k hk => earOwnedEdges_polar_sum_le D hT (Finset.mem_filter.mp hk).2
      _ = ((rawOOOEars D).card : ℝ) * (2 * Real.arcsin (1 / M0)) := by simp
      _ = (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) := by rw [hRaw_card]
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  linarith

private theorem beta30_le_four_alpha30 :
    2 * Real.arcsin (1 / M0) ≤ 4 * Real.arcsin upperRadius := by
  have hchk : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.beta30Iv.hi ≤ (FixedIv.scaleInt 4 alpha30Iv).lo := by
    decide +kernel
  have h4 : (FixedIv.scaleInt 4 alpha30Iv).Contains (4 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 alpha30Iv_contains
  have hle : (DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.beta30Iv.hi : ℝ) / (S : ℝ) ≤
      ((FixedIv.scaleInt 4 alpha30Iv).lo : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk) S_pos_real.le
  exact DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.beta30Iv_contains.2.trans (hle.trans h4.1)

/-- **Direct Raw-`D` `OOO` Angle Frontier Exclusion**:
if `D`'s actual `(singleEarCount D, quadCapCount D)` dominates any pure-angle
frontier row `(D.B, ncA, ksA) ∈ Frontend.IntervalChecks.oooAngleFrontierRows`,
then `False`. -/
theorem ooo_raw_ear_frontier_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {ncA ksA : ℕ}
    (hRow : (D.B, ncA, ksA) ∈ oooAngleFrontierRows)
    (hnc : ncA ≤ singleEarCount D + quadCapCount D)
    (hks : ksA ≤ singleEarCount D + 2 * quadCapCount D)
    (hdiff : singleEarCount D + quadCapCount D - ncA ≤
      singleEarCount D + 2 * quadCapCount D - ksA) : False := by
  let nCut := singleEarCount D + quadCapCount D
  let kSum := singleEarCount D + 2 * quadCapCount D
  have hbase := total_polar_sum_le_of_rawOOOEars D hT
  have hcard : kSum + nCut ≤ D.B := by
    have h1 := ear_cap_edges_le_ooo D
    have h2 := fanDegree_sum_add_ooo_eq_B D
    dsimp only [nCut, kSum]; omega
  have ha0 : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr upperRadius_pos.le
  have hmon :
      ((D.B - kSum - nCut : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) ≤
      ((D.B - ksA - ncA : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        (ncA : ℝ) * (2 * Real.arcsin (1 / M0)) := by
    have hdn : nCut - ncA ≤ (D.B - ksA - ncA) - (D.B - kSum - nCut) := by omega
    have h2dn : 2 * (nCut - ncA) ≤ (D.B - ksA - ncA) - (D.B - kSum - nCut) := by omega
    have hB1 : ((D.B - ksA - ncA : ℕ) : ℝ) - ((D.B - kSum - nCut : ℕ) : ℝ) ≥
        2 * ((nCut - ncA : ℕ) : ℝ) := by
      have hnat : D.B - kSum - nCut + 2 * (nCut - ncA) ≤ D.B - ksA - ncA := by omega
      have hR : ((D.B - kSum - nCut : ℕ) : ℝ) + 2 * ((nCut - ncA : ℕ) : ℝ) ≤
          ((D.B - ksA - ncA : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hncR : (nCut : ℝ) - (ncA : ℝ) = ((nCut - ncA : ℕ) : ℝ) := by
      have : ncA + (nCut - ncA) = nCut := by omega
      have hR : (ncA : ℝ) + ((nCut - ncA : ℕ) : ℝ) = (nCut : ℝ) := by exact_mod_cast this
      linarith
    have h4 := beta30_le_four_alpha30
    have hnn : 0 ≤ ((nCut - ncA : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact ooo_angle_frontier_excluded D hT.1 hRow (hbase.trans hmon)

/-- Any single `OO` Voronoi chord spanning `r` boundary edges with `2 ≤ r ≤ 7`
bounds the full boundary polar sum by `(D.B - r) * (2 arcsin upperRadius) + 2 arcsin(1/M0)`. -/
theorem total_polar_sum_le_of_oo_chord (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {r : ℕ} (hr2 : 2 ≤ r) (hr7 : r ≤ 7)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (ownerStep D r a))) :
    (∑ k : Fin D.B, scaledPolarGap D k) ≤
      ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        2 * Real.arcsin (1 / M0) := by
  have h7 := seven_le_boundary D
  let S_arc : Finset (Fin D.B) := Finset.univ.image (fun t : Fin r => ownerStep D t.val a)
  let R : Finset (Fin D.B) := Finset.univ \ S_arc
  have hpart : (Finset.univ : Finset (Fin D.B)) = R ∪ S_arc := by
    ext k; simp only [R, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    exact (Classical.em _).symm
  have hS_card : S_arc.card = r := by
    rw [Finset.card_image_of_injective _ (ownerStep_injOn D a (by omega))]
    simp
  have hR_card : R.card = D.B - r := by
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_arc)
    simp only [Finset.card_univ, Fintype.card_fin, hS_card] at hsub
    dsimp only [R]
    omega
  have hS_sum : (∑ k ∈ S_arc, scaledPolarGap D k) ≤ 2 * Real.arcsin (1 / M0) := by
    rw [Finset.sum_image (fun x _ y _ h => ownerStep_injOn D a (by omega) h)]
    exact oo_chord_chainPolarSpan_le D hT a (by omega) hr7 hadj
  have hR_sum : (∑ k ∈ R, scaledPolarGap D k) ≤
      ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by
    calc _ ≤ ∑ _k ∈ R, (2 * Real.arcsin upperRadius) :=
            Finset.sum_le_sum fun k _ => scaledPolarGap_le_two_arcsin_upperRadius D hT.1 k
      _ = (R.card : ℝ) * (2 * Real.arcsin upperRadius) := by simp
      _ = ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by rw [hR_card]
  conv_lhs => rw [hpart]
  rw [Finset.sum_union Finset.sdiff_disjoint]
  linarith

/-- **Unconditional `B = 15` Zero-Chord Theorem on Raw `D`**:
every `B = 15` strict competitor `D` has no non-consecutive `OO` Voronoi chord. -/
theorem b15_no_oo_chord (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 15) {a b : Fin D.B}
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b)) :
    b = D.boundary.next a ∨ a = D.boundary.next b := by
  by_contra hnot
  push Not at hnot
  have hne : a ≠ b := fun h => hadj.1 (congrArg D.boundary.owner h)
  let r := (b.val + D.B - a.val) % D.B
  have hr_lt : r < D.B := Nat.mod_lt _ D.boundary.count_pos
  have hstep_r : ownerStep D r a = b := by
    apply Fin.ext
    rw [ownerStep_val]
    have ha := a.isLt; have hb := b.isLt
    dsimp [r]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases hab : a.val ≤ b.val
    · rw [show a.val + (b.val + D.B - a.val) = b.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · rw [show a.val + (b.val + D.B - a.val) = b.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hr_ne0 : r ≠ 0 := by
    intro h0; rw [h0] at hstep_r; exact hne hstep_r
  have hr_ne1 : r ≠ 1 := by
    intro h1; rw [h1] at hstep_r; exact hnot.1 hstep_r.symm
  have hr_ne14 : r ≠ 14 := by
    intro h14
    apply hnot.2
    have hnext : D.boundary.next b = ownerStep D 15 a := by
      rw [← hstep_r, h14]; rfl
    rw [hnext]
    apply Fin.ext
    rw [ownerStep_val, show (15 : ℕ) = D.B from hB.symm, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have ha0 : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr upperRadius_pos.le
  by_cases hr7 : r ≤ 7
  · have hsum := total_polar_sum_le_of_oo_chord D hT a (by omega) hr7 (hstep_r.symm ▸ hadj)
    have hle13 : ((D.B - r : ℕ) : ℝ) ≤ ((15 - 1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show D.B - r ≤ 13 by omega)
    have hrow : (D.B, 1, 1) ∈ oooAngleFrontierRows := by
      rw [hB]; simp [oooAngleFrontierRows]
    exact ooo_angle_frontier_excluded D hT.1 hrow (by
      have h1 : ((D.B - 1 - 1 : ℕ) : ℝ) = ((15 - 1 - 1 : ℕ) : ℝ) := by rw [hB]
      have hmul : ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) ≤
          ((15 - 1 - 1 : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) :=
        mul_le_mul_of_nonneg_right hle13 (by linarith)
      rw [h1]; simp only [Nat.cast_one, one_mul]
      exact hsum.trans (add_le_add hmul le_rfl))
  · let r' := D.B - r
    have hr'2 : 2 ≤ r' := by omega
    have hr'7 : r' ≤ 7 := by omega
    have hstep_r' : ownerStep D r' b = a := by
      rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
      apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    have hadj' : VoronoiAdjacent D.center (D.boundary.owner b) (D.boundary.owner a) :=
      ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩
    have hsum := total_polar_sum_le_of_oo_chord D hT b hr'2 hr'7 (hstep_r'.symm ▸ hadj')
    have hle13 : ((D.B - r' : ℕ) : ℝ) ≤ ((15 - 1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show D.B - r' ≤ 13 by omega)
    have hrow : (D.B, 1, 1) ∈ oooAngleFrontierRows := by
      rw [hB]; simp [oooAngleFrontierRows]
    exact ooo_angle_frontier_excluded D hT.1 hrow (by
      have h1 : ((D.B - 1 - 1 : ℕ) : ℝ) = ((15 - 1 - 1 : ℕ) : ℝ) := by rw [hB]
      have hmul : ((D.B - r' : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) ≤
          ((15 - 1 - 1 : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) :=
        mul_le_mul_of_nonneg_right hle13 (by linarith)
      rw [h1]; simp only [Nat.cast_one, one_mul]
      exact hsum.trans (add_le_add hmul le_rfl))

/-- **Unconditional `B = 15` Clean-Boundary Theorem (`oooBoundaryEdges D = ∅`)**:
directly from `b15_no_oo_chord`, EVERY `B = 15` strict competitor has no `OOO`
boundary edges. -/
theorem b15_oooBoundaryEdges_empty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 15) :
    oooBoundaryEdges D = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  have hbnd : boundaryEdgeApex D k ∈ BoundarySites D := (Finset.mem_filter.mp hk).2
  obtain ⟨j, hj⟩ := (mem_BoundarySites_iff D _).mp hbnd
  have hsp := boundaryEdgeApex_spec D k
  have hadj1 : VoronoiAdjacent D.center (D.boundary.owner k) (D.boundary.owner j) := by
    rw [hj]
    exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.1.symm
      (boundaryEdgeFace_mem_left D k) hsp.1
  have hadj2 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next k)) (D.boundary.owner j) := by
    rw [hj]
    exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.2.symm
      (boundaryEdgeFace_mem_right D k) hsp.1
  have h1 := b15_no_oo_chord D hT hB hadj1
  have h2 := b15_no_oo_chord D hT hB hadj2
  have hne1 : j ≠ k := fun h => hsp.2.1 (hj.symm.trans (congrArg D.boundary.owner h))
  have hne2 : j ≠ D.boundary.next k := fun h => hsp.2.2 (hj.symm.trans (congrArg D.boundary.owner h))
  rcases h1 with rfl | h1
  · exact hne2 rfl
  · rcases h2 with h2 | h2
    · have h3 : ownerStep D 3 j = j := by
        change D.boundary.next (D.boundary.next (D.boundary.next j)) = j
        rw [← h1, ← h2]
      have hsh : boundaryShift D j 3 = boundaryShift D j 0 := by
        rw [← ownerStep_eq_boundaryShift, h3, boundaryShift_zero]
      have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j (by omega) (by omega)).mp hsh
      omega
    · exact hne1 (D.boundary.next_injective h2).symm

/-- **Unconditional `B = 16` `OO`-Chord Span Theorem**:
at `D.B = 16`, every `OO` Voronoi chord has cyclic span at most `2` (so every
`OOO` boundary edge belongs to a raw `OOO` ear, `quadCapCount D = 0`, and
`singleEarCount D ≤ 2`). -/
theorem b16_ooo_classified (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 16) :
    quadCapCount D = 0 ∧
    singleEarCount D ≤ 2 ∧
    (∀ k ∈ oooBoundaryEdges D, isRawOOOEars D k ∨ isRawOOOEars D (D.boundary.next k)) := by
  have hq0 : quadCapCount D = 0 := by
    by_contra hne
    have h1 : 1 ≤ quadCapCount D := Nat.pos_of_ne_zero hne
    have hrow : (D.B, 1, 2) ∈ oooAngleFrontierRows := by
      rw [hB]; simp [oooAngleFrontierRows]
    exact ooo_raw_ear_frontier_excluded D hT hrow (by omega) (by omega) (by omega)
  have he2 : singleEarCount D ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ singleEarCount D := by omega
    have hrow : (D.B, 3, 3) ∈ oooAngleFrontierRows := by
      rw [hB]; simp [oooAngleFrontierRows]
    exact ooo_raw_ear_frontier_excluded D hT hrow (by omega) (by omega) (by omega)
  refine ⟨hq0, he2, ?_⟩
  intro k hk
  have hbnd : boundaryEdgeApex D k ∈ BoundarySites D := (Finset.mem_filter.mp hk).2
  obtain ⟨j, hj⟩ := (mem_BoundarySites_iff D _).mp hbnd
  have hsp := boundaryEdgeApex_spec D k
  have hne1 : j ≠ k := fun h => hsp.2.1 (hj.symm.trans (congrArg D.boundary.owner h))
  have hne2 : j ≠ D.boundary.next k := fun h => hsp.2.2 (hj.symm.trans (congrArg D.boundary.owner h))
  have hadj1 : VoronoiAdjacent D.center (D.boundary.owner k) (D.boundary.owner j) := by
    rw [hj]
    exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.1.symm
      (boundaryEdgeFace_mem_left D k) hsp.1
  have hadj2 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next k)) (D.boundary.owner j) := by
    rw [hj]
    exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.2.symm
      (boundaryEdgeFace_mem_right D k) hsp.1
  let r := (j.val + D.B - k.val) % D.B
  have hr_lt : r < 16 := by rw [← hB]; exact Nat.mod_lt _ D.boundary.count_pos
  have hstep_r : ownerStep D r k = j := by
    apply Fin.ext; rw [ownerStep_val]
    have hkLt := k.isLt; have hjLt := j.isLt
    dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show k.val + (j.val + D.B - k.val) = j.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hjLt]
  have hr_ne0 : r ≠ 0 := by intro h0; rw [h0] at hstep_r; exact hne1 hstep_r.symm
  have hr_ne1 : r ≠ 1 := by intro h1; rw [h1] at hstep_r; exact hne2 hstep_r.symm
  have hkill : ∀ (u : Fin D.B) (span : ℕ), 3 ≤ span → span ≤ 7 →
      VoronoiAdjacent D.center (D.boundary.owner u) (D.boundary.owner (ownerStep D span u)) →
      False := by
    intro u span h3 h7 hadjU
    have hsum := total_polar_sum_le_of_oo_chord D hT u (by omega) h7 hadjU
    have ha0 : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr upperRadius_pos.le
    have hle13 : ((D.B - span : ℕ) : ℝ) ≤ ((16 - 2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show D.B - span ≤ 13 by omega)
    have hrow : (D.B, 1, 2) ∈ oooAngleFrontierRows := by
      rw [hB]; simp [oooAngleFrontierRows]
    exact ooo_angle_frontier_excluded D hT.1 hrow (by
      have h1 : ((D.B - 2 - 1 : ℕ) : ℝ) = ((16 - 2 - 1 : ℕ) : ℝ) := by rw [hB]
      have hmul : ((D.B - span : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) ≤
          ((16 - 2 - 1 : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) :=
        mul_le_mul_of_nonneg_right hle13 (by linarith)
      rw [h1]; simp only [Nat.cast_one, one_mul]
      exact hsum.trans (add_le_add hmul le_rfl))
  by_cases hr2 : r = 2
  · right
    have hjEq : j = D.boundary.next (D.boundary.next k) := by
      rw [← hstep_r, hr2]; rfl
    have hf := boundaryEdgeFace_unique D (D.boundary.next k)
      (boundaryEdgeFace_mem_right D k) (hjEq ▸ hj ▸ hsp.1)
    unfold isRawOOOEars
    rw [boundaryPrev_next, hf]
  · by_cases hr15 : r = 15
    · left
      have hjEq : j = boundaryPrev D k := by
        apply D.boundary.next_injective
        rw [boundaryNext_prev, ← hstep_r, hr15]
        apply Fin.ext
        change ((ownerStep D 15 k).val + 1) % D.B = k.val
        rw [ownerStep_val, Nat.mod_add_mod, show k.val + 15 + 1 = k.val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      have hf := boundaryEdgeFace_unique D (boundaryPrev D k)
        (hjEq ▸ hj ▸ hsp.1) (by rw [boundaryNext_prev]; exact boundaryEdgeFace_mem_left D k)
      exact hf.symm
    · exfalso
      by_cases hr7 : r ≤ 7
      · exact hkill k r (by omega) hr7 (hstep_r.symm ▸ hadj1)
      · by_cases hr8 : r = 8
        · have hstep7 : ownerStep D 7 (D.boundary.next k) = j := by
            rw [← hstep_r, hr8]; change ownerStep D 7 (ownerStep D 1 k) = ownerStep D 8 k
            rw [ownerStep_add]
          exact hkill (D.boundary.next k) 7 (by omega) (by omega) (hstep7.symm ▸ hadj2)
        · let r' := 16 - r
          have hstep_r' : ownerStep D r' j = k := by
            rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
            apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          have hadj1' : VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner k) :=
            ⟨hadj1.1.symm, hadj1.2.choose, hadj1.2.choose_spec.2, hadj1.2.choose_spec.1⟩
          by_cases hr'3 : 3 ≤ r'
          · exact hkill j r' hr'3 (by omega) (hstep_r'.symm ▸ hadj1')
          · have hr'2 : r' = 2 := by omega
            have hstep3 : ownerStep D 3 j = D.boundary.next k := by
              rw [show (3 : ℕ) = r' + 1 by omega, ← ownerStep_add, hstep_r']; rfl
            have hadj2' : VoronoiAdjacent D.center (D.boundary.owner j)
                (D.boundary.owner (D.boundary.next k)) :=
              ⟨hadj2.1.symm, hadj2.2.choose, hadj2.2.choose_spec.2, hadj2.2.choose_spec.1⟩
            exact hkill j 3 (by omega) (by omega) (hstep3.symm ▸ hadj2')

/-- At `D.B = 16`, absence of single ears implies `oooBoundaryEdges D = ∅` directly. -/
theorem b16_oooBoundaryEdges_empty_of_no_ears (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 16) (he1 : singleEarCount D = 0) :
    oooBoundaryEdges D = ∅ := by
  obtain ⟨hq0, _, hall⟩ := b16_ooo_classified D hT hB
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  have hnoRaw : ∀ j : Fin D.B, ¬ isRawOOOEars D j := by
    intro j hj
    by_cases hq : isQuadCap D j
    · have : 0 < quadCapCount D := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hq⟩⟩
      omega
    · have : 0 < singleEarCount D :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨hj, hq⟩⟩⟩
      omega
  rcases hall k hk with h | h
  · exact hnoRaw k h
  · exact hnoRaw (D.boundary.next k) h

/-! ### Section 2: Central-Patch Shell Ring, Exact Annulus Partition & Outer Fan Walk -/

/-- The origin-rooted central 2-connected block always has at least `5` vertices
(the origin deep site and its `≥ 4` interior neighbors). -/
theorem root_block_card_ge_five (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    ∃ root : InteriorVertex D.center,
      root.val ∈ DeepSites D ∧
      VoronoiCell D.center root.val (0, 0) ∧
      5 ≤ (originalBlock root).card := by
  obtain ⟨v₀, hv₀D, hv₀Cell⟩ := exists_origin_deep_site D hT
  have hv₀I : v₀ ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact DeepSites_subset_interior D hv₀D
  let root : InteriorVertex D.center := ⟨v₀, hv₀I⟩
  have hnotSh : root.val ∉ shellSites D.center :=
    Finset.disjoint_left.mp (disjoint_shell_deep D).symm hv₀D
  have hbypass := deep_bypass D.normalizedCover
  have hsub : insert v₀ (neighbors D.center v₀) ⊆ originalBlock root := by
    intro w hw
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hwN
    · exact origin_mem root
    · exact block_deep_neighbors root hbypass (origin_mem root) hnotSh (mem_neighbors.mp hwN)
  have hnotmem : v₀ ∉ neighbors D.center v₀ := by
    intro h; exact (mem_neighbors.mp h).1 rfl
  have hdeg4 : 4 ≤ (neighbors D.center v₀).card :=
    interior_degree_ge_four D (DeepSites_subset_interior D hv₀D)
  have hcard : 5 ≤ (insert v₀ (neighbors D.center v₀)).card := by
    rw [Finset.card_insert_of_notMem hnotmem]; omega
  exact ⟨root, hv₀D, hv₀Cell, hcard.trans (Finset.card_le_card hsub)⟩

/-- Core-block coverage witness on `D`: the origin-rooted 2-connected central
block covers all interior sites (`ShellSites D ∪ DeepSites D`), meaning `D`'s
interior subgraph has no cut-vertex separating any branch from the deep core. -/
structure CoreBlockCover (D : RadialStrictVoronoiCover 30 radius) where
  root : InteriorVertex D.center
  root_deep : root.val ∈ DeepSites D
  block_eq_interior : originalBlock root = D.interiorSites

/-- Canonical `CentralPatchBoundary.Data` on `D.interiorSites` extracted directly
from `CentralPatchBoundary.of_normalizedCover`. -/
def extractCentralPatchData (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D) :
    Data D.center D.interiorSites := by
  have hrootNotSh : hCore.root.val ∉ shellSites D.center :=
    Finset.disjoint_left.mp (disjoint_shell_deep D).symm hCore.root_deep
  have hdeepSub : deepSites D.center ⊆ originalBlock hCore.root := by
    rw [hCore.block_eq_interior]; exact DeepSites_subset_interior D
  have hcard3 : 3 ≤ (originalBlock hCore.root).card := by
    rw [hCore.block_eq_interior, ← shell_union_deep_eq_interior D,
      Finset.card_union_of_disjoint (disjoint_shell_deep D)]
    have hc := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.extracted_core_invariants D hT
    omega
  exact hCore.block_eq_interior ▸
    of_normalizedCover D.normalizedCover hCore.root hrootNotSh hdeepSub hcard3

theorem centralPatch_size_eq_shellCount {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) :
    P.size = shellCount D := by
  have h := P.size_eq_shell_card
  have hinter : D.interiorSites ∩ shellSites D.center = ShellSites D :=
    Finset.inter_eq_right.mpr (ShellSites_subset_interior D)
  rw [hinter] at h
  exact h

/-- Canonical CCW cyclic shell-ring ordering `Fin (shellCount D) → Fin D.m`
extracted from `CentralPatchBoundary.Data`. -/
def shellRing {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) : Fin (shellCount D) → Fin D.m :=
  fun t => P.vertex (t.cast (centralPatch_size_eq_shellCount P).symm)

theorem shellRing_shell {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) (t : Fin (shellCount D)) :
    shellRing P t ∈ ShellSites D :=
  (Finset.mem_inter.mp (P.vertex_mem _)).2

theorem shellRing_inj {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) :
    Function.Injective (shellRing P) := by
  intro a b hab
  have h := P.vertex.injective hab
  exact Fin.ext (by simpa using congrArg Fin.val h)

theorem shellRing_surj {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) :
    Finset.univ.image (shellRing P) = ShellSites D := by
  have hinter : D.interiorSites ∩ shellSites D.center = ShellSites D :=
    Finset.inter_eq_right.mpr (ShellSites_subset_interior D)
  rw [← hinter, ← P.vertex_image]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, shellRing]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.cast (centralPatch_size_eq_shellCount P), by simp⟩

/-- The finite set of all actual central faces (wholly contained in `D.interiorSites`). -/
def centralFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  Finset.univ.filter (fun f => f.val ⊆ D.interiorSites)

/-- Exact Euler face count for the central disk `centralFaces D`. -/
theorem centralFaces_card_eq (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) :
    (centralFaces D).card + shellCount D + 2 = 2 * (shellCount D + deepCount D) := by
  have hrootNotSh : hCore.root.val ∉ shellSites D.center :=
    Finset.disjoint_left.mp (disjoint_shell_deep D).symm hCore.root_deep
  have hdeepSub : deepSites D.center ⊆ originalBlock hCore.root := by
    rw [hCore.block_eq_interior]; exact DeepSites_subset_interior D
  have hcard3 : 3 ≤ (originalBlock hCore.root).card := by
    rw [hCore.block_eq_interior, ← shell_union_deep_eq_interior D,
      Finset.card_union_of_disjoint (disjoint_shell_deep D)]
    have hc := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.extracted_core_invariants D hT
    omega
  let P' : Data D.center (originalBlock hCore.root) := hCore.block_eq_interior.symm ▸ P
  have hfc := face_count D.normalizedCover hCore.root hrootNotSh hdeepSub hcard3 P'
  have hP'sz : P'.size = shellCount D := by
    have h1 := P'.size_eq_shell_card
    have h2 : originalBlock hCore.root ∩ shellSites D.center = ShellSites D := by
      rw [hCore.block_eq_interior]; exact Finset.inter_eq_right.mpr (ShellSites_subset_interior D)
    rw [h2] at h1
    exact h1
  have hIntCard : (originalBlock hCore.root).card = shellCount D + deepCount D := by
    rw [hCore.block_eq_interior, ← shell_union_deep_eq_interior D,
      Finset.card_union_of_disjoint (disjoint_shell_deep D)]
    rfl
  have hFaceEq : (centralFaces D).card =
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center
        (originalBlock hCore.root)).card := by
    rw [← face_card D.center (originalBlock hCore.root)]
    let e : ↥(centralFaces D) ≃
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.PatchFace D.center
          (originalBlock hCore.root) :=
      { toFun := fun f => ⟨f.val, hCore.block_eq_interior.symm ▸ (Finset.mem_filter.mp f.property).2⟩
        invFun := fun f => ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCore.block_eq_interior ▸ f.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe (centralFaces D), Fintype.card_congr e]
  rw [hFaceEq, ← hIntCard, ← hP'sz]
  exact hfc

/-- The `K` outer `SSO` rim faces `{P.vertex i, P.vertex (i+1), P.support i}`. -/
def ssoFaces {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) : Finset D.Face :=
  Finset.univ.image P.outsideFace

theorem outsideFace_injective {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) :
    Function.Injective P.outsideFace := by
  intro i j hij
  have hpair : ({P.vertex i, P.vertex (finRotate P.size i)} : Finset (Fin D.m)) =
      {P.vertex j, P.vertex (finRotate P.size j)} := by
    have hv (x : Fin P.size) :
        (P.outsideFace x).val ∩ D.interiorSites =
          {P.vertex x, P.vertex (finRotate P.size x)} := by
      rw [P.outside_vertices x]
      ext u
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have hu1 : P.vertex x ∈ D.interiorSites := (Finset.mem_inter.mp (P.vertex_mem x)).1
      have hu2 : P.vertex (finRotate P.size x) ∈ D.interiorSites :=
        (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size x))).1
      have hu3 : P.support x ∉ D.interiorSites := fun hm =>
        (mem_interiorSites_iff D _).mp hm (P.support_outer x)
      constructor
      · rintro ⟨rfl | rfl | rfl, huI⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hu3 huI).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hu1⟩
        · exact ⟨Or.inr (Or.inl rfl), hu2⟩
    rw [← hv i, ← hv j, hij]
  have hrim (x : Fin P.size) : (P.vertex x, P.vertex (finRotate P.size x)) ∈ rim D.center D.interiorSites := by
    rw [P.rim_complete]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have heq := rim_order_of_edge_eq D.normalizedCover (hrim i) (hrim j) (Subtype.ext hpair)
  exact P.vertex.injective heq.1

theorem ssoFaces_card_eq {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) :
    (ssoFaces P).card = shellCount D := by
  rw [ssoFaces, Finset.card_image_of_injective _ (outsideFace_injective P),
    Finset.card_univ, Fintype.card_fin, centralPatch_size_eq_shellCount P]

/-- The `B` boundary-edge `SOO` faces on a clean-boundary cover (`oooBoundaryEdges D = ∅`). -/
def sooFacesClean {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  Finset.univ.image (boundaryEdgeFace D)

theorem boundaryEdgeFace_injective_of_clean {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hClean : oooBoundaryEdges D = ∅) :
    Function.Injective (boundaryEdgeFace D) := by
  intro k₁ k₂ hEq
  have h7 := seven_le_boundary D
  have hApexSh (k : Fin D.B) : boundaryEdgeApex D k ∈ ShellSites D := by
    rcases boundaryEdgeApex_mem_boundary_or_shell D k with hb | hs
    · exfalso
      have hk : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩
      rw [hClean] at hk; exact Finset.notMem_empty k hk
    · exact hs
  have hBndPart (k : Fin D.B) :
      (boundaryEdgeFace D k).val ∩ BoundarySites D =
        {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
    rw [boundaryEdgeFace_val D k]
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    have hnot : boundaryEdgeApex D k ∉ BoundarySites D :=
      Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (hApexSh k)
    constructor
    · rintro ⟨rfl | rfl | rfl, hu⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnot hu).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
      · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
  have hpair : ({D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) =
      {D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} := by
    rw [← hBndPart k₁, ← hBndPart k₂, hEq]
  have hm1 : D.boundary.owner k₁ ∈
      ({D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
    rw [← hpair]; simp
  have hm2 : D.boundary.owner (D.boundary.next k₁) ∈
      ({D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
    rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1
  · exact D.owner_injective h1
  · rcases hm2 with h2 | h2
    · exfalso
      have h1' := D.owner_injective h1
      have h2' := D.owner_injective h2
      have hcyc : ownerStep D 2 k₂ = k₂ := by
        change D.boundary.next (D.boundary.next k₂) = k₂
        rw [← h1', h2']
      have hsh : boundaryShift D k₂ 2 = boundaryShift D k₂ 0 := by
        rw [← ownerStep_eq_boundaryShift, hcyc, boundaryShift_zero]
      have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k₂ (by omega) (by omega)).mp hsh
      omega
    · exact D.boundary.next_injective (D.owner_injective h2)

theorem sooFacesClean_card_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hClean : oooBoundaryEdges D = ∅) :
    (sooFacesClean D).card = D.B := by
  rw [sooFacesClean, Finset.card_image_of_injective _ (boundaryEdgeFace_injective_of_clean D hClean),
    Finset.card_univ, Fintype.card_fin]

/-- **Exact Clean-Boundary Face Partition Theorem on `D`**:
every actual Delaunay face of `D` belongs to exactly one of the three pairwise
disjoint families `centralFaces D` (`0` boundary owners), `ssoFaces P` (`1`
boundary owner), or `sooFacesClean D` (`2` boundary owners). -/
theorem clean_face_partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) (hClean : oooBoundaryEdges D = ∅) :
    Disjoint (centralFaces D) (ssoFaces P) ∧
    Disjoint (centralFaces D) (sooFacesClean D) ∧
    Disjoint (ssoFaces P) (sooFacesClean D) ∧
    centralFaces D ∪ ssoFaces P ∪ sooFacesClean D = Finset.univ := by
  have hApexSh (k : Fin D.B) : boundaryEdgeApex D k ∈ ShellSites D := by
    rcases boundaryEdgeApex_mem_boundary_or_shell D k with hb | hs
    · exfalso
      have hk : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩
      rw [hClean] at hk; exact Finset.notMem_empty k hk
    · exact hs
  have hBndCard_central (f : D.Face) (hf : f ∈ centralFaces D) :
      (f.val ∩ BoundarySites D).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hfI := (Finset.mem_filter.mp hf).2 (Finset.mem_inter.mp hv).1
    exact (mem_interiorSites_iff D v).mp hfI (Finset.mem_inter.mp hv).2
  have hBndCard_sso (f : D.Face) (hf : f ∈ ssoFaces P) :
      (f.val ∩ BoundarySites D).card = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    have heq : (P.outsideFace i).val ∩ BoundarySites D = {P.support i} := by
      rw [P.outside_vertices i]
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have h1 : P.vertex i ∉ BoundarySites D :=
        (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem i)).1
      have h2 : P.vertex (finRotate P.size i) ∉ BoundarySites D :=
        (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem _)).1
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩
        · exact (h1 hb).elim
        · exact (h2 hb).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), P.support_outer i⟩
    rw [heq, Finset.card_singleton]
  have hBndCard_soo (f : D.Face) (hf : f ∈ sooFacesClean D) :
      (f.val ∩ BoundarySites D).card = 2 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
    have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
      D.boundary.neighbor_labels_ne (by omega) k
    have heq : (boundaryEdgeFace D k).val ∩ BoundarySites D =
        {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
      rw [boundaryEdgeFace_val D k]
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have hnot : boundaryEdgeApex D k ∉ BoundarySites D :=
        Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (hApexSh k)
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnot hb).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
        · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
    rw [heq, Finset.card_pair hne]
  have hd1 : Disjoint (centralFaces D) (ssoFaces P) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have c1 := hBndCard_central f h1; have c2 := hBndCard_sso f h2; omega
  have hd2 : Disjoint (centralFaces D) (sooFacesClean D) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have c1 := hBndCard_central f h1; have c2 := hBndCard_soo f h2; omega
  have hd3 : Disjoint (ssoFaces P) (sooFacesClean D) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have c1 := hBndCard_sso f h1; have c2 := hBndCard_soo f h2; omega
  refine ⟨hd1, hd2, hd3, ?_⟩
  apply Finset.eq_univ_of_card
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
      Finset.card_union_of_disjoint hd1,
      ssoFaces_card_eq P, sooFacesClean_card_eq D hClean]
  have hcf := centralFaces_card_eq D hT hCore P
  have heu := face_count_euler D
  have hdec := site_decomposition D
  have hFcard : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
  omega

/-- The unique boundary-owner index `supIdx P i: Fin D.B` supporting the `i`-th
rim edge `(P.vertex i, P.vertex (i+1))`. -/
def supIdx {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) (i : Fin P.size) : Fin D.B :=
  ((mem_BoundarySites_iff D (P.support i)).mp (P.support_outer i)).choose

theorem owner_supIdx {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) (i : Fin P.size) :
    D.boundary.owner (supIdx P i) = P.support i :=
  ((mem_BoundarySites_iff D (P.support i)).mp (P.support_outer i)).choose_spec

/-- Exact directed-edge triple of `P.outsideFace i` on `D`. -/
theorem outsideFace_directedEdges {D : RadialStrictVoronoiCover 30 radius}
    (P : Data D.center D.interiorSites) (i : Fin P.size) :
    directedEdges (positiveTriangle (P.outsideFace i)) =
      {(P.vertex (finRotate P.size i), P.vertex i),
       (P.vertex i, P.support i),
       (P.support i, P.vertex (finRotate P.size i))} := by
  let f := P.outsideFace i
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hed := P.outside_edge i
  have hval := P.outside_vertices i
  have hverts : ({t.a, t.b, t.c} : Finset (Fin D.m)) =
      {P.vertex i, P.vertex (finRotate P.size i), P.support i} := by
    have hv := positiveTriangle_vertices f
    rw [hval] at hv
    simpa [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
  have hmemS : P.support i ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [hverts]; simp
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hed hmemS ⊢
  rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : t.c = P.support i := by
      rcases hmemS with h | h | h
      · exfalso
        have hI : P.vertex (finRotate P.size i) ∈ D.interiorSites :=
          (Finset.mem_inter.mp (P.vertex_mem _)).1
        exact (mem_interiorSites_iff D _).mp hI (h1 ▸ h.symm ▸ P.support_outer i)
      · exfalso
        have hI : P.vertex i ∈ D.interiorSites := (Finset.mem_inter.mp (P.vertex_mem _)).1
        exact (mem_interiorSites_iff D _).mp hI (h2 ▸ h.symm ▸ P.support_outer i)
      · exact h.symm
    rw [h1, h2, h3]
  · have h3 : t.a = P.support i := by
      rcases hmemS with h | h | h
      · exact h.symm
      · exfalso
        have hI : P.vertex (finRotate P.size i) ∈ D.interiorSites :=
          (Finset.mem_inter.mp (P.vertex_mem _)).1
        exact (mem_interiorSites_iff D _).mp hI (h1 ▸ h.symm ▸ P.support_outer i)
      · exfalso
        have hI : P.vertex i ∈ D.interiorSites := (Finset.mem_inter.mp (P.vertex_mem _)).1
        exact (mem_interiorSites_iff D _).mp hI (h2 ▸ h.symm ▸ P.support_outer i)
    rw [h1, h2, h3]; ext x; simp; tauto
  · have h3 : t.b = P.support i := by
      rcases hmemS with h | h | h
      · exfalso
        have hI : P.vertex i ∈ D.interiorSites := (Finset.mem_inter.mp (P.vertex_mem _)).1
        exact (mem_interiorSites_iff D _).mp hI (h2 ▸ h.symm ▸ P.support_outer i)
      · exact h.symm
      · exfalso
        have hI : P.vertex (finRotate P.size i) ∈ D.interiorSites :=
          (Finset.mem_inter.mp (P.vertex_mem _)).1
        exact (mem_interiorSites_iff D _).mp hI (h1 ▸ h.symm ▸ P.support_outer i)
    rw [h1, h2, h3]; ext x; simp; tauto

/-- Exact directed-edge triple of `boundaryEdgeFace D k` on `D`. -/
theorem boundaryEdgeFace_directedEdges {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    directedEdges (positiveTriangle (boundaryEdgeFace D k)) =
      {(D.boundary.owner k, D.boundary.owner (D.boundary.next k)),
       (D.boundary.owner (D.boundary.next k), boundaryEdgeApex D k),
       (boundaryEdgeApex D k, D.boundary.owner k)} := by
  obtain ⟨f, hf⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half k
  obtain ⟨_, _, ha, hb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f hf
  have hfeq : f = boundaryEdgeFace D k := boundaryEdgeFace_unique D k ha hb
  rw [hfeq] at hf
  let t := positiveTriangle (boundaryEdgeFace D k)
  have hsp := boundaryEdgeApex_spec D k
  have hverts : ({t.a, t.b, t.c} : Finset (Fin D.m)) =
      {D.boundary.owner k, D.boundary.owner (D.boundary.next k), boundaryEdgeApex D k} := by
    have hv := positiveTriangle_vertices (boundaryEdgeFace D k)
    rw [boundaryEdgeFace_val D k] at hv
    simpa [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
  have hmemA : boundaryEdgeApex D k ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [hverts]; simp
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf hmemA ⊢
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : t.c = boundaryEdgeApex D k := by
      rcases hmemA with h | h | h
      · exact (hsp.2.1 (h.trans h1.symm)).elim
      · exact (hsp.2.2 (h.trans h2.symm)).elim
      · exact h.symm
    rw [h1, h2, h3]
  · have h3 : t.a = boundaryEdgeApex D k := by
      rcases hmemA with h | h | h
      · exact h.symm
      · exact (hsp.2.1 (h.trans h1.symm)).elim
      · exact (hsp.2.2 (h.trans h2.symm)).elim
    rw [h1, h2, h3]; ext x; simp; tauto
  · have h3 : t.b = boundaryEdgeApex D k := by
      rcases hmemA with h | h | h
      · exact (hsp.2.2 (h.trans h2.symm)).elim
      · exact h.symm
      · exact (hsp.2.1 (h.trans h1.symm)).elim
    rw [h1, h2, h3]; ext x; simp; tauto

/-- **Master Clean-Annulus Outer-Fan Contiguity Theorem on Raw `D`**:
around every shell vertex `s = P.vertex i`, its `SOO` boundary fan is a single
contiguous CCW arc `[a, a+1..., b-1]` from `a = supIdx P (i - 1)` to
`b = supIdx P i`, with exact length `fanDegree D s`, exact boundary progression
`supIdx P i = ownerStep D (fanDegree D s) (supIdx P (i - 1))`, and exact
degree identity `siteDegree D s = interiorNeighborCount D s + fanDegree D s + 1`. -/
theorem clean_outer_fan_structure (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) (hClean : oooBoundaryEdges D = ∅)
    (i : Fin P.size) :
    let s := P.vertex i
    let a := supIdx P ((finRotate P.size).symm i)
    let b := supIdx P i
    let g := fanDegree D s
    ownerStep D g a = b ∧
    (∀ t < g, boundaryEdgeApex D (ownerStep D t a) = s) ∧
    shellBoundaryEdges D s = (Finset.univ.image (fun t : Fin g => ownerStep D t.val a)) ∧
    siteDegree D s = interiorNeighborCount D s + g + 1 := by
  intro s a b g
  have hpart := clean_face_partition D hT hCore P hClean
  have hsI : s ∈ D.interiorSites := (Finset.mem_inter.mp (P.vertex_mem i)).1
  have hsNb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsI
  let deg := siteDegree D s
  obtain ⟨v, F, hcyc⟩ := exists_cycle D.normalizedCover hsNb (k := deg) rfl
  have hdeg4 : 4 ≤ deg := interior_degree_ge_four D hsI
  have hdegPos : 0 < deg := by omega
  have hv_inj : Function.Injective v := by
    intro x y hxy
    have hF : F x = F y := by rw [(hcyc x).2, (hcyc y).2, hxy]
    exact F.injective hF
  have hstep_dir (j : Fin deg) :
      directedEdges (positiveTriangle (F j).val) =
        {(s, (v j).val), ((v j).val, (v (finRotate deg j)).val), ((v (finRotate deg j)).val, s)} := by
    rw [(hcyc j).2, step_edges D.normalizedCover hsNb (v j), (hcyc j).1]
  -- Locate `j0` with `F j0 = P.outsideFace (i - 1)`
  let iPrev := (finRotate P.size).symm i
  have hiPrev_rot : finRotate P.size iPrev = i := (finRotate P.size).apply_symm_apply i
  have hs_in_prev : s ∈ (P.outsideFace iPrev).val := by
    rw [P.outside_vertices iPrev, hiPrev_rot]; simp [s]
  let j0 : Fin deg := F.symm ⟨P.outsideFace iPrev, hs_in_prev⟩
  have hFj0 : (F j0).val = P.outsideFace iPrev :=
    congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace iPrev, hs_in_prev⟩)
  -- Identify `v j0 = P.vertex iPrev` and `v (j0 + 1) = P.support iPrev = owner a`
  have hv_j0_next : (v j0).val = P.vertex iPrev ∧ (v (finRotate deg j0)).val = D.boundary.owner a := by
    have hdir := hstep_dir j0
    rw [hFj0, outsideFace_directedEdges P iPrev, hiPrev_rot] at hdir
    have hmem : (s, P.vertex iPrev) ∈
        ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val),
          ((v (finRotate deg j0)).val, s)} : Finset (Fin D.m × Fin D.m)) := by
      rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    have hv0 : (v j0).val = P.vertex iPrev := by
      rcases hmem with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact ((v j0).property.1 h1).elim
      · exact ((v (finRotate deg j0)).property.1 h1).elim
    have hmem2 : (P.support iPrev, s) ∈
        ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val),
          ((v (finRotate deg j0)).val, s)} : Finset (Fin D.m × Fin D.m)) := by
      rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem2
    have hv1 : (v (finRotate deg j0)).val = P.support iPrev := by
      rcases hmem2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ((mem_interiorSites_iff D s).mp hsI (h1.symm ▸ P.support_outer iPrev)).elim
      · exact ((v (finRotate deg j0)).property.1 h2).elim
      · exact h1.symm
    exact ⟨hv0, hv1.trans (owner_supIdx P iPrev).symm⟩
  -- Locate `j1` with `F j1 = P.outsideFace i`
  have hs_in_cur : s ∈ (P.outsideFace i).val := by
    rw [P.outside_vertices i]; simp [s]
  let j1 : Fin deg := F.symm ⟨P.outsideFace i, hs_in_cur⟩
  have hFj1 : (F j1).val = P.outsideFace i :=
    congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace i, hs_in_cur⟩)
  have hv_j1_next : (v j1).val = D.boundary.owner b ∧
      (v (finRotate deg j1)).val = P.vertex (finRotate P.size i) := by
    have hdir := hstep_dir j1
    rw [hFj1, outsideFace_directedEdges P i] at hdir
    have hmem : (s, P.support i) ∈
        ({(s, (v j1).val), ((v j1).val, (v (finRotate deg j1)).val),
          ((v (finRotate deg j1)).val, s)} : Finset (Fin D.m × Fin D.m)) := by
      rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    have hv0 : (v j1).val = P.support i := by
      rcases hmem with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact ((v j1).property.1 h1).elim
      · exact ((v (finRotate deg j1)).property.1 h1).elim
    have hmem2 : (P.vertex (finRotate P.size i), s) ∈
        ({(s, (v j1).val), ((v j1).val, (v (finRotate deg j1)).val),
          ((v (finRotate deg j1)).val, s)} : Finset (Fin D.m × Fin D.m)) := by
      rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem2
    have hv1 : (v (finRotate deg j1)).val = P.vertex (finRotate P.size i) := by
      rcases hmem2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (P.consecutive_ne D.normalizedCover i h1.symm).elim
      · exact ((v (finRotate deg j1)).property.1 h2).elim
      · exact h1.symm
    exact ⟨hv0.trans (owner_supIdx P i).symm, hv1⟩
  -- Helper: cyclic shift on `Fin deg`
  let rot (t : ℕ) (x : Fin deg) : Fin deg := (finRotate deg)^[t] x
  have hrot_val (t : ℕ) (x : Fin deg) : (rot t x).val = (x.val + t) % deg := by
    induction t with
    | zero => simp [rot, Nat.mod_eq_of_lt x.isLt]
    | succ m ih =>
      dsimp only [rot]
      rw [Function.iterate_succ_apply',
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      change ((rot m x).val + 1) % deg = (x.val + (m + 1)) % deg
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hrot_succ (t : ℕ) (x : Fin deg) : rot (t + 1) x = finRotate deg (rot t x) :=
    Function.iterate_succ_apply' (finRotate deg) t x
  -- Distance `d01` from `j0` to `j1` satisfies `1 ≤ d01 ≤ deg - 1`
  have hj01 : j0 ≠ j1 := by
    intro heq
    have hF := congrArg (fun x => (F x).val) heq
    rw [hFj0, hFj1] at hF
    have hiEq := outsideFace_injective P hF
    have hrot_eq : finRotate P.size i = i := by
      conv_lhs => rw [← hiEq]; exact hiPrev_rot
    exact P.consecutive_ne D.normalizedCover i (congrArg P.vertex hrot_eq.symm)
  let d01 := (j1.val + deg - j0.val) % deg
  have hd01_lt : d01 < deg := Nat.mod_lt _ hdegPos
  have hrot_j0_j1 : rot d01 j0 = j1 := by
    apply Fin.ext; rw [hrot_val]
    have h0 := j0.isLt; have h1 := j1.isLt
    dsimp [d01]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j0.val + (j1.val + deg - j0.val) = j1.val + deg by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  have hd01_pos : 1 ≤ d01 := by
    by_contra h0
    have hz : d01 = 0 := by omega
    rw [hz] at hrot_j0_j1
    exact hj01 hrot_j0_j1
  let m := d01 - 1
  -- Key step 1: classify every face `F (rot (1 + t) j0)` for `t < m` as `boundaryEdgeFace D (ownerStep D t a)`
  have hOuterArc : ∀ t ≤ m,
      (v (rot (1 + t) j0)).val = D.boundary.owner (ownerStep D t a) ∧
      (∀ ht : t < m,
        (F (rot (1 + t) j0)).val = boundaryEdgeFace D (ownerStep D t a) ∧
        boundaryEdgeApex D (ownerStep D t a) = s) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hv1 : (v (rot 1 j0)).val = D.boundary.owner (ownerStep D 0 a) := hv_j0_next.2
      refine ⟨hv1, fun hm0 => ?_⟩
      -- Face `F (rot 1 j0)` contains `(s, owner a)`, and `rot 1 j0 ≠ j1` since `0 < m`
      have hne1 : rot 1 j0 ≠ j1 := by
        intro h
        have hv := congrArg Fin.val (h.trans hrot_j0_j1.symm)
        rw [hrot_val, hrot_val] at hv
        have h0 := j0.isLt
        have hsub (x : ℕ) (hx : x < deg) : (j0.val + x) % deg = if j0.val + x < deg then j0.val + x else j0.val + x - deg := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [← Nat.mod_eq_of_lt (show j0.val + x - deg < deg by omega),
              ← Nat.add_mod_right (j0.val + x - deg) deg,
              show j0.val + x - deg + deg = j0.val + x by omega]
        rw [hsub 1 (by omega), hsub d01 hd01_lt] at hv
        split_ifs at hv <;> omega
      have hmemU : (F (rot 1 j0)).val ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
        rw [hpart.2.2.2]; exact Finset.mem_univ _
      have hdir := hstep_dir (rot 1 j0)
      have hedIn : (s, D.boundary.owner a) ∈ directedEdges (positiveTriangle (F (rot 1 j0)).val) := by
        rw [hdir, hv1]; simp [ownerStep]
      simp only [Finset.mem_union] at hmemU
      rcases hmemU with (hc | hsso) | hsoo
      · exfalso
        have hoI : D.boundary.owner a ∈ D.interiorSites := by
          obtain ⟨_, _, _, hoF, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ hedIn
          exact (Finset.mem_filter.mp hc).2 hoF
        exact (mem_interiorSites_iff D _).mp hoI (D.boundary.owner_boundary a)
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
        rw [← huEq, outsideFace_directedEdges P u] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem u)).1
            (h2 ▸ D.boundary.owner_boundary a)
        · have hui : u = i := P.vertex.injective h1.symm
          rw [hui] at huEq
          exact hne1 (F.injective (Subtype.ext (huEq.symm.trans hFj1.symm)))
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ P.support_outer u)
      · obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hsoo
        rw [← hkEq, boundaryEdgeFace_directedEdges D k] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary k)).elim
        · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)).elim
        · have hka : k = a := D.owner_injective h2.symm
          rw [hka] at hkEq h1
          exact ⟨hkEq.symm, h1.symm⟩
    | succ t' ih =>
      intro htm
      obtain ⟨hvPrev, hFacePrev⟩ := ih (by omega)
      obtain ⟨hFprevEq, hApPrev⟩ := hFacePrev (by omega)
      -- Advance `v` from `1 + t'` to `1 + (t' + 1)` via `boundaryEdgeFace D (ownerStep D t' a)`
      have hvNext : (v (rot (1 + (t' + 1)) j0)).val =
          D.boundary.owner (ownerStep D (t' + 1) a) := by
        have hdir := hstep_dir (rot (1 + t') j0)
        rw [hFprevEq, boundaryEdgeFace_directedEdges D (ownerStep D t' a), hApPrev] at hdir
        have hmem : (D.boundary.owner (ownerStep D (t' + 1) a), s) ∈
            ({(s, (v (rot (1 + t') j0)).val),
              ((v (rot (1 + t') j0)).val, (v (finRotate deg (rot (1 + t') j0))).val),
              ((v (finRotate deg (rot (1 + t') j0))).val, s)} : Finset (Fin D.m × Fin D.m)) := by
          rw [← hdir]
          have hn : D.boundary.next (ownerStep D t' a) = ownerStep D (t' + 1) a :=
            (Function.iterate_succ_apply' D.boundary.next t' a).symm
          rw [hn]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        have hrot_eq : finRotate deg (rot (1 + t') j0) = rot (1 + (t' + 1)) j0 :=
          (hrot_succ (1 + t') j0).symm
        rw [hrot_eq] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ((mem_interiorSites_iff D s).mp hsI (h1.symm ▸ D.boundary.owner_boundary _)).elim
        · exact ((v (rot (1 + (t' + 1)) j0)).property.1 h2).elim
        · exact h1.symm
      refine ⟨hvNext, fun hltm => ?_⟩
      have hne1 : rot (1 + (t' + 1)) j0 ≠ j1 := by
        intro h
        have hv := congrArg Fin.val (h.trans hrot_j0_j1.symm)
        rw [hrot_val, hrot_val] at hv
        have h0 := j0.isLt
        have hsub (x : ℕ) (hx : x < deg) : (j0.val + x) % deg = if j0.val + x < deg then j0.val + x else j0.val + x - deg := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [← Nat.mod_eq_of_lt (show j0.val + x - deg < deg by omega),
              ← Nat.add_mod_right (j0.val + x - deg) deg,
              show j0.val + x - deg + deg = j0.val + x by omega]
        rw [hsub (1 + (t' + 1)) (by omega), hsub d01 hd01_lt] at hv
        split_ifs at hv <;> omega
      have hmemU : (F (rot (1 + (t' + 1)) j0)).val ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
        rw [hpart.2.2.2]; exact Finset.mem_univ _
      have hdir := hstep_dir (rot (1 + (t' + 1)) j0)
      have hedIn : (s, D.boundary.owner (ownerStep D (t' + 1) a)) ∈
          directedEdges (positiveTriangle (F (rot (1 + (t' + 1)) j0)).val) := by
        rw [hdir, hvNext]; simp
      simp only [Finset.mem_union] at hmemU
      rcases hmemU with (hc | hsso) | hsoo
      · exfalso
        have hoI : D.boundary.owner (ownerStep D (t' + 1) a) ∈ D.interiorSites := by
          obtain ⟨_, _, _, hoF, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ hedIn
          exact (Finset.mem_filter.mp hc).2 hoF
        exact (mem_interiorSites_iff D _).mp hoI (D.boundary.owner_boundary _)
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
        rw [← huEq, outsideFace_directedEdges P u] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem u)).1
            (h2 ▸ D.boundary.owner_boundary _)
        · have hui : u = i := P.vertex.injective h1.symm
          rw [hui] at huEq
          exact hne1 (F.injective (Subtype.ext (huEq.symm.trans hFj1.symm)))
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ P.support_outer u)
      · obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hsoo
        rw [← hkEq, boundaryEdgeFace_directedEdges D k] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary k)).elim
        · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)).elim
        · have hka : k = ownerStep D (t' + 1) a := D.owner_injective h2.symm
          rw [hka] at hkEq h1
          exact ⟨hkEq.symm, h1.symm⟩
  have hstep_m_eq : ownerStep D m a = b := by
    have h1 := (hOuterArc m le_rfl).1
    have hrot_m : rot (1 + m) j0 = j1 := by
      have : 1 + m = d01 := by omega
      rw [this]; exact hrot_j0_j1
    rw [hrot_m, hv_j1_next.1] at h1
    exact D.owner_injective h1.symm
  -- Key step 2: every face in the complementary arc `rot (1 + d01 + r) j0` (`r < deg - 1 - d01`)
  -- lies in `centralFaces D`, and every vertex `v (rot (1 + d01 + r) j0)` (`r ≤ deg - 1 - d01`)
  -- lies in `D.interiorSites`.
  let rem := deg - 1 - d01
  have hInnerArc : ∀ r ≤ rem,
      (v (rot (d01 + 1 + r) j0)).val ∈ D.interiorSites ∧
      (∀ hr : r < rem, (F (rot (d01 + 1 + r) j0)).val ∈ centralFaces D) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hvStart : (v (rot (d01 + 1) j0)).val ∈ D.interiorSites := by
        rw [hrot_succ d01 j0, hrot_j0_j1, hv_j1_next.2]
        exact (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).1
      refine ⟨hvStart, fun hrem0 => ?_⟩
      have hne0 : rot (d01 + 1) j0 ≠ j0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [hrot_val] at hv
        have h0 := j0.isLt
        by_cases hlt : j0.val + (d01 + 1) < deg
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hsub : (j0.val + (d01 + 1)) % deg = j0.val + (d01 + 1) - deg := by
            rw [← Nat.mod_eq_of_lt (show j0.val + (d01 + 1) - deg < deg by omega),
              ← Nat.add_mod_right (j0.val + (d01 + 1) - deg) deg,
              show j0.val + (d01 + 1) - deg + deg = j0.val + (d01 + 1) by omega]
          rw [hsub] at hv; omega
      have hmemU : (F (rot (d01 + 1) j0)).val ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
        rw [hpart.2.2.2]; exact Finset.mem_univ _
      have hdir := hstep_dir (rot (d01 + 1) j0)
      have hedIn : (s, (v (rot (d01 + 1) j0)).val) ∈
          directedEdges (positiveTriangle (F (rot (d01 + 1) j0)).val) := by
        rw [hdir]; simp
      simp only [Finset.mem_union] at hmemU
      rcases hmemU with (hc | hsso) | hsoo
      · exact hc
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
        rw [← huEq, outsideFace_directedEdges P u] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have hui : u = iPrev := by
            apply (finRotate P.size).injective
            rw [hiPrev_rot]; exact P.vertex.injective h1.symm
          rw [hui] at huEq
          exact hne0 (F.injective (Subtype.ext (huEq.symm.trans hFj0.symm)))
        · exact (mem_interiorSites_iff D _).mp hvStart (h2 ▸ P.support_outer u)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ P.support_outer u)
      · exfalso
        obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hsoo
        rw [← hkEq, boundaryEdgeFace_directedEdges D k] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary k)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp hvStart (h2 ▸ D.boundary.owner_boundary k)
    | succ r' ih =>
      intro hrle
      obtain ⟨_, hFprev⟩ := ih (by omega)
      have hcPrev := hFprev (by omega)
      have hvNext : (v (rot (d01 + 1 + (r' + 1)) j0)).val ∈ D.interiorSites := by
        have hdir := hstep_dir (rot (d01 + 1 + r') j0)
        have hrot_step : rot (d01 + 1 + (r' + 1)) j0 = finRotate deg (rot (d01 + 1 + r') j0) := by
          rw [show d01 + 1 + (r' + 1) = (d01 + 1 + r') + 1 by omega]
          exact hrot_succ (d01 + 1 + r') j0
        have hed : ((v (rot (d01 + 1 + (r' + 1)) j0)).val, s) ∈
            directedEdges (positiveTriangle (F (rot (d01 + 1 + r') j0)).val) := by
          rw [hdir, hrot_step]; simp
        obtain ⟨_, _, hvm, _, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ hed
        exact (Finset.mem_filter.mp hcPrev).2 hvm
      refine ⟨hvNext, fun hrlt => ?_⟩
      have hne0 : rot (d01 + 1 + (r' + 1)) j0 ≠ j0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [hrot_val] at hv
        have h0 := j0.isLt
        by_cases hlt : j0.val + (d01 + 1 + (r' + 1)) < deg
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hsub : (j0.val + (d01 + 1 + (r' + 1))) % deg = j0.val + (d01 + 1 + (r' + 1)) - deg := by
            rw [← Nat.mod_eq_of_lt (show j0.val + (d01 + 1 + (r' + 1)) - deg < deg by omega),
              ← Nat.add_mod_right (j0.val + (d01 + 1 + (r' + 1)) - deg) deg,
              show j0.val + (d01 + 1 + (r' + 1)) - deg + deg = j0.val + (d01 + 1 + (r' + 1)) by omega]
          rw [hsub] at hv; omega
      have hmemU : (F (rot (d01 + 1 + (r' + 1)) j0)).val ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
        rw [hpart.2.2.2]; exact Finset.mem_univ _
      have hdir := hstep_dir (rot (d01 + 1 + (r' + 1)) j0)
      have hedIn : (s, (v (rot (d01 + 1 + (r' + 1)) j0)).val) ∈
          directedEdges (positiveTriangle (F (rot (d01 + 1 + (r' + 1)) j0)).val) := by
        rw [hdir]; simp
      simp only [Finset.mem_union] at hmemU
      rcases hmemU with (hc | hsso) | hsoo
      · exact hc
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
        rw [← huEq, outsideFace_directedEdges P u] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have hui : u = iPrev := by
            apply (finRotate P.size).injective
            rw [hiPrev_rot]; exact P.vertex.injective h1.symm
          rw [hui] at huEq
          exact hne0 (F.injective (Subtype.ext (huEq.symm.trans hFj0.symm)))
        · exact (mem_interiorSites_iff D _).mp hvNext (h2 ▸ P.support_outer u)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ P.support_outer u)
      · exfalso
        obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hsoo
        rw [← hkEq, boundaryEdgeFace_directedEdges D k] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary k)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp hvNext (h2 ▸ D.boundary.owner_boundary k)
  -- Key step 3: `shellBoundaryEdges D s` is exactly `{ownerStep D t a | t < m}`.
  have hEdgesEq : shellBoundaryEdges D s = Finset.univ.image (fun t : Fin m => ownerStep D t.val a) := by
    ext k
    simp only [shellBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hAp
      have hsIn : s ∈ (boundaryEdgeFace D k).val := hAp ▸ (boundaryEdgeApex_spec D k).1
      let j := F.symm ⟨boundaryEdgeFace D k, hsIn⟩
      have hFj : (F j).val = boundaryEdgeFace D k :=
        congrArg Subtype.val (F.apply_symm_apply ⟨boundaryEdgeFace D k, hsIn⟩)
      let dist := (j.val + deg - j0.val) % deg
      have hdist_lt : dist < deg := Nat.mod_lt _ hdegPos
      have hrot_d : rot dist j0 = j := by
        apply Fin.ext; rw [hrot_val]
        have h0 := j0.isLt; have hj := j.isLt
        dsimp [dist]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j0.val + (j.val + deg - j0.val) = j.val + deg by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hsoo : (F j).val ∈ sooFacesClean D := hFj ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      have hd_ne0 : dist ≠ 0 := by
        intro h0
        have : j = j0 := by rw [← hrot_d, h0]; rfl
        rw [this, hFj0] at hsoo
        exact Finset.disjoint_left.mp hpart.2.2.1 (Finset.mem_image.mpr ⟨iPrev, Finset.mem_univ _, rfl⟩) hsoo
      have hd_ne01 : dist ≠ d01 := by
        intro h01
        have : j = j1 := by rw [← hrot_d, h01]; exact hrot_j0_j1
        rw [this, hFj1] at hsoo
        exact Finset.disjoint_left.mp hpart.2.2.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hsoo
      have hd_lt01 : dist < d01 := by
        by_contra hge
        have hge1 : d01 + 1 ≤ dist := by omega
        let r := dist - (d01 + 1)
        have hrlt : r < rem := by omega
        have hc := (hInnerArc r (by omega)).2 hrlt
        have hre : d01 + 1 + r = dist := by omega
        rw [hre, hrot_d] at hc
        exact Finset.disjoint_left.mp hpart.2.1 hc hsoo
      let t : Fin m := ⟨dist - 1, by omega⟩
      have ht_eq : 1 + t.val = dist := by dsimp [t]; omega
      have hF_t := ((hOuterArc t.val (by omega)).2 t.isLt).1
      rw [ht_eq, hrot_d, hFj] at hF_t
      exact ⟨t, (boundaryEdgeFace_injective_of_clean D hClean hF_t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ((hOuterArc t.val (by omega)).2 t.isLt).2
  -- Key step 4: `m < D.B` (in fact `m + 1 ≤ D.B`, since `v` maps `0..m` injectively into boundary owners!)
  have hm_lt_B : m + 1 ≤ D.B := by
    let S_o : Finset (Fin D.m) := Finset.univ.image (fun t : Fin (m + 1) => (v (rot (1 + t.val) j0)).val)
    have hsub : S_o ⊆ BoundarySites D := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      rw [(hOuterArc t.val (by omega)).1]
      exact D.boundary.owner_boundary _
    have hinj_rot : Function.Injective (fun t : Fin (m + 1) => rot (1 + t.val) j0) := by
      intro x y hxy
      have hv := congrArg Fin.val hxy
      rw [hrot_val, hrot_val] at hv
      have h0 := j0.isLt
      have hsub2 (z : ℕ) (hz : z < deg) : (j0.val + z) % deg = if j0.val + z < deg then j0.val + z else j0.val + z - deg := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [← Nat.mod_eq_of_lt (show j0.val + z - deg < deg by omega),
            ← Nat.add_mod_right (j0.val + z - deg) deg,
            show j0.val + z - deg + deg = j0.val + z by omega]
      rw [hsub2 (1 + x.val) (by omega), hsub2 (1 + y.val) (by omega)] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    have hcard : S_o.card = m + 1 := by
      dsimp only [S_o]
      rw [Finset.card_image_of_injective _ (fun x y h => hinj_rot (hv_inj (Subtype.ext h)))]
      simp
    have hle := Finset.card_le_card hsub
    rw [hcard, BoundarySites_card] at hle
    exact hle
  have hg_eq : g = m := by
    dsimp only [g]
    unfold fanDegree
    rw [hEdgesEq, Finset.card_image_of_injective _ (ownerStep_injOn D a (by omega))]
    simp
  -- Key step 5: `interiorNeighborCount D s = deg - (m + 1)` -> `deg = interiorNeighborCount + g + 1`.
  have hIntCount : interiorNeighborCount D s + (m + 1) = deg := by
    let eShift : Fin deg ≃ Fin deg :=
      { toFun := fun t => rot t.val j0
        invFun := fun j => ⟨(j.val + deg - j0.val) % deg, Nat.mod_lt _ hdegPos⟩
        left_inv := fun t => by
          apply Fin.ext
          change ((rot t.val j0).val + deg - j0.val) % deg = t.val
          rw [hrot_val]
          have h0 := j0.isLt; have ht := t.isLt
          by_cases hlt : j0.val + t.val < deg
          · rw [Nat.mod_eq_of_lt hlt, show j0.val + t.val + deg - j0.val = t.val + deg by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · have hsub : (j0.val + t.val) % deg = j0.val + t.val - deg := by
              rw [← Nat.mod_eq_of_lt (show j0.val + t.val - deg < deg by omega),
                ← Nat.add_mod_right (j0.val + t.val - deg) deg,
                show j0.val + t.val - deg + deg = j0.val + t.val by omega]
            rw [hsub, show j0.val + t.val - deg + deg - j0.val = t.val by omega, Nat.mod_eq_of_lt ht]
        right_inv := fun j => by
          apply Fin.ext
          change (rot ((j.val + deg - j0.val) % deg) j0).val = j.val
          rw [hrot_val]
          have h0 := j0.isLt; have hj := j.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j0.val + (j.val + deg - j0.val) = j.val + deg by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
    have himg_all : Finset.univ.image (fun t : Fin deg => (v (eShift t)).val) = neighbors D.center s := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        exact mem_neighbors.mpr (v (eShift t)).property
      · rw [Finset.card_image_of_injective _ (fun x y h => eShift.injective (hv_inj (Subtype.ext h))),
          Finset.card_univ, Fintype.card_fin]
        exact le_rfl
    have hfilt_eq :
        (Finset.univ.filter (fun t : Fin deg => (v (eShift t)).val ∈ D.interiorSites)) =
        Finset.univ.filter (fun t : Fin deg => t.val = 0 ∨ d01 + 1 ≤ t.val) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hI
        by_contra hnot
        push Not at hnot
        have h1 : 1 ≤ t.val := by omega
        have h2 : t.val ≤ d01 := by omega
        have hEq : t.val = 1 + (t.val - 1) := by omega
        have ho := (hOuterArc (t.val - 1) (by omega)).1
        rw [← hEq] at ho
        change (v (rot t.val j0)).val ∈ D.interiorSites at hI
        rw [ho] at hI
        exact (mem_interiorSites_iff D _).mp hI (D.boundary.owner_boundary _)
      · rintro (ht0 | htge)
        · have he0 : eShift t = j0 := by dsimp [eShift]; rw [ht0]; rfl
          rw [he0, hv_j0_next.1]
          exact (Finset.mem_inter.mp (P.vertex_mem iPrev)).1
        · let r := t.val - (d01 + 1)
          have hre : d01 + 1 + r = t.val := by omega
          have hI := (hInnerArc r (by omega)).1
          rw [hre] at hI
          exact hI
    have hIntImg : (Finset.univ.filter (fun t : Fin deg => (v (eShift t)).val ∈ D.interiorSites)).image
        (fun t : Fin deg => (v (eShift t)).val) = neighbors D.center s ∩ D.interiorSites := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨t, htI, rfl⟩
        exact ⟨mem_neighbors.mpr (v (eShift t)).property, htI⟩
      · rintro ⟨hxN, hxI⟩
        rw [← himg_all] at hxN
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxN
        exact ⟨t, hxI, rfl⟩
    have hCardInt : interiorNeighborCount D s =
        (Finset.univ.filter (fun t : Fin deg => t.val = 0 ∨ d01 + 1 ≤ t.val)).card := by
      unfold interiorNeighborCount
      rw [← hIntImg, Finset.card_image_of_injective _
        (fun x y h => eShift.injective (hv_inj (Subtype.ext h))), hfilt_eq]
    have hCardComp : (Finset.univ.filter (fun t : Fin deg => ¬ (t.val = 0 ∨ d01 + 1 ≤ t.val))).card =
        m + 1 := by
      have himg : (Finset.univ.filter (fun t : Fin deg => ¬ (t.val = 0 ∨ d01 + 1 ≤ t.val))) =
          Finset.univ.image (fun u : Fin (m + 1) => (⟨1 + u.val, by omega⟩ : Fin deg)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_or, not_le]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨t.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨u, rfl⟩
          exact ⟨by dsimp; omega, by dsimp; omega⟩
      rw [himg, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    have htot : (Finset.univ.filter (fun t : Fin deg => t.val = 0 ∨ d01 + 1 ≤ t.val)).card +
        (Finset.univ.filter (fun t : Fin deg => ¬ (t.val = 0 ∨ d01 + 1 ≤ t.val))).card = deg := by
      have hdisj : Disjoint (Finset.univ.filter (fun t : Fin deg => t.val = 0 ∨ d01 + 1 ≤ t.val))
          (Finset.univ.filter (fun t : Fin deg => ¬ (t.val = 0 ∨ d01 + 1 ≤ t.val))) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : (Finset.univ.filter (fun t : Fin deg => t.val = 0 ∨ d01 + 1 ≤ t.val)) ∪
          (Finset.univ.filter (fun t : Fin deg => ¬ (t.val = 0 ∨ d01 + 1 ≤ t.val))) = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hg_eq]
  exact ⟨hstep_m_eq, fun t ht => ((hOuterArc t (by omega)).2 ht).2, hEdgesEq, by omega⟩

/-- **Automatic Positive-Fan Theorem for Every `SSS` Ear Tip on `D`**:
every shell vertex `s = P.vertex i` with `interiorNeighborCount D s = 2` (an `SSS`
ear tip on the clean-boundary shell ring) unconditionally satisfies `1 ≤ fanDegree D s`
from `interior_degree_ge_four`. -/
theorem earTip_fanDegree_ge_one (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) (hClean : oooBoundaryEdges D = ∅)
    (i : Fin P.size) (hEarTip : interiorNeighborCount D (P.vertex i) = 2) :
    1 ≤ fanDegree D (P.vertex i) := by
  have hdeg := (clean_outer_fan_structure D hT hCore P hClean i).2.2.2
  have h4 : 4 ≤ siteDegree D (P.vertex i) :=
    interior_degree_ge_four D (Finset.mem_inter.mp (P.vertex_mem i)).1
  omega

/-- Every ordinary (`hShell = 3`) zero-fan (`g = 0`) shell site on a clean boundary
has exact Voronoi degree `4` and shares the same boundary owner `O` across both
incident `SSO` rim faces. -/
theorem ordinary_zero_shell_deg_four (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) (hClean : oooBoundaryEdges D = ∅)
    (i : Fin P.size)
    (hOrd : interiorNeighborCount D (P.vertex i) = 3)
    (hZero : fanDegree D (P.vertex i) = 0) :
    siteDegree D (P.vertex i) = 4 ∧
    P.support ((finRotate P.size).symm i) = P.support i := by
  have hfan := clean_outer_fan_structure D hT hCore P hClean i
  have hdeg : siteDegree D (P.vertex i) = 4 := by omega
  have hsup : supIdx P ((finRotate P.size).symm i) = supIdx P i := by
    have h1 := hfan.1
    rw [hZero] at h1
    exact h1
  exact ⟨hdeg, by rw [← owner_supIdx, ← owner_supIdx, hsup]⟩

/-- Whenever `zeroFanCount D ≤ 2`, no triple-zero ordinary run (`WordPred.noOrd000`)
can occur on `extractedShellWord D ring`. -/
theorem evalWordPred_noOrd000_of_zeroFan_le_two {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {K : ℕ} (hK3 : 3 ≤ K)
    (ring : Fin K → Fin D.m)
    (ring_shell : ∀ t : Fin K, ring t ∈ ShellSites D)
    (ring_inj : Function.Injective ring)
    (hz2 : zeroFanCount D ≤ 2) (sid : Nat) :
    evalWordPred .noOrd000 (extractedHShell D ring) sid (extractedShellWord D ring) = true := by
  have hKne : (K == 0) = false := by
    cases K with | zero => omega | succ _ => rfl
  dsimp only [evalWordPred]
  rw [extractedShellWord_length, hKne]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, Bool.and_eq_true, beq_iff_eq]
  intro i hi hcontra
  rcases hcontra with ⟨⟨⟨⟨⟨hg0, hg1⟩, hg2⟩, _⟩, _⟩, _⟩
  let i0 : Fin K := ⟨i, hi⟩
  let i1 : Fin K := ⟨(i + 1) % K, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin K := ⟨(i + 2) % K, Nat.mod_lt _ (by omega)⟩
  have hne01 : i0 ≠ i1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv
    by_cases hlt : i + 1 < K
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i + 1 = K := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hne12 : i1 ≠ i2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv
    have h1 : ((i + 1) % K + 1) % K = (i + 2) % K := by rw [Nat.mod_add_mod]
    have hlt1 : (i + 1) % K < K := Nat.mod_lt _ (by omega)
    by_cases hlt : (i + 1) % K + 1 < K
    · rw [← h1, Nat.mod_eq_of_lt hlt] at hv; omega
    · have : (i + 1) % K + 1 = K := by omega
      rw [← h1, this, Nat.mod_self] at hv; omega
  have hne02 : i0 ≠ i2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv
    by_cases hlt : i + 2 < K
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hsub : (i + 2) % K = i + 2 - K := by
        rw [← Nat.mod_eq_of_lt (show i + 2 - K < K by omega),
          ← Nat.add_mod_right (i + 2 - K) K, show i + 2 - K + K = i + 2 by omega]
      rw [hsub] at hv; omega
  rw [extractedShellWord_getD D ring i0.isLt] at hg0
  rw [extractedShellWord_getD D ring i1.isLt] at hg1
  rw [extractedShellWord_getD D ring i2.isLt] at hg2
  have hsub : ({ring i0, ring i1, ring i2} : Finset (Fin D.m)) ⊆ zeroFanSites D := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ring_shell i0, hg0⟩
    · exact Finset.mem_filter.mpr ⟨ring_shell i1, hg1⟩
    · exact Finset.mem_filter.mpr ⟨ring_shell i2, hg2⟩
  have h3 : ({ring i0, ring i1, ring i2} : Finset (Fin D.m)).card = 3 := by
    simp [ring_inj.ne hne01, ring_inj.ne hne02, ring_inj.ne hne12]
  have hle := Finset.card_le_card hsub
  rw [h3] at hle
  unfold zeroFanCount at hz2
  omega

/-! ### Section 3: Outerplanar Deep Core, Ear/Cap Excision & `PhysicalSkeletonEmbedding` -/

/-- No four deep (or arbitrary) sites of `D` can form a 4-clique `K_4`. -/
theorem no_deep_four_clique {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (v : Fin 4 ↪ Fin D.m)
    (hcomplete : ∀ i j : Fin 4, i ≠ j → VoronoiAdjacent D.center (v i) (v j)) : False :=
  no_four_clique D.normalizedCover D.prepared.private_points v hcomplete

/-- For every `d ≤ 4`, EVERY deep site of `D` is adjacent to at least one shell
site (so the deep subgraph `G[DeepSites D]` is unconditionally outerplanar with
every deep vertex on the shell-adjacent outer face). -/
theorem deep_touches_shell_of_d_le_four {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hd4 : deepCount D ≤ 4)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    1 ≤ shellNeighborDegree D v := by
  have hdeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
  have hsplit := (deep_site_degree_split D hv).2
  have hdd := deepDegree_lt_deepCount D hv
  omega

/-- Finite combinatorial central-disk triangulation (`0..K-1` = CCW shell cycle,
`K..K+d-1` = deep sites), carrying the exact `SkelMeta` fields plus the `c_SS`
ear-tip count and oriented interior faces. -/
structure CentralDiskTri where
  sid : Nat
  K : Nat
  d : Nat
  cSS : Nat
  faces : Array TriFace
  hShell : Array Nat
  earTips : List Nat
  deriving DecidableEq, Repr

/-- Project a `CentralDiskTri` to `FixedSkeletonDP.SkelMeta`. -/
def CentralDiskTri.toSkelMeta (cd : CentralDiskTri) : SkelMeta where
  sid := cd.sid
  hShell := cd.hShell
  earTips := cd.earTips

/-- Pure-kernel validation that `cd.earTips` has cardinality `cd.cSS` and every
declared `SSS` ear tip has `cd.hShell[fm] = 2` (and `fm < cd.K`). -/
def checkCentralDiskEarTips (cd : CentralDiskTri) : Bool :=
  cd.hShell.size == cd.K &&
  cd.earTips.length == cd.cSS &&
  cd.earTips.all fun fm => fm < cd.K && cd.hShell.getD fm 0 == 2

/-- Dihedral reindexing of a cyclic shell ring `ring: Fin K → Fin D.m` by
cyclic rotation `shift: Nat` and optional reflection `mirror: Bool`. -/
def dihedralShellIdx {K : ℕ} (hK : 0 < K) (shift : Nat) (mirror : Bool) (t : Fin K) : Fin K :=
  ⟨if mirror then (shift % K + K - t.val) % K else (shift + t.val) % K,
    by split_ifs <;> exact Nat.mod_lt _ hK⟩

def dihedralShellRing {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {K : ℕ}
    (hK : 0 < K) (ring : Fin K → Fin D.m) (shift : Nat) (mirror : Bool) : Fin K → Fin D.m :=
  fun t => ring (dihedralShellIdx hK shift mirror t)

private theorem dihedralIdx_bijective {K : ℕ} (hK : 0 < K) (shift : Nat) (mirror : Bool) :
    Function.Bijective (dihedralShellIdx hK shift mirror) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  dsimp only [dihedralShellIdx] at hv
  have ha := a.isLt; have hb := b.isLt; have hs := Nat.mod_lt shift hK
  cases mirror
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv
    have h1 : (shift % K + a.val) % K = (shift % K + b.val) % K := by
      rwa [Nat.mod_add_mod, Nat.mod_add_mod]
    have hsub (x : ℕ) (hx : x < K) : (shift % K + x) % K =
        if shift % K + x < K then shift % K + x else shift % K + x - K := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [← Nat.mod_eq_of_lt (show shift % K + x - K < K by omega),
          ← Nat.add_mod_right (shift % K + x - K) K,
          show shift % K + x - K + K = shift % K + x by omega]
    rw [hsub a.val ha, hsub b.val hb] at h1
    apply Fin.ext; split_ifs at h1 <;> omega
  · simp only [↓reduceIte] at hv
    have hsub (x : ℕ) (hx : x < K) : (shift % K + K - x) % K =
        if x ≤ shift % K then shift % K - x else shift % K + K - x := by
      split_ifs with hle
      · rw [show shift % K + K - x = (shift % K - x) + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hsub a.val ha, hsub b.val hb] at hv
    apply Fin.ext; split_ifs at hv <;> omega

theorem dihedralShellRing_shell {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {K : ℕ}
    (hK : 0 < K) (ring : Fin K → Fin D.m)
    (hs : ∀ t : Fin K, ring t ∈ ShellSites D) (shift : Nat) (mirror : Bool) :
    ∀ t : Fin K, dihedralShellRing D hK ring shift mirror t ∈ ShellSites D :=
  fun t => hs (dihedralShellIdx hK shift mirror t)

theorem dihedralShellRing_inj {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {K : ℕ}
    (hK : 0 < K) (ring : Fin K → Fin D.m)
    (hinj : Function.Injective ring) (shift : Nat) (mirror : Bool) :
    Function.Injective (dihedralShellRing D hK ring shift mirror) :=
  fun _ _ hab => (dihedralIdx_bijective hK shift mirror).1 (hinj hab)

theorem dihedralShellRing_surj {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {K : ℕ}
    (hK : 0 < K) (ring : Fin K → Fin D.m)
    (hsurj : Finset.univ.image ring = ShellSites D) (shift : Nat) (mirror : Bool) :
    Finset.univ.image (dihedralShellRing D hK ring shift mirror) = ShellSites D := by
  rw [← hsurj]
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, dihedralShellRing]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨dihedralShellIdx hK shift mirror t, rfl⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := (dihedralIdx_bijective hK shift mirror).2 u
    exact ⟨t, congrArg ring ht⟩

/-- **Forward Constructor of `Frontend.SkeletonRealization.PhysicalSkeletonEmbedding` from Patch Data**:
given `P: CentralPatchBoundary.Data D.center D.interiorSites`, applies any
dihedral catalog alignment `(shift, mirror)` and discharges `hEarTips`
automatically via `earTip_fanDegree_ge_one`. -/
def physicalSkeletonEmbedding_of_patch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites)
    {dom : DomainSpec} {skels : Array SkelMeta}
    (hClean : oooBoundaryEdges D = ∅)
    (hN : D.m = dom.nTarget) (hB : D.B = dom.B)
    (hK : shellCount D = dom.K) (hD : deepCount D = dom.d)
    (hGMax : maxFanDegree D ≤ dom.gMax)
    (hRegime : match dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ skels.toList) (hSidInDom : sk.sid ∈ dom.sids)
    (hKPos : 0 < dom.K)
    (hHShell : sk.hShell = extractedHShell D
      (dihedralShellRing D hKPos (fun t => shellRing P (t.cast hK.symm)) shift mirror))
    (hEarSpec : ∀ fm ∈ sk.earTips, fm < dom.K ∧ sk.hShell.getD fm 0 = 2) :
    PhysicalSkeletonEmbedding D dom skels := by
  let ring0 : Fin dom.K → Fin D.m := fun t => shellRing P (t.cast hK.symm)
  let ring := dihedralShellRing D hKPos ring0 shift mirror
  have hring0_sh : ∀ t : Fin dom.K, ring0 t ∈ ShellSites D := fun t => shellRing_shell P _
  have hring0_inj : Function.Injective ring0 := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val (shellRing_inj P h))
  have hring0_surj : Finset.univ.image ring0 = ShellSites D := by
    rw [← shellRing_surj P]
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, ring0]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t.cast hK.symm, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u.cast hK, by simp⟩
  refine
    { hT := hT
      ring := ring
      ring_shell := dihedralShellRing_shell D hKPos ring0 hring0_sh shift mirror
      ring_inj := dihedralShellRing_inj D hKPos ring0 hring0_inj shift mirror
      ring_surj := dihedralShellRing_surj D hKPos ring0 hring0_surj shift mirror
      hClean := hClean
      hN := hN
      hB := hB
      hD := hD
      hGMax := hGMax
      sk := sk
      hskMem := hskMem
      hSidInDom := hSidInDom
      hHShell := hHShell
      hEarTips := fun fm hfm => ?_
      hRegime := hRegime }
  obtain ⟨hfmLt, hfmH2⟩ := hEarSpec fm hfm
  rw [extractedShellWord_getD D ring hfmLt]
  rw [hHShell, extractedHShell_getD D ring hfmLt] at hfmH2
  dsimp only [ring, dihedralShellRing, ring0, shellRing] at hfmH2 ⊢
  exact earTip_fanDegree_ge_one D hT hCore P hClean _ hfmH2

/-- **Forward Constructor of `Frontend.SkeletonRealization.PhysicalSkeletonEmbedding` from Raw `D`**:
extracts `P:= extractCentralPatchData D hT hCore` directly from `D` and constructs
`PhysicalSkeletonEmbedding D dom skels`. -/
def physicalSkeletonEmbedding_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {dom : DomainSpec} {skels : Array SkelMeta}
    (hClean : oooBoundaryEdges D = ∅)
    (hN : D.m = dom.nTarget) (hB : D.B = dom.B)
    (hK : shellCount D = dom.K) (hD : deepCount D = dom.d)
    (hGMax : maxFanDegree D ≤ dom.gMax)
    (hRegime : match dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ skels.toList) (hSidInDom : sk.sid ∈ dom.sids)
    (hKPos : 0 < dom.K)
    (hHShell : sk.hShell = extractedHShell D
      (dihedralShellRing D hKPos
        (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) shift mirror))
    (hEarSpec : ∀ fm ∈ sk.earTips, fm < dom.K ∧ sk.hShell.getD fm 0 = 2) :
    PhysicalSkeletonEmbedding D dom skels :=
  physicalSkeletonEmbedding_of_patch D hT hCore (extractCentralPatchData D hT hCore)
    hClean hN hB hK hD hGMax hRegime shift mirror sk hskMem hSidInDom hKPos hHShell hEarSpec

/-- Specialized `B = 15` forward embedding constructor discharging `hClean`
automatically via `b15_oooBoundaryEdges_empty`. -/
def physicalSkeletonEmbedding_of_cover_b15
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {dom : DomainSpec} {skels : Array SkelMeta}
    (hN : D.m = dom.nTarget) (hB15 : D.B = 15) (hDomB : dom.B = 15)
    (hK : shellCount D = dom.K) (hD : deepCount D = dom.d)
    (hGMax : maxFanDegree D ≤ dom.gMax)
    (hRegime : match dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ skels.toList) (hSidInDom : sk.sid ∈ dom.sids)
    (hKPos : 0 < dom.K)
    (hHShell : sk.hShell = extractedHShell D
      (dihedralShellRing D hKPos
        (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) shift mirror))
    (hEarSpec : ∀ fm ∈ sk.earTips, fm < dom.K ∧ sk.hShell.getD fm 0 = 2) :
    PhysicalSkeletonEmbedding D dom skels :=
  physicalSkeletonEmbedding_of_cover D hT hCore
    (b15_oooBoundaryEdges_empty D hT hB15)
    hN (hB15.trans hDomB.symm) hK hD hGMax hRegime shift mirror sk hskMem hSidInDom
    hKPos hHShell hEarSpec

/-- Generalized skeleton embedding supporting both clean (`e_1 = 0`) and
single-ear-excised (`e_1 = 1`) boundary regimes, plus `c_SS ∈ {0, 1, 2}` `SSS`
ear tips and `c_2 ∈ {0, 1}` single-`C6` cap excision. -/
structure ExcisedSkeletonEmbedding (D : RadialStrictVoronoiCover 30 radius)
    (dom : DomainSpec) (skels : Array SkelMeta) (e1Flag : Bool) where
  hT : ResidualTarget D
  ring : Fin dom.K → Fin D.m
  ring_shell : ∀ t : Fin dom.K, ring t ∈ ShellSites D
  ring_inj : Function.Injective ring
  ring_surj : Finset.univ.image ring = ShellSites D
  hBoundary :
    if e1Flag then
      ∃ kEar : Fin D.B, isSingleEar D kEar ∧
        oooBoundaryEdges D = {boundaryPrev D kEar, kEar}
    else
      oooBoundaryEdges D = ∅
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

/-- Clean-boundary specialization converting `ExcisedSkeletonEmbedding D dom skels false`
directly into `Frontend.SkeletonRealization.PhysicalSkeletonEmbedding D dom skels`. -/
def ExcisedSkeletonEmbedding.toClean {D : RadialStrictVoronoiCover 30 radius}
    {dom : DomainSpec} {skels : Array SkelMeta}
    (emb : ExcisedSkeletonEmbedding D dom skels false) :
    PhysicalSkeletonEmbedding D dom skels where
  hT := emb.hT
  ring := emb.ring
  ring_shell := emb.ring_shell
  ring_inj := emb.ring_inj
  ring_surj := emb.ring_surj
  hClean := emb.hBoundary
  hN := emb.hN
  hB := emb.hB
  hD := emb.hD
  hGMax := emb.hGMax
  sk := emb.sk
  hskMem := emb.hskMem
  hSidInDom := emb.hSidInDom
  hHShell := emb.hHShell
  hEarTips := emb.hEarTips
  hRegime := emb.hRegime

/-- On an `e_1 = 1` excised embedding, the extracted raw-`SOO` shell word sums
identically to `dom.B - 2` (the `B - 2` non-ear outer boundary edges, leaving `1`
cut-chord `SOO` face for total active `B_0 = dom.B - 1`). -/
theorem ExcisedSkeletonEmbedding.word_sum_e1 {D : RadialStrictVoronoiCover 30 radius}
    {dom : DomainSpec} {skels : Array SkelMeta}
    (emb : ExcisedSkeletonEmbedding D dom skels true) :
    (extractedShellWord D emb.ring).sum + 2 = dom.B := by
  have hsum := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedShellWord_sum_add_ooo_eq_B D emb.ring
    emb.ring_inj emb.ring_surj
  obtain ⟨kEar, _, hOOO⟩ := emb.hBoundary
  have h7 := seven_le_boundary D
  have hne : boundaryPrev D kEar ≠ kEar := by
    intro h
    have h1 : D.boundary.next kEar = kEar := by
      conv_lhs => rw [← h]; exact boundaryNext_prev D kEar
    have hsh : boundaryShift D kEar 1 = boundaryShift D kEar 0 := by
      rw [boundaryShift_zero]; exact h1
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kEar (by omega) (by omega)).mp hsh
    omega
  rw [hOOO, Finset.card_pair hne, emb.hB] at hsum
  exact hsum

/-- Inner-core `SSS` ear-excision cardinality conservation (`c_SS ∈ {0, 1, 2}`):
removing `c` `SSS` ear tips (`hShell = 2`) from `ShellSites D` leaves `K - c`
inner shell vertices and removes `c` `SSS` faces from `centralFaces D`, preserving
the exact inner Euler relation `(F_inner) + (K - c) + 2 = 2((K - c) + d)`. -/
theorem sss_ear_excision_euler {K d c F : ℕ}
    (hc : c ≤ K) (hF : c ≤ F)
    (hEuler : F + K + 2 = 2 * (K + d)) :
    (F - c) + (K - c) + 2 = 2 * ((K - c) + d) := by
  omega

/-- Single-`C6` cap excision Euler conservation (`c_2 = 1`):
removing a paired pure-shell cap (`2` shell vertices and `2` `SSS` faces) leaves
`K - 2` inner shell vertices and `F - 2` inner faces satisfying the exact inner
Euler relation `(F - 2) + (K - 2) + 2 = 2((K - 2) + d)`. -/
theorem c6_cap_excision_euler {K d F : ℕ}
    (hK : 2 ≤ K) (hF : 2 ≤ F)
    (hEuler : F + K + 2 = 2 * (K + d)) :
    (F - 2) + (K - 2) + 2 = 2 * ((K - 2) + d) := by
  omega

/-- **Exact `B = 16`, `e_1 = 1` Boundary-Edge Identification**:
at `D.B = 16` with `singleEarCount D = 1`, there exists a unique standalone ear
tip `kEar` such that `oooBoundaryEdges D = {boundaryPrev D kEar, kEar}`. -/
theorem b16_singleEar_oooBoundaryEdges_eq (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 16) (he1 : singleEarCount D = 1) :
    ∃ kEar : Fin D.B, isSingleEar D kEar ∧
      oooBoundaryEdges D = {boundaryPrev D kEar, kEar} := by
  obtain ⟨hq0, _, hclass⟩ := b16_ooo_classified D hT hB
  obtain ⟨kEar, hSingleSet⟩ := Finset.card_eq_one.mp he1
  have hkMem : kEar ∈ singleEarIndices D := by rw [hSingleSet]; simp
  have hkSingle : isSingleEar D kEar := (Finset.mem_filter.mp hkMem).2
  have hrawUnique : ∀ m : Fin D.B, isRawOOOEars D m → m = kEar := by
    intro m hm
    have hnotQ : ¬ isQuadCap D m := by
      intro hq
      have hpos : 0 < quadCapCount D :=
        Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hq⟩⟩
      omega
    have hmSingle : m ∈ singleEarIndices D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm, hnotQ⟩
    rw [hSingleSet, Finset.mem_singleton] at hmSingle
    exact hmSingle
  refine ⟨kEar, hkSingle, ?_⟩
  ext k
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    rcases hclass k hk with h1 | h2
    · exact Or.inr (hrawUnique k h1)
    · left
      have hne := hrawUnique (D.boundary.next k) h2
      rw [← hne, boundaryPrev_next]
  · rintro (hkEq | hkEq)
    · rw [hkEq]
      have hsub := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges_subset_ooo D hkSingle.1
      apply hsub
      unfold earOwnedEdges
      have hnf : ¬ isForwardQuadCap D kEar := fun hf => hkSingle.2 (Or.inl hf)
      have hnb : ¬ isBackwardQuadCap D kEar := fun hb => hkSingle.2 (Or.inr hb)
      simp [hnf, hnb]
    · rw [hkEq]
      have hsub := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges_subset_ooo D hkSingle.1
      apply hsub
      unfold earOwnedEdges
      have hnf : ¬ isForwardQuadCap D kEar := fun hf => hkSingle.2 (Or.inl hf)
      have hnb : ¬ isBackwardQuadCap D kEar := fun hb => hkSingle.2 (Or.inr hb)
      simp [hnf, hnb]

/-- Forward constructor of `ExcisedSkeletonEmbedding D dom skels true` at `B = 16`,
`e_1 = 1` directly from raw `D` and `CoreBlockCover D`. -/
def excisedSkeletonEmbedding_of_cover_e1
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {dom : DomainSpec} {skels : Array SkelMeta}
    (hB16 : D.B = 16) (hDomB : dom.B = 16) (he1 : singleEarCount D = 1)
    (hN : D.m = dom.nTarget) (hK : shellCount D = dom.K) (hD : deepCount D = dom.d)
    (hGMax : maxFanDegree D ≤ dom.gMax)
    (hRegime : match dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ skels.toList) (hSidInDom : sk.sid ∈ dom.sids)
    (hKPos : 0 < dom.K)
    (hHShell : sk.hShell = extractedHShell D
      (dihedralShellRing D hKPos
        (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) shift mirror))
    (hEarTips : ∀ fm ∈ sk.earTips,
      1 ≤ (extractedShellWord D
        (dihedralShellRing D hKPos
          (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
          shift mirror)).getD fm 0) :
    ExcisedSkeletonEmbedding D dom skels true := by
  let P := extractCentralPatchData D hT hCore
  let ring0 : Fin dom.K → Fin D.m := fun t => shellRing P (t.cast hK.symm)
  let ring := dihedralShellRing D hKPos ring0 shift mirror
  have hring0_sh : ∀ t : Fin dom.K, ring0 t ∈ ShellSites D := fun t => shellRing_shell P _
  have hring0_inj : Function.Injective ring0 := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val (shellRing_inj P h))
  have hring0_surj : Finset.univ.image ring0 = ShellSites D := by
    rw [← shellRing_surj P]
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, ring0]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t.cast hK.symm, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u.cast hK, by simp⟩
  exact
    { hT := hT
      ring := ring
      ring_shell := dihedralShellRing_shell D hKPos ring0 hring0_sh shift mirror
      ring_inj := dihedralShellRing_inj D hKPos ring0 hring0_inj shift mirror
      ring_surj := dihedralShellRing_surj D hKPos ring0 hring0_surj shift mirror
      hBoundary := b16_singleEar_oooBoundaryEdges_eq D hT hB16 he1
      hN := hN
      hB := hB16.trans hDomB.symm
      hD := hD
      hGMax := hGMax
      sk := sk
      hskMem := hskMem
      hSidInDom := hSidInDom
      hHShell := hHShell
      hEarTips := hEarTips
      hRegime := hRegime }

/-! ### Section 4: Forward `PhysicalTableTelescoping` & `PhysicalFixedSkeletonRealization` -/

/-- Build `GlobalDualWeights D` directly from integer price tables divided by `den`,
with automatic antisymmetrization of undirected edge multipliers `lxRaw, leRaw`. -/
def globalDualWeightsOfUndirIntTable {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (den : Int)
    (lInt : Int) (pInt : Fin D.m → Int)
    (lxRaw leRaw : Fin D.m → Fin D.m → Int)
    (phi1Int phi2Int : Fin D.m → Int)
    (wLInt wRInt : Fin D.B → Int) : GlobalDualWeights D where
  L := (lInt : ℝ) / (den : ℝ)
  p v := (pInt v : ℝ) / (den : ℝ)
  lx e :=
    if e.1.val < e.2.val then (lxRaw e.1 e.2 : ℝ) / (den : ℝ)
    else if e.2.val < e.1.val then -((lxRaw e.2 e.1 : ℝ) / (den : ℝ))
    else 0
  lx_antisymm e := by
    dsimp only [Prod.swap]
    by_cases h1 : e.1.val < e.2.val
    · have h2 : ¬ (e.2.val < e.1.val) := by omega
      simp [h1, h2]
    · by_cases h2 : e.2.val < e.1.val
      · simp [h1, h2]
      · simp [h1, h2]
  le e :=
    if e.1.val < e.2.val then (leRaw e.1 e.2 : ℝ) / (den : ℝ)
    else if e.2.val < e.1.val then -((leRaw e.2 e.1 : ℝ) / (den : ℝ))
    else 0
  le_antisymm e := by
    dsimp only [Prod.swap]
    by_cases h1 : e.1.val < e.2.val
    · have h2 : ¬ (e.2.val < e.1.val) := by omega
      simp [h1, h2]
    · by_cases h2 : e.2.val < e.1.val
      · simp [h1, h2]
      · simp [h1, h2]
  phi1 v := (phi1Int v : ℝ) / (den : ℝ)
  phi2 v := (phi2Int v : ℝ) / (den : ℝ)
  wL k := (wLInt k : ℝ) / (den : ℝ)
  wR k := (wRInt k : ℝ) / (den : ℝ)

/-- Direct `PhysicalFaceBound` constructor from `GlobalDualWeights D` and a
certified `checkFaceTree` proof via `dualFaceWeight_eq_physicalFaceWeight`. -/
theorem physicalFaceBound_of_dualFaceWeight_tree
    {D : RadialStrictVoronoiCover 30 radius} (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec)
    (boundRaw : Int) (t : BoxTree 2)
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : checkFaceTree sp boundRaw t = true)
    (hp0 : (sp.p0 : ℝ) = W.p (positiveTriangle f).a)
    (hp1 : (sp.p1 : ℝ) = W.p (positiveTriangle f).b)
    (hp2 : (sp.p2 : ℝ) = W.p (positiveTriangle f).c)
    (hl0 : (sp.l0 : ℝ) = W.lx ((positiveTriangle f).b, (positiveTriangle f).c))
    (hl1 : (sp.l1 : ℝ) = W.lx ((positiveTriangle f).c, (positiveTriangle f).a))
    (hl2 : (sp.l2 : ℝ) = W.lx ((positiveTriangle f).a, (positiveTriangle f).b))
    (hm0 : (sp.m0 : ℝ) = W.le ((positiveTriangle f).b, (positiveTriangle f).c))
    (hm1 : (sp.m1 : ℝ) = W.le ((positiveTriangle f).c, (positiveTriangle f).a))
    (hm2 : (sp.m2 : ℝ) = W.le ((positiveTriangle f).a, (positiveTriangle f).b)) :
    PhysicalFaceBound D boundRaw (dualFaceWeight W f) :=
  .ofCheckFaceTree sp t f hord hcert
    (le_of_eq (dualFaceWeight_eq_physicalFaceWeight hU W f sp
      hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2))

/-- Direct `PhysicalFaceBound` constructor from `GlobalDualWeights D` and a
certified `autoCheckFace` proof via `dualFaceWeight_eq_physicalFaceWeight`. -/
theorem physicalFaceBound_of_dualFaceWeight_auto
    {D : RadialStrictVoronoiCover 30 radius} (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec)
    (boundRaw : Int) (depth : Nat)
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : autoCheckFace sp boundRaw depth = true)
    (hp0 : (sp.p0 : ℝ) = W.p (positiveTriangle f).a)
    (hp1 : (sp.p1 : ℝ) = W.p (positiveTriangle f).b)
    (hp2 : (sp.p2 : ℝ) = W.p (positiveTriangle f).c)
    (hl0 : (sp.l0 : ℝ) = W.lx ((positiveTriangle f).b, (positiveTriangle f).c))
    (hl1 : (sp.l1 : ℝ) = W.lx ((positiveTriangle f).c, (positiveTriangle f).a))
    (hl2 : (sp.l2 : ℝ) = W.lx ((positiveTriangle f).a, (positiveTriangle f).b))
    (hm0 : (sp.m0 : ℝ) = W.le ((positiveTriangle f).b, (positiveTriangle f).c))
    (hm1 : (sp.m1 : ℝ) = W.le ((positiveTriangle f).c, (positiveTriangle f).a))
    (hm2 : (sp.m2 : ℝ) = W.le ((positiveTriangle f).a, (positiveTriangle f).b)) :
    PhysicalFaceBound D boundRaw (dualFaceWeight W f) :=
  .ofAutoCheckFace sp depth f hord hcert
    (le_of_eq (dualFaceWeight_eq_physicalFaceWeight hU W f sp
      hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2))

/-- Direct `PhysicalBndBound` constructor for an ordinary boundary edge from
`GlobalDualWeights D` and `checkBoundaryTree`. -/
theorem physicalBndBound_of_dualBoundaryWeight_tree
    {D : RadialStrictVoronoiCover 30 radius}
    (W : GlobalDualWeights D) (k : Fin D.B) (sp : BoundarySpec)
    (boundRaw : Int) (t : BoxTree 3)
    (hQ : AtScaleU30 sp) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (hcert : checkBoundaryTree sp boundRaw t = true)
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner k))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (D.boundary.next k)))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner k, D.boundary.owner (D.boundary.next k)))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner k, D.boundary.owner (D.boundary.next k)))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner k))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (D.boundary.next k)))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner k))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (D.boundary.next k)))
    (hwi : (sp.wi : ℝ) = W.wL k) (hwj : (sp.wj : ℝ) = W.wR k) :
    PhysicalBndBound D boundRaw (dualBoundaryWeight W k) :=
  .ofOrdinaryTree sp t k hQ hlmax hcert
    (le_of_eq (dualBoundaryWeight_eq_boundaryEdgeWeight W k sp
      hL hpi hpj hlx hle hp1i hp1j hp2i hp2j hwi hwj))

/-- Direct `PhysicalBndBound` constructor for an ordinary boundary edge from
`GlobalDualWeights D` and `autoCheckBoundary`. -/
theorem physicalBndBound_of_dualBoundaryWeight_auto
    {D : RadialStrictVoronoiCover 30 radius}
    (W : GlobalDualWeights D) (k : Fin D.B) (sp : BoundarySpec)
    (boundRaw : Int) (depth : Nat)
    (hQ : AtScaleU30 sp) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (hcert : autoCheckBoundary sp boundRaw depth = true)
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner k))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (D.boundary.next k)))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner k, D.boundary.owner (D.boundary.next k)))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner k, D.boundary.owner (D.boundary.next k)))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner k))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (D.boundary.next k)))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner k))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (D.boundary.next k)))
    (hwi : (sp.wi : ℝ) = W.wL k) (hwj : (sp.wj : ℝ) = W.wR k) :
    PhysicalBndBound D boundRaw (dualBoundaryWeight W k) :=
  .ofOrdinaryAuto sp depth k hQ hlmax hcert
    (le_of_eq (dualBoundaryWeight_eq_boundaryEdgeWeight W k sp
      hL hpi hpj hlx hle hp1i hp1j hp2i hp2j hwi hwj))

/-- Direct `PhysicalBndBound` constructor for an excised 1-skip ear cut chord
(`D_cut`) from raw `hEar: isRawOOOEars D kEar` and `checkBoundaryTree`,
automatically discharging cut-chord adjacency via `ear_face_structure`. -/
theorem physicalBndBound_of_dualCutBoundaryWeight_tree
    {D : RadialStrictVoronoiCover 30 radius}
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ) (sp : BoundarySpec)
    (boundRaw : Int) (t : BoxTree 3)
    (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
    (hcm : 2 ≤ sp.cutMult) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (hcert : checkBoundaryTree sp boundRaw t = true)
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner (ownerPrev D kEar)))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner (ownerPrev D kEar),
      D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner (ownerPrev D kEar),
      D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner (ownerPrev D kEar)))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner (ownerPrev D kEar)))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hwi : (sp.wi : ℝ) = wCutL) (hwj : (sp.wj : ℝ) = wCutR) :
    PhysicalBndBound D boundRaw
      (dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR) := by
  have hadj : VoronoiAdjacent D.center (D.boundary.owner (ownerPrev D kEar))
      (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := by
    have hstep := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar
    rw [hstep]
    exact (ear_face_structure D hEar).2.2
  exact .ofCutEdgeTree sp t 2 (ownerPrev D kEar) hQ henf
    (by decide) (by decide) (by omega) hlmax hadj hcert
    (le_of_eq (dualCutBoundaryWeight_eq_boundaryEdgeWeight W (ownerPrev D kEar)
      wCutL wCutR sp hL hpi hpj hlx hle hp1i hp1j hp2i hp2j hwi hwj))

/-- Direct `PhysicalBndBound` constructor for an excised 1-skip ear cut chord
(`D_cut`) from raw `hEar: isRawOOOEars D kEar` and `autoCheckBoundary`. -/
theorem physicalBndBound_of_dualCutBoundaryWeight_auto
    {D : RadialStrictVoronoiCover 30 radius}
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ) (sp : BoundarySpec)
    (boundRaw : Int) (depth : Nat)
    (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
    (hcm : 2 ≤ sp.cutMult) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (hcert : autoCheckBoundary sp boundRaw depth = true)
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner (ownerPrev D kEar)))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner (ownerPrev D kEar),
      D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner (ownerPrev D kEar),
      D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner (ownerPrev D kEar)))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner (ownerPrev D kEar)))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hwi : (sp.wi : ℝ) = wCutL) (hwj : (sp.wj : ℝ) = wCutR) :
    PhysicalBndBound D boundRaw
      (dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR) := by
  have hadj : VoronoiAdjacent D.center (D.boundary.owner (ownerPrev D kEar))
      (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := by
    have hstep := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar
    rw [hstep]
    exact (ear_face_structure D hEar).2.2
  exact .ofCutEdgeAuto sp depth 2 (ownerPrev D kEar) hQ henf
    (by decide) (by decide) (by omega) hlmax hadj hcert
    (le_of_eq (dualCutBoundaryWeight_eq_boundaryEdgeWeight W (ownerPrev D kEar)
      wCutL wCutR sp hL hpi hpj hlx hle hp1i hp1j hp2i hp2j hwi hwj))

private theorem finset_toList_union_perm {α : Type*} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) :
    (A ∪ B).toList.Perm (A.toList ++ B.toList) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Finset.coe_toList, Finset.coe_toList,
    Finset.coe_toList, ← Finset.disjUnion_eq_union A B hdisj]
  rfl

private theorem list_foldr_union_perm {α : Type*} [DecidableEq α] :
    ∀ (L : List (Finset α)), L.Pairwise Disjoint →
      (L.foldr (· ∪ ·) (∅ : Finset α)).toList.Perm (L.map Finset.toList).flatten
  | [], _ => by simp
  | A :: rest, hp => by
    obtain ⟨hA, hrest⟩ := List.pairwise_cons.mp hp
    have hdisj : Disjoint A (rest.foldr (· ∪ ·) (∅ : Finset α)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxU
      have hmem : ∀ (M : List (Finset α)),
          x ∈ M.foldr (· ∪ ·) (∅ : Finset α) → ∃ B ∈ M, x ∈ B := by
        intro M
        induction M with
        | nil => intro h; simp at h
        | cons B Bs ih =>
          intro h
          simp only [List.foldr_cons, Finset.mem_union] at h
          rcases h with hB | hBs
          · exact ⟨B, by simp, hB⟩
          · obtain ⟨C, hCM, hxC⟩ := ih hBs
            exact ⟨C, List.mem_cons_of_mem _ hCM, hxC⟩
      obtain ⟨B, hBM, hxB⟩ := hmem rest hxU
      exact Finset.disjoint_left.mp (hA B hBM) hxA hxB
    simp only [List.foldr_cons, List.map_cons, List.flatten_cons]
    exact (finset_toList_union_perm hdisj).trans
      (List.Perm.append_left A.toList (list_foldr_union_perm rest hrest))

private theorem list_perm_flatten_map {α β : Type*} {f g : α → List β} :
    ∀ (L : List α), (∀ x ∈ L, (f x).Perm (g x)) →
      (L.map f).flatten.Perm (L.map g).flatten
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.flatten_cons]
    exact (h x (by simp)).append (list_perm_flatten_map xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- **General Disjoint Step-Partition Permutation Theorem**:
whenever a finite set `S: Finset α` splits into a disjoint fixed subset `SFix`
and pairwise-disjoint step subsets `SStep: Fin K → Finset α` whose slot multisets
match `fixedIdxs` and `stepIdxs t`, the mapped list `S.toList.map slot` is a
permutation of `fixedIdxs ++ ((List.finRange K).map stepIdxs).flatten`. -/
theorem finset_toList_map_perm_of_step_partition {α : Type*} [DecidableEq α] {K : ℕ}
    (S SFix : Finset α) (SStep : Fin K → Finset α)
    (slot : α → Nat) (fixedIdxs : List Nat) (stepIdxs : Fin K → List Nat)
    (hCover : S = SFix ∪ Finset.univ.biUnion SStep)
    (hDisjFix : ∀ t : Fin K, Disjoint SFix (SStep t))
    (hDisjStep : ∀ t1 t2 : Fin K, t1 ≠ t2 → Disjoint (SStep t1) (SStep t2))
    (hFixPerm : (SFix.toList.map slot).Perm fixedIdxs)
    (hStepPerm : ∀ t : Fin K, ((SStep t).toList.map slot).Perm (stepIdxs t)) :
    (S.toList.map slot).Perm
      (fixedIdxs ++ ((List.finRange K).map stepIdxs).flatten) := by
  have hFoldEq : ((List.finRange K).map SStep).foldr (· ∪ ·) (∅ : Finset α) =
      Finset.univ.biUnion SStep := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    have haux : ∀ (L : List (Fin K)),
        x ∈ (L.map SStep).foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ t ∈ L, x ∈ SStep t := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih,
          List.mem_cons, exists_eq_or_imp]
    rw [haux (List.finRange K)]
    simp
  have hPair : ((List.finRange K).map SStep).Pairwise Disjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange K).imp (fun {a b} hab => hDisjStep a b hab)
  have hDisjAll : Disjoint SFix (Finset.univ.biUnion SStep) := by
    rw [Finset.disjoint_biUnion_right]
    intro t _
    exact hDisjFix t
  have hU : S.toList.Perm (SFix.toList ++ (Finset.univ.biUnion SStep).toList) := by
    rw [hCover]
    exact finset_toList_union_perm hDisjAll
  have hF : (Finset.univ.biUnion SStep).toList.Perm
      (((List.finRange K).map SStep).map Finset.toList).flatten := by
    rw [← hFoldEq]
    exact list_foldr_union_perm _ hPair
  have hMap : (S.toList.map slot).Perm
      (SFix.toList.map slot ++
        ((List.finRange K).map fun t => (SStep t).toList.map slot).flatten) := by
    have h1 := hU.map slot
    rw [List.map_append] at h1
    have h2 := hF.map slot
    rw [List.map_flatten, List.map_map, List.map_map] at h2
    exact h1.trans (List.Perm.append_left _ h2)
  exact hMap.trans (hFixPerm.append (list_perm_flatten_map (List.finRange K)
    (fun t _ => hStepPerm t)))

private theorem list_map_finRange_eq_map {α β : Type*} {K : ℕ}
    (L : List α) (hLen : L.length = K) (f : α → β) :
    (List.finRange K).map (fun t : Fin K => f (L[t.val]'(by omega))) = L.map f := by
  apply List.ext_getElem (by simp [hLen])
  intro i hi1 hi2
  simp

/-- **Forward `PhysicalTableTelescoping.fullComplex` Constructor directly from `D`**:
binds a global dual assignment `W`, disjoint face/boundary step partitions,
certified `Oracles.PhysicalBridge` bounds, and the integer `π`-angle conservation check
directly into `Frontend.SkeletonRealization.PhysicalTableTelescoping`. -/
theorem physicalTableTelescoping_fullComplex_of_cover
    {D : RadialStrictVoronoiCover 30 radius}
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (hLen : cycleSteps.length = cert.K)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat)
    (faceFix : Finset D.Face) (faceStep : Fin cert.K → Finset D.Face)
    (hFaceCover : Finset.univ = faceFix ∪ Finset.univ.biUnion faceStep)
    (hFaceDisjFix : ∀ t : Fin cert.K, Disjoint faceFix (faceStep t))
    (hFaceDisjStep : ∀ t1 t2 : Fin cert.K, t1 ≠ t2 → Disjoint (faceStep t1) (faceStep t2))
    (hFaceFixPerm : (faceFix.toList.map faceSlot).Perm
      (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    (hFaceStepPerm : ∀ t : Fin cert.K,
      ((faceStep t).toList.map faceSlot).Perm
        ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    (bndFix : Finset (Fin D.B)) (bndStep : Fin cert.K → Finset (Fin D.B))
    (hBndCover : Finset.univ = bndFix ∪ Finset.univ.biUnion bndStep)
    (hBndDisjFix : ∀ t : Fin cert.K, Disjoint bndFix (bndStep t))
    (hBndDisjStep : ∀ t1 t2 : Fin cert.K, t1 ≠ t2 → Disjoint (bndStep t1) (bndStep t2))
    (hBndFixPerm : (bndFix.toList.map bndSlot).Perm
      (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList)
    (hBndStepPerm : ∀ t : Fin cert.K,
      ((bndStep t).toList.map bndSlot).Perm
        ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList)
    (hFaceBound : ∀ f : D.Face,
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f))
    (hBndBound : ∀ k : Fin D.B,
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    PhysicalTableTelescoping D cert cycleSteps j := by
  have hFP := finset_toList_map_perm_of_step_partition Finset.univ faceFix faceStep faceSlot
    (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList
    (fun t => ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    hFaceCover hFaceDisjFix hFaceDisjStep hFaceFixPerm hFaceStepPerm
  have hBP := finset_toList_map_perm_of_step_partition Finset.univ bndFix bndStep bndSlot
    (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList
    (fun t => ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList)
    hBndCover hBndDisjFix hBndDisjStep hBndFixPerm hBndStepPerm
  rw [list_map_finRange_eq_map cycleSteps hLen
    (fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)] at hFP
  rw [list_map_finRange_eq_map cycleSteps hLen
    (fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList)] at hBP
  exact .fullComplex W hpsi faceSlot bndSlot hFaceBound hBndBound hFP hBP hPiMatch

/-- **Forward `PhysicalTableTelescoping.excisedEar` Constructor directly from `D`**:
handles single-ear excision (`e_1 = 1`) with an actual raw `OOO` ear `kEar`,
disjoint face and ordinary-boundary step partitions, explicit cut-chord slot
`cutSlot` (`D_cut`), certified `Oracles.PhysicalBridge` bounds, and `excisedPsiCoeff ≤ 0`. -/
theorem physicalTableTelescoping_excisedEar_of_cover
    {D : RadialStrictVoronoiCover 30 radius}
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (hLen : cycleSteps.length = cert.K)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (hpsi : ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0)
    (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat) (cutSlot : Nat)
    (faceFix : Finset D.Face) (faceStep : Fin cert.K → Finset D.Face)
    (hFaceCover : (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar) =
      faceFix ∪ Finset.univ.biUnion faceStep)
    (hFaceDisjFix : ∀ t : Fin cert.K, Disjoint faceFix (faceStep t))
    (hFaceDisjStep : ∀ t1 t2 : Fin cert.K, t1 ≠ t2 → Disjoint (faceStep t1) (faceStep t2))
    (hFaceFixPerm : (faceFix.toList.map faceSlot).Perm
      (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    (hFaceStepPerm : ∀ t : Fin cert.K,
      ((faceStep t).toList.map faceSlot).Perm
        ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    (bndFix : Finset (Fin D.B)) (bndStep : Fin cert.K → Finset (Fin D.B))
    (hBndCover : ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar) =
      bndFix ∪ Finset.univ.biUnion bndStep)
    (hBndDisjFix : ∀ t : Fin cert.K, Disjoint bndFix (bndStep t))
    (hBndDisjStep : ∀ t1 t2 : Fin cert.K, t1 ≠ t2 → Disjoint (bndStep t1) (bndStep t2))
    (hBndPerm : (cutSlot :: (bndFix.toList.map bndSlot ++
        ((List.finRange cert.K).map fun t => (bndStep t).toList.map bndSlot).flatten)).Perm
      (allTableBndIdxs cert cycleSteps j))
    (hFaceBound : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f))
    (hBndBound : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k))
    (hCutBound : PhysicalBndBound D (cert.bndBounds.getD cutSlot 0)
      (dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    PhysicalTableTelescoping D cert cycleSteps j := by
  have hFP := finset_toList_map_perm_of_step_partition
    ((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar))
    faceFix faceStep faceSlot
    (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList
    (fun t => ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    hFaceCover hFaceDisjFix hFaceDisjStep hFaceFixPerm hFaceStepPerm
  rw [list_map_finRange_eq_map cycleSteps hLen
    (fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)] at hFP
  have hBP0 := finset_toList_map_perm_of_step_partition
    (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar))
    bndFix bndStep bndSlot
    (bndFix.toList.map bndSlot)
    (fun t => (bndStep t).toList.map bndSlot)
    hBndCover hBndDisjFix hBndDisjStep (List.Perm.refl _) (fun _ => List.Perm.refl _)
  have hBP : (cutSlot ::
      (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
      (allTableBndIdxs cert cycleSteps j) :=
    (List.Perm.cons cutSlot hBP0).trans hBndPerm
  exact .excisedEar kEar hEar W wCutL wCutR hpsi faceSlot bndSlot cutSlot
    hFaceBound hBndBound hCutBound hFP hBP hPiMatch

/-- Specialized 6-state `edgeMoves6` (`psiMode = .cutEp`) single-ear telescoping
constructor discharging `excisedPsiCoeff ≤ 0` automatically from a valid
cyclic `edgeMoves6` phase trace. -/
theorem physicalTableTelescoping_excisedEar_of_edgeMoves6
    {D : RadialStrictVoronoiCover 30 radius}
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (hLen : cycleSteps.length = cert.K)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR psiScale : ℝ)
    {moves : List PsiMove} {p0 : Nat}
    (hNe : 0 < moves.length)
    (hValid : ∀ (i : Nat) (hi : i < moves.length),
      let cur : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiPhase := if i = 0 then ⟨false, p0⟩ else moves[i - 1]!.next
      moves[i] ∈ DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.edgeMoves6 cur)
    (hEnd : (match moves.getLast? with
      | none => (⟨false, p0⟩ : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiPhase)
      | some m => m.next) = (⟨true, p0⟩ : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiPhase))
    (idx : Fin D.B → Nat)
    (hIdxLt : ∀ k : Fin D.B, k ≠ kEar → idx k < moves.length)
    (hOut : ∀ (k : Fin D.B) (hk : k ≠ kEar),
      (if k = ownerPrev D kEar then wCutL else W.wL k) =
        psiScale * ((moves[idx k]'(hIdxLt k hk)).wi : ℝ))
    (hIn : ∀ (k : Fin D.B) (hk : k ≠ kEar),
      (if k = D.boundary.next kEar then wCutR else W.wR (ownerPrev D k)) =
        psiScale * ((moves[if idx k = 0 then moves.length - 1 else idx k - 1]'(by
          have := hIdxLt k hk; split_ifs <;> omega)).wj : ℝ))
    (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat) (cutSlot : Nat)
    (faceFix : Finset D.Face) (faceStep : Fin cert.K → Finset D.Face)
    (hFaceCover : (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar) =
      faceFix ∪ Finset.univ.biUnion faceStep)
    (hFaceDisjFix : ∀ t : Fin cert.K, Disjoint faceFix (faceStep t))
    (hFaceDisjStep : ∀ t1 t2 : Fin cert.K, t1 ≠ t2 → Disjoint (faceStep t1) (faceStep t2))
    (hFaceFixPerm : (faceFix.toList.map faceSlot).Perm
      (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    (hFaceStepPerm : ∀ t : Fin cert.K,
      ((faceStep t).toList.map faceSlot).Perm
        ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    (bndFix : Finset (Fin D.B)) (bndStep : Fin cert.K → Finset (Fin D.B))
    (hBndCover : ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar) =
      bndFix ∪ Finset.univ.biUnion bndStep)
    (hBndDisjFix : ∀ t : Fin cert.K, Disjoint bndFix (bndStep t))
    (hBndDisjStep : ∀ t1 t2 : Fin cert.K, t1 ≠ t2 → Disjoint (bndStep t1) (bndStep t2))
    (hBndPerm : (cutSlot :: (bndFix.toList.map bndSlot ++
        ((List.finRange cert.K).map fun t => (bndStep t).toList.map bndSlot).flatten)).Perm
      (allTableBndIdxs cert cycleSteps j))
    (hFaceBound : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f))
    (hBndBound : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k))
    (hCutBound : PhysicalBndBound D (cert.bndBounds.getD cutSlot 0)
      (dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    PhysicalTableTelescoping D cert cycleSteps j :=
  physicalTableTelescoping_excisedEar_of_cover hLen kEar hEar W wCutL wCutR
    (fun k hk => le_of_eq (excisedPsiCoeff_zero_of_edgeMoves6 W wCutL wCutR psiScale
      hNe hValid hEnd idx hIdxLt hOut hIn k hk))
    faceSlot bndSlot cutSlot faceFix faceStep hFaceCover hFaceDisjFix hFaceDisjStep
    hFaceFixPerm hFaceStepPerm bndFix bndStep hBndCover hBndDisjFix hBndDisjStep
    hBndPerm hFaceBound hBndBound hCutBound hPiMatch

/-- **Forward `PhysicalFixedSkeletonRealization` Constructor directly from Raw `D`**:
extracts the CCW shell ring directly from `extractCentralPatchData D hT hCore`
(with dihedral alignment `(shift, mirror)`), binds the cyclic DP trace, and
assembles `Frontend.SkeletonRealization.PhysicalFixedSkeletonRealization D cert`. -/
def physicalFixedSkeletonRealization_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {cert : FixedSkeletonDPCert}
    (hK : shellCount D = cert.K) (hKPos : 0 < cert.K)
    (shift : Nat) (mirror : Bool)
    (s0Local g0 e1Prox0 : Nat)
    (hStartMem : (s0Local, g0) ∈ cert.startStates.toList)
    (hProxMem : e1Prox0 ∈
      (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]))
    (cycleSteps : List DPTransEdge)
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
    (tableProofs : ∀ j < cert.kTables, PhysicalTableTelescoping D cert cycleSteps j) :
    PhysicalFixedSkeletonRealization D cert :=
  let P := extractCentralPatchData D hT hCore
  let ring0 : Fin cert.K → Fin D.m := fun t => shellRing P (t.cast hK.symm)
  { hT := hT
    ring := dihedralShellRing D hKPos ring0 shift mirror
    ring_shell := dihedralShellRing_shell D hKPos ring0 (fun t => shellRing_shell P _) shift mirror
    ring_inj := dihedralShellRing_inj D hKPos ring0
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (shellRing_inj P h))) shift mirror
    s0Local := s0Local
    g0 := g0
    e1Prox0 := e1Prox0
    hStartMem := hStartMem
    hProxMem := hProxMem
    cycleSteps := cycleSteps
    hKPos := hKPos
    hLen := hLen
    hStepMem := hStepMem
    states := states
    hStatesLen := hStatesLen
    hInit := hInit
    hAdvance := hAdvance
    hAccept := hAccept
    tableProofs := tableProofs }

/-- Forward fixed-skeleton exclusion directly from raw `D` and checked
`FixedSkeletonDPCert`. -/
theorem fixed_skeleton_forward_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {cert : FixedSkeletonDPCert}
    (hchk : checkFixedSkeletonDP cert = true)
    (hK : shellCount D = cert.K) (hKPos : 0 < cert.K)
    (shift : Nat) (mirror : Bool)
    (s0Local g0 e1Prox0 : Nat)
    (hStartMem : (s0Local, g0) ∈ cert.startStates.toList)
    (hProxMem : e1Prox0 ∈
      (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]))
    (cycleSteps : List DPTransEdge)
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
    (tableProofs : ∀ j < cert.kTables, PhysicalTableTelescoping D cert cycleSteps j) :
    False :=
  fixed_skeleton_physical_excluded hchk
    (physicalFixedSkeletonRealization_of_cover D hT hCore hK hKPos shift mirror
      s0Local g0 e1Prox0 hStartMem hProxMem cycleSteps hLen hStepMem states hStatesLen
      hInit hAdvance hAccept tableProofs)

/-! ### Section 5: Forward `PhysicalPhysLeafRealization` from Raw `D` -/

/-- Canonical scaled squared half-chord edge metric on `D` indexed by `edgeVerts`. -/
def physEdgeSqW {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) (ei : Nat) : ℝ :=
  sqDist (scaledCenter D (edgeVerts ei).1) (scaledCenter D (edgeVerts ei).2) /
    (4 * upperRadius ^ 2)

/-- Canonical scaled half-chord length edge metric on `D` indexed by `edgeVerts`. -/
def physEdgeLenW {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) (ei : Nat) : ℝ :=
  length (vsub (scaledCenter D (edgeVerts ei).2) (scaledCenter D (edgeVerts ei).1)) /
    (2 * upperRadius)

private theorem physEdgeSqW_eq_of_unordered {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeSqW D edgeVerts ei =
      sqDist (scaledCenter D u) (scaledCenter D v) / (4 * upperRadius ^ 2) := by
  unfold physEdgeSqW
  rcases h with h | h <;> rw [h]
  rw [sqDist_swap]

private theorem physEdgeLenW_eq_of_unordered {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeLenW D edgeVerts ei =
      length (vsub (scaledCenter D v) (scaledCenter D u)) / (2 * upperRadius) := by
  unfold physEdgeLenW
  rcases h with h | h <;> rw [h]
  rw [length_vsub_swap]

private def faceLocalFlux {m : ℕ} (a b c : Fin m) (vBC vCA vAB : ℝ)
    (e : Fin m × Fin m) : ℝ :=
  if e = (b, c) then vBC
  else if e = (c, b) then -vBC
  else if e = (c, a) then vCA
  else if e = (a, c) then -vCA
  else if e = (a, b) then vAB
  else if e = (b, a) then -vAB
  else 0

private theorem faceLocalFlux_antisymm {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (vBC vCA vAB : ℝ) (e : Fin m × Fin m) :
    faceLocalFlux a b c vBC vCA vAB e.swap = -faceLocalFlux a b c vBC vCA vAB e := by
  rcases e with ⟨u, v⟩
  unfold faceLocalFlux
  dsimp only [Prod.swap]
  by_cases h1 : (v, u) = (b, c)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    simp [hbc, hbc.symm]
  · by_cases h2 : (v, u) = (c, b)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp [hbc, hbc.symm]
    · by_cases h3 : (v, u) = (c, a)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        simp [hab, hca, hbc.symm, hca.symm]
      · by_cases h4 : (v, u) = (a, c)
        · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
          simp [hab, hca, hbc.symm, hca.symm]
        · by_cases h5 : (v, u) = (a, b)
          · rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩
            simp [hab, hbc, hab.symm, hca.symm]
          · by_cases h6 : (v, u) = (b, a)
            · rcases Prod.mk.inj h6 with ⟨rfl, rfl⟩
              simp [hab, hbc, hab.symm, hca.symm]
            · have h1' : (u, v) ≠ (b, c) := fun h => h2 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h2' : (u, v) ≠ (c, b) := fun h => h1 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h3' : (u, v) ≠ (c, a) := fun h => h4 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h4' : (u, v) ≠ (a, c) := fun h => h3 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h5' : (u, v) ≠ (a, b) := fun h => h6 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h6' : (u, v) ≠ (b, a) := fun h => h5 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              simp [h1, h2, h3, h4, h5, h6, h1', h2', h3', h4', h5', h6']

/-- **Exact Direct-Price Face Weight Identification (`physTriFaceWeight = physicalFaceWeight`)**:
whenever the three corners of `tri.faces[fMap f]` align (in any permutation) with
the three opposite edges `{t.b, t.c}`, `{t.c, t.a}`, `{t.a, t.b}` of
`t:= positiveTriangle f` via `edgeVerts`, `physTriFaceWeight` equals
`Oracles.PhysicalBridge.physicalFaceWeight sp D f` identically. -/
theorem physTriFaceWeight_eq_physicalFaceWeight {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (vMap : Fin D.m → Nat) (fMap : D.Face → Nat)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (f : D.Face) (sp : FaceSpec)
    (w0 w1 w2 e0 e1 e2 : Nat) (s0 s1 s2 : Int)
    (hCornersPerm : (tri.faces.getD (fMap f) #[]).toList.Perm
      [(w0, e0, s0), (w1, e1, s1), (w2, e2, s2)])
    (he0 : edgeVerts e0 = ((positiveTriangle f).b, (positiveTriangle f).c) ∨
      edgeVerts e0 = ((positiveTriangle f).c, (positiveTriangle f).b))
    (he1 : edgeVerts e1 = ((positiveTriangle f).c, (positiveTriangle f).a) ∨
      edgeVerts e1 = ((positiveTriangle f).a, (positiveTriangle f).c))
    (he2 : edgeVerts e2 = ((positiveTriangle f).a, (positiveTriangle f).b) ∨
      edgeVerts e2 = ((positiveTriangle f).b, (positiveTriangle f).a))
    (hp0 : (sp.p0 : ℝ) = (pvec.getD (1 + vMap (positiveTriangle f).a) 0 : ℝ) / (den : ℝ))
    (hp1 : (sp.p1 : ℝ) = (pvec.getD (1 + vMap (positiveTriangle f).b) 0 : ℝ) / (den : ℝ))
    (hp2 : (sp.p2 : ℝ) = (pvec.getD (1 + vMap (positiveTriangle f).c) 0 : ℝ) / (den : ℝ))
    (hl0 : (sp.l0 : ℝ) = ((s0 * pvec.getD (1 + tri.nVerts + e0) 0 : Int) : ℝ) / (den : ℝ))
    (hl1 : (sp.l1 : ℝ) = ((s1 * pvec.getD (1 + tri.nVerts + e1) 0 : Int) : ℝ) / (den : ℝ))
    (hl2 : (sp.l2 : ℝ) = ((s2 * pvec.getD (1 + tri.nVerts + e2) 0 : Int) : ℝ) / (den : ℝ))
    (hm0 : (sp.m0 : ℝ) = ((s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0 : Int) : ℝ) / (den : ℝ))
    (hm1 : (sp.m1 : ℝ) = ((s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0 : Int) : ℝ) / (den : ℝ))
    (hm2 : (sp.m2 : ℝ) = ((s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0 : Int) : ℝ) / (den : ℝ)) :
    physTriFaceWeight D den tri pvec vMap fMap
        (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f =
      physicalFaceWeight sp D f := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : t.a ≠ t.b := ht.1.1
  have hbc : t.b ≠ t.c := ht.2.1.1
  have hca : t.c ≠ t.a := ht.2.2.1
  let lxBC : ℝ := ((s0 * pvec.getD (1 + tri.nVerts + e0) 0 : Int) : ℝ) / (den : ℝ)
  let lxCA : ℝ := ((s1 * pvec.getD (1 + tri.nVerts + e1) 0 : Int) : ℝ) / (den : ℝ)
  let lxAB : ℝ := ((s2 * pvec.getD (1 + tri.nVerts + e2) 0 : Int) : ℝ) / (den : ℝ)
  let leBC : ℝ := ((s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0 : Int) : ℝ) / (den : ℝ)
  let leCA : ℝ := ((s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0 : Int) : ℝ) / (den : ℝ)
  let leAB : ℝ := ((s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0 : Int) : ℝ) / (den : ℝ)
  let W : GlobalDualWeights D :=
    { L := 0
      p := fun v => (pvec.getD (1 + vMap v) 0 : ℝ) / (den : ℝ)
      lx := faceLocalFlux t.a t.b t.c lxBC lxCA lxAB
      lx_antisymm := faceLocalFlux_antisymm hab hbc hca lxBC lxCA lxAB
      le := faceLocalFlux t.a t.b t.c leBC leCA leAB
      le_antisymm := faceLocalFlux_antisymm hab hbc hca leBC leCA leAB
      phi1 := fun _ => 0
      phi2 := fun _ => 0
      wL := fun _ => 0
      wR := fun _ => 0 }
  have hW_lx_bc : W.lx (t.b, t.c) = lxBC := by simp [W, faceLocalFlux]
  have hW_lx_ca : W.lx (t.c, t.a) = lxCA := by
    simp [W, faceLocalFlux, hab, hbc.symm, hca.symm]
  have hW_lx_ab : W.lx (t.a, t.b) = lxAB := by
    simp [W, faceLocalFlux, hab, hbc, hab.symm, hca.symm]
  have hW_le_bc : W.le (t.b, t.c) = leBC := by simp [W, faceLocalFlux]
  have hW_le_ca : W.le (t.c, t.a) = leCA := by
    simp [W, faceLocalFlux, hab, hbc.symm, hca.symm]
  have hW_le_ab : W.le (t.a, t.b) = leAB := by
    simp [W, faceLocalFlux, hab, hbc, hab.symm, hca.symm]
  have hDualEq : dualFaceWeight W f = physicalFaceWeight sp D f :=
    dualFaceWeight_eq_physicalFaceWeight hU W f sp hp0 hp1 hp2
      (hl0.trans hW_lx_bc.symm) (hl1.trans hW_lx_ca.symm) (hl2.trans hW_lx_ab.symm)
      (hm0.trans hW_le_bc.symm) (hm1.trans hW_le_ca.symm) (hm2.trans hW_le_ab.symm)
  rw [← hDualEq]
  unfold physTriFaceWeight dualFaceWeight
  dsimp only
  congr 1
  have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => hab (congrArg Prod.fst h)
  have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => hca (congrArg Prod.fst h).symm
  have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => hbc (congrArg Prod.fst h)
  have hPermSum := (hCornersPerm.map (fun (_, ei, sgn) =>
    (((sgn * pvec.getD (1 + tri.nVerts + ei) 0 : Int) : ℝ) / (den : ℝ)) *
      physEdgeSqW D edgeVerts ei +
    (((sgn * pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0 : Int) : ℝ) / (den : ℝ)) *
      physEdgeLenW D edgeVerts ei)).sum_eq
  rw [hPermSum]
  change (List.map (fun (_, ei, sgn) =>
      (((sgn * pvec.getD (1 + tri.nVerts + ei) 0 : Int) : ℝ) / (den : ℝ)) *
        physEdgeSqW D edgeVerts ei +
      (((sgn * pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0 : Int) : ℝ) / (den : ℝ)) *
        physEdgeLenW D edgeVerts ei) [(w0, e0, s0), (w1, e1, s1), (w2, e2, s2)]).sum =
    ∑ e ∈ directedEdges t,
      (W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
        W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius)))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [physEdgeSqW_eq_of_unordered D edgeVerts he0,
    physEdgeSqW_eq_of_unordered D edgeVerts he1,
    physEdgeSqW_eq_of_unordered D edgeVerts he2,
    physEdgeLenW_eq_of_unordered D edgeVerts he0,
    physEdgeLenW_eq_of_unordered D edgeVerts he1,
    physEdgeLenW_eq_of_unordered D edgeVerts he2,
    hW_lx_bc, hW_lx_ca, hW_lx_ab, hW_le_bc, hW_le_ca, hW_le_ab]
  dsimp only [t, lxBC, lxCA, lxAB, leBC, leCA, leAB]
  ring

/-- Exact direct-price boundary weight identification on raw `D` using
`physEdgeSqW` / `physEdgeLenW`. -/
theorem physTriBndWeight_eq_boundaryEdgeWeight_of_phys {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (edgeVerts : Nat → Fin D.m × Fin D.m) (k : Fin D.B) (sp : BoundarySpec)
    (hB : tri.B = D.B)
    (hEdge : edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
        (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
      edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
        (D.boundary.owner (D.boundary.next k), D.boundary.owner k))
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
    physTriBndWeight D den tri pvec (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k =
      boundaryEdgeWeight sp D k (D.boundary.next k) :=
  physTriBndWeight_eq_boundaryEdgeWeight D den tri pvec
    (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k sp hB
    (physEdgeSqW_eq_of_unordered D edgeVerts hEdge)
    (physEdgeLenW_eq_of_unordered D edgeVerts hEdge)
    hL hpi hpj hlx hle hp1i hp1j hp2i hp2j hwi hwj

/-- **Forward `PhysicalPhysLeafRealization` Constructor directly from Raw `D`**:
binds `D`'s concrete triangulation match `(vMap, fMap, edgeVerts)` and certified
`Oracles.PhysicalBridge` face/boundary specs directly into
`Frontend.SkeletonRealization.PhysicalPhysLeafRealization D cert`. -/
def physicalPhysLeafRealization_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : PhysLeafCert}
    (wordIdx : Nat) (hWordLt : wordIdx < cert.words.size)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (vMap : Fin D.m ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).nVerts)
    (hVBound : ∀ k : Fin D.B, (vMap (D.boundary.owner k)).val = k.val)
    (fMap : D.Face ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hFaceK2 : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ f : D.Face,
        ∃ (sp : FaceSpec),
          (sp.ordered = false ∨ IsSymmetricFaceSpec sp) ∧
          ((∃ t : BoxTree 2,
              checkFaceTree sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0) t = true) ∨
           (∃ depth : Nat,
              autoCheckFace sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0) depth = true)) ∧
          physTriFaceWeight D cert.den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val)
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f ≤
            physicalFaceWeight sp D f)
    (hBndK2 : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ k : Fin D.B,
        ∃ (sp : BoundarySpec),
          AtScaleU30 sp ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ) ∧
          ((∃ t : BoxTree 3,
              checkBoundaryTree sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) t = true) ∨
           (∃ depth : Nat,
              autoCheckBoundary sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) depth = true)) ∧
          physTriBndWeight D cert.den tri pvec
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k ≤
            boundaryEdgeWeight sp D k (D.boundary.next k)) :
    PhysicalPhysLeafRealization D cert where
  hT := hT
  wordIdx := wordIdx
  hWordLt := hWordLt
  hN := hN
  hB := hB
  vMap := vMap
  hVBound := hVBound
  fMap := fMap
  sqW := physEdgeSqW D edgeVerts
  lenW := physEdgeLenW D edgeVerts
  hFaceBound pvecs hpv f := by
    obtain ⟨sp, hord, (⟨t, hc⟩ | ⟨d, hc⟩), hle⟩ := hFaceK2 pvecs hpv f
    · exact .ofCheckFaceTree sp t f hord hc hle
    · exact .ofAutoCheckFace sp d f hord hc hle
  hBndBound pvecs hpv k := by
    obtain ⟨sp, hQ, hl, (⟨t, hc⟩ | ⟨d, hc⟩), hle⟩ := hBndK2 pvecs hpv k
    · exact .ofOrdinaryTree sp t k hQ hl hc hle
    · exact .ofOrdinaryAuto sp d k hQ hl hc hle

/-- Forward direct physical-price leaf exclusion from raw `D` and `checkPhysLeaf = true`. -/
theorem phys_leaf_forward_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : PhysLeafCert}
    (hchk : checkPhysLeaf cert = true)
    (wordIdx : Nat) (hWordLt : wordIdx < cert.words.size)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (vMap : Fin D.m ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).nVerts)
    (hVBound : ∀ k : Fin D.B, (vMap (D.boundary.owner k)).val = k.val)
    (fMap : D.Face ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hFaceK2 : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ f : D.Face,
        ∃ (sp : FaceSpec),
          (sp.ordered = false ∨ IsSymmetricFaceSpec sp) ∧
          ((∃ t : BoxTree 2,
              checkFaceTree sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0) t = true) ∨
           (∃ depth : Nat,
              autoCheckFace sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0) depth = true)) ∧
          physTriFaceWeight D cert.den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val)
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f ≤
            physicalFaceWeight sp D f)
    (hBndK2 : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ k : Fin D.B,
        ∃ (sp : BoundarySpec),
          AtScaleU30 sp ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ) ∧
          ((∃ t : BoxTree 3,
              checkBoundaryTree sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) t = true) ∨
           (∃ depth : Nat,
              autoCheckBoundary sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) depth = true)) ∧
          physTriBndWeight D cert.den tri pvec
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k ≤
            boundaryEdgeWeight sp D k (D.boundary.next k)) :
    False :=
  phys_leaf_physical_excluded hchk
    (physicalPhysLeafRealization_of_cover D hT wordIdx hWordLt hN hB vMap hVBound fMap
      edgeVerts hFaceK2 hBndK2)

/-! ### Section 6: Forward `K1` Triangulation Match, K5 Leaves & `CAND` Leaf Exclusion -/

/-- Prefix sum of the first `i` fan degrees in a shell word. -/
def k1Prefix (word : List Nat) (i : Nat) : Nat :=
  (word.take i).sum

theorem k1Prefix_zero (word : List Nat) : k1Prefix word 0 = 0 := by
  simp [k1Prefix]

theorem k1Prefix_succ {word : List Nat} {i : Nat} (hi : i < word.length) :
    k1Prefix word (i + 1) = k1Prefix word i + word.getD i 0 := by
  unfold k1Prefix
  rw [List.take_add_one, List.sum_append]
  have hget : word[i]? = some (word[i]'hi) := List.getElem?_eq_getElem hi
  rw [hget]
  simp [List.getD_eq_getElem?_getD, hget]

/-- Positively oriented `SOO` outer-fan faces of the `K1` full triangulation. -/
def k1SOOFaces (B K : Nat) (word : List Nat) : List TriFace :=
  (List.range K).flatMap fun i =>
    let p := k1Prefix word i
    let g := word.getD i 0
    (List.range g).map fun t => (B + i, (p + t) % B, (p + t + 1) % B)

/-- Positively oriented `SSO` rim faces of the `K1` full triangulation. -/
def k1SSOFaces (B K : Nat) (word : List Nat) : List TriFace :=
  (List.range K).map fun i =>
    let p := k1Prefix word (i + 1)
    (B + i, p % B, B + (i + 1) % K)

/-- Positively oriented central-core faces shifted by `B` into `B..n-1`. -/
def k1CentralFaces (B : Nat) (centralFaces : Array TriFace) : List TriFace :=
  centralFaces.toList.map fun (u, v, w) => (B + u, B + v, B + w)

/-- Full positively oriented `K1` planar triangulation (`SOO ++ SSO ++ central`)
with boundary vertices `0..B-1`, shell vertices `B..B+K-1`, and deep vertices
`B+K..n-1`. -/
def k1FullFaces (B K : Nat) (centralFaces : Array TriFace) (word : List Nat) :
    Array TriFace :=
  (k1SOOFaces B K word ++ k1SSOFaces B K word ++ k1CentralFaces B centralFaces).toArray

/-- Exact forward `K1` face-list triangulation isomorphism witness directly on
`D: RadialStrictVoronoiCover 30 radius` (field-for-field identical to
`PhysicalK1TriangulationMatch` for K5 Hermitian / Schur-RLT transport). -/
structure ForwardK1TriangulationMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (n B : Nat) (k1Faces : Array TriFace) where
  hB : D.B = B
  rot : Nat
  vK1 : Fin n ≃ Fin D.m
  hBound : ∀ (j : Fin B) (hj : j.val < n),
    vK1 ⟨j.val, hj⟩ =
      D.boundary.owner ⟨(j.val + rot) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩
  hK1Face : ∀ f ∈ k1Faces.toList,
    ∀ (ha : f.1 < n) (hb : f.2.1 < n) (hc : f.2.2 < n),
    ∃ df : D.Face,
      vK1 ⟨f.1, ha⟩ ∈ df.val ∧ vK1 ⟨f.2.1, hb⟩ ∈ df.val ∧ vK1 ⟨f.2.2, hc⟩ ∈ df.val ∧
      0 ≤ orient (D.center (vK1 ⟨f.1, ha⟩))
                 (D.center (vK1 ⟨f.2.1, hb⟩))
                 (D.center (vK1 ⟨f.2.2, hc⟩))

private theorem finRotate_symm_zero {K : ℕ} (hK : 0 < K) :
    (finRotate K).symm ⟨0, hK⟩ = ⟨K - 1, by omega⟩ := by
  apply (finRotate K).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  dsimp only
  rw [show K - 1 + 1 = K by omega, Nat.mod_self]

private theorem finRotate_symm_succ {K : ℕ} {m : ℕ} (hm : m + 1 < K) :
    (finRotate K).symm ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
  apply (finRotate K).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  exact (Nat.mod_eq_of_lt hm).symm

theorem centralPatch_size_pos (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (P : Data D.center D.interiorSites) :
    0 < P.size := by
  rw [centralPatch_size_eq_shellCount P, ← ShellSites_card D]
  have hc := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.extracted_core_invariants D hT
  omega

/-- Exact cumulative fan-prefix formula for rim support indices around `Fin D.B`:
anchoring `rotIdx:= supIdx P ⟨P.size - 1, _⟩`, every rim support `supIdx P i`
equals `ownerStep D (k1Prefix word (i.val + 1)) rotIdx`. -/
theorem supIdx_eq_prefix_step (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) (hClean : oooBoundaryEdges D = ∅)
    (i : Fin P.size) :
    let rotIdx : Fin D.B := supIdx P ⟨P.size - 1, by
      have := centralPatch_size_pos D hT P; omega⟩
    let word := extractedShellWord D (shellRing P)
    supIdx P i = ownerStep D (k1Prefix word (i.val + 1)) rotIdx := by
  intro rotIdx word
  have hP := centralPatch_size_pos D hT P
  have hPeq : P.size = shellCount D := centralPatch_size_eq_shellCount P
  have hWordLen : word.length = P.size := by
    dsimp only [word]; rw [extractedShellWord_length, hPeq]
  have hWordAt : ∀ (m : ℕ) (hm : m < P.size),
      word.getD m 0 = fanDegree D (P.vertex ⟨m, hm⟩) := by
    intro m hm
    dsimp only [word]
    rw [extractedShellWord_getD D (shellRing P) (by omega)]
    rfl
  suffices hInd : ∀ (m : ℕ) (hm : m < P.size),
      supIdx P ⟨m, hm⟩ = ownerStep D (k1Prefix word (m + 1)) rotIdx from
    hInd i.val i.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    have hfan := (clean_outer_fan_structure D hT hCore P hClean ⟨0, hm⟩).1
    rw [finRotate_symm_zero hP] at hfan
    rw [k1Prefix_succ (by omega), k1Prefix_zero, zero_add, hWordAt 0 hm]
    exact hfan.symm
  | succ k ih =>
    intro hk1
    have hfan := (clean_outer_fan_structure D hT hCore P hClean ⟨k + 1, hk1⟩).1
    rw [finRotate_symm_succ hk1] at hfan
    rw [k1Prefix_succ (by omega), hWordAt (k + 1) hk1, ← ownerStep_add, ← ih (by omega)]
    exact hfan.symm

/-- Predecessor rim-support index equals `ownerStep D (k1Prefix word i.val) rotIdx`. -/
theorem supIdx_prev_eq_prefix_step (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) (hClean : oooBoundaryEdges D = ∅)
    (i : Fin P.size) :
    let rotIdx : Fin D.B := supIdx P ⟨P.size - 1, by
      have := centralPatch_size_pos D hT P; omega⟩
    let word := extractedShellWord D (shellRing P)
    supIdx P ((finRotate P.size).symm i) = ownerStep D (k1Prefix word i.val) rotIdx := by
  intro rotIdx word
  have hP := centralPatch_size_pos D hT P
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
    rw [finRotate_symm_zero hP, k1Prefix_zero]
    rfl
  | succ k =>
    rw [finRotate_symm_succ hm]
    exact supIdx_eq_prefix_step D hT hCore P hClean ⟨k, by omega⟩

/-- Canonical `K1` vertex bijection `Fin D.m ≃ Fin D.m` placing boundary owners
`O_{(j + rot) % B}` on `0..D.B-1`, shell ring `P.vertex i` on `D.B..D.B+K-1`,
and deep sites `deepMap r` on `D.B+K..D.m-1`. -/
def k1VertexEquiv (D : RadialStrictVoronoiCover 30 radius)
    (P : Data D.center D.interiorSites)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (rot : Nat) : Fin D.m ≃ Fin D.m := by
  have hsd : D.m = D.B + shellCount D + deepCount D := site_decomposition D
  have hPeq : P.size = shellCount D := centralPatch_size_eq_shellCount P
  let f : Fin D.m → Fin D.m := fun u =>
    if h1 : u.val < D.B then
      D.boundary.owner ⟨(u.val + rot) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩
    else if h2 : u.val < D.B + P.size then
      P.vertex ⟨u.val - D.B, by omega⟩
    else
      (deepMap ⟨u.val - D.B - P.size, by omega⟩).val
  have hBnd (u : Fin D.m) (h1 : u.val < D.B) : f u ∈ BoundarySites D := by
    simp only [f, h1, ↓reduceDIte]
    exact D.boundary.owner_boundary _
  have hSh (u : Fin D.m) (h1 : ¬ u.val < D.B) (h2 : u.val < D.B + P.size) :
      f u ∈ ShellSites D := by
    simp only [f, h1, h2, ↓reduceDIte]
    exact (Finset.mem_inter.mp (P.vertex_mem _)).2
  have hDp (u : Fin D.m) (h1 : ¬ u.val < D.B) (h2 : ¬ u.val < D.B + P.size) :
      f u ∈ DeepSites D := by
    simp only [f, h1, h2, ↓reduceDIte]
    exact (deepMap _).property
  have hinj : Function.Injective f := by
    intro u v huv
    by_cases hu1 : u.val < D.B <;> by_cases hv1 : v.val < D.B
    · simp only [f, hu1, hv1, ↓reduceDIte] at huv
      have hidx := congrArg Fin.val (D.owner_injective huv)
      dsimp only at hidx
      have hBpos : 0 < D.B := D.boundary.count_pos
      have hrm : rot % D.B < D.B := Nat.mod_lt rot hBpos
      have h1 : (u.val + rot % D.B) % D.B = (v.val + rot % D.B) % D.B := by
        rwa [Nat.add_mod_mod, Nat.add_mod_mod]
      have hsub (x : ℕ) (hx : x < D.B) : (x + rot % D.B) % D.B =
          if x + rot % D.B < D.B then x + rot % D.B else x + rot % D.B - D.B := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [← Nat.mod_eq_of_lt (show x + rot % D.B - D.B < D.B by omega),
            ← Nat.add_mod_right (x + rot % D.B - D.B) D.B,
            show x + rot % D.B - D.B + D.B = x + rot % D.B by omega]
      rw [hsub u.val hu1, hsub v.val hv1] at h1
      apply Fin.ext; split_ifs at h1 <;> omega
    · by_cases hv2 : v.val < D.B + P.size
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (hBnd u hu1) (huv ▸ hSh v hv1 hv2)).elim
      · exact (Finset.disjoint_left.mp (disjoint_boundary_deep D)
          (hBnd u hu1) (huv ▸ hDp v hv1 hv2)).elim
    · by_cases hu2 : u.val < D.B + P.size
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (huv ▸ hBnd v hv1) (hSh u hu1 hu2)).elim
      · exact (Finset.disjoint_left.mp (disjoint_boundary_deep D)
          (huv ▸ hBnd v hv1) (hDp u hu1 hu2)).elim
    · by_cases hu2 : u.val < D.B + P.size <;> by_cases hv2 : v.val < D.B + P.size
      · simp only [f, hu1, hv1, hu2, hv2, ↓reduceDIte] at huv
        have hidx := congrArg Fin.val (P.vertex.injective huv)
        dsimp only at hidx
        apply Fin.ext; omega
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D)
          (hSh u hu1 hu2) (huv ▸ hDp v hv1 hv2)).elim
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D)
          (huv ▸ hSh v hv1 hv2) (hDp u hu1 hu2)).elim
      · simp only [f, hu1, hv1, hu2, hv2, ↓reduceDIte] at huv
        have hidx := congrArg Fin.val (deepMap.injective (Subtype.ext huv))
        dsimp only at hidx
        apply Fin.ext; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

theorem k1VertexEquiv_bound (D : RadialStrictVoronoiCover 30 radius)
    (P : Data D.center D.interiorSites)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (rot : Nat) (j : Fin D.B) (hj : j.val < D.m) :
    k1VertexEquiv D P deepMap rot ⟨j.val, hj⟩ =
      D.boundary.owner ⟨(j.val + rot) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ := by
  simp [k1VertexEquiv, j.isLt]

theorem k1VertexEquiv_shell (D : RadialStrictVoronoiCover 30 radius)
    (P : Data D.center D.interiorSites)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (rot : Nat) (i : Fin P.size) (hi : D.B + i.val < D.m) :
    k1VertexEquiv D P deepMap rot ⟨D.B + i.val, hi⟩ = P.vertex i := by
  have h1 : ¬ (D.B + i.val < D.B) := by omega
  have h2 : D.B + i.val < D.B + P.size := by omega
  simp only [k1VertexEquiv, Equiv.ofBijective_apply, h1, h2, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; omega

theorem k1VertexEquiv_deep (D : RadialStrictVoronoiCover 30 radius)
    (P : Data D.center D.interiorSites)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (rot : Nat) (r : Fin (deepCount D)) (hr : D.B + P.size + r.val < D.m) :
    k1VertexEquiv D P deepMap rot ⟨D.B + P.size + r.val, hr⟩ = (deepMap r).val := by
  have h1 : ¬ (D.B + P.size + r.val < D.B) := by omega
  have h2 : ¬ (D.B + P.size + r.val < D.B + P.size) := by omega
  simp only [k1VertexEquiv, Equiv.ofBijective_apply, h1, h2, ↓reduceDIte]
  congr 2; apply Fin.ext; dsimp only; omega

theorem orient_pos_of_directedEdges_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {a b c : Fin D.m}
    (hab : a ≠ b)
    (hdir : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    0 < orient (D.center a) (D.center b) (D.center c) := by
  let t := positiveTriangle f
  have hpos := positiveTriangle_positive D.normalizedCover f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hmem1 : (a, b) ∈ directedEdges t := by rw [hdir]; simp
  have hmem2 : (b, c) ∈ directedEdges t := by rw [hdir]; simp
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem1 hmem2
  rcases hmem1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hmem2 with ⟨h3, _⟩ | ⟨_, h4⟩ | ⟨h3, _⟩
    · exact (hab (h1.trans h3.symm)).elim
    · rw [h1, h2, h4]; exact hpos
    · exact (ht.2.1.1 (h2.symm.trans h3)).elim
  · rcases hmem2 with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
    · exact (ht.2.2.1 (h2.symm.trans h3)).elim
    · exact (hab (h1.trans h3.symm)).elim
    · rw [h1, h2, h4]
      rw [orient_rotate]
      exact hpos
  · rcases hmem2 with ⟨_, h4⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
    · rw [h1, h2, h4]
      rw [orient_rotate (D.center t.b), orient_rotate (D.center t.a)]
      exact hpos
    · exact (ht.1.1 (h2.symm.trans h3)).elim
    · exact (hab (h1.trans h3.symm)).elim

/-- **Forward `K1` Full-Triangulation Realization Theorem from Patch Data**:
given a clean-boundary `D`, central-patch data `P`, a deep enumeration `deepMap`,
and a positively oriented central-core triangulation `centralTriFaces`,
constructs `ForwardK1TriangulationMatch D D.m D.B (k1FullFaces ...)` matching
ALL `SOO`, `SSO`, and central faces on `D` with positive orientation and exact
cyclic boundary alignment. -/
def k1FullTriangulation_match_of_patch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites)
    (hClean : oooBoundaryEdges D = ∅)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentral : ∀ f ∈ centralTriFaces.toList,
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ orient (D.center (vK1 ⟨D.B + f.1, ha⟩))
                     (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
                     (D.center (vK1 ⟨D.B + f.2.2, hc⟩))) :
    ForwardK1TriangulationMatch D D.m D.B
      (k1FullFaces D.B (shellCount D) centralTriFaces (extractedShellWord D (shellRing P))) := by
  have hP := centralPatch_size_pos D hT P
  have hPeq : P.size = shellCount D := centralPatch_size_eq_shellCount P
  let rotIdx : Fin D.B := supIdx P ⟨P.size - 1, by omega⟩
  let rot : Nat := rotIdx.val
  let vK1 := k1VertexEquiv D P deepMap rot
  let word := extractedShellWord D (shellRing P)
  refine
    { hB := rfl
      rot := rot
      vK1 := vK1
      hBound := fun j hj => k1VertexEquiv_bound D P deepMap rot j hj
      hK1Face := ?_ }
  intro f hf ha hb hc
  change f ∈ k1SOOFaces D.B (shellCount D) word ++ k1SSOFaces D.B (shellCount D) word ++
    k1CentralFaces D.B centralTriFaces at hf
  simp only [List.mem_append] at hf
  rcases hf with (hSOO | hSSO) | hCent
  · -- Case 1: `SOO` face `(D.B + i, (p + t) % D.B, (p + t + 1) % D.B)`
    simp only [k1SOOFaces, List.mem_flatMap, List.mem_range, List.mem_map] at hSOO
    rcases hSOO with ⟨i, hiK, t, htG, rfl⟩
    have hiP : i < P.size := by omega
    let iFin : Fin P.size := ⟨i, hiP⟩
    have hgEq : word.getD i 0 = fanDegree D (P.vertex iFin) := by
      dsimp only [word]
      rw [extractedShellWord_getD D (shellRing P) hiK]
      rfl
    have htFan : t < fanDegree D (P.vertex iFin) := by omega
    let k : Fin D.B := ownerStep D (k1Prefix word i + t) rotIdx
    have hk_eq_prev : k = ownerStep D t (supIdx P ((finRotate P.size).symm iFin)) := by
      dsimp only [k]
      rw [supIdx_prev_eq_prefix_step D hT hCore P hClean iFin, ownerStep_add]
    have hapex : boundaryEdgeApex D k = P.vertex iFin := by
      rw [hk_eq_prev]
      exact (clean_outer_fan_structure D hT hCore P hClean iFin).2.1 t htFan
    have hnext_val : (D.boundary.next k).val = ((k1Prefix word i + t + 1) % D.B + rot) % D.B := by
      change (k.val + 1) % D.B = _
      dsimp only [k]
      rw [ownerStep_val, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    have hk_val : k.val = ((k1Prefix word i + t) % D.B + rot) % D.B := by
      dsimp only [k]
      rw [ownerStep_val, Nat.mod_add_mod]
      congr 1; omega
    have hvA : vK1 ⟨D.B + i, ha⟩ = P.vertex iFin :=
      k1VertexEquiv_shell D P deepMap rot iFin ha
    have hvB : vK1 ⟨(k1Prefix word i + t) % D.B, hb⟩ = D.boundary.owner k := by
      rw [k1VertexEquiv_bound D P deepMap rot ⟨(k1Prefix word i + t) % D.B,
        Nat.mod_lt _ D.boundary.count_pos⟩ hb]
      congr 1; apply Fin.ext; exact hk_val.symm
    have hvC : vK1 ⟨(k1Prefix word i + t + 1) % D.B, hc⟩ = D.boundary.owner (D.boundary.next k) := by
      rw [k1VertexEquiv_bound D P deepMap rot ⟨(k1Prefix word i + t + 1) % D.B,
        Nat.mod_lt _ D.boundary.count_pos⟩ hc]
      congr 1; apply Fin.ext; exact hnext_val.symm
    refine ⟨boundaryEdgeFace D k, ?_, ?_, ?_, ?_⟩
    · rw [hvA, ← hapex]; exact (boundaryEdgeApex_spec D k).1
    · rw [hvB]; exact boundaryEdgeFace_mem_left D k
    · rw [hvC]; exact boundaryEdgeFace_mem_right D k
    · rw [hvA, hvB, hvC, ← hapex]
      have hdir := boundaryEdgeFace_directedEdges D k
      have hsp := boundaryEdgeApex_spec D k
      have h7 := seven_le_boundary D
      have hne_kn : k ≠ D.boundary.next k := by
        intro h
        have hsh : boundaryShift D k 0 = boundaryShift D k 1 := by
          rw [boundaryShift_zero]; exact h
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega) (by omega)).mp hsh
        omega
      have hpos := orient_pos_of_directedEdges_eq D (boundaryEdgeFace D k)
        (D.owner_injective.ne hne_kn) hdir
      rw [← orient_rotate]
      exact hpos.le
  · -- Case 2: `SSO` face `(D.B + i, k1Prefix word (i + 1) % D.B, D.B + (i + 1) % shellCount D)`
    simp only [k1SSOFaces, List.mem_map, List.mem_range] at hSSO
    rcases hSSO with ⟨i, hiK, rfl⟩
    have hiP : i < P.size := by omega
    let iFin : Fin P.size := ⟨i, hiP⟩
    have hrot_eq : (finRotate P.size iFin).val = (i + 1) % shellCount D := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      congr 1
    have hvA : vK1 ⟨D.B + i, ha⟩ = P.vertex iFin :=
      k1VertexEquiv_shell D P deepMap rot iFin ha
    have hvC : vK1 ⟨D.B + (i + 1) % shellCount D, hc⟩ = P.vertex (finRotate P.size iFin) := by
      have hc' : D.B + (finRotate P.size iFin).val < D.m := by rw [hrot_eq]; exact hc
      have h := k1VertexEquiv_shell D P deepMap rot (finRotate P.size iFin) hc'
      simpa only [hrot_eq] using h
    have hsupEq : supIdx P iFin =
        ⟨(k1Prefix word (i + 1) % D.B + rot) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ := by
      rw [supIdx_eq_prefix_step D hT hCore P hClean iFin]
      apply Fin.ext
      dsimp only [iFin, rot, rotIdx, word]
      rw [ownerStep_val, Nat.mod_add_mod]
      congr 1; omega
    have hvB : vK1 ⟨k1Prefix word (i + 1) % D.B, hb⟩ = P.support iFin := by
      rw [k1VertexEquiv_bound D P deepMap rot
        ⟨k1Prefix word (i + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ hb,
        ← hsupEq, owner_supIdx]
    refine ⟨P.outsideFace iFin, ?_, ?_, ?_, ?_⟩
    · rw [hvA, P.outside_vertices iFin]; simp
    · rw [hvB, P.outside_vertices iFin]; simp
    · rw [hvC, P.outside_vertices iFin]; simp
    · rw [hvA, hvB, hvC]
      have hdir := outsideFace_directedEdges P iFin
      have hne1 : P.vertex (finRotate P.size iFin) ≠ P.vertex iFin :=
        (P.consecutive_ne D.normalizedCover iFin).symm
      have hne2 : P.vertex iFin ≠ P.support iFin := fun h =>
        (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem iFin)).1
          (h ▸ P.support_outer iFin)
      have hne3 : P.support iFin ≠ P.vertex (finRotate P.size iFin) := fun h =>
        (mem_interiorSites_iff D _).mp
          (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size iFin))).1
          (h.symm ▸ P.support_outer iFin)
      have hpos := orient_pos_of_directedEdges_eq D (P.outsideFace iFin) hne1 hdir
      rw [orient_rotate]
      exact hpos.le
  · -- Case 3: Central face `(D.B + u, D.B + v, D.B + w)`
    simp only [k1CentralFaces, List.mem_map] at hCent
    rcases hCent with ⟨g, hgMem, rfl⟩
    exact hCentral g hgMem ha hb hc

/-- **Forward `K1` Full-Triangulation Realization Theorem directly from Raw `D`**:
extracts `P:= extractCentralPatchData D hT hCore` and builds
`ForwardK1TriangulationMatch`. -/
def k1FullTriangulation_match_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentral : ∀ f ∈ centralTriFaces.toList,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ orient (D.center (vK1 ⟨D.B + f.1, ha⟩))
                     (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
                     (D.center (vK1 ⟨D.B + f.2.2, hc⟩))) :
    ForwardK1TriangulationMatch D D.m D.B
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))) :=
  k1FullTriangulation_match_of_patch D hT hCore (extractCentralPatchData D hT hCore)
    hClean deepMap centralTriFaces hCentral

theorem canonFace_false_cyclic (a b c : Nat) :
    canonFace (a, b, c) false = (a, b, c) ∨
    canonFace (a, b, c) false = (b, c, a) ∨
    canonFace (a, b, c) false = (c, a, b) := by
  have hx : canonFace (a, b, c) false =
      if a ≤ b && a ≤ c then (a, b, c)
      else if b ≤ a && b ≤ c then (b, c, a) else (c, a, b) := rfl
  rw [hx]
  split_ifs <;> simp

theorem canonFace_eq_false_cyclic {a b c u v w : Nat}
    (h : canonFace (a, b, c) false = canonFace (u, v, w) false) :
    (u = a ∧ v = b ∧ w = c) ∨
    (u = b ∧ v = c ∧ w = a) ∨
    (u = c ∧ v = a ∧ w = b) := by
  rcases canonFace_false_cyclic a b c with h1 | h1 | h1 <;>
    rcases canonFace_false_cyclic u v w with h2 | h2 | h2 <;>
    rw [h1, h2] at h <;>
    rcases Prod.mk.inj h with ⟨e1, hrest⟩ <;>
    rcases Prod.mk.inj hrest with ⟨e2, e3⟩
  · exact Or.inl ⟨e1.symm, e2.symm, e3.symm⟩
  · exact Or.inr (Or.inr ⟨e3.symm, e1.symm, e2.symm⟩)
  · exact Or.inr (Or.inl ⟨e2.symm, e3.symm, e1.symm⟩)
  · exact Or.inr (Or.inl ⟨e1.symm, e2.symm, e3.symm⟩)
  · exact Or.inl ⟨e3.symm, e1.symm, e2.symm⟩
  · exact Or.inr (Or.inr ⟨e2.symm, e3.symm, e1.symm⟩)
  · exact Or.inr (Or.inr ⟨e1.symm, e2.symm, e3.symm⟩)
  · exact Or.inr (Or.inl ⟨e3.symm, e1.symm, e2.symm⟩)
  · exact Or.inl ⟨e2.symm, e3.symm, e1.symm⟩

/-- **Orientation-Preserving `checkK1FaceIso` Transport on `ForwardK1TriangulationMatch`**:
transports any `ForwardK1TriangulationMatch D n B k1Faces` across a checked
`HermitianObstruction.checkK1FaceIso` witness with `mirror = false`, producing
an explicit `ForwardK1TriangulationMatch D n B entryFaces`. -/
def forwardK1Match_transport_rot
    {D : RadialStrictVoronoiCover 30 radius}
    {n B : Nat} {k1Faces entryFaces : Array TriFace}
    (m : ForwardK1TriangulationMatch D n B k1Faces)
    {shift : Nat} {isoMap isoInv : Array Nat}
    (hIso : checkK1FaceIso n B k1Faces entryFaces shift false isoMap isoInv = true) :
    ForwardK1TriangulationMatch D n B entryFaces := by
  have hIso' := hIso
  simp only [checkK1FaceIso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hIso'
  rcases hIso' with ⟨⟨⟨⟨⟨⟨⟨hBpos, hBleN⟩, _⟩, _⟩, _⟩, hbij⟩, hbnd⟩, ⟨_, hbwd⟩⟩
  let eIso : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨isoMap.getD i.val n, (hbij i.val i.isLt).1.1.1⟩
      invFun := fun i => ⟨isoInv.getD i.val n, (hbij i.val i.isLt).1.1.2⟩
      left_inv := fun i => Fin.ext (hbij i.val i.isLt).1.2
      right_inv := fun i => Fin.ext (hbij i.val i.isLt).2 }
  let rot' : Nat := (m.rot + (B - shift % B)) % B
  refine
    { hB := m.hB
      rot := rot'
      vK1 := eIso.symm.trans m.vK1
      hBound := ?_
      hK1Face := ?_ }
  · intro j hj
    have hsm : shift % B < B := Nat.mod_lt shift hBpos
    let srcNat : Nat := (j.val + (B - shift % B)) % B
    have hsrcLtB : srcNat < B := Nat.mod_lt _ hBpos
    have hsrcLtN : srcNat < n := lt_of_lt_of_le hsrcLtB hBleN
    have hmapSrc : eIso ⟨srcNat, hsrcLtN⟩ = ⟨j.val, hj⟩ := by
      apply Fin.ext
      change isoMap.getD srcNat n = j.val
      have h1 := hbnd srcNat hsrcLtB
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [h1]
      dsimp only [srcNat]
      have hjB := j.isLt
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod shift B (j.val + (B - shift % B)),
        show shift % B + (j.val + (B - shift % B)) = j.val + B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjB]
    have hinvJ : eIso.symm ⟨j.val, hj⟩ = ⟨srcNat, hsrcLtN⟩ := by
      rw [← hmapSrc, Equiv.symm_apply_apply]
    change m.vK1 (eIso.symm ⟨j.val, hj⟩) = _
    rw [hinvJ, m.hBound ⟨srcNat, hsrcLtB⟩ hsrcLtN]
    congr 1; apply Fin.ext
    dsimp only [srcNat, rot']
    rw [m.hB, Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1; omega
  · intro g hg ha hb hc
    rcases g with ⟨g1, g2, g3⟩
    have hgCanon : canonFace (g1, g2, g3) false ∈
        entryFaces.toList.map (fun x => canonFace x false) :=
      List.mem_map.mpr ⟨(g1, g2, g3), hg, rfl⟩
    have hmemC1m := List.contains_iff_mem.mp (hbwd _ hgCanon)
    obtain ⟨f, hfMem, hfEq⟩ := List.mem_map.mp hmemC1m
    have hf1 : f.1 < n := by
      by_contra hge
      have hdef : isoMap.getD f.1 n = n := by
        simp [Array.getD, show ¬ (f.1 < isoMap.size) by omega]
      rcases canonFace_eq_false_cyclic hfEq with ⟨e1, _, _⟩ | ⟨_, _, e3⟩ | ⟨_, e2, _⟩
      · rw [hdef] at e1; exact absurd e1 (ne_of_lt ha)
      · rw [hdef] at e3; exact absurd e3 (ne_of_lt hc)
      · rw [hdef] at e2; exact absurd e2 (ne_of_lt hb)
    have hf2 : f.2.1 < n := by
      by_contra hge
      have hdef : isoMap.getD f.2.1 n = n := by
        simp [Array.getD, show ¬ (f.2.1 < isoMap.size) by omega]
      rcases canonFace_eq_false_cyclic hfEq with ⟨_, e2, _⟩ | ⟨e1, _, _⟩ | ⟨_, _, e3⟩
      · rw [hdef] at e2; exact absurd e2 (ne_of_lt hb)
      · rw [hdef] at e1; exact absurd e1 (ne_of_lt ha)
      · rw [hdef] at e3; exact absurd e3 (ne_of_lt hc)
    have hf3 : f.2.2 < n := by
      by_contra hge
      have hdef : isoMap.getD f.2.2 n = n := by
        simp [Array.getD, show ¬ (f.2.2 < isoMap.size) by omega]
      rcases canonFace_eq_false_cyclic hfEq with ⟨_, _, e3⟩ | ⟨_, e2, _⟩ | ⟨e1, _, _⟩
      · rw [hdef] at e3; exact absurd e3 (ne_of_lt hc)
      · rw [hdef] at e2; exact absurd e2 (ne_of_lt hb)
      · rw [hdef] at e1; exact absurd e1 (ne_of_lt ha)
    obtain ⟨df, hda, hdb, hdc, hor⟩ := m.hK1Face f hfMem hf1 hf2 hf3
    have hInvOf (x : Fin n) (y : Fin n) (hxy : isoMap.getD x.val n = y.val) :
        eIso.symm y = x := by
      have : eIso x = y := Fin.ext hxy
      rw [← this, Equiv.symm_apply_apply]
    rcases canonFace_eq_false_cyclic hfEq with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · refine ⟨df, ?_, ?_, ?_, ?_⟩
      · change m.vK1 (eIso.symm ⟨g1, ha⟩) ∈ df.val
        rw [hInvOf ⟨f.1, hf1⟩ ⟨g1, ha⟩ e1.symm]; exact hda
      · change m.vK1 (eIso.symm ⟨g2, hb⟩) ∈ df.val
        rw [hInvOf ⟨f.2.1, hf2⟩ ⟨g2, hb⟩ e2.symm]; exact hdb
      · change m.vK1 (eIso.symm ⟨g3, hc⟩) ∈ df.val
        rw [hInvOf ⟨f.2.2, hf3⟩ ⟨g3, hc⟩ e3.symm]; exact hdc
      · change 0 ≤ orient (D.center (m.vK1 (eIso.symm ⟨g1, ha⟩)))
          (D.center (m.vK1 (eIso.symm ⟨g2, hb⟩)))
          (D.center (m.vK1 (eIso.symm ⟨g3, hc⟩)))
        rw [hInvOf ⟨f.1, hf1⟩ ⟨g1, ha⟩ e1.symm,
          hInvOf ⟨f.2.1, hf2⟩ ⟨g2, hb⟩ e2.symm,
          hInvOf ⟨f.2.2, hf3⟩ ⟨g3, hc⟩ e3.symm]
        exact hor
    · refine ⟨df, ?_, ?_, ?_, ?_⟩
      · change m.vK1 (eIso.symm ⟨g1, ha⟩) ∈ df.val
        rw [hInvOf ⟨f.2.1, hf2⟩ ⟨g1, ha⟩ e1.symm]; exact hdb
      · change m.vK1 (eIso.symm ⟨g2, hb⟩) ∈ df.val
        rw [hInvOf ⟨f.2.2, hf3⟩ ⟨g2, hb⟩ e2.symm]; exact hdc
      · change m.vK1 (eIso.symm ⟨g3, hc⟩) ∈ df.val
        rw [hInvOf ⟨f.1, hf1⟩ ⟨g3, hc⟩ e3.symm]; exact hda
      · change 0 ≤ orient (D.center (m.vK1 (eIso.symm ⟨g1, ha⟩)))
          (D.center (m.vK1 (eIso.symm ⟨g2, hb⟩)))
          (D.center (m.vK1 (eIso.symm ⟨g3, hc⟩)))
        rw [hInvOf ⟨f.2.1, hf2⟩ ⟨g1, ha⟩ e1.symm,
          hInvOf ⟨f.2.2, hf3⟩ ⟨g2, hb⟩ e2.symm,
          hInvOf ⟨f.1, hf1⟩ ⟨g3, hc⟩ e3.symm, orient_rotate]
        exact hor
    · refine ⟨df, ?_, ?_, ?_, ?_⟩
      · change m.vK1 (eIso.symm ⟨g1, ha⟩) ∈ df.val
        rw [hInvOf ⟨f.2.2, hf3⟩ ⟨g1, ha⟩ e1.symm]; exact hdc
      · change m.vK1 (eIso.symm ⟨g2, hb⟩) ∈ df.val
        rw [hInvOf ⟨f.1, hf1⟩ ⟨g2, hb⟩ e2.symm]; exact hda
      · change m.vK1 (eIso.symm ⟨g3, hc⟩) ∈ df.val
        rw [hInvOf ⟨f.2.1, hf2⟩ ⟨g3, hc⟩ e3.symm]; exact hdb
      · change 0 ≤ orient (D.center (m.vK1 (eIso.symm ⟨g1, ha⟩)))
          (D.center (m.vK1 (eIso.symm ⟨g2, hb⟩)))
          (D.center (m.vK1 (eIso.symm ⟨g3, hc⟩)))
        rw [hInvOf ⟨f.2.2, hf3⟩ ⟨g1, ha⟩ e1.symm,
          hInvOf ⟨f.1, hf1⟩ ⟨g2, hb⟩ e2.symm,
          hInvOf ⟨f.2.1, hf2⟩ ⟨g3, hc⟩ e3.symm, ← orient_rotate]
        exact hor

/-- **Forward K5-Leaf `K1` Triangulation Match from Raw `D`**:
when a clean-boundary `D` hits a `K5` leaf whose face list `k1Faces` equals
`k1FullFaces D.B (shellCount D) centralTriFaces (extractedShellWord D (shellRing P))`
(and optionally matches an entry face list `entryFaces` via `checkK1FaceIso`),
produces both the `ForwardK1TriangulationMatch` directly on `D` and the
`k1FaceIso_sound` face-bijection witness for K5 Hermitian / Schur-RLT refutation. -/
theorem k5Leaf_forwardK1Match_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentral : ∀ f ∈ centralTriFaces.toList,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ orient (D.center (vK1 ⟨D.B + f.1, ha⟩))
                     (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
                     (D.center (vK1 ⟨D.B + f.2.2, hc⟩)))
    {entryFaces : Array TriFace} {shift : Nat} {mirror : Bool}
    {isoMap isoInv : Array Nat}
    (hIso : checkK1FaceIso D.m D.B
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))
      entryFaces shift mirror isoMap isoInv = true) :
    Nonempty (ForwardK1TriangulationMatch D D.m D.B
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))) ∧
    (∃ e : Fin D.m ≃ Fin D.m,
      (∀ j : Fin D.m, j.val < D.B →
        (e j).val = if mirror then (shift % D.B + D.B - j.val % D.B) % D.B
          else (shift + j.val) % D.B) ∧
      (∀ f ∈ (k1FullFaces D.B (shellCount D) centralTriFaces
          (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))).toList,
        canonFace (isoMap.getD f.1 D.m, isoMap.getD f.2.1 D.m, isoMap.getD f.2.2 D.m) false ∈
          entryFaces.toList.map (fun g => canonFace g mirror))) :=
  ⟨⟨k1FullTriangulation_match_of_cover D hT hCore hClean deepMap centralTriFaces hCentral⟩,
   k1FaceIso_sound hIso⟩

/-- **Completeness of `k1FullFaces` over ALL Actual Faces of `D`**:
under `clean_face_partition`, whenever every central face `df ∈ centralFaces D`
appears in `centralTriFaces`, EVERY actual Delaunay face `df: D.Face` of `D`
equals `{vK1 a, vK1 b, vK1 c}` for some `(a, b, c) ∈ (k1FullFaces ...).toList`. -/
theorem k1FullTriangulation_covers_all_faces
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites)
    (hClean : oooBoundaryEdges D = ∅)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩}) :
    let rot := (supIdx P ⟨P.size - 1, by
      have := centralPatch_size_pos D hT P; omega⟩).val
    let vK1 := k1VertexEquiv D P deepMap rot
    let k1Faces := k1FullFaces D.B (shellCount D) centralTriFaces (extractedShellWord D (shellRing P))
    ∀ df : D.Face, ∃ f ∈ k1Faces.toList,
      ∃ (ha : f.1 < D.m) (hb : f.2.1 < D.m) (hc : f.2.2 < D.m),
        df.val = {vK1 ⟨f.1, ha⟩, vK1 ⟨f.2.1, hb⟩, vK1 ⟨f.2.2, hc⟩} := by
  intro rot vK1 k1Faces df
  have hP := centralPatch_size_pos D hT P
  have hPeq : P.size = shellCount D := centralPatch_size_eq_shellCount P
  have hsd : D.m = D.B + shellCount D + deepCount D := site_decomposition D
  let rotIdx : Fin D.B := supIdx P ⟨P.size - 1, by omega⟩
  let word := extractedShellWord D (shellRing P)
  have hpart := (clean_face_partition D hT hCore P hClean).2.2.2
  have hdfMem : df ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
    rw [hpart]; exact Finset.mem_univ df
  simp only [Finset.mem_union] at hdfMem
  rcases hdfMem with (hC | hS) | hO
  · -- Central face
    obtain ⟨g, hgMem, ha, hb, hc, hval⟩ := hCentralCover df hC
    refine ⟨(D.B + g.1, D.B + g.2.1, D.B + g.2.2), ?_, ha, hb, hc, hval⟩
    change (D.B + g.1, D.B + g.2.1, D.B + g.2.2) ∈
      k1SOOFaces D.B (shellCount D) word ++ k1SSOFaces D.B (shellCount D) word ++
        k1CentralFaces D.B centralTriFaces
    simp only [List.mem_append]
    right
    exact List.mem_map.mpr ⟨g, hgMem, rfl⟩
  · -- `SSO` face
    obtain ⟨iFin, _, rfl⟩ := Finset.mem_image.mp hS
    have hiK : iFin.val < shellCount D := by omega
    have ha : D.B + iFin.val < D.m := by omega
    have hb : k1Prefix word (iFin.val + 1) % D.B < D.m :=
      lt_of_lt_of_le (Nat.mod_lt _ D.boundary.count_pos) (by omega)
    have hc : D.B + (iFin.val + 1) % shellCount D < D.m := by
      have := Nat.mod_lt (iFin.val + 1) (show 0 < shellCount D by omega)
      omega
    have hrot_eq : (finRotate P.size iFin).val = (iFin.val + 1) % shellCount D := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      congr 1
    have hvA : vK1 ⟨D.B + iFin.val, ha⟩ = P.vertex iFin :=
      k1VertexEquiv_shell D P deepMap rot iFin ha
    have hvC : vK1 ⟨D.B + (iFin.val + 1) % shellCount D, hc⟩ = P.vertex (finRotate P.size iFin) := by
      have hc' : D.B + (finRotate P.size iFin).val < D.m := by rw [hrot_eq]; exact hc
      have h := k1VertexEquiv_shell D P deepMap rot (finRotate P.size iFin) hc'
      simpa only [hrot_eq] using h
    have hsupEq : supIdx P iFin =
        ⟨(k1Prefix word (iFin.val + 1) % D.B + rot) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ := by
      rw [supIdx_eq_prefix_step D hT hCore P hClean iFin]
      apply Fin.ext
      dsimp only [rot, rotIdx, word]
      rw [ownerStep_val, Nat.mod_add_mod]
      congr 1; omega
    have hvB : vK1 ⟨k1Prefix word (iFin.val + 1) % D.B, hb⟩ = P.support iFin := by
      rw [k1VertexEquiv_bound D P deepMap rot
        ⟨k1Prefix word (iFin.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ hb,
        ← hsupEq, owner_supIdx]
    refine ⟨(D.B + iFin.val, k1Prefix word (iFin.val + 1) % D.B,
        D.B + (iFin.val + 1) % shellCount D), ?_, ha, hb, hc, ?_⟩
    · change (D.B + iFin.val, k1Prefix word (iFin.val + 1) % D.B,
        D.B + (iFin.val + 1) % shellCount D) ∈
        k1SOOFaces D.B (shellCount D) word ++ k1SSOFaces D.B (shellCount D) word ++
          k1CentralFaces D.B centralTriFaces
      simp only [List.mem_append]
      left; right
      exact List.mem_map.mpr ⟨iFin.val, List.mem_range.mpr hiK, rfl⟩
    · rw [P.outside_vertices iFin, hvA, hvB, hvC]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · -- `SOO` face
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
    have hapexSh : boundaryEdgeApex D k ∈ ShellSites D := by
      rcases boundaryEdgeApex_mem_boundary_or_shell D k with hbnd | hsh
      · exfalso
        have hkOOO : k ∈ oooBoundaryEdges D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hbnd⟩
        rw [hClean] at hkOOO
        exact Finset.notMem_empty k hkOOO
      · exact hsh
    rw [← shellRing_surj P] at hapexSh
    obtain ⟨iSh, _, hiEq⟩ := Finset.mem_image.mp hapexSh
    let iFin : Fin P.size := iSh.cast hPeq.symm
    have hVtxEq : P.vertex iFin = boundaryEdgeApex D k := by
      dsimp only [shellRing] at hiEq; exact hiEq
    have hkIn : k ∈ shellBoundaryEdges D (P.vertex iFin) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hVtxEq.symm⟩
    rw [(clean_outer_fan_structure D hT hCore P hClean iFin).2.2.1] at hkIn
    obtain ⟨tFin, _, htEq⟩ := Finset.mem_image.mp hkIn
    have htFan : tFin.val < fanDegree D (P.vertex iFin) := tFin.isLt
    have hiK : iFin.val < shellCount D := by omega
    have hgEq : word.getD iFin.val 0 = fanDegree D (P.vertex iFin) := by
      dsimp only [word]
      rw [extractedShellWord_getD D (shellRing P) hiK]
      rfl
    have hkStep : k = ownerStep D (k1Prefix word iFin.val + tFin.val) rotIdx := by
      rw [← htEq, supIdx_prev_eq_prefix_step D hT hCore P hClean iFin, ownerStep_add]
    have ha : D.B + iFin.val < D.m := by omega
    have hb : (k1Prefix word iFin.val + tFin.val) % D.B < D.m :=
      lt_of_lt_of_le (Nat.mod_lt _ D.boundary.count_pos) (by omega)
    have hc : (k1Prefix word iFin.val + tFin.val + 1) % D.B < D.m :=
      lt_of_lt_of_le (Nat.mod_lt _ D.boundary.count_pos) (by omega)
    have hk_val : k.val = ((k1Prefix word iFin.val + tFin.val) % D.B + rot) % D.B := by
      rw [hkStep, ownerStep_val, Nat.mod_add_mod]
      congr 1; dsimp only [rot, rotIdx]; omega
    have hnext_val : (D.boundary.next k).val =
        ((k1Prefix word iFin.val + tFin.val + 1) % D.B + rot) % D.B := by
      change (k.val + 1) % D.B = _
      rw [hkStep, ownerStep_val, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; dsimp only [rot, rotIdx]; omega
    have hvA : vK1 ⟨D.B + iFin.val, ha⟩ = boundaryEdgeApex D k :=
      (k1VertexEquiv_shell D P deepMap rot iFin ha).trans hVtxEq
    have hvB : vK1 ⟨(k1Prefix word iFin.val + tFin.val) % D.B, hb⟩ = D.boundary.owner k := by
      rw [k1VertexEquiv_bound D P deepMap rot
        ⟨(k1Prefix word iFin.val + tFin.val) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ hb]
      congr 1; apply Fin.ext; exact hk_val.symm
    have hvC : vK1 ⟨(k1Prefix word iFin.val + tFin.val + 1) % D.B, hc⟩ =
        D.boundary.owner (D.boundary.next k) := by
      rw [k1VertexEquiv_bound D P deepMap rot
        ⟨(k1Prefix word iFin.val + tFin.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ hc]
      congr 1; apply Fin.ext; exact hnext_val.symm
    refine ⟨(D.B + iFin.val, (k1Prefix word iFin.val + tFin.val) % D.B,
        (k1Prefix word iFin.val + tFin.val + 1) % D.B), ?_, ha, hb, hc, ?_⟩
    · change (D.B + iFin.val, (k1Prefix word iFin.val + tFin.val) % D.B,
        (k1Prefix word iFin.val + tFin.val + 1) % D.B) ∈
        k1SOOFaces D.B (shellCount D) word ++ k1SSOFaces D.B (shellCount D) word ++
          k1CentralFaces D.B centralTriFaces
      simp only [List.mem_append]
      left; left
      simp only [k1SOOFaces, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨iFin.val, hiK, tFin.val, by rw [hgEq]; exact htFan, rfl⟩
    · rw [boundaryEdgeFace_val D k, hvA, hvB, hvC]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Computable verifier that every undirected edge of every triangle in `faces`
(mapped through bijection `(isoMap, isoInv)` on `Fin 30` with CCW boundary shift
`shift: Nat` mod `16`) belongs to candidate leaf `k: Fin 21`. -/
def checkFacesEdgesInCandidateLeafIso (k : Fin 21) (faces : Array TriFace)
    (shift : Nat) (isoMap isoInv : Array Nat) : Bool :=
  isoMap.size == 30 && isoInv.size == 30 &&
  (List.range 30).all (fun i =>
    let y := isoMap.getD i 30
    let x := isoInv.getD i 30
    y < 30 && x < 30 && isoInv.getD y 30 == i && isoMap.getD x 30 == i) &&
  (List.range 16).all (fun j =>
    isoMap.getD j 30 == (j + shift) % 16) &&
  faces.toList.all fun (a, b, c) =>
    a < 30 && b < 30 && c < 30 &&
    let ma := isoMap.getD a 30
    let mb := isoMap.getD b 30
    let mc := isoMap.getD c 30
    (candidateLeaf k).hasEdge ma mb &&
    (candidateLeaf k).hasEdge mb mc &&
    (candidateLeaf k).hasEdge mc ma

/-- Identity-permutation specialization of `checkFacesEdgesInCandidateLeafIso`. -/
def checkFacesEdgesInCandidateLeaf (k : Fin 21) (faces : Array TriFace) : Bool :=
  faces.toList.all fun (a, b, c) =>
    a < 30 && b < 30 && c < 30 &&
    (candidateLeaf k).hasEdge a b &&
    (candidateLeaf k).hasEdge b c &&
    (candidateLeaf k).hasEdge c a

theorem pair_mem_leafEdgeImage_of_hasEdge {m : ℕ}
    (φ : Fin 30 ≃ Fin m) (k : Fin 21) {u v : Fin 30}
    (hEdge : (candidateLeaf k).hasEdge u.val v.val = true) :
    ({φ u, φ v} : Finset (Fin m)) ∈ leafEdgeImage φ k := by
  have hmem : (min u.val v.val, max u.val v.val) ∈ (candidateLeaf k).edges.toList := by
    simpa [CandidateLeaf.hasEdge] using hEdge
  rw [leafEdgeImage, List.mem_toFinset, List.mem_filterMap]
  refine ⟨(min u.val v.val, max u.val v.val), hmem, ?_⟩
  have h1 : min u.val v.val < 30 := by omega
  have h2 : max u.val v.val < 30 := by omega
  simp only [h1, h2, ↓reduceDIte, Option.some.injEq]
  by_cases huv : u.val ≤ v.val
  · have hmin : (⟨min u.val v.val, h1⟩ : Fin 30) = u := Fin.ext (Nat.min_eq_left huv)
    have hmax : (⟨max u.val v.val, h2⟩ : Fin 30) = v := Fin.ext (Nat.max_eq_right huv)
    rw [hmin, hmax]
  · have hvu : v.val ≤ u.val := by omega
    have hmin : (⟨min u.val v.val, h1⟩ : Fin 30) = v := Fin.ext (Nat.min_eq_right hvu)
    have hmax : (⟨max u.val v.val, h2⟩ : Fin 30) = u := Fin.ext (Nat.max_eq_left hvu)
    rw [hmin, hmax, Finset.pair_comm]

theorem checkFacesEdgesInCandidateLeafIso_spec
    {k : Fin 21} {faces : Array TriFace} {shift : Nat} {isoMap isoInv : Array Nat}
    (h : checkFacesEdgesInCandidateLeafIso k faces shift isoMap isoInv = true) :
    (∀ i < 30,
      isoMap.getD i 30 < 30 ∧ isoInv.getD i 30 < 30 ∧
      isoInv.getD (isoMap.getD i 30) 30 = i ∧
      isoMap.getD (isoInv.getD i 30) 30 = i) ∧
    (∀ j < 16, isoMap.getD j 30 = (j + shift) % 16) ∧
    (∀ f ∈ faces.toList,
      f.1 < 30 ∧ f.2.1 < 30 ∧ f.2.2 < 30 ∧
      (candidateLeaf k).hasEdge (isoMap.getD f.1 30) (isoMap.getD f.2.1 30) = true ∧
      (candidateLeaf k).hasEdge (isoMap.getD f.2.1 30) (isoMap.getD f.2.2 30) = true ∧
      (candidateLeaf k).hasEdge (isoMap.getD f.2.2 30) (isoMap.getD f.1 30) = true) := by
  simp only [checkFacesEdgesInCandidateLeafIso, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨_, _⟩, hbij⟩, hbnd⟩, hfe⟩
  refine ⟨fun i hi => ?_, hbnd, fun f hf => ?_⟩
  · rcases hbij i hi with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rcases hfe f hf with ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h6⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Forward `PhysicalCandEdgeMatchShifted` Constructor directly from Raw `D`**:
proves via `BoundaryCycle.edge_has_face` and `k1FullTriangulation_covers_all_faces`
that EVERY actual Voronoi edge of `D` lies inside `leafEdgeImage φ k`, building
`Frontend.SkeletonRealization.PhysicalCandEdgeMatchShifted D` directly from raw `D`. -/
def physicalCandEdgeMatchShifted_of_patch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites)
    (hClean : oooBoundaryEdges D = ∅)
    (hm : D.m = 30) (hB : D.B = 16)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (k : Fin 21) (shift : Nat) (isoMap isoInv : Array Nat)
    (hEdgesOk : checkFacesEdgesInCandidateLeafIso k
      (k1FullFaces D.B (shellCount D) centralTriFaces (extractedShellWord D (shellRing P)))
      shift isoMap isoInv = true) :
    PhysicalCandEdgeMatchShifted D :=
  let rotIdx : Fin D.B := supIdx P ⟨P.size - 1, by
    have := centralPatch_size_pos D hT P; omega⟩
  let rot : Nat := rotIdx.val
  let vK1 := k1VertexEquiv D P deepMap rot
  let hChk := checkFacesEdgesInCandidateLeafIso_spec hEdgesOk
  let eIso : Fin 30 ≃ Fin 30 :=
    { toFun := fun i => ⟨isoMap.getD i.val 30, (hChk.1 i.val i.isLt).1⟩
      invFun := fun i => ⟨isoInv.getD i.val 30, (hChk.1 i.val i.isLt).2.1⟩
      left_inv := fun i => Fin.ext (hChk.1 i.val i.isLt).2.2.1
      right_inv := fun i => Fin.ext (hChk.1 i.val i.isLt).2.2.2 }
  let φ : Fin 30 ≃ Fin D.m := (eIso.symm.trans (finCongr hm.symm)).trans vK1
  let rotAnchor : Anchor := ⟨(rot + (16 - shift % 16)) % 16, Nat.mod_lt _ (by decide)⟩
  { hB := hB
    k := k
    rot := rotAnchor
    φ := φ
    hBound := by
      intro j
      have hsm : shift % 16 < 16 := Nat.mod_lt shift (by decide)
      let srcNat : Nat := (j.val + (16 - shift % 16)) % 16
      have hsrc16 : srcNat < 16 := Nat.mod_lt _ (by decide)
      have hmapSrc : eIso ⟨srcNat, by omega⟩ = boundarySite j := by
        apply Fin.ext
        change isoMap.getD srcNat 30 = j.val
        rw [hChk.2.1 srcNat hsrc16]
        dsimp only [srcNat]
        have hj16 := j.isLt
        have h2 : ((j.val + (16 - shift % 16)) + shift % 16) = j.val + 16 := by omega
        rw [Nat.mod_add_mod, ← Nat.add_mod_mod (j.val + (16 - shift % 16)) shift 16,
          h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj16]
      have hinvJ : eIso.symm (boundarySite j) = ⟨srcNat, by omega⟩ := by
        rw [← hmapSrc, Equiv.symm_apply_apply]
      change vK1 ((finCongr hm.symm) (eIso.symm (boundarySite j))) = _
      rw [hinvJ]
      have hsrcB : srcNat < D.B := by omega
      have hsrcM : srcNat < D.m := by omega
      change vK1 ⟨srcNat, hsrcM⟩ = _
      rw [k1VertexEquiv_bound D P deepMap rot ⟨srcNat, hsrcB⟩ hsrcM]
      congr 1; apply Fin.ext
      change (srcNat + rot) % D.B = (j.val + rotAnchor.val) % 16
      rw [hB]
      dsimp only [srcNat, rotAnchor]
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; omega
    hSub := by
      intro e he
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp
        ((mem_voronoiEdges_iff D.center e).mp he).1
      obtain ⟨df, hdfSub⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.edge_has_face
          D.boundary D.normalizedCover D.rho_half {x, y} he
      obtain ⟨f, hfMem, ha, hb, hc, hval⟩ :=
        k1FullTriangulation_covers_all_faces D hT hCore P hClean deepMap centralTriFaces
          hCentralCover df
      have hxMem : x ∈ ({vK1 ⟨f.1, ha⟩, vK1 ⟨f.2.1, hb⟩, vK1 ⟨f.2.2, hc⟩} : Finset (Fin D.m)) := by
        rw [← hval]; exact hdfSub (by simp)
      have hyMem : y ∈ ({vK1 ⟨f.1, ha⟩, vK1 ⟨f.2.1, hb⟩, vK1 ⟨f.2.2, hc⟩} : Finset (Fin D.m)) := by
        rw [← hval]; exact hdfSub (by simp)
      obtain ⟨hf1, hf2, hf3, he12, he23, he31⟩ := hChk.2.2 f hfMem
      have hphi_of (u : Nat) (hu : u < D.m) (hu30 : u < 30) :
          φ (eIso ⟨u, hu30⟩) = vK1 ⟨u, hu⟩ := by
        change vK1 ((finCongr hm.symm) (eIso.symm (eIso ⟨u, hu30⟩))) = _
        rw [Equiv.symm_apply_apply]
        rfl
      have heA := hphi_of f.1 ha hf1
      have heB := hphi_of f.2.1 hb hf2
      have heC := hphi_of f.2.2 hc hf3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem hyMem
      rcases hxMem with rfl | rfl | rfl <;> rcases hyMem with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · rw [← heA, ← heB]
        exact pair_mem_leafEdgeImage_of_hasEdge φ k he12
      · rw [← heA, ← heC, Finset.pair_comm]
        exact pair_mem_leafEdgeImage_of_hasEdge φ k he31
      · rw [← heB, ← heA, Finset.pair_comm]
        exact pair_mem_leafEdgeImage_of_hasEdge φ k he12
      · exact (hxy rfl).elim
      · rw [← heB, ← heC]
        exact pair_mem_leafEdgeImage_of_hasEdge φ k he23
      · rw [← heC, ← heA]
        exact pair_mem_leafEdgeImage_of_hasEdge φ k he31
      · rw [← heC, ← heB, Finset.pair_comm]
        exact pair_mem_leafEdgeImage_of_hasEdge φ k he23
      · exact (hxy rfl).elim }

/-- **Direct Unshifted `MatchesCandidateLeaf` Constructor when `rot = 0`**:
builds `Frontend.CandidateExit.MatchesCandidateLeaf D hB k` directly when `D`'s `K1`
triangulation has zero boundary shift against candidate leaf `k: Fin 21`. -/
theorem matchesCandidateLeaf_of_patch_zero_rot
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites)
    (hClean : oooBoundaryEdges D = ∅)
    (hm : D.m = 30) (hB : D.B = 16)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (k : Fin 21) (shift : Nat) (isoMap isoInv : Array Nat)
    (hEdgesOk : checkFacesEdgesInCandidateLeafIso k
      (k1FullFaces D.B (shellCount D) centralTriFaces (extractedShellWord D (shellRing P)))
      shift isoMap isoInv = true)
    (hRot0 : ((supIdx P ⟨P.size - 1, by
      have := centralPatch_size_pos D hT P; omega⟩).val + (16 - shift % 16)) % 16 = 0) :
    MatchesCandidateLeaf D hB k := by
  let m := physicalCandEdgeMatchShifted_of_patch D hT hCore P hClean hm hB deepMap
    centralTriFaces hCentralCover k shift isoMap isoInv hEdgesOk
  have hrotZero : m.rot = 0 := Fin.ext hRot0
  exact matchesCandidateLeaf_of_edge_subset D hB k m.φ
    (fun j => by have := m.hBound j; rwa [hrotZero, add_zero] at this) m.hSub

/-- **Master Forward `CAND`-Leaf Exclusion Theorem directly from Raw `D`**:
when a clean-boundary `B = 16, m = 30` competitor `D` hits any candidate leaf
`k: Fin 21` (with any cyclic shift and interior bijection verified by
`checkFacesEdgesInCandidateLeafIso`), `D` produces a concrete
`PhysicalCandEdgeMatchShifted D` and is excluded (`False`) via
`RealizationBridge.candidate_graph_iso_shifted_excluded`. -/
theorem candLeaf_forward_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hm : D.m = 30) (hB : D.B = 16)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (k : Fin 21) (shift : Nat) (isoMap isoInv : Array Nat)
    (hEdgesOk : checkFacesEdgesInCandidateLeafIso k
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))
      shift isoMap isoInv = true) :
    False :=
  (physicalCandEdgeMatchShifted_of_patch D hT hCore (extractCentralPatchData D hT hCore)
    hClean hm hB deepMap centralTriFaces hCentralCover k shift isoMap isoInv hEdgesOk).excluded

/-- Identity-labeling convenience corollary for `candLeaf_forward_excluded_of_cover`. -/
theorem candLeaf_forward_excluded_id_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hm : D.m = 30) (hB : D.B = 16)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (k : Fin 21)
    (hEdgesOk : checkFacesEdgesInCandidateLeaf k
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))) = true) :
    False := by
  let idArr : Array Nat := (List.range 30).toArray
  have hIsoOk : checkFacesEdgesInCandidateLeafIso k
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))
      0 idArr idArr = true := by
    have hGet : ∀ i < 30, idArr.getD i 30 = i := by
      intro i hi
      simp [idArr, Array.getD, hi]
    simp only [checkFacesEdgesInCandidateLeafIso, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨by decide, by decide⟩, ?_⟩, ?_⟩, ?_⟩
    · intro i hi; simp [hGet i hi, hi]
    · intro j hj; simp [hGet j (by omega), Nat.mod_eq_of_lt hj]
    · intro f hf
      have h1 := List.all_eq_true.mp hEdgesOk f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h12⟩, h23⟩, h31⟩
      simp [ha, hb, hc, hGet f.1 ha, hGet f.2.1 hb, hGet f.2.2 hc, h12, h23, h31]
  exact candLeaf_forward_excluded_of_cover D hT hCore hClean hm hB deepMap
    centralTriFaces hCentralCover k 0 idArr idArr hIsoOk

end
end DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
