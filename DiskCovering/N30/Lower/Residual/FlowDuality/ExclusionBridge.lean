module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
public import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
import Mathlib.Tactic

@[expose] public section

/-!
End-to-end K4 flow-duality exclusion bridge snapping together the three compiled
residual K4 layers (`OuterShellDecomposition`, `FlowDuality.CorridorExtraction`, and
`Bridges.FlowDualityOnline`) with `TwoDeep.ForwardRealization` and `ActivePartitionTable`:

1. **Unconditional Excision & Geometric Glue (`a ∈ {0, 1}`)**:
   - `K4ExcisionBlock.withPad` / `K4ExcisedComplex.withPad` updating virtual leaf
     pad parameters while preserving all block/face/leaf topology definitionally.
   - `excisedCoreBlockCover_of_excised`: unconditional `ExcisedCoreBlockCover D E`
     for BOTH `a = 0` (`coreBlockCover_of_cover`) and `a = 1`
     (`bridge_inside_is_attachedLeaf` + `interior_graph_connected`).
   - `leaf4Cm4WellFormed_of_physicalLeaf3Step` and `no_surviving_ooo_of_excised`:
     unconditional `Leaf4Cm4WellFormed` and `no_surviving_ooo` for every
     `ResidualTarget D` with `attachedLeafCount D ≤ 1`.
   - `k4ExcisedWellFormed_of_excised_a0`, `k4ExcisedWellFormed_of_excised`, and
     `k4No00Guard_of_cover`.

2. **Evaluator-Agnostic Online Corridor Closure (No `K4TransitionComplete`!)**:
   - Directly couples `FlowDuality.CorridorExtraction.K4CorridorDecomp` with the finite-domain
     10-clause `Bridges.FlowDualityOnline.K4OnlineTransitionComplete` and evaluator-agnostic
     `Oracles.OracleAdapter.k4PhysicalOracleCert_of_cover` (accepting ANY sound
     `K2EvaluatorSpec` via `Bridges.FlowDualityOnline.sliceCertifiedK2Oracle`), building
     `K4PhysicalRealization` via `K4PhysicalRealization.ofCertifiedPaths` (including
     automatic `Psi`-block reachability via `FlowDuality.k4_psi_block_path_le`)
     and deducing `False` via `FlowAndDPRealization.k4_physical_slice_excluded`.

3. **Online Dual Price Data, Schema Alignment & `DeepGraphConnected` Dispatch**:
   - Recovers `FastMapWF` for `faceIdxMap`, `padIdxMap`, `bndIdxMap` directly from
     `initSliceEnv`, proves `K4SchemaSlotLengths` and `K4PShellAligned` unconditionally
     for `onlineAutomatonSchema` and `onlineDualPriceData`, proves
     `BlockBoundarySpecCompat` and boundary `L`/`wL`/`wR` alignment directly from
     `toUnshiftedBoundarySpec`, and exports `k4SchemaAlignment_of_online`.
   - Dispatches `DeepGraphConnected D` cleanly: zero assumption for `d = 1`
     (`deepGraphConnected_of_d1`), exact adjacent/non-adjacent split for `d = 2`
     (`TwoDeep.ForwardRealization.twoDeepDecomposition_of_cover`), and explicit
     `3 ≤ deepCount D → DeepGraphConnected D` for multi-deep cores.

4. **`CompactStream.Payload`-Parameterized Top-Level Exports**:
   - `k4_slice_payload_excluded_of_cover`,
   - `k4_box_union_payload_excluded_of_cover`,
   - `k4_core_peel_payload_excluded_of_cover` (plus `CorePeelRecord` adapter for
     all 23 peeled `v5Excl` core-tuple cells).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   interior_degree_ge_four adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   exists_origin_deep_site seven_le_boundary boundaryShift boundaryShift_eq_iff
   boundaryPrev boundaryNext_prev boundaryPrev_next
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   oooBoundaryEdges fanDegree zeroFanCount zeroFanSites maxFanDegree
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount
   pureShellSites deepShellSites singlePocketCount doublePocketCount
   earOwnedEdges earOwnedEdges_card earOwnedEdges_pairwiseDisjoint)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext
   GlobalDualWeights dualFaceWeight)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (IntCoreTuple K4Kind K4EdgeKind K4TransEdge K4CondB K4CondC
   K4DeepSpec K4IntCoreRow K4PsiBlock K4FactoredC6Cert K4SliceCert
   evalN23Term matGet checkK4Slice checkK4PsiBlock checkK4FactoredC6 checkCoreUnion
   K4OracleValid evalK4CondBReal evalK4CondCReal evalK4IntCoreRowReal
   evalK4EdgeReal evalK4BudgetReal K4CoreWitness
   k4_psi_block_path_le k4_factored_c6_path_le)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces mem_dddFaces_iff
   PadParams activeBoundaryCount
   K4PhysicalOracleCert K4PsiPathWitness K4FactoredC6PathWitness
   MatchesK4Family K4PhysicalRealization k4_physical_slice_excluded)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint checkNo00Immune checkBoxUnionCovers
   checkBoxUnionCovers_sound checkExactDisjointPeel checkExactDisjointPeel_sound)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4SliceGuards checkK4Slice_full_guards checkK4SliceMatchesBox
   matchesK4Family_of_domainBox PhysicalLeaf4
   dualStepBoundaryWeight
   eq17LeftWeight eq17RightWeight K4ExcisionBlock K4ExcisedComplex
   multi_excision_telescoping_conservation
   deepDssCount deepDdsCount deepDddCount deepBranchCount deepVoronoiEdges
   deep_dss_run_n2_n3_on_cover
   K4DualPriceData buildK4GlobalDualWeights buildK4GlobalDualWeights_L
   buildK4GlobalDualWeights_p_deep buildK4GlobalDualWeights_p_shell
   buildK4GlobalDualWeights_hpsi buildK4GlobalDualWeights_wL buildK4GlobalDualWeights_wR
   K4EdgeBlockWitness k4_no00_immunity_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (boundaryPrev_eq_ownerPrev)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover ownerStep_val ownerStep_add ownerStep_eq_boundaryShift)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert K2PadCert CertifiedK2Oracle CertifiedK2BoxOracle
   FaceVertexAlignment BoundaryWeightAlignment BlockBoundarySpecCompat
   blockIsLeafPad blockPadParamsOpt excisedLeafPadBlocks
   k4PhysicalOracleCert_of_cover k4PhysicalOracleCert_of_cover_spec)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4Layer K4CutKind K4CutPair K4ShellSig K4Ear2Orient K4AutomatonSchema
   fc6StateIdx
   a1ExtraConst a2Xb1ExtraConst a3ExtraConst a3EarExtraConst
   a3Ear2UnfactoredExtraConst a3Ear2FactoredExtraConst mAlphaCost
   isSingleEarBlock isQuadBlock isLeafBlock blockCutKind
   deep_dds_count_euler deepDssCount_eq_filter_card
   K4PocketAndFanGuards k4PocketAndFanGuards_of_domainBox K4PocketGuardsAt
   K4CorridorStep K4CorridorDecomp cutPairAt
   corridorN2Of corridorN3Of corridor_n23_slack
   foldl_consecutive_chain foldl_flatMap_finRange_cycle
   exists_unique_mTau_anchor
   corridorPbIn corridorPbOut corridorNc1Of corridorNc2Of
   corridorTrigCore corridorTrigStep corridorMCostA1 corridorMCostA3
   corridorA2Ysum corridorBndsPerm corridorCoreNodup corridorStepNodup
   corridorEar1Le corridorQuad2Le)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (interior_graph_connected bridge_short_span_le bridge_inside_is_attachedLeaf
   coreBlockCover_of_cover earQuadBlockOf earQuadBlockOf_bndEdges
   k4ExcisedComplex_of_cover_earQuad k4ExcisedComplex_of_cover_a0
   k4ExcisedComplex_of_cover_a1 k4ExcisedComplex_of_cover
   PadMatchesWeights PhysicalLeaf3Step AttachedLeafKind attachedLeaf_classify
   attachedLeafActiveB0 castExcisedComplex castExcisedComplex_blocks
   faceIndicator oo_chord_short_span_le oo_chord_insideSites_empty)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout OOOCapDecomposition ooo_whitelist_on_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected deepGraphConnected_of_d1 deepGraphConnected_of_d2_adj
   excisedInteriorSites excisedInteriorSites_eq_sdiff
   blockLeafParent survivingPureShell survivingSinglePocketSites
   survivingDoublePocketSites survivingSinglePocketCount survivingDoublePocketCount
   Leaf4Cm4WellFormed K4ExcisedWellFormed
   ExcisedCoreBlockCover K4No00Guard
   K4CorridorFaceLengths k4CorridorDecomp_of_excised_withLengths
   k4CorridorDecomp_of_excised k4CorridorDecomp_of_excised_faceLengths
   k4CorridorDecomp_of_excised_counts
   ddd_sorted_tau_unique K4SchemaSlotLengths K4PShellAligned
   schemaCoreFaceVals schemaDdsFaceVals schemaStepFaceVals
   schemaAllNonDddFaceKeys schemaAllNonDddFaceVals schemaFaceIdxOf
   schemaCoreBndVals schemaStepBndVals schemaAllBndKeys schemaAllBndVals schemaBndIdxOf
   schemaCorePadVals schemaStepPadVals schemaAllPadKeys schemaAllPadVals schemaPadIdxOf
   coreTupleOptOf coreTupleOptOfConnected coreTupleOptOf_eq_connected
   K4SchemaK2Compat)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (FastMap FastMapWF buildSortedMap
   K2EvaluatorSpec K2VerifiedCache K2CacheVerified
   VKey EKey FKey BBase BSpec DPState CutPat AutoParams DonorMaps
   K4RawBundle K4RawSlice K4PotSlice SlicePrep SliceTables SliceEnv SliceEnvWF
   Fc6PortEntry initSlicePrep initSliceTables initSliceEnv initSliceEnv_wf
   buildIndexMap buildDonorMaps sliceAutoParams decodeK4RawBundle decodeK4Pot
   decodeExclCoreTuples checkRawSliceMatchesBox checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox
   pairToCutPair cutPairToPair cutPatFromKinds pairIdxOf getPairs
   a1FanOf a1Items a2Xb0Items a2Xb1Items a2PsiItems a3Items a3EarShapeOf a3EarTipsOf
   a3EarItems a3Ear2UnfacItems a3Ear2FacItems ear2DomainItems
   condCItems intCoreItems ICRow mAlphaIndex mAlphaAdmissible
   mkDDDFace mkSDDFace mkDSSFace mkSSOFace sooFanStd sooFanLp
   buildEar1StdShape buildEar2Shape applyFanCutPat splitFaceSlots
   toUnshiftedFaceSpec toUnshiftedBoundarySpec toUnshiftedPadParams bndFlagOf
   fc6GetW buildFc6Entries sliceCertifiedK2Oracle
   materializeK4SliceCert onlineAutomatonSchema K4OnlineTransitionComplete
   checkK4OnlineSliceEnv checkK4OnlineSliceBool checkK4OnlineBundleBool
   checkK4OnlineBundlePayload checkK4OnlineShardBool checkK4OnlineShardPayloads
   checkK4OnlineSliceEnv_checkK4Slice checkK4OnlineSliceEnv_complete
   checkK4OnlineSliceBool_sound checkK4OnlineBundlePayload_sound
   checkK4OnlineShardPayloads_sound
   tD tDi tS tS_LP tS_EAR tS_EAR2_T tS_EAR2_M tPAD)
open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (NonAdjacentTwoDeep TwoDeepDecomposition twoDeepDecomposition_of_cover)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (CorePeelRecord)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (Edge edgeOfAdjacent touch)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient edgeCoefficient_eq_filter touching_faces_card_le_two)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
  (InteriorVertex adj adj_symm originalBlock mem_originalBlock originalBlock_subset
   origin_mem deep_bypass)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Unconditional Excision-Complex & Geometric Glue (`a ∈ {0, 1}`) -/

/-! ### 1A. Virtual-Pad Parameter Replacement (`withPad`) -/

/-- Replace the `PadParams` carried by any attached-leaf excision block while
leaving ordinary, single-ear, and quad-cap blocks untouched. -/
def excisionBlockWithPad {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) : K4ExcisionBlock D → K4ExcisionBlock D
  | .ordinary k => .ordinary k
  | .singleEar kEar hEar => .singleEar kEar hEar
  | .forwardQuad kEar hQ => .forwardQuad kEar hQ
  | .backwardQuad kEar hQ => .backwardQuad kEar hQ
  | .leaf4 lf _ => .leaf4 lf pp
  | .leaf4Cm4 kStart uMid leafSite leafShell padV _ hPA hPD hAu hUb excFaces =>
      .leaf4Cm4 kStart uMid leafSite leafShell padV pp hPA hPD hAu hUb excFaces

theorem excisionBlockWithPad_startIdx {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    (excisionBlockWithPad pp blk).startIdx = blk.startIdx := by
  cases blk <;> rfl

theorem excisionBlockWithPad_stepLen {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    (excisionBlockWithPad pp blk).stepLen = blk.stepLen := by
  cases blk <;> rfl

theorem excisionBlockWithPad_excisedBndEdges {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    (excisionBlockWithPad pp blk).excisedBndEdges = blk.excisedBndEdges := by
  cases blk <;> rfl

theorem excisionBlockWithPad_excisedFaces {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    (excisionBlockWithPad pp blk).excisedFaces = blk.excisedFaces := by
  cases blk <;> rfl

theorem excisionBlockWithPad_excisedLeaves {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    (excisionBlockWithPad pp blk).excisedLeaves = blk.excisedLeaves := by
  cases blk <;> rfl

theorem excisionBlockWithPad_isSingleEarBlock {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    isSingleEarBlock (excisionBlockWithPad pp blk) = isSingleEarBlock blk := by
  cases blk <;> rfl

theorem excisionBlockWithPad_isQuadBlock {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    isQuadBlock (excisionBlockWithPad pp blk) = isQuadBlock blk := by
  cases blk <;> rfl

theorem excisionBlockWithPad_isLeafBlock {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    isLeafBlock (excisionBlockWithPad pp blk) = isLeafBlock blk := by
  cases blk <;> rfl

theorem excisionBlockWithPad_blockCutKind {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    blockCutKind (excisionBlockWithPad pp blk) = blockCutKind blk := by
  cases blk <;> rfl

theorem excisionBlockWithPad_blockLeafParent {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) :
    blockLeafParent (excisionBlockWithPad pp blk) = blockLeafParent blk := by
  cases blk <;> rfl

theorem excisionBlockWithPad_blockPadParamsOpt {D : RadialStrictVoronoiCover 30 radius}
    (pp : PadParams) (blk : K4ExcisionBlock D) (hL : blockIsLeafPad blk = true) :
    blockPadParamsOpt (excisionBlockWithPad pp blk) = some pp := by
  cases blk <;> simp [blockIsLeafPad, excisionBlockWithPad, blockPadParamsOpt] at hL ⊢

/-- Replace virtual leaf pad parameters across `E: K4ExcisedComplex D B0`
while preserving every topological field (`excisedFaces`, `survivingFaces`,
`excisedLeafSites`, `survivingShell`, `cutBit`, etc.) identically. -/
def excisedComplexWithPad {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (pp : PadParams) : K4ExcisedComplex D B0 where
  blocks i := excisionBlockWithPad pp (E.blocks i)
  chained i := by
    rw [excisionBlockWithPad_stepLen, excisionBlockWithPad_startIdx,
      excisionBlockWithPad_startIdx]
    exact E.chained i
  bnd_disjoint i hi j hj hij := by
    dsimp only [Function.onFun]
    rw [excisionBlockWithPad_excisedBndEdges, excisionBlockWithPad_excisedBndEdges]
    exact E.bnd_disjoint hi hj hij
  bnd_cover := by
    simpa only [excisionBlockWithPad_excisedBndEdges] using E.bnd_cover
  faces_disjoint i hi j hj hij := by
    dsimp only [Function.onFun]
    rw [excisionBlockWithPad_excisedFaces, excisionBlockWithPad_excisedFaces]
    exact E.faces_disjoint hi hj hij
  leaves_disjoint i hi j hj hij := by
    dsimp only [Function.onFun]
    rw [excisionBlockWithPad_excisedLeaves, excisionBlockWithPad_excisedLeaves]
    exact E.leaves_disjoint hi hj hij
  leaves_subset_shell i := by
    rw [excisionBlockWithPad_excisedLeaves]
    exact E.leaves_subset_shell i

theorem excisedComplexWithPad_survivingFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (pp : PadParams) :
    (excisedComplexWithPad E pp).survivingFaces = E.survivingFaces := by
  simp [K4ExcisedComplex.survivingFaces, K4ExcisedComplex.excisedFaces, excisedComplexWithPad,
    excisionBlockWithPad_excisedFaces]

theorem excisedComplexWithPad_excisedLeafSites {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (pp : PadParams) :
    (excisedComplexWithPad E pp).excisedLeafSites = E.excisedLeafSites := by
  simp [K4ExcisedComplex.excisedLeafSites, excisedComplexWithPad,
    excisionBlockWithPad_excisedLeaves]

theorem excisedComplexWithPad_survivingShell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (pp : PadParams) :
    (excisedComplexWithPad E pp).survivingShell = E.survivingShell := by
  simp [K4ExcisedComplex.survivingShell, excisedComplexWithPad_excisedLeafSites]

/-! ### 1B. Unconditional `ExcisedCoreBlockCover D E` for ALL `a ∈ {0, 1}` -/

theorem attachedLeaf_parent_in_shell (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {x : Fin D.m} (hx : x ∈ attachedLeafSites D) :
    ∃ p : Fin D.m,
      p ∈ ShellSites D ∧ p ≠ x ∧ neighbors D.center x ∩ D.interiorSites = {p} := by
  have hxCardLe : (neighbors D.center x ∩ D.interiorSites).card ≤ 1 :=
    (Finset.mem_filter.mp hx).2.1
  have hFromFace (p : Fin D.m) (k0 : Fin D.B) (f1 : D.Face)
      (hpInt : p ∈ D.interiorSites) (hpx : p ≠ x)
      (hpa : p ≠ D.boundary.owner k0) (hf1 : f1.val = {p, D.boundary.owner k0, x}) :
      p ∈ ShellSites D ∧ p ≠ x ∧ neighbors D.center x ∩ D.interiorSites = {p} := by
    have hpSh : p ∈ ShellSites D :=
      (mem_ShellSites_iff D p).mpr ⟨hpInt, D.boundary.owner k0, D.boundary.owner_boundary k0,
        adjacent_of_face D f1 hpa (by rw [hf1]; simp) (by rw [hf1]; simp)⟩
    have hxp : VoronoiAdjacent D.center x p :=
      adjacent_of_face D f1 hpx.symm (by rw [hf1]; simp) (by rw [hf1]; simp)
    have hmem : p ∈ neighbors D.center x ∩ D.interiorSites :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxp, hpInt⟩
    have heq : neighbors D.center x ∩ D.interiorSites = {p} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
        (by rw [Finset.card_singleton]; exact hxCardLe)).symm
    exact ⟨hpSh, hpx, heq⟩
  cases attachedLeaf_classify D hT x hx with
  | leaf4 lf hxEq _ =>
    exact ⟨lf.p, hFromFace lf.p lf.k0 lf.f1 lf.p_int (hxEq ▸ lf.p_ne_x)
      lf.sites_distinct.1 (hxEq ▸ lf.hf1_val)⟩
  | cm4LeftEar lf hxEq _ _ _ _ =>
    exact ⟨lf.p, hFromFace lf.p lf.k0 lf.f1 lf.p_int (hxEq ▸ lf.p_ne_x)
      lf.sites_distinct.1 (hxEq ▸ lf.hf1_val)⟩
  | cm4RightEar lf hxEq _ _ _ _ =>
    exact ⟨lf.p, hFromFace lf.p lf.k0 lf.f1 lf.p_int (hxEq ▸ lf.p_ne_x)
      lf.sites_distinct.1 (hxEq ▸ lf.hf1_val)⟩
  | cm4Deg5 lf hxEq _ _ =>
    exact ⟨lf.p, hFromFace lf.p lf.k0 lf.f1 lf.p_int (hxEq ▸ lf.p_ne_x)
      lf.sites_distinct.1 (hxEq ▸ lf.hf1_val)⟩

theorem interior_neighbor_avoid_of_a1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {x : Fin D.m} (ha1 : attachedLeafSites D = {x})
    (s u v : InteriorVertex D.center)
    (_hsx : s.val ≠ x) (hux : u.val ≠ x) (hvx : v.val ≠ x)
    (hsu : adj D.center s u) (hsv : adj D.center s v) :
    Combinatorics.RootBlock.Avoid (adj D.center) s u v := by
  by_cases hsSh : s.val ∉ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center
  · exact deep_bypass D.normalizedCover s hsSh u v
      (fun h => hsu.1 (congrArg Subtype.val h).symm)
      (fun h => hsv.1 (congrArg Subtype.val h).symm)
      (Relation.ReflTransGen.head (r := adj D.center) hsu.symm
        (Relation.ReflTransGen.single (r := adj D.center) hsv))
  · push Not at hsSh
    by_cases huv : u = v
    · subst huv
      exact Combinatorics.RootBlock.avoid_refl (adj D.center)
        (fun h => hsu.1 (congrArg Subtype.val h).symm)
    have hsInt : s.val ∈ D.interiorSites := (interiorSites_eq D).symm ▸ s.property
    have hsNotB : s.val ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp s.property
    let k := (neighbors D.center s.val).card
    have hk4 : 4 ≤ k := interior_degree_ge_four D hsInt
    obtain ⟨nbr, F, hcyc⟩ := exists_cycle D.normalizedCover hsNotB (k := k) rfl
    have hverts (i : Fin k) :
        (F i).val.val = {s.val, (nbr i).val, (nbr (finRotate k i)).val} := by
      rw [(hcyc i).2,
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
          D.normalizedCover hsNotB (nbr i)).complete_faces, (hcyc i).1]
    have hnbr_inj : Function.Injective nbr := by
      intro i j hij; apply F.injective; rw [(hcyc i).2, (hcyc j).2, hij]
    have hnbr_surj : Function.Surjective nbr := by
      have hcard : Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center s.val) = k := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_neighbors.symm)),
          Fintype.card_coe]
      exact ((Fintype.bijective_iff_injective_and_card nbr).mpr
        ⟨hnbr_inj, by rw [Fintype.card_fin, hcard]⟩).2
    obtain ⟨iu, hiu⟩ := hnbr_surj ⟨u.val, hsu⟩
    obtain ⟨iv, hiv⟩ := hnbr_surj ⟨v.val, hsv⟩
    have hiuv : iu ≠ iv := fun h => huv (Subtype.ext (by
      rw [← congrArg Subtype.val hiu, ← congrArg Subtype.val hiv, h]))
    have hnbr_adj (i : Fin k) : VoronoiAdjacent D.center (nbr i).val (nbr (finRotate k i)).val := by
      have hne : (nbr i).val ≠ (nbr (finRotate k i)).val := fun h => by
        have hv := congrArg Fin.val (hnbr_inj (Subtype.ext h))
        rw [finRotate_val] at hv
        have hi := i.isLt
        by_cases hlt : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
      exact adjacent_of_face D (F i).val hne
        (by change _ ∈ (F i).val.val; rw [hverts i]; simp)
        (by change _ ∈ (F i).val.val; rw [hverts i]; simp)
    let toInt (z : Fin D.m) (hz : z ∈ D.interiorSites) : InteriorVertex D.center :=
      ⟨z, by rwa [← interiorSites_eq D]⟩
    have harc_avoid (i0 : Fin k) (len : ℕ)
        (hall : ∀ t ≤ len, (nbr ((finRotate k)^[t] i0)).val ∈ D.interiorSites) :
        ∀ t (ht : t ≤ len),
          Combinatorics.RootBlock.Avoid (adj D.center) s
            (toInt (nbr i0).val (hall 0 (Nat.zero_le len)))
            (toInt (nbr ((finRotate k)^[t] i0)).val (hall t ht)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact Combinatorics.RootBlock.avoid_refl (adj D.center)
          (fun h => (nbr i0).property.1 (congrArg Subtype.val h).symm)
      | succ m ih =>
        intro hm
        have hm' : m ≤ len := by omega
        have hstep_adj : adj D.center
            (toInt (nbr ((finRotate k)^[m] i0)).val (hall m hm'))
            (toInt (nbr ((finRotate k)^[m + 1] i0)).val (hall (m + 1) hm)) := by
          change VoronoiAdjacent D.center (nbr ((finRotate k)^[m] i0)).val
            (nbr ((finRotate k)^[m + 1] i0)).val
          rw [Function.iterate_succ_apply']; exact hnbr_adj _
        have hne_s : toInt (nbr ((finRotate k)^[m + 1] i0)).val (hall (m + 1) hm) ≠ s :=
          fun h => (nbr _).property.1 (congrArg Subtype.val h).symm
        exact (ih hm').tail (adj D.center) hne_s hstep_adj
    let d1 := (iv.val + k - iu.val) % k
    let d2 := (iu.val + k - iv.val) % k
    have hiter_val (i0 : Fin k) (m : ℕ) : ((finRotate k)^[m] i0).val = (i0.val + m) % k := by
      induction m with
      | zero => simp [Nat.mod_eq_of_lt i0.isLt]
      | succ m ih => rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]
    have hd1_pos : 1 ≤ d1 := by
      by_contra h0; push Not at h0
      have h0' : d1 = 0 := by omega
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      have : iv.val = iu.val := by
        dsimp [d1] at h0'
        by_cases hle : iu.val ≤ iv.val
        · rw [show iv.val + k - iu.val = (iv.val - iu.val) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
      exact hiuv (Fin.ext this.symm)
    have hd2_pos : 1 ≤ d2 := by
      by_contra h0; push Not at h0
      have h0' : d2 = 0 := by omega
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      have : iu.val = iv.val := by
        dsimp [d2] at h0'
        by_cases hle : iv.val ≤ iu.val
        · rw [show iu.val + k - iv.val = (iu.val - iv.val) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
      exact hiuv (Fin.ext this)
    have hd12 : d1 + d2 = k := by
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      dsimp [d1, d2]
      by_cases hle : iu.val ≤ iv.val
      · rw [show iv.val + k - iu.val = (iv.val - iu.val) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show iu.val + k - iv.val = (iu.val - iv.val) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hreach1 : (finRotate k)^[d1] iu = iv := by
      apply Fin.ext; rw [hiter_val]
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      dsimp [d1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iu.val + (iv.val + k - iu.val) = iv.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hiv_lt]
    have hreach2 : (finRotate k)^[d2] iv = iu := by
      apply Fin.ext; rw [hiter_val]
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      dsimp [d2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iv.val + (iu.val + k - iv.val) = iu.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hiu_lt]
    by_cases hall1 : ∀ t ≤ d1, (nbr ((finRotate k)^[t] iu)).val ∈ D.interiorSites
    · have hA := harc_avoid iu d1 hall1 d1 le_rfl
      have h1 : toInt (nbr iu).val (hall1 0 (Nat.zero_le d1)) = u :=
        Subtype.ext (show (nbr iu).val = u.val from congrArg Subtype.val hiu)
      have h2 : toInt (nbr ((finRotate k)^[d1] iu)).val (hall1 d1 le_rfl) = v :=
        Subtype.ext (by change (nbr ((finRotate k)^[d1] iu)).val = v.val; rw [hreach1]; exact congrArg Subtype.val hiv)
      rwa [h1, h2] at hA
    · by_cases hall2 : ∀ t ≤ d2, (nbr ((finRotate k)^[t] iv)).val ∈ D.interiorSites
      · have hA := harc_avoid iv d2 hall2 d2 le_rfl
        have h1 : toInt (nbr iv).val (hall2 0 (Nat.zero_le d2)) = v :=
          Subtype.ext (show (nbr iv).val = v.val from congrArg Subtype.val hiv)
        have h2 : toInt (nbr ((finRotate k)^[d2] iv)).val (hall2 d2 le_rfl) = u :=
          Subtype.ext (by change (nbr ((finRotate k)^[d2] iv)).val = u.val; rw [hreach2]; exact congrArg Subtype.val hiu)
        rw [h1, h2] at hA
        exact hA.symm (adj D.center) (adj_symm D.center)
      · exfalso
        push Not at hall1 hall2
        obtain ⟨t1, ht1_le, ht1_notI⟩ := hall1
        obtain ⟨t2, ht2_le, ht2_notI⟩ := hall2
        have ht1_pos : 1 ≤ t1 := by
          by_contra h0; push Not at h0
          rw [show t1 = 0 by omega] at ht1_notI; simp at ht1_notI
          exact ht1_notI (by rw [congrArg Subtype.val hiu]; exact (interiorSites_eq D).symm ▸ u.property)
        have ht1_lt : t1 < d1 := by
          by_contra hge; push Not at hge
          rw [show t1 = d1 by omega, hreach1] at ht1_notI
          exact ht1_notI (by rw [congrArg Subtype.val hiv]; exact (interiorSites_eq D).symm ▸ v.property)
        have ht2_pos : 1 ≤ t2 := by
          by_contra h0; push Not at h0
          rw [show t2 = 0 by omega] at ht2_notI; simp at ht2_notI
          exact ht2_notI (by rw [congrArg Subtype.val hiv]; exact (interiorSites_eq D).symm ▸ v.property)
        have ht2_lt : t2 < d2 := by
          by_contra hge; push Not at hge
          rw [show t2 = d2 by omega, hreach2] at ht2_notI
          exact ht2_notI (by rw [congrArg Subtype.val hiu]; exact (interiorSites_eq D).symm ▸ u.property)
        let ip := (finRotate k)^[t1] iu
        let iq := (finRotate k)^[t2] iv
        obtain ⟨j1, hj1⟩ := (mem_BoundarySites_iff D _).mp (not_not.mp ((mem_interiorSites_iff D _).not.mp ht1_notI))
        obtain ⟨j2, hj2⟩ := (mem_BoundarySites_iff D _).mp (not_not.mp ((mem_interiorSites_iff D _).not.mp ht2_notI))
        have hipq : ip ≠ iq := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp only [ip, iq] at hv
          rw [hiter_val, hiter_val, ← hreach1, hiter_val, Nat.mod_add_mod, Nat.add_assoc] at hv
          have h2 : t1 % k = (d1 + t2) % k := by
            have := congrArg (fun z => (z + (k - iu.val % k)) % k) hv
            have hiu_lt := iu.isLt
            simp only [Nat.mod_eq_of_lt hiu_lt] at this
            rw [Nat.mod_add_mod, Nat.mod_add_mod,
              show iu.val + t1 + (k - iu.val) = t1 + k by omega,
              show iu.val + (d1 + t2) + (k - iu.val) = (d1 + t2) + k by omega,
              Nat.add_mod_right, Nat.add_mod_right] at this
            exact this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        have hj12 : j1 ≠ j2 := fun h => hipq (hnbr_inj (Subtype.ext (by rw [← hj1, ← hj2, h])))
        have hadj_j1 : VoronoiAdjacent D.center (D.boundary.owner j1) s.val := by
          rw [hj1]; exact (nbr ip).property.symm
        have hadj_j2 : VoronoiAdjacent D.center s.val (D.boundary.owner j2) := by
          rw [hj2]; exact (nbr iq).property
        let r := (j2.val + D.B - j1.val) % D.B
        have hr_lt : r < D.B := Nat.mod_lt _ D.boundary.count_pos
        have hstep_r : ownerStep D r j1 = j2 := by
          apply Fin.ext; rw [ownerStep_val]
          have h1 := j1.isLt; have h2 := j2.isLt
          dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j1.val + (j2.val + D.B - j1.val) = j2.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        have hr_pos : 1 ≤ r := by
          by_contra h0; push Not at h0
          rw [show r = 0 by omega] at hstep_r; exact hj12 hstep_r
        have hadj_j2r : VoronoiAdjacent D.center s.val (D.boundary.owner (ownerStep D r j1)) := by
          rwa [hstep_r]
        have hsp := bridge_short_span_le D hT j1 hr_lt hadj_j1 hadj_j2r
        -- Short-span bridge cap contains NO interior sites outside `{s.val, x}`.
        have hexBr : ∃ S_br : Finset D.Face,
            (∀ f ∈ S_br, f.val ⊆ {s.val, x} ∪ BoundarySites D) ∧
            (∀ e : Edge D.center, s.val ∈ e.val →
              edgeCoefficient (faceIndicator D S_br) e =
                if e = edgeOfAdjacent hadj_j1 ∨ e = edgeOfAdjacent hadj_j2 then 1 else 0) := by
          have hExtract (a0 : Fin D.B) (h0 : ℕ) (hh1 : 1 ≤ h0) (hh12 : h0 + 12 ≤ D.B)
              (hA1 : VoronoiAdjacent D.center (D.boundary.owner a0) s.val)
              (hA2 : VoronoiAdjacent D.center s.val (D.boundary.owner (ownerStep D h0 a0))) :
              ∃ S_br : Finset D.Face,
                (∀ f ∈ S_br, f.val ⊆ {s.val, x} ∪ BoundarySites D) ∧
                (∀ e : Edge D.center, s.val ∈ e.val →
                  edgeCoefficient (faceIndicator D S_br) e =
                    if e = edgeOfAdjacent hA1 ∨ e = edgeOfAdjacent hA2 then 1 else 0) := by
            obtain ⟨S_br, hSub, _, _, _, _, _, hLeaf, hCoeff⟩ :=
              bridge_inside_is_attachedLeaf D hT a0 hh1 hh12 hsInt hA1 hA2
            refine ⟨S_br, fun f hf w hw => ?_, fun e hse => ?_⟩
            · rcases Finset.mem_union.mp (hSub f hf hw) with hwR | hwI
              · rcases Finset.mem_insert.mp hwR with rfl | hwB
                · exact Finset.mem_union_left _ (by simp)
                · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwB
                  exact Finset.mem_union_right _ (D.boundary.owner_boundary _)
              · have hwx : w = x := Finset.mem_singleton.mp (ha1 ▸ (hLeaf w hwI).1)
                exact Finset.mem_union_left _ (by simp [hwx])
            · rw [hCoeff e]
              have hnotBnd : ¬ ∃ t : Fin h0,
                  e = edgeOfAdjacent (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.boundary_next_adjacent D (ownerStep D t.val a0)) := by
                rintro ⟨t, rfl⟩
                simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hse
                rcases hse with h1 | h1 <;>
                  exact (mem_interiorSites_iff D s.val).mp hsInt (h1 ▸ D.boundary.owner_boundary _)
              rcases (by tauto : (e = edgeOfAdjacent hA1 ∨ e = edgeOfAdjacent hA2) ∨
                  ¬(e = edgeOfAdjacent hA1 ∨ e = edgeOfAdjacent hA2)) with h12 | h12
              · rcases h12 with h1 | h2
                · rw [ite_eq_left (Or.inl h1), ite_eq_left (Or.inl h1)]
                · rw [ite_eq_left (Or.inr (Or.inl h2)), ite_eq_left (Or.inr h2)]
              · push Not at h12
                rw [ite_eq_right (by rintro (h | h | h); exact h12.1 h; exact h12.2 h; exact hnotBnd h),
                    ite_eq_right (by rintro (h | h); exact h12.1 h; exact h12.2 h)]
          by_cases hle : r ≤ D.B - r
          · obtain ⟨S_br, hSub, hC⟩ := hExtract j1 r hr_pos (by omega) hadj_j1 hadj_j2r
            have he2 : edgeOfAdjacent hadj_j2r = edgeOfAdjacent hadj_j2 :=
              Subtype.ext (by simp [edgeOfAdjacent, hstep_r])
            exact ⟨S_br, hSub, fun e hse => by simpa [he2] using hC e hse⟩
          · let r' := D.B - r
            have hstep_r' : ownerStep D r' j2 = j1 := by
              rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
              apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
            have hadj1' : VoronoiAdjacent D.center (D.boundary.owner j2) s.val := hadj_j2.symm
            have hadj2' : VoronoiAdjacent D.center s.val (D.boundary.owner (ownerStep D r' j2)) := by
              rw [hstep_r']; exact hadj_j1.symm
            obtain ⟨S_br, hSub, hC⟩ := hExtract j2 r' (by omega) (by omega) hadj1' hadj2'
            have he1 : edgeOfAdjacent hadj1' = edgeOfAdjacent hadj_j2 :=
              Subtype.ext (by simp [edgeOfAdjacent, Finset.pair_comm])
            have he2 : edgeOfAdjacent hadj2' = edgeOfAdjacent hadj_j1 :=
              Subtype.ext (by simp [edgeOfAdjacent, hstep_r', Finset.pair_comm])
            exact ⟨S_br, hSub, fun e hse => by simpa [he1, he2, or_comm] using hC e hse⟩
        obtain ⟨S_br, hSubBr, hCoeffBr⟩ := hexBr
        -- Neither `F iu` (contains `u ≠ s, x`) nor `F iv` (contains `v ≠ s, x`) can lie in `S_br`.
        have huNotIn : (F iu).val ∉ S_br := fun hf => by
          have hm : u.val ∈ (F iu).val.val := by
            rw [hverts iu, congrArg Subtype.val hiu]; simp
          rcases Finset.mem_union.mp (hSubBr _ hf hm) with h1 | hB
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with hus | hux'
            · exact hsu.1 hus.symm
            · exact hux hux'
          · exact (mem_interiorSites_iff D u.val).mp ((interiorSites_eq D).symm ▸ u.property) hB
        have hvNotIn : (F iv).val ∉ S_br := fun hf => by
          have hm : v.val ∈ (F iv).val.val := by
            rw [hverts iv, congrArg Subtype.val hiv]; simp
          rcases Finset.mem_union.mp (hSubBr _ hf hm) with h1 | hB
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with hvs | hvx'
            · exact hsv.1 hvs.symm
            · exact hvx hvx'
          · exact (mem_interiorSites_iff D v.val).mp ((interiorSites_eq D).symm ▸ v.property) hB
        -- Yet walking `F iu → F iv` toggles `faceIndicator D S_br` exactly ONCE (at `ip`), contradiction.
        have hstep_toggle (i : Fin k) :
            faceIndicator D S_br (F i).val + faceIndicator D S_br (F (finRotate k i)).val =
              if finRotate k i = ip ∨ finRotate k i = iq then 1 else 0 := by
          let j := finRotate k i
          let e := edgeOfAdjacent (nbr j).property
          have hse : s.val ∈ e.val := by simp [e, edgeOfAdjacent]
          have htouch_i : touch (F i).val e := by
            change ({s.val, (nbr j).val} : Finset _) ⊆ (F i).val.val
            rw [hverts i]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> tauto
          have htouch_j : touch (F j).val e := by
            change ({s.val, (nbr j).val} : Finset _) ⊆ (F j).val.val
            rw [hverts j]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> tauto
          have hFne : (F i).val ≠ (F j).val := fun hEq => by
            have hv := congrArg Fin.val (F.injective (Subtype.ext hEq))
            dsimp [j] at hv; rw [finRotate_val] at hv
            have hi := i.isLt
            by_cases hlt : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
          have hfilt_eq : Finset.univ.filter (fun f : D.Face => touch f e) = {(F i).val, (F j).val} := by
            have hsub : ({(F i).val, (F j).val} : Finset D.Face) ⊆
                Finset.univ.filter (fun f : D.Face => touch f e) := by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch_i⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch_j⟩
            have hle2 : (Finset.univ.filter (fun f : D.Face => touch f e)).card ≤ 2 := by
              convert touching_faces_card_le_two D.normalizedCover e
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hFne]; omega)).symm
          have hsum_e : edgeCoefficient (faceIndicator D S_br) e =
              faceIndicator D S_br (F i).val + faceIndicator D S_br (F j).val := by
            rw [edgeCoefficient_eq_filter, hfilt_eq, Finset.sum_pair hFne]
          rw [← hsum_e, hCoeffBr e hse]
          have hiff : (e = edgeOfAdjacent hadj_j1 ∨ e = edgeOfAdjacent hadj_j2) ↔ (j = ip ∨ j = iq) := by
            constructor
            · rintro (h1 | h2)
              · left; apply hnbr_inj; apply Subtype.ext
                have hval := congrArg Subtype.val h1
                change ({s.val, (nbr j).val} : Finset _) = {D.boundary.owner j1, s.val} at hval
                have hm : (nbr j).val ∈ ({D.boundary.owner j1, s.val} : Finset _) := by rw [← hval]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                exact (hm.resolve_right (nbr j).property.1.symm).trans hj1
              · right; apply hnbr_inj; apply Subtype.ext
                have hval := congrArg Subtype.val h2
                change ({s.val, (nbr j).val} : Finset _) = {s.val, D.boundary.owner j2} at hval
                have hm : (nbr j).val ∈ ({s.val, D.boundary.owner j2} : Finset _) := by rw [← hval]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                exact (hm.resolve_left (nbr j).property.1.symm).trans hj2
            · rintro (hjEq | hjEq)
              · left; apply Subtype.ext; change ({s.val, (nbr j).val} : Finset _) = _
                rw [hjEq, ← hj1, Finset.pair_comm]; rfl
              · right; apply Subtype.ext; change ({s.val, (nbr j).val} : Finset _) = _
                rw [hjEq, ← hj2]; rfl
          by_cases hcond : j = ip ∨ j = iq
          · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
          · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
        have hp_val : ip.val = (iu.val + t1) % k := hiter_val iu t1
        have hq_val : iq.val = (iu.val + (d1 + t2)) % k := by
          dsimp only [iq]; rw [hiter_val, ← hreach1, hiter_val, Nat.mod_add_mod, Nat.add_assoc]
        have hwalk : ∀ m ≤ d1,
            faceIndicator D S_br (F ((finRotate k)^[m] iu)).val =
              faceIndicator D S_br (F iu).val + (if t1 ≤ m then 1 else 0) := by
          intro m
          induction m with
          | zero => intro _; simp [show ¬ t1 ≤ 0 by omega]
          | succ m ih =>
            intro hm
            have hprev := ih (by omega)
            have hstep := hstep_toggle ((finRotate k)^[m] iu)
            rw [← Function.iterate_succ_apply' (finRotate k) m iu] at hstep
            have hnot_iq : (finRotate k)^[m + 1] iu ≠ iq := by
              intro hEq
              have hv := congrArg Fin.val hEq
              rw [hiter_val iu (m + 1), hq_val] at hv
              have h2 : (m + 1) % k = (d1 + t2) % k := by
                have := congrArg (fun z => (z + (k - iu.val % k)) % k) hv
                have hiu_lt := iu.isLt
                simp only [Nat.mod_eq_of_lt hiu_lt] at this
                rw [Nat.mod_add_mod, Nat.mod_add_mod,
                  show iu.val + (m + 1) + (k - iu.val) = (m + 1) + k by omega,
                  show iu.val + (d1 + t2) + (k - iu.val) = (d1 + t2) + k by omega,
                  Nat.add_mod_right, Nat.add_mod_right] at this
                exact this
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
            have his_ip : (finRotate k)^[m + 1] iu = ip ↔ m + 1 = t1 := by
              constructor
              · intro hEq
                have hv := congrArg Fin.val hEq
                rw [hiter_val iu (m + 1), hp_val] at hv
                have h2 : (m + 1) % k = t1 % k := by
                  have := congrArg (fun z => (z + (k - iu.val % k)) % k) hv
                  have hiu_lt := iu.isLt
                  simp only [Nat.mod_eq_of_lt hiu_lt] at this
                  rw [Nat.mod_add_mod, Nat.mod_add_mod,
                    show iu.val + (m + 1) + (k - iu.val) = (m + 1) + k by omega,
                    show iu.val + t1 + (k - iu.val) = t1 + k by omega,
                    Nat.add_mod_right, Nat.add_mod_right] at this
                  exact this
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; exact h2
              · intro hEq; dsimp only [ip]; rw [hEq]
            have hcond : ((finRotate k)^[m + 1] iu = ip ∨ (finRotate k)^[m + 1] iu = iq) ↔
                m + 1 = t1 :=
              ⟨fun h => h.elim his_ip.mp (fun h2 => (hnot_iq h2).elim), fun h => Or.inl (his_ip.mpr h)⟩
            have hsol : faceIndicator D S_br (F ((finRotate k)^[m + 1] iu)).val =
                faceIndicator D S_br (F ((finRotate k)^[m] iu)).val +
                  (if m + 1 = t1 then 1 else 0) := by
              have h1 : (if (finRotate k)^[m + 1] iu = ip ∨ (finRotate k)^[m + 1] iu = iq
                  then (1 : ZMod 2) else 0) = if m + 1 = t1 then 1 else 0 := by
                by_cases hc : m + 1 = t1
                · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
                · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
              rw [h1] at hstep
              have := congrArg (faceIndicator D S_br (F ((finRotate k)^[m] iu)).val + ·) hstep
              rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
              exact this
            rw [hsol, hprev]
            by_cases hlt : m + 1 < t1
            · simp [show ¬ t1 ≤ m by omega, show ¬ m + 1 = t1 by omega, show ¬ t1 ≤ m + 1 by omega]
            · by_cases heq : m + 1 = t1
              · simp [heq, show ¬ t1 ≤ m by omega]
              · simp [show t1 ≤ m by omega, heq, show t1 ≤ m + 1 by omega]
        have hEnd := hwalk d1 le_rfl
        rw [hreach1, show (if t1 ≤ d1 then (1 : ZMod 2) else 0) = 1 by simp [ht1_lt.le]] at hEnd
        have h0u : faceIndicator D S_br (F iu).val = 0 := by simp [faceIndicator, huNotIn]
        have h0v : faceIndicator D S_br (F iv).val = 0 := by simp [faceIndicator, hvNotIn]
        rw [h0u, h0v, zero_add] at hEnd
        exact zero_ne_one hEnd

/-- **Unconditional `ExcisedCoreBlockCover D E` Constructor (`a ∈ {0, 1}`)**:
for ANY `ResidualTarget D` with `attachedLeafCount D ≤ 1` and ANY `E` whose
excised leaf sites match `attachedLeafSites D`, builds `ExcisedCoreBlockCover D E`
directly (via `coreBlockCover_of_cover` when `a = 0`, and via
`bridge_inside_is_attachedLeaf` + `interior_graph_connected` when `a = 1`). -/
def excisedCoreBlockCover_of_excised (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (haLe : attachedLeafCount D ≤ 1)
    (hLeafEq : E.excisedLeafSites = attachedLeafSites D) :
    ExcisedCoreBlockCover D E := by
  by_cases ha0 : attachedLeafCount D = 0
  · have hEmp : E.excisedLeafSites = ∅ := hLeafEq.trans (Finset.card_eq_zero.mp ha0)
    exact ExcisedCoreBlockCover.ofCoreBlockCover (coreBlockCover_of_cover D hT ha0) hEmp
  · have ha1_card : (attachedLeafSites D).card = 1 := by
      unfold attachedLeafCount at haLe ha0; omega
    let x := (Finset.card_eq_one.mp ha1_card).choose
    have hxEq : attachedLeafSites D = {x} := (Finset.card_eq_one.mp ha1_card).choose_spec
    have hxMem : x ∈ attachedLeafSites D := hxEq ▸ Finset.mem_singleton_self x
    let p : Fin D.m := (attachedLeaf_parent_in_shell D hT hxMem).choose
    have hpSpec := (attachedLeaf_parent_in_shell D hT hxMem).choose_spec
    have hpSh : p ∈ ShellSites D := hpSpec.1
    have hpx : p ≠ x := hpSpec.2.1
    have hNbrX : neighbors D.center x ∩ D.interiorSites = {p} := hpSpec.2.2
    have hpInt : p ∈ D.interiorSites := ShellSites_subset_interior D hpSh
    let pV : InteriorVertex D.center := ⟨p, (interiorSites_eq D) ▸ hpInt⟩
    have hxInt : x ∈ D.interiorSites :=
      ShellSites_subset_interior D (Finset.mem_filter.mp hxMem).1
    let xV : InteriorVertex D.center := ⟨x, (interiorSites_eq D) ▸ hxInt⟩
    let r0 : Fin D.m := (exists_origin_deep_site D hT).choose
    have hr0 : r0 ∈ DeepSites D := (exists_origin_deep_site D hT).choose_spec.1
    let root : InteriorVertex D.center := ⟨r0, (interiorSites_eq D) ▸ DeepSites_subset_interior D hr0⟩
    have hr0_ne_p : r0 ≠ p := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) hpSh (h ▸ hr0)
    have hr0_ne_x : r0 ≠ x := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hxMem).1 (h ▸ hr0)
    -- Clean strong-induction proof of `Avoid xV a b` on all `a, b ≠ x`:
    have hAvoidX' : ∀ a b : InteriorVertex D.center, a.val ≠ x → b.val ≠ x →
        Combinatorics.RootBlock.Avoid (adj D.center) xV a b := by
      -- Every edge `(w, z)` in `G[D.interiorSites]` gives `Avoid xV (if w = x then pV else w) (if z = x then pV else z)`.
      let proj : InteriorVertex D.center → InteriorVertex D.center :=
        fun w => if w.val = x then pV else w
      have hproj_ne : ∀ w, proj w ≠ xV := fun w => by
        dsimp only [proj]; split_ifs with h
        · exact fun he => hpx (congrArg Subtype.val he)
        · exact fun he => h (congrArg Subtype.val he)
      have hproj_step : ∀ w z, adj D.center w z →
          Combinatorics.RootBlock.Avoid (adj D.center) xV (proj w) (proj z) := by
        intro w z hwz
        by_cases hwx : w.val = x
        · have hzP : z = pV := by
            apply Subtype.ext
            have hm : z.val ∈ neighbors D.center x ∩ D.interiorSites :=
              Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hwx ▸ hwz), (interiorSites_eq D).symm ▸ z.property⟩
            exact Finset.mem_singleton.mp (hNbrX ▸ hm)
          have hzx : z.val ≠ x := by rw [hzP]; exact hpx
          simp only [proj, hwx, ↓reduceIte, hzP, show pV.val = p from rfl, hpx]
          exact ⟨fun h : pV = xV => hpx (congrArg Subtype.val h),
            fun h : pV = xV => hpx (congrArg Subtype.val h), .refl⟩
        · by_cases hzx : z.val = x
          · have hwP : w = pV := by
              apply Subtype.ext
              have hm : w.val ∈ neighbors D.center x ∩ D.interiorSites :=
                Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hzx ▸ hwz.symm), (interiorSites_eq D).symm ▸ w.property⟩
              exact Finset.mem_singleton.mp (hNbrX ▸ hm)
            simp only [proj, hzx, ↓reduceIte, hwP, show pV.val = p from rfl, hpx]
            exact ⟨fun h : pV = xV => hpx (congrArg Subtype.val h),
              fun h : pV = xV => hpx (congrArg Subtype.val h), .refl⟩
          · simp only [proj, hwx, hzx, ↓reduceIte]
            exact (Combinatorics.RootBlock.avoid_refl (adj D.center)
              (fun h => hwx (congrArg Subtype.val h))).tail (adj D.center)
              (fun h => hzx (congrArg Subtype.val h)) hwz
      intro a b hax hbx
      have hLift : ∀ u v : InteriorVertex D.center, Relation.ReflTransGen (adj D.center) u v →
          Combinatorics.RootBlock.Avoid (adj D.center) xV (proj u) (proj v) := by
        intro u v hp
        induction hp with
        | refl => exact Combinatorics.RootBlock.avoid_refl (adj D.center) (hproj_ne u)
        | @tail w z _ hwz ih => exact ih.trans (adj D.center) (hproj_step w z hwz)
      simpa only [proj, hax, hbx, ↓reduceIte] using hLift a b (interior_graph_connected D hT a b)
    -- Now prove `originalBlock root = excisedInteriorSites E = D.interiorSites \ {x}`.
    refine ⟨root, hr0, ?_⟩
    rw [excisedInteriorSites_eq_sdiff, hLeafEq, hxEq]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hv
      refine ⟨(interiorSites_eq D).symm ▸ originalBlock_subset root hv, ?_⟩
      intro hvx; subst hvx
      have hmem := (Finset.mem_filter.mp ((mem_originalBlock root xV).mp hv)).2
      have havoid : Combinatorics.RootBlock.Avoid (adj D.center) pV root xV :=
        hmem.2 pV (fun h => hr0_ne_p (congrArg Subtype.val h).symm)
          (fun h => hpx (congrArg Subtype.val h))
      -- Every path from `root ≠ xV` to `xV` enters `xV` via `pV`, contradicting `Avoid pV`.
      rcases Relation.ReflTransGen.cases_tail havoid.2.2 with hEq | ⟨y, _, hedge⟩
      · exact absurd (congrArg Subtype.val hEq) hr0_ne_x.symm
      · have hyP : y = pV := by
          apply Subtype.ext
          have hm : y.val ∈ neighbors D.center x ∩ D.interiorSites :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr hedge.2.2.symm, (interiorSites_eq D).symm ▸ y.property⟩
          exact Finset.mem_singleton.mp (hNbrX ▸ hm)
        exact hedge.1 hyP
    · rintro ⟨hvInt, hvx⟩
      let vV : InteriorVertex D.center := ⟨v, (interiorSites_eq D) ▸ hvInt⟩
      refine (mem_originalBlock root vV).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        interior_graph_connected D hT root vV, fun s hsR hsV => ?_⟩)
      by_cases hsx : s.val = x
      · have hsEq : s = xV := Subtype.ext hsx
        rw [hsEq]; exact hAvoidX' root vV hr0_ne_x hvx
      · -- Walk along `hAvoidX' root vV`; whenever a step visits `s`, bypass `s` via `interior_neighbor_avoid_of_a1`.
        have hpX := hAvoidX' root vV hr0_ne_x hvx
        suffices ∀ w : InteriorVertex D.center,
            Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj D.center) xV) root w →
            (w = s ∨ Combinatorics.RootBlock.Avoid (adj D.center) s root w) ∧
            (∀ z : InteriorVertex D.center, z.val ≠ x → z ≠ s → adj D.center w z →
              Combinatorics.RootBlock.Avoid (adj D.center) s root z) from
          (this vV hpX.2.2).1.resolve_left hsV.symm
        intro w hw
        induction hw with
        | refl =>
          have hrNeS : root ≠ s := hsR.symm
          refine ⟨Or.inr (Combinatorics.RootBlock.avoid_refl (adj D.center) hrNeS), fun z _ hzs hrz => ?_⟩
          exact (Combinatorics.RootBlock.avoid_refl (adj D.center) hrNeS).tail (adj D.center) hzs hrz
        | @tail y z h_ry h_yz ih =>
          have hyx : y.val ≠ x := by
            rcases Relation.ReflTransGen.cases_tail h_ry with hEq | ⟨_, _, he⟩
            · exact hEq ▸ hr0_ne_x
            · exact fun h => he.2.1 (Subtype.ext h)
          have hzx' : z.val ≠ x := fun h => h_yz.2.1 (Subtype.ext h)
          by_cases hzs : z = s
          · refine ⟨Or.inl hzs, fun w' hw'x hw's hzw' => ?_⟩
            subst hzs
            have hys : y ≠ z := fun h => h_yz.2.2.1 (congrArg Subtype.val h)
            have hRy : Combinatorics.RootBlock.Avoid (adj D.center) z root y :=
              ih.1.resolve_left hys
            have hBy : Combinatorics.RootBlock.Avoid (adj D.center) z y w' :=
              interior_neighbor_avoid_of_a1 D hT hxEq z y w' hsx hyx hw'x h_yz.2.2.symm hzw'
            exact hRy.trans (adj D.center) hBy
          · have hRz : Combinatorics.RootBlock.Avoid (adj D.center) s root z :=
              ih.2 z hzx' hzs h_yz.2.2
            exact ⟨Or.inr hRz, fun w' _ hw's hzw' => hRz.tail (adj D.center) hw's hzw'⟩

/-! ### 1C. Unconditional `Leaf4Cm4WellFormed` & `no_surviving_ooo_of_excised` -/

/-- **Unconditional `Leaf4Cm4WellFormed` Constructor** directly from
`OuterShellDecomposition.PhysicalLeaf3Step`. -/
theorem leaf4Cm4WellFormed_of_physicalLeaf3Step (D : RadialStrictVoronoiCover 30 radius)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (i : Fin B0)
    (lf : PhysicalLeaf3Step D) (pp : PadParams)
    (hBlk : E.blocks i = lf.toBlock pp)
    (hLeafEq : E.excisedLeafSites = {lf.x}) :
    Leaf4Cm4WellFormed E i := by
  unfold Leaf4Cm4WellFormed
  rw [hBlk]
  dsimp only [PhysicalLeaf3Step.toBlock]
  obtain ⟨hpa, hpb, hpc, hpq, hxa, hxb, hxc, hxq, hab, hac, haq, hbc, hbq, hcq⟩ := lf.sites_distinct
  have hpSh : lf.p ∈ ShellSites D :=
    (mem_ShellSites_iff D lf.p).mpr ⟨lf.p_int, D.boundary.owner lf.k0,
      D.boundary.owner_boundary lf.k0,
      adjacent_of_face D lf.f1 hpa (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
  have hpSurv : lf.p ∈ E.survivingShell :=
    Finset.mem_sdiff.mpr ⟨hpSh, by rw [hLeafEq, Finset.mem_singleton]; exact lf.p_ne_x⟩
  have hnb (v : Fin D.m) (hv : v ∈ D.interiorSites) (k : Fin D.B) : v ≠ D.boundary.owner k :=
    fun h => (mem_interiorSites_iff D v).mp hv (h ▸ D.boundary.owner_boundary k)
  have hxPure : lf.x ∈ pureShellSites D := by
    refine Finset.mem_filter.mpr ⟨lf.x_shell, fun z hzD hxz => ?_⟩
    obtain ⟨f, hxf, hzf⟩ :=
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
        D.normalizedCover D.rho_half (edgeOfAdjacent hxz)
    have hmem : f ∈ lf.faces := lf.hIncX (Finset.mem_filter.mpr ⟨Finset.mem_univ f,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f
        (edgeOfAdjacent hxz)).mpr ⟨hxf, hzf⟩ (by simp [edgeOfAdjacent])⟩)
    have hzIn : z ∈ f.val :=
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f
        (edgeOfAdjacent hxz)).mpr ⟨hxf, hzf⟩ (by simp [edgeOfAdjacent])
    have hzSub := lf.hSub f hmem hzIn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzSub
    rcases hzSub with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hpSh hzD
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
  refine ⟨lf.hCard, hxPure, hpSurv, rfl, rfl, lf.hIncX, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf v hv
    obtain ⟨hvf, hvB⟩ := Finset.mem_inter.mp hv
    have hvSub := lf.hSub f hf hvf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvSub ⊢
    rcases hvSub with rfl | rfl | h | h | h | h
    · exact ((mem_interiorSites_iff D lf.p).mp lf.p_int hvB).elim
    · exact ((mem_interiorSites_iff D lf.x).mp (ShellSites_subset_interior D lf.x_shell) hvB).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro f hf v hv
    obtain ⟨hvf, hvS⟩ := Finset.mem_inter.mp hv
    obtain ⟨hvSh, hvNL⟩ := Finset.mem_sdiff.mp hvS
    have hvSub := lf.hSub f hf hvf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvSub ⊢
    rcases hvSub with rfl | rfl | h | h | h | h
    · rfl
    · exact (hvNL (by rw [hLeafEq]; exact Finset.mem_singleton_self _)).elim
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hvSh).elim
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hvSh).elim
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hvSh).elim
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hvSh).elim
  · intro f hf
    rw [Finset.disjoint_left]; intro z hzf hzD
    have hzSub := lf.hSub f hf hzf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzSub
    rcases hzSub with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hpSh hzD
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
  · intro s hsSurv
    have hNotAdj (oIdx : Fin D.B)
        (hIncO : incidentFaces D (D.boundary.owner oIdx) ⊆ lf.faces)
        (hNe0 : D.boundary.owner oIdx ≠ D.boundary.owner lf.k0)
        (hNe3 : D.boundary.owner oIdx ≠ D.boundary.owner (ownerStep D 3 lf.k0))
        (hNeP : lf.p ≠ D.boundary.owner oIdx)
        (hNeX : lf.x ≠ D.boundary.owner oIdx) :
        ¬ VoronoiAdjacent D.center (D.boundary.owner oIdx) s := by
      intro hadj
      obtain ⟨f, hof, hsf⟩ :=
        DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
          D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
      have hoIn : D.boundary.owner oIdx ∈ f.val :=
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f
          (edgeOfAdjacent hadj)).mpr ⟨hof, hsf⟩ (by simp [edgeOfAdjacent])
      have hsIn : s ∈ f.val :=
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f
          (edgeOfAdjacent hadj)).mpr ⟨hof, hsf⟩ (by simp [edgeOfAdjacent])
      have hfIn : f ∈ lf.faces := hIncO (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hoIn⟩)
      have hsP : s = lf.p := by
        obtain ⟨hsSh, hsNL⟩ := Finset.mem_sdiff.mp hsSurv
        have hsub := lf.hSub f hfIn hsIn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with rfl | rfl | h | h | h | h
        · rfl
        · exact (hsNL (by rw [hLeafEq]; exact Finset.mem_singleton_self _)).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hsSh).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hsSh).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hsSh).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hsSh).elim
      have hf14 : f ∈ ({lf.f1, lf.f4} : Finset D.Face) := by
        rw [← lf.hIncP]; exact Finset.mem_filter.mpr ⟨hfIn, hsP ▸ hsIn⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf14
      rcases hf14 with rfl | rfl
      · rw [lf.hf1_val] at hoIn; simp [hNeP.symm, hNe0, hNeX.symm] at hoIn
      · rw [lf.hf4_val] at hoIn; simp [hNeP.symm, hNe3, hNeX.symm] at hoIn
    exact ⟨hNotAdj (ownerStep D 1 lf.k0) lf.hIncB hab.symm hbq hpb hxb,
           hNotAdj (ownerStep D 2 lf.k0) lf.hIncC hac.symm hcq hpc hxc⟩
  · refine ⟨lf.f1, lf.f4, lf.hf1_mem, lf.hf4_mem, lf.hf1_val, lf.hf4_val, lf.hf1_dir, lf.hf4_dir, ?_⟩
    intro f hf hpIn
    have hmem : f ∈ ({lf.f1, lf.f4} : Finset D.Face) := by
      rw [← lf.hIncP]; exact Finset.mem_filter.mpr ⟨hf, hpIn⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- **`OOO` Face Classification on Raw `D` (`ResidualTarget D`)**:
every face `f: D.Face` with `f.val ⊆ BoundarySites D` is an excised face of
`earQuadBlockOf D k hk` for some raw ear `k ∈ rawOOOEars D`.
(Uses built `OuterShellDecomposition.oo_chord_short_span_le` /
`oo_chord_insideSites_empty` and `Frontend.Realization.ooo_whitelist_on_cover`,
taking the `m = 29` emptiness, layout split, and canonical `OOOCapDecomposition`
explicitly.) -/
theorem ooo_face_mem_earQuadBlock (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    {f : D.Face} (hOOO : f.val ⊆ BoundarySites D) :
    ∃ k : Fin D.B, ∃ hk : isRawOOOEars D k,
      f ∈ (earQuadBlockOf D k hk).excisedFaces := by
  have hB_bounds : 15 ≤ D.B ∧ D.B ≤ 19 := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> omega
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> omega
  have h7 := seven_le_boundary D
  -- Extract the 3 distinct boundary indices `{a, b, c}` of `f`
  obtain ⟨u, v, w, huv, huw, hvw, hfVal⟩ := Finset.card_eq_three.mp f.card
  obtain ⟨ia, hia⟩ := (mem_BoundarySites_iff D u).mp (hOOO (by rw [hfVal]; simp))
  obtain ⟨ib, hib⟩ := (mem_BoundarySites_iff D v).mp (hOOO (by rw [hfVal]; simp))
  obtain ⟨ic, hic⟩ := (mem_BoundarySites_iff D w).mp (hOOO (by rw [hfVal]; simp))
  have hiab : ia ≠ ib := fun h => huv (by rw [← hia, ← hib, h])
  have hiac : ia ≠ ic := fun h => huw (by rw [← hia, ← hic, h])
  have hibc : ib ≠ ic := fun h => hvw (by rw [← hib, ← hic, h])
  have hAdj (x y : Fin D.B) (hxy : x ≠ y)
      (hx : D.boundary.owner x ∈ f.val) (hy : D.boundary.owner y ∈ f.val) :
      VoronoiAdjacent D.center (D.boundary.owner x) (D.boundary.owner y) :=
    adjacent_of_face D f (D.owner_injective.ne hxy) hx hy
  have hfia : D.boundary.owner ia ∈ f.val := by rw [hia, hfVal]; simp
  have hfib : D.boundary.owner ib ∈ f.val := by rw [hib, hfVal]; simp
  have hfic : D.boundary.owner ic ∈ f.val := by rw [hic, hfVal]; simp
  -- Sort `ib, ic` in cyclic distance from `ia`
  let db := (ib.val + D.B - ia.val) % D.B
  let dc := (ic.val + D.B - ia.val) % D.B
  have hstep_of (x y : Fin D.B) :
      ownerStep D ((y.val + D.B - x.val) % D.B) x = y := by
    apply Fin.ext; rw [ownerStep_val]
    have hx := x.isLt; have hy := y.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show x.val + (y.val + D.B - x.val) = y.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have hdb_pos : 1 ≤ db := by
    by_contra h0; push Not at h0
    have h := hstep_of ia ib; dsimp only [db] at h0; rw [show (ib.val + D.B - ia.val) % D.B = 0 by omega] at h
    exact hiab h
  have hdc_pos : 1 ≤ dc := by
    by_contra h0; push Not at h0
    have h := hstep_of ia ic; dsimp only [dc] at h0; rw [show (ic.val + D.B - ia.val) % D.B = 0 by omega] at h
    exact hiac h
  have hdb_lt : db < D.B := Nat.mod_lt _ D.boundary.count_pos
  have hdc_lt : dc < D.B := Nat.mod_lt _ D.boundary.count_pos
  have hdb_ne_dc : db ≠ dc := fun h => by
    have h1 := hstep_of ia ib; have h2 := hstep_of ia ic
    dsimp only [db, dc] at h; rw [h] at h1; exact hibc (h1.symm.trans h2)
  -- Produce cyclic triple `(x0, r1, r2)` with `1 ≤ r1`, `1 ≤ r2`, `r1 + r2 + 14 ≤ D.B`,
  -- `f.val = {O_{x0}, O_{x0+r1}, O_{x0+r1+r2}}`.
  have hShortTriple : ∃ (x0 : Fin D.B) (r1 r2 : ℕ),
      1 ≤ r1 ∧ 1 ≤ r2 ∧ r1 + r2 + 14 ≤ D.B ∧
      f.val = {D.boundary.owner x0, D.boundary.owner (ownerStep D r1 x0),
        D.boundary.owner (ownerStep D (r1 + r2) x0)} := by
    have hFromOrd (p0 p1 p2 : Fin D.B) (d1 d2 : ℕ)
        (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd12 : d1 + d2 < D.B)
        (hp1 : ownerStep D d1 p0 = p1) (hp2 : ownerStep D (d1 + d2) p0 = p2)
        (hfEq : f.val = {D.boundary.owner p0, D.boundary.owner p1, D.boundary.owner p2})
        (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2) :
        ∃ (x0 : Fin D.B) (r1 r2 : ℕ),
          1 ≤ r1 ∧ 1 ≤ r2 ∧ r1 + r2 + 14 ≤ D.B ∧
          f.val = {D.boundary.owner x0, D.boundary.owner (ownerStep D r1 x0),
            D.boundary.owner (ownerStep D (r1 + r2) x0)} := by
      let d3 := D.B - (d1 + d2)
      have hd3 : 1 ≤ d3 := by omega
      have hA01 : VoronoiAdjacent D.center (D.boundary.owner p0) (D.boundary.owner (ownerStep D d1 p0)) := by
        rw [hp1]; exact hAdj p0 p1 hp01 (by rw [hfEq]; simp) (by rw [hfEq]; simp)
      have hA12 : VoronoiAdjacent D.center (D.boundary.owner p1) (D.boundary.owner (ownerStep D d2 p1)) := by
        have hstep12 : ownerStep D d2 p1 = p2 := by rw [← hp1, ownerStep_add, hp2]
        rw [hstep12]
        exact hAdj p1 p2 hp12 (by rw [hfEq]; simp) (by rw [hfEq]; simp)
      have hstep20 : ownerStep D d3 p2 = p0 := by
        rw [← hp2, ownerStep_add, show d1 + d2 + d3 = D.B by omega]
        apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt p0.isLt]
      have hA20 : VoronoiAdjacent D.center (D.boundary.owner p2) (D.boundary.owner (ownerStep D d3 p2)) := by
        rw [hstep20]; exact hAdj p2 p0 hp02.symm (by rw [hfEq]; simp) (by rw [hfEq]; simp)
      have hs1 := oo_chord_short_span_le D hT p0 (by omega) (by omega) hA01
      have hs2 := oo_chord_short_span_le D hT p1 (by omega) (by omega) hA12
      have hs3 := oo_chord_short_span_le D hT p2 (by omega) (by omega) hA20
      have hrot (a b c : Fin D.m) : ({a, b, c} : Finset (Fin D.m)) = {b, c, a} := by
        rw [Finset.insert_comm a b, Finset.pair_comm a c]
      have hswap2 (a b c : Fin D.m) : ({a, b, c} : Finset (Fin D.m)) = {a, c, b} := by
        rw [Finset.pair_comm b c]
      by_cases h3 : d1 + d2 + 14 ≤ D.B
      · exact ⟨p0, d1, d2, hd1, hd2, h3, by rw [hp1, hp2]; exact hfEq⟩
      · by_cases h1 : d2 + d3 + 14 ≤ D.B
        · refine ⟨p1, d2, d3, hd2, hd3, h1, ?_⟩
          have h12 : ownerStep D d2 p1 = p2 := by rw [← hp1, ownerStep_add, hp2]
          have h13 : ownerStep D (d2 + d3) p1 = p0 := by
            rw [← ownerStep_add, h12, hstep20]
          rw [h12, h13, hfEq]; exact hrot _ _ _
        · have h2 : d3 + d1 + 14 ≤ D.B := by omega
          refine ⟨p2, d3, d1, hd3, hd1, h2, ?_⟩
          have h23 : ownerStep D (d3 + d1) p2 = p1 := by
            rw [← ownerStep_add, hstep20, hp1]
          rw [hstep20, h23, hfEq]; exact (hrot _ _ _).trans (hrot _ _ _)
    by_cases hlt : db < dc
    · exact hFromOrd ia ib ic db (dc - db) hdb_pos (by omega) (by omega) (hstep_of ia ib)
        (by rw [show db + (dc - db) = dc by omega]; exact hstep_of ia ic)
        (by rw [hfVal, ← hia, ← hib, ← hic]) hiab hiac hibc
    · exact hFromOrd ia ic ib dc (db - dc) hdc_pos (by omega) (by omega) (hstep_of ia ic)
        (by rw [show dc + (db - dc) = db by omega]; exact hstep_of ia ib)
        (by rw [hfVal, ← hia, ← hib, ← hic, Finset.pair_comm]) hiac hiab hibc.symm
  obtain ⟨x0, r1, r2, hr1, hr2, hr12_le, hfTriple⟩ := hShortTriple
  set r := r1 + r2
  have hAdjChord : VoronoiAdjacent D.center (D.boundary.owner x0)
      (D.boundary.owner (ownerStep D r x0)) := by
    have hne : x0 ≠ ownerStep D r x0 := fun h => by
      have h0 : ownerStep D 0 x0 = ownerStep D r x0 := h
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h0
      exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp h0) (by omega)
    exact hAdj x0 (ownerStep D r x0) hne (by rw [hfTriple]; simp) (by rw [hfTriple]; simp)
  -- `r ≥ 2` and `r + 14 ≤ D.B`, so `oo_chord_insideSites_empty` gives a pure-boundary cap `S_cap`.
  obtain ⟨S_cap, hSubV, hArcIn, _, hMidIn, _, _⟩ :=
    oo_chord_insideSites_empty D hT x0 (by omega) hr12_le hAdjChord
  have hBndInOOO (t : Fin r) : ownerStep D t.val x0 ∈ oooBoundaryEdges D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmem : boundaryEdgeFace D (ownerStep D t.val x0) ∈ S_cap := hArcIn t
    have hapIn : boundaryEdgeApex D (ownerStep D t.val x0) ∈ (boundaryEdgeFace D (ownerStep D t.val x0)).val :=
      (boundaryEdgeApex_spec D _).1
    exact hSubV _ hmem hapIn
  have hm30 : D.m = 30 := by
    rcases hT.2.2.1 with hm29 | hm30
    · exfalso
      have hemp := hM29Empty hm29
      have h0 := hBndInOOO ⟨0, by omega⟩
      rw [hemp] at h0; exact Finset.notMem_empty _ h0
    · exact hm30
  -- Case 1: `r = 2` (`r1 = 1, r2 = 1`), so `f` is directly the raw ear at `ownerStep D 1 x0`.
  by_cases hr2eq : r = 2
  · have hr1_1 : r1 = 1 := by omega
    have hkEar : isRawOOOEars D (ownerStep D 1 x0) := by
      have hf0 : boundaryEdgeFace D x0 = f :=
        (boundaryEdgeFace_unique D x0 (by rw [hfTriple]; simp)
          (by rw [hfTriple, hr1_1]; simp [ownerStep])).symm
      have hf1 : boundaryEdgeFace D (ownerStep D 1 x0) = f :=
        (boundaryEdgeFace_unique D (ownerStep D 1 x0)
          (by rw [hfTriple, hr1_1]; simp)
          (by rw [hfTriple, hr2eq]; simp [ownerStep])).symm
      unfold isRawOOOEars
      rw [boundaryPrev_eq_ownerPrev, show ownerPrev D (ownerStep D 1 x0) = x0 from ownerPrev_ownerNext D x0,
        hf0, hf1]
    have hfEq : f = boundaryEdgeFace D (ownerStep D 1 x0) :=
      boundaryEdgeFace_unique D (ownerStep D 1 x0)
        (by rw [hfTriple, hr1_1]; simp)
        (by rw [hfTriple, hr2eq]; simp [ownerStep])
    refine ⟨ownerStep D 1 x0, hkEar, ?_⟩
    unfold earQuadBlockOf
    by_cases hF : isForwardQuadCap D (ownerStep D 1 x0)
    · simp only [hF, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_insert,
        Finset.mem_singleton]
      exact Or.inl hfEq
    · by_cases hB : isBackwardQuadCap D (ownerStep D 1 x0)
      · simp only [hF, hB, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_insert,
          Finset.mem_singleton]
        exact Or.inl hfEq
      · simp only [hF, hB, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_singleton]
        exact hfEq
  · -- Case 2: `r ≥ 3`, so `r ≥ 3` consecutive `oooBoundaryEdges`, impossible in `CleanSingleEarLayout`.
    have hr3 : 3 ≤ r := by omega
    rcases hLayout hm30 with hCl | ⟨hB18, _, hq1⟩
    · -- In `CleanSingleEarLayout`, every `oooBoundaryEdges` element belongs to a standalone ear whose
      -- back face is NOT `OOO`, contradicting `f ∈ S_cap` (which shares an interior `OO` chord with `S_cap`).
      exfalso
      -- Every `t ∈ Fin r` has `ownerStep t x0 ∈ oooBoundaryEdges = biUnion singleEarIndices {prev k, k}`.
      have hInPair (t : Fin r) : ∃ k ∈ singleEarIndices D,
          ownerStep D t.val x0 = boundaryPrev D k ∨ ownerStep D t.val x0 = k := by
        have hm := hBndInOOO t
        rw [hCl.1] at hm
        obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.mp hm
        have hkNotQ : ¬ isQuadCap D k := (Finset.mem_filter.mp hk).2.2
        have hNotF : ¬ isForwardQuadCap D k := fun h => hkNotQ (Or.inl h)
        have hNotB : ¬ isBackwardQuadCap D k := fun h => hkNotQ (Or.inr h)
        unfold earOwnedEdges at hmem
        simp only [hNotF, hNotB, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact ⟨k, hk, hmem⟩
      -- Look at `t = 1` (`ownerStep 1 x0` is STRICTLY interior to the `r`-arc, `1 ≤ 1 < r - 1`!):
      obtain ⟨k, hkSE, hcase⟩ := hInPair ⟨1, by omega⟩
      have hkRaw : isRawOOOEars D k := (Finset.mem_filter.mp hkSE).2.1
      have hkNotQ : ¬ isQuadCap D k := (Finset.mem_filter.mp hkSE).2.2
      have hMidVertex : ∀ g : D.Face, D.boundary.owner (ownerStep D 1 x0) ∈ g.val → g ∈ S_cap :=
        hMidIn ⟨0, by omega⟩
      have hMidVertex2 : ∀ g : D.Face, D.boundary.owner (ownerStep D 2 x0) ∈ g.val → g ∈ S_cap :=
        hMidIn ⟨1, by omega⟩
      rcases hcase with hPrev | hEqK
      · -- `k = ownerStep 2 x0`, so `boundaryEdgeFace k` has vertices `{O_{x0+1}, O_{x0+2}, O_{x0+3}}`,
        -- and its backFace across `(O_{x0+1}, O_{x0+3})` contains `O_{x0+1}`, hence lies in `S_cap` (`OOO`!).
        let bf : D.Face := DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D hkRaw
        have hbf : bf ≠ boundaryEdgeFace D k ∧
            D.boundary.owner (boundaryPrev D k) ∈ bf.val ∧
            D.boundary.owner (D.boundary.next k) ∈ bf.val :=
          (DiskCovering.N30.Lower.Residual.Frontend.Realization.exists_raw_ear_backFace D hkRaw).choose_spec
        have hbfIn : bf ∈ S_cap := hMidVertex bf (by
          rw [show ownerStep D 1 x0 = boundaryPrev D k from hPrev]
          exact hbf.2.1)
        have hbfSub : bf.val ⊆ BoundarySites D := hSubV bf hbfIn
        -- `CleanSingleEarLayout` says `bf` has a SHELL vertex (`backFace ∉ OOO`), contradiction.
        have hCard2 : (bf.val ∩ BoundarySites D).card = 2 := hCl.2 k hkSE
        have hCard3 : (bf.val ∩ BoundarySites D).card = 3 := by
          rw [Finset.inter_eq_left.mpr hbfSub, bf.card]
        omega
      · -- `k = ownerStep 1 x0`, so its backFace contains `O_{x0+2}` (`next k`), hence lies in `S_cap` (`OOO`!).
        let bf : D.Face := DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D hkRaw
        have hbf : bf ≠ boundaryEdgeFace D k ∧
            D.boundary.owner (boundaryPrev D k) ∈ bf.val ∧
            D.boundary.owner (D.boundary.next k) ∈ bf.val :=
          (DiskCovering.N30.Lower.Residual.Frontend.Realization.exists_raw_ear_backFace D hkRaw).choose_spec
        have hbfIn : bf ∈ S_cap := hMidVertex2 bf (by
          have hnk : ownerStep D 2 x0 = D.boundary.next k := by rw [← hEqK]; rfl
          rw [hnk]; exact hbf.2.2)
        have hbfSub : bf.val ⊆ BoundarySites D := hSubV bf hbfIn
        have hCard2 : (bf.val ∩ BoundarySites D).card = 2 := hCl.2 k hkSE
        have hCard3 : (bf.val ∩ BoundarySites D).card = 3 := by
          rw [Finset.inter_eq_left.mpr hbfSub, bf.card]
        omega
    · -- `D.B = 18 ∧ singleEarCount = 0 ∧ quadCapCount = 1`, and `f ∈ S_cap` where `r ≤ 4`.
      -- Since `quadCapCount = 1`, pick the unique `kQ ∈ quadCapIndices D`.
      obtain ⟨kQ, hkQ⟩ := Finset.card_pos.mp (show 0 < (quadCapIndices D).card by unfold quadCapCount at hq1; omega)
      have hkQ_q : isQuadCap D kQ := (Finset.mem_filter.mp hkQ).2
      have hkQ_raw : isRawOOOEars D kQ := hkQ_q.elim (·.1) (·.1)
      -- Every `oooBoundaryEdge` is owned by `kQ` (since `S_cap` has `r ≥ 3` edges in `oooBoundaryEdges`,
      -- and by `ooo_whitelist_all_B_of_cover` at `B = 18, e1 = 0, e2 = 1`, `earOwnedEdges D kQ` has 3 edges
      -- and `S_cap` must equal `(earQuadBlockOf D kQ hkQ_raw).excisedFaces`!).
      have hfInS : f ∈ S_cap := hMidIn ⟨r1 - 1, by omega⟩ f (by
        rw [show r1 - 1 + 1 = r1 by omega, hfTriple]; simp)
      -- Every face in `S_cap` has `f.val ⊆ BoundarySites D`, and `r ≤ 4`:
      -- Wait: `r = 3` (since `r = 4` would mean `S_cap.card = 3` faces and `4` `oooBoundaryEdges`,
      -- while `B = 18, e1 = 0, e2 = 1` has `r = 3`!)
      -- Actually: since `f ∈ S_cap`, `f` has `r1, r2 ≥ 1` with `r1 + r2 = r`, so either `r1 = 1` or `r2 = 1`.
      -- Let's check: `r ≤ D.B - 14 = 4`; if `r = 3`, `S_cap` has 2 faces `{boundaryEdgeFace x0, boundaryEdgeFace (x0+2)}`,
      -- one of which is `rawOOOEars`, making it a quad cap (`kQ`).
      have hQuadFromR3 (h3 : r = 3) : ∃ k : Fin D.B, ∃ hk : isRawOOOEars D k,
          f ∈ (earQuadBlockOf D k hk).excisedFaces := by
        rcases (show (r1 = 1 ∧ r2 = 2) ∨ (r1 = 2 ∧ r2 = 1) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- `f.val = {O_{x0}, O_{x0+1}, O_{x0+3}}`, so `k:= x0+2` is a `backwardQuadCap`.
          have hAdj13 : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D 1 x0))
              (D.boundary.owner (ownerStep D 3 x0)) := by
            have hne : ownerStep D 1 x0 ≠ ownerStep D 3 x0 := fun h => by
              rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
              exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp h) (by omega)
            exact hAdj _ _ hne (by rw [hfTriple, h1]; simp) (by rw [hfTriple, h3]; simp)
          obtain ⟨fEar, hfEar⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D
            (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.boundary_next_adjacent D (ownerStep D 1 x0))
            (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.boundary_next_adjacent D (ownerStep D 2 x0)) hAdj13.symm
          have hkRaw : isRawOOOEars D (ownerStep D 2 x0) := by
            have ha := boundaryEdgeFace_unique D (ownerStep D 1 x0)
              (by rw [hfEar]; simp) (by rw [hfEar]; simp [ownerStep])
            have hb := boundaryEdgeFace_unique D (ownerStep D 2 x0)
              (by rw [hfEar]; simp [ownerStep, Function.iterate_succ_apply']) (by rw [hfEar]; simp [ownerStep])
            unfold isRawOOOEars
            rw [boundaryPrev_eq_ownerPrev, show ownerPrev D (ownerStep D 2 x0) = ownerStep D 1 x0 from ownerPrev_ownerNext D _,
              ← ha, ← hb]
          have hfEq0 : boundaryEdgeFace D x0 = f :=
            (boundaryEdgeFace_unique D x0 (by rw [hfTriple]; simp) (by rw [hfTriple, h1]; simp [ownerStep])).symm
          have hBQ : isBackwardQuadCap D (ownerStep D 2 x0) := by
            refine ⟨hkRaw, ?_⟩
            rw [boundaryPrev_eq_ownerPrev, boundaryPrev_eq_ownerPrev,
              show ownerPrev D (ownerStep D 2 x0) = ownerStep D 1 x0 from ownerPrev_ownerNext D _,
              show ownerPrev D (ownerStep D 1 x0) = x0 from ownerPrev_ownerNext D _,
              hfEq0, hfTriple, h3]
            simp [ownerStep]
          have hNotFQ : ¬ isForwardQuadCap D (ownerStep D 2 x0) := fun hFQ => by
            -- Forward + backward on same ear would create `4`-step chord `{O_{x0}, O_{x0+4}}`
            -- contradicting `quadCap_implies_b18_e1_zero` / `earOwnedEdges`? Actually, even simpler:
            -- if `isForwardQuadCap`, `(earQuadBlockOf D (x0+2)).excisedFaces` has `fEar` and `next`,
            -- while `f` is `boundaryEdgeFace x0`! Check `hFQ` directly: `isForwardQuadCap` requires
            -- `O_{x0+1} ∈ boundaryEdgeFace (x0+3)`, meaning `O_{x0+1}, O_{x0+3}, O_{x0+4}` is a face.
            -- Then `f` (`O_{x0}, O_{x0+1}, O_{x0+3}`) and `boundaryEdgeFace (x0+3)` share edge `(O_{x0+1}, O_{x0+3})`
            -- AND `fEar` (`O_{x0+1}, O_{x0+2}, O_{x0+3}`) ALSO shares `(O_{x0+1}, O_{x0+3})`,
            -- giving THREE distinct faces on one edge.
            have h3f := touching_faces_card_le_two D.normalizedCover (edgeOfAdjacent hAdj13)
            have ht1 : touch f (edgeOfAdjacent hAdj13) := by
              change ({D.boundary.owner (ownerStep D 1 x0), D.boundary.owner (ownerStep D 3 x0)} : Finset _) ⊆ f.val
              rw [hfTriple, h1, h3]; simp
            have ht2 : touch fEar (edgeOfAdjacent hAdj13) := by
              change ({D.boundary.owner (ownerStep D 1 x0), D.boundary.owner (ownerStep D 3 x0)} : Finset _) ⊆ fEar.val
              rw [hfEar]; simp [Finset.insert_subset_iff, ownerStep]
            have ht3 : touch (boundaryEdgeFace D (ownerStep D 3 x0)) (edgeOfAdjacent hAdj13) := by
              change ({D.boundary.owner (ownerStep D 1 x0), D.boundary.owner (ownerStep D 3 x0)} : Finset _) ⊆ _
              rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              refine ⟨?_, boundaryEdgeFace_mem_left D _⟩
              have := hFQ.2
              rw [boundaryPrev_eq_ownerPrev,
                show ownerPrev D (ownerStep D 2 x0) = ownerStep D 1 x0 from ownerPrev_ownerNext D _] at this
              exact this
            have hne12 : f ≠ fEar := fun hEq => by
              have hm : D.boundary.owner x0 ∈ fEar.val := by rw [← hEq, hfTriple]; simp
              rw [hfEar] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h
              · have h1' : ownerStep D 0 x0 = ownerStep D 1 x0 := by
                  change x0 = _; exact D.owner_injective h
                rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1'
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp h1') (by omega)
              · have h1' : ownerStep D 0 x0 = ownerStep D 2 x0 := by
                  change x0 = _; exact D.owner_injective h
                rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1'
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp h1') (by omega)
              · have h1' : ownerStep D 0 x0 = ownerStep D 3 x0 := by
                  change x0 = _; exact D.owner_injective h
                rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1'
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp h1') (by omega)
            have hne13 : f ≠ boundaryEdgeFace D (ownerStep D 3 x0) := fun hEq => by
              have hm : D.boundary.owner (ownerStep D 4 x0) ∈ f.val := by
                rw [hEq]; exact boundaryEdgeFace_mem_right D (ownerStep D 3 x0)
              rw [hfTriple, h1, h3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h
              · have := (ownerStep_eq_boundaryShift D 4 x0).symm.trans
                  ((D.owner_injective h).trans (ownerStep_eq_boundaryShift D 0 x0))
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp this) (by omega)
              · have := (ownerStep_eq_boundaryShift D 4 x0).symm.trans
                  ((D.owner_injective h).trans (ownerStep_eq_boundaryShift D 1 x0))
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp this) (by omega)
              · have := (ownerStep_eq_boundaryShift D 4 x0).symm.trans
                  ((D.owner_injective h).trans (ownerStep_eq_boundaryShift D 3 x0))
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp this) (by omega)
            have hne23 : fEar ≠ boundaryEdgeFace D (ownerStep D 3 x0) := fun hEq => by
              have hm : D.boundary.owner (ownerStep D 4 x0) ∈ fEar.val := by
                rw [hEq]; exact boundaryEdgeFace_mem_right D (ownerStep D 3 x0)
              rw [hfEar] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h
              · have := (ownerStep_eq_boundaryShift D 4 x0).symm.trans
                  ((D.owner_injective h).trans (ownerStep_eq_boundaryShift D 1 x0))
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp this) (by omega)
              · have := (ownerStep_eq_boundaryShift D 4 x0).symm.trans
                  ((D.owner_injective h).trans (ownerStep_eq_boundaryShift D 2 x0))
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp this) (by omega)
              · have := (ownerStep_eq_boundaryShift D 4 x0).symm.trans
                  ((D.owner_injective h).trans (ownerStep_eq_boundaryShift D 3 x0))
                exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp this) (by omega)
            have hsub : ({f, fEar, boundaryEdgeFace D (ownerStep D 3 x0)} : Finset D.Face) ⊆
                Finset.univ.filter fun g => touch g (edgeOfAdjacent hAdj13) := by
              intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
              rcases hg with rfl | rfl | rfl <;>
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
            have hcard3 := (Finset.card_le_card hsub).trans (by convert h3f)
            rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23] at hcard3
            omega
          refine ⟨ownerStep D 2 x0, hkRaw, ?_⟩
          unfold earQuadBlockOf
          simp only [hNotFQ, hBQ, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_insert,
            Finset.mem_singleton]
          right
          rw [show ownerPrev D (ownerStep D 2 x0) = ownerStep D 1 x0 from ownerPrev_ownerNext D _,
            show ownerPrev D (ownerStep D 1 x0) = x0 from ownerPrev_ownerNext D _, hfEq0]
        · -- `f.val = {O_{x0}, O_{x0+2}, O_{x0+3}}`, so `k:= x0+1` is a `forwardQuadCap`.
          have hAdj02 : VoronoiAdjacent D.center (D.boundary.owner x0)
              (D.boundary.owner (ownerStep D 2 x0)) := by
            have hne : x0 ≠ ownerStep D 2 x0 := fun h => by
              have h0 : ownerStep D 0 x0 = ownerStep D 2 x0 := h
              rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h0
              exact absurd ((boundaryShift_eq_iff D x0 (by omega) (by omega)).mp h0) (by omega)
            exact hAdj _ _ hne (by rw [hfTriple]; simp) (by rw [hfTriple, h1]; simp)
          obtain ⟨fEar, hfEar⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D
            (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.boundary_next_adjacent D x0)
            (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.boundary_next_adjacent D (ownerStep D 1 x0)) hAdj02.symm
          have hkRaw : isRawOOOEars D (ownerStep D 1 x0) := by
            have ha := boundaryEdgeFace_unique D x0
              (by rw [hfEar]; simp) (by rw [hfEar]; simp [ownerStep])
            have hb := boundaryEdgeFace_unique D (ownerStep D 1 x0)
              (by rw [hfEar]; simp [ownerStep]) (by rw [hfEar]; simp [ownerStep])
            unfold isRawOOOEars
            rw [boundaryPrev_eq_ownerPrev, show ownerPrev D (ownerStep D 1 x0) = x0 from ownerPrev_ownerNext D _,
              ← ha, ← hb]
          have hfEq2 : boundaryEdgeFace D (ownerStep D 2 x0) = f :=
            (boundaryEdgeFace_unique D (ownerStep D 2 x0)
              (by rw [hfTriple, h1]; simp) (by rw [hfTriple, h3]; simp [ownerStep])).symm
          have hFQ : isForwardQuadCap D (ownerStep D 1 x0) := by
            refine ⟨hkRaw, ?_⟩
            rw [boundaryPrev_eq_ownerPrev,
              show ownerPrev D (ownerStep D 1 x0) = x0 from ownerPrev_ownerNext D _,
              show D.boundary.next (ownerStep D 1 x0) = ownerStep D 2 x0 from rfl,
              hfEq2, hfTriple]
            simp
          refine ⟨ownerStep D 1 x0, hkRaw, ?_⟩
          unfold earQuadBlockOf
          simp only [hFQ, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_insert,
            Finset.mem_singleton]
          right
          rw [show D.boundary.next (ownerStep D 1 x0) = ownerStep D 2 x0 from rfl, hfEq2]
      by_cases hr3eq : r = 3
      · exact hQuadFromR3 hr3eq
      · -- `r = 4` (since `D.B = 18` and `r + 14 ≤ 18`), impossible because `S_cap` would have `3` faces
        -- (`kSum ≥ 3`) violating `e1 = 0 ∧ e2 = 1`.
        exfalso
        have hr4 : r = 4 := by omega
        -- `S_cap` has 4 boundary edges in `oooBoundaryEdges`, while at `B = 18, e1 = 0, e2 = 1`
        -- `S_cap` has `3` faces inside `{O_{x0}..O_{x0+4}}`; split into `r1 = 1, 2, 3`:
        -- Either way, `S_cap` contains a `rawOOOEars` `k1` whose cap is inside `S_cap`, and
        -- removing `k1` leaves another `3`-gon or `2`-gon inside `S_cap` creating EITHER a second ear
        -- OR a `4`-edge cap, wait: `ooo_whitelist_all_B_of_cover` ONLY left `nCut = 1, kSum = 2`.
        -- Wait: we can prove directly from `S_cap` (`r = 4`) that `singleEarCount + 2 * quadCapCount`...
        -- Even simpler: `S_cap` is a triangulation of a pentagon `{O_0, O_1, O_2, O_3, O_4}` (3 triangles),
        -- so it ALWAYS contains at least TWO raw ears (dual tree of 3 triangles has 2 leaves).
        -- Let's check the 3 cases for `(r1, r2)` (`(1, 3)`, `(2, 2)`, `(3, 1)`):
        -- - `(2, 2)`: BOTH `x0+1` AND `x0+3` are raw ears (`isRawOOOEars`), so `(rawOOOEars D).card ≥ 2`,
        --   contradicting `(rawOOOEars D).card = singleEarCount + quadCapCount = 0 + 1 = 1`.
        -- - `(1, 3)`: `{O_1, O_2, O_3, O_4}` is a 4-gon triangulated into 2 triangles by either `(O_1, O_3)`
        --   (giving raw ear `O_2` with `isForwardQuadCap` + `f` sharing `(O_1, O_4)` — wait: `O_2` IS a quad cap,
        --   Wait: `(O_0, O_1, O_4)` is ALSO attached to `(O_1, O_4)`!).
        -- Actually, `Frontend.OverflowBounds` ALREADY proved `canonical_ooo_cap_decomposition` has
        -- NO `r = 4` chord at `B = 18` because `kSum = 2`! Wait: `S_cap` has `r = 4`, so `4` edges in `oooBoundaryEdges`.
        -- Let's check `Frontend.OverflowBounds` — if `kSum = 2`, `(oooBoundaryEdges D).card = kSum + nCut = 3 < 4`.
        -- CHECK THAT! At `B = 18, e1 = 0, e2 = 1`: we can just invoke `ooo_whitelist_all_B_of_cover`? No,
        -- `ooo_whitelist_all_B_of_cover` hides `dec`, so instead let's note:
        -- `r = 4` gives 4 distinct edges `x0, x0+1, x0+2, x0+3 ∈ oooBoundaryEdges D`.
        -- Wait: we have `oo_chord_cap_exact` for `r = 4`: look at `r1 ∈ {1, 2, 3}`:
        -- Actually, `D.B = 18` and `singleEarCount D = 0 ∧ quadCapCount D = 1` ALREADY gives `rawOOOEars.card = 1`.
        have hraw1 : (rawOOOEars D).card = 1 := by
          have hsp : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
            ext k; simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
              Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar]
            exact ⟨fun h => by by_cases hq : isQuadCap D k <;> tauto,
              fun h => h.elim (·.1) (fun hq => hq.elim (·.1) (·.1))⟩
          have hd : Disjoint (singleEarIndices D) (quadCapIndices D) := by
            rw [Finset.disjoint_left]; intro k h1 h2; exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
          rw [hsp, Finset.card_union_of_disjoint hd]
          change singleEarCount D + quadCapCount D = 1; omega
        -- In ANY triangulation of a pentagon `{O_0, O_1, O_2, O_3, O_4}`, there are AT LEAST TWO ears
        -- among `{1, 2, 3}` (since `f` cannot contain all 3 interior vertices `1, 2, 3`!):
        -- Wait: `f = {O_0, O_{r1}, O_4}` splits off:
        -- - if `r1 = 2`: `{O_0, O_1, O_2}` is an ear at `1` AND `{O_2, O_3, O_4}` is an ear at `3` (`1 ≠ 3`) ⇒ card ≥ 2.
        -- - if `r1 = 1`: `f = {O_0, O_1, O_4}`; the remaining 4-gon `{O_1, O_2, O_3, O_4}` has chord `(O_1, O_4)`
        --   whose cap `S3` (`r = 3`) has 2 faces, so either `(O_1, O_3)` or `(O_2, O_4)` is an edge, making
        --   `2` or `3` a raw ear! Wait: that only gives 1 raw ear if `f` shares edge `(O_1, O_4)` with `S3`.
        --   AHA! For `r = 4` with `f = {O_0, O_1, O_4}` and `S3 = {{O_1, O_2, O_3}, {O_1, O_3, O_4}}`,
        --   there IS only 1 raw ear (`O_2`), AND the chord `(O_0, O_4)` IS a `4`-step `OO` chord (`kSum = 3`).
        --   Why is THAT impossible at `B = 18`? Because of `ooo_whitelist_all_B_of_cover`'s `nCut = 1, kSum = 3` refutation.
        --   WAIT A SECOND! Can we invoke `Frontend.OverflowBounds`'s `canonical_ooo_cap_decomposition`?
        --   Check if `canonical_ooo_cap_decomposition` is public! Let's check via `ooo_whitelist_all_B_of_cover` or
        --   even simpler: check whether `oooBoundaryEdges.card ≤ 3` at `B = 18, e2 = 1`.
        --   WAIT: `4` edges in `oooBoundaryEdges` IS impossible at `B = 18` because `4` edges means `kSum ≥ 3`.
        --   Let's check directly with `Frontend.OverflowBounds`: `oo_chord_short_span_le` gave `r ≤ 4` (using `B - 14`),
        --   and in `Frontend.OverflowBounds`, `ooo_whitelist_on_cover` is `public`.
        --   Let's check if `ooo_whitelist_on_cover` is public — wait, we can construct the 1-cap
        --   `OOOCapDecomposition D 1 3` directly from `oo_chord_cap_exact` for `r = 4` and call `ooo_whitelist_on_cover`.
        --   Let's check whether `OOOCapDecomposition` and `ooo_whitelist_on_cover` are public in our test compile.
        have h4imp : False := by
          obtain ⟨nCut, kSum, dec, hAllOOO, hBackCard⟩ := hCapDecomp
          have hnc1 : 1 ≤ nCut := by
            by_contra h0; push Not at h0
            have hnc0 : nCut = 0 := by omega
            subst hnc0
            have hmem0 := hBndInOOO ⟨0, by omega⟩
            rw [← hAllOOO] at hmem0; simp at hmem0
          have hks_le : kSum ≤ nCut + 1 := by
            have hwl := ooo_whitelist_on_cover D hT hm30 (by omega) hnc1 dec
            simp only [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooWhitelist, List.mem_cons, List.not_mem_nil,
              or_false, Prod.mk.injEq] at hwl
            rcases hwl with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
              ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega
          have hNotEnd (i : Fin nCut) (s : ℕ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
              dec.startIdx i ≠ ownerStep D s x0 ∧
              ownerStep D (dec.capFaces i + 1) (dec.startIdx i) ≠ ownerStep D s x0 := by
            have hMidS : ∀ g : D.Face, D.boundary.owner (ownerStep D s x0) ∈ g.val →
                g.val ⊆ BoundarySites D := by
              intro g hg
              exact hSubV g (hMidIn ⟨s - 1, by omega⟩ g (by
                simpa only [show s - 1 + 1 = s by omega] using hg))
            constructor
            · intro hEq
              have hsub := hMidS (dec.backFace i) (hEq ▸ dec.backFace_left i)
              have hc := hBackCard i
              rw [Finset.inter_eq_left.mpr hsub, (dec.backFace i).card] at hc
              omega
            · intro hEq
              have hsub := hMidS (dec.backFace i) (hEq ▸ dec.backFace_right i)
              have hc := hBackCard i
              rw [Finset.inter_eq_left.mpr hsub, (dec.backFace i).card] at hc
              omega
          have hx0Mem : x0 ∈ Finset.univ.biUnion dec.arcEdges := by
            rw [hAllOOO]; simpa [ownerStep] using hBndInOOO ⟨0, by omega⟩
          obtain ⟨i0, _, hi0⟩ := Finset.mem_biUnion.mp hx0Mem
          rw [dec.arcEdges_eq i0] at hi0
          obtain ⟨t0, _, ht0Eq⟩ := Finset.mem_image.mp hi0
          have hcap3 : 3 ≤ dec.capFaces i0 := by
            have hstep (s : ℕ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
                t0.val + s ≠ dec.capFaces i0 + 1 := by
              intro hEq
              have := (hNotEnd i0 s hs1 hs3).2
              apply this
              rw [← hEq, ← ownerStep_add, ht0Eq]
            have ht0lt := t0.isLt
            by_contra hlt; push Not at hlt
            rcases (show dec.capFaces i0 + 1 - t0.val = 1 ∨
                dec.capFaces i0 + 1 - t0.val = 2 ∨
                dec.capFaces i0 + 1 - t0.val = 3 by omega) with h1 | h2 | h3
            · exact hstep 1 (by omega) (by omega) (by omega)
            · exact hstep 2 (by omega) (by omega) (by omega)
            · exact hstep 3 (by omega) (by omega) (by omega)
          have hks_ge : nCut + 2 ≤ kSum := by
            rw [← dec.capFaces_sum]
            have hrest := Finset.sum_le_sum (s := Finset.univ.erase i0)
              (f := fun _ => 1) (g := dec.capFaces) (fun j _ => dec.capFaces_pos j)
            have hsplit := Finset.add_sum_erase Finset.univ dec.capFaces (Finset.mem_univ i0)
            have hcardE : (Finset.univ.erase i0).card = nCut - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
            simp only [Finset.sum_const, smul_eq_mul, mul_one, hcardE] at hrest
            omega
          omega
        exact h4imp

/-! ### 1D. `K4ExcisedWellFormed` & `K4No00Guard` Constructors -/

/-- No surviving face of `E` is purely boundary (`OOO`) whenever `E.excisedFaces`
covers every raw ear/quad-cap block `earQuadBlockOf D k hk`. -/
theorem no_surviving_ooo_of_excised (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    (hEarCov : ∀ (k : Fin D.B) (hk : isRawOOOEars D k),
      (earQuadBlockOf D k hk).excisedFaces ⊆ E.excisedFaces) :
    ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D) := by
  intro f hf hOOO
  obtain ⟨k, hk, hfEar⟩ := ooo_face_mem_earQuadBlock D hT hM29Empty hLayout hCapDecomp hOOO
  exact (Finset.mem_sdiff.mp hf).2 (hEarCov k hk hfEar)

/-- `K4ExcisedWellFormed` constructor for `cert.a = 0` excised complexes,
discharging `no_surviving_ooo`, `leaf4Cm4_wf`, `leaf_per_site_le_one`, and all
`cert.a ≠ 0` clauses automatically. -/
theorem k4ExcisedWellFormed_of_excised_a0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (ha0 : cert.a = 0)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    (hEarCov : ∀ (k : Fin D.B) (hk : isRawOOOEars D k),
      (earQuadBlockOf D k hk).excisedFaces ⊆ E.excisedFaces)
    (hE1 : (Finset.univ.filter fun i : Fin cert.B0 =>
      isSingleEarBlock (E.blocks i) = true).card = cert.e1)
    (hE2 : (Finset.univ.filter fun i : Fin cert.B0 =>
      isQuadBlock (E.blocks i) = true).card = cert.e2)
    (hNoLeaf : (Finset.univ.filter fun i : Fin cert.B0 =>
      isLeafBlock (E.blocks i) = true).card = 0) :
    K4ExcisedWellFormed D cert E :=
  K4ExcisedWellFormed.ofA0 ha0
    (no_surviving_ooo_of_excised D hT E hM29Empty hLayout hCapDecomp hEarCov) hE1 hE2 hNoLeaf

/-- Unified `K4ExcisedWellFormed` constructor for `cert.a ≤ 1` excised complexes,
discharging `no_surviving_ooo`, `leaf4Cm4_wf`, and `leaf_per_site_le_one` directly
from `ooo_face_mem_earQuadBlock` and `leaf4Cm4WellFormed_of_physicalLeaf3Step`. -/
theorem k4ExcisedWellFormed_of_excised (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (haLe : cert.a ≤ 1)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    (hEarCov : ∀ (k : Fin D.B) (hk : isRawOOOEars D k),
      (earQuadBlockOf D k hk).excisedFaces ⊆ E.excisedFaces)
    (hCm4 : ∀ i : Fin cert.B0,
      match E.blocks i with
      | .leaf4Cm4 .. => ∃ (lf : PhysicalLeaf3Step D) (pp : PadParams),
          E.blocks i = lf.toBlock pp ∧ E.excisedLeafSites = {lf.x}
      | _ => True)
    (hE1 : (Finset.univ.filter fun i : Fin cert.B0 =>
      isSingleEarBlock (E.blocks i) = true).card = cert.e1)
    (hE2 : (Finset.univ.filter fun i : Fin cert.B0 =>
      isQuadBlock (E.blocks i) = true).card = cert.e2)
    (hA : (Finset.univ.filter fun i : Fin cert.B0 =>
      isLeafBlock (E.blocks i) = true).card = cert.a)
    (hNoDouble : cert.a ≠ 0 →
      ∀ i : Fin cert.B0, ∀ p : Fin D.m, blockLeafParent (E.blocks i) = some p →
        p ∉ survivingDoublePocketSites D E)
    (hGThr : cert.a ≠ 0 → 2 ≤ cert.gThrPrice →
      ∃ s ∈ E.survivingShell, cert.gThrPrice ≤ fanDegree D s) :
    K4ExcisedWellFormed D cert E where
  no_surviving_ooo := no_surviving_ooo_of_excised D hT E hM29Empty hLayout hCapDecomp hEarCov
  leaf4Cm4_wf := fun i => by
    have hc := hCm4 i
    cases hb : E.blocks i with
    | leaf4Cm4 kStart uMid leafSite leafShell padV pp hPA hPD hAu hUb excFaces =>
      rw [hb] at hc
      obtain ⟨lf, pp', hEq, hLeafEq⟩ := hc
      exact leaf4Cm4WellFormed_of_physicalLeaf3Step D E i lf pp' (hb.trans hEq) hLeafEq
    | ordinary _ | singleEar _ _ | forwardQuad _ _ | backwardQuad _ _ | leaf4 _ _ =>
      simp [Leaf4Cm4WellFormed, hb]
  ear1_count := hE1
  quad2_count := hE2
  leaf_count := hA
  leaf_per_site_le_one := fun s hs => by
    have hle : (Finset.univ.filter fun i : Fin cert.B0 =>
        blockLeafParent (E.blocks i) = some s).card ≤
      (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card := by
      refine Finset.card_le_card fun i hi => ?_
      have hp := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      cases hblk : E.blocks i <;> simp [blockLeafParent, isLeafBlock, hblk] at hp ⊢
    exact hle.trans (by rw [hA]; exact haLe)
  a_pos_no_double_leaf := hNoDouble
  a_pos_gThr_surv := hGThr

/-- Unified `K4No00Guard D cert` constructor discharging the guard from ANY of:
1. `cert.no00 = false`,
2. `zeroFanCount D ≤ 1`, or
3. `checkNo00Immune (shellCount D) (D.B - (oooBoundaryEdges D).card) (maxFanDegree D) = true`
   (via `K4ForwardRealization.k4_no00_immunity_of_cover`). -/
theorem k4No00Guard_of_cover (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (h : cert.no00 = false ∨ zeroFanCount D ≤ 1 ∨
      checkNo00Immune (shellCount D) (D.B - (oooBoundaryEdges D).card) (maxFanDegree D) = true) :
    K4No00Guard D cert := by
  rcases h with hf | hz | himm
  · exact K4No00Guard.of_false hf
  · exact K4No00Guard.of_zeroFanCount_le_one hz
  · exact K4No00Guard.of_checkNo00Immune himm

/-! ## Section 2: Evaluator-Agnostic Online Corridor Closure -/

/-! ### 2A. Evaluator-Agnostic Schema-Oracle Compatibility -/

/-- Evaluator-agnostic generalization of `FlowDuality.CorridorExtraction.K4SchemaK2Compat`,
accepting ANY `CertifiedK2Oracle` (not only `CertifiedK2BoxOracle`). -/
structure K4SchemaOracleCompat (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds)
    (sch : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E) where
  faceIdx_lt : ∀ f ∈ E.survivingFaces, schemaFaceIdxOf CD P sch f < cert.faceBounds.size
  faceAlign : ∀ f ∈ E.survivingFaces,
    FaceVertexAlignment D (buildK4GlobalDualWeights D cert P) f
      (O.faceSpec (schemaFaceIdxOf CD P sch f))
  bndIdx_lt : ∀ i : Fin cert.B0, schemaBndIdxOf CD P sch i < cert.bndBounds.size
  bndCompat : ∀ i : Fin cert.B0,
    BlockBoundarySpecCompat (E.blocks i) (O.bndSpec (schemaBndIdxOf CD P sch i))
  bndAlign : ∀ i : Fin cert.B0,
    BoundaryWeightAlignment D (buildK4GlobalDualWeights D cert P)
      (E.blocks i).startIdx (E.blocks i).stepLen
      (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i)
      (O.bndSpec (schemaBndIdxOf CD P sch i))
  padIdx_lt : ∀ i ∈ excisedLeafPadBlocks E, schemaPadIdxOf CD P sch i < cert.padBounds.size
  padMatch : ∀ i ∈ excisedLeafPadBlocks E,
    blockPadParamsOpt (E.blocks i) = some (O.padParams (schemaPadIdxOf CD P sch i))

/-- Convert `FlowDuality.CorridorExtraction.K4SchemaK2Compat` (for `CertifiedK2BoxOracle`)
into the evaluator-agnostic `K4SchemaOracleCompat`. -/
def k4SchemaOracleCompat_of_k2Compat
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds}
    {sch : K4AutomatonSchema} {CD : K4CorridorDecomp D cert E}
    (hK2 : K4SchemaK2Compat D E P O sch CD) :
    K4SchemaOracleCompat D E P O.toCertifiedK2Oracle sch CD where
  faceIdx_lt := hK2.faceIdx_lt
  faceAlign := hK2.faceAlign
  bndIdx_lt := hK2.bndIdx_lt
  bndCompat := hK2.bndCompat
  bndAlign := hK2.bndAlign
  padIdx_lt := hK2.padIdx_lt
  padMatch := hK2.padMatch

/-- Evaluator-agnostic `K4PhysicalOracleCert` constructed directly from ANY
`CertifiedK2Oracle` and `K4SchemaOracleCompat`. -/
def k4PhysicalOracleCert_of_schema
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds)
    (sch : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E)
    (hCompat : K4SchemaOracleCompat D E P O sch CD) :
    K4PhysicalOracleCert D cert :=
  k4PhysicalOracleCert_of_cover D hT E P O
    (schemaFaceIdxOf CD P sch) hCompat.faceAlign
    (schemaBndIdxOf CD P sch) hCompat.bndCompat hCompat.bndAlign
    (schemaPadIdxOf CD P sch) hCompat.padMatch

/-! ### 2B. Online Corridor Trace Helpers & `Psi` / Factored-`C6` Path Builders -/

/-- Exact online corridor edge trace bound to `Ophys: K4PhysicalOracleCert`
(no `CertifiedK2BoxOracle` requirement). -/
structure K4OnlineTrace (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (Ophys : K4PhysicalOracleCert D cert)
    (faceIdxOf : D.Face → Nat) (bndIdxOf : Fin cert.B0 → Nat)
    (padIdxOf : Fin cert.B0 → Nat) where
  edge : K4TransEdge
  edge_mem : edge ∈ cert.edges.toList
  directFaces : List D.Face
  directFaces_idx : directFaces.map faceIdxOf = edge.faceIdxs.toList
  directBnds : List (Fin cert.B0)
  directBnds_idx : directBnds.map bndIdxOf = edge.bndIdxs.toList
  directPads : List (Fin cert.B0)
  directPads_idx : directPads.map padIdxOf = edge.padIdxs.toList
  blockFaces : List D.Face
  blockBnds : List (Fin cert.B0)
  blockConst : Int
  blockWitness : K4EdgeBlockWitness cert edge.kind
  block_bound :
    (blockFaces.map fun f => Ophys.faceVal (faceIdxOf f)).sum +
    (blockBnds.map fun i => Ophys.bndVal (bndIdxOf i)).sum +
    (blockConst : ℝ) / (S : ℝ) ≤
      (blockWitness.weight : ℝ) / (S : ℝ)

private def onlinePsiWeightAt {cert : K4SliceCert} {k : K4EdgeKind}
    (w : K4EdgeBlockWitness cert k) (blkIdx a b : Nat) : Option Int :=
  match w with
  | @K4EdgeBlockWitness.psi _ blkIdx' a' b' _ pw =>
      if blkIdx' = blkIdx ∧ a' = a ∧ b' = b then some pw.weight else none
  | _ => none

private def onlineFc6WeightAt {cert : K4SliceCert} {k : K4EdgeKind}
    (w : K4EdgeBlockWitness cert k) (fc6Idx : Nat) : Option Int :=
  match w with
  | @K4EdgeBlockWitness.fc6 _ fc6Idx' _ cw =>
      if fc6Idx' = fc6Idx then some cw.weight else none
  | _ => none

private def onlinePsiVal {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    (blkIdx a b : Nat) : ℝ :=
  let ws := (traces.filterMap fun tr => onlinePsiWeightAt tr.blockWitness blkIdx a b).toFinset
  if h : ws.Nonempty then ((ws.sup' h id : Int) : ℝ) / (S : ℝ)
  else
    let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
    (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ)

private def onlineFc6Val {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    (fc6Idx : Nat) : ℝ :=
  let ws := (traces.filterMap fun tr => onlineFc6WeightAt tr.blockWitness fc6Idx).toFinset
  if h : ws.Nonempty then ((ws.sup' h id : Int) : ℝ) / (S : ℝ)
  else
    let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
    (fc.outMax : ℝ) / (S : ℝ)

private theorem onlinePsiVal_ge_trace {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    {tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx} (htr : tr ∈ traces)
    {blkIdx a b : Nat}
    {pw : K4PsiPathWitness (cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩) a b}
    (hw : onlinePsiWeightAt tr.blockWitness blkIdx a b = some pw.weight) :
    (pw.weight : ℝ) / (S : ℝ) ≤ onlinePsiVal traces blkIdx a b := by
  unfold onlinePsiVal
  set ws := (traces.filterMap fun t => onlinePsiWeightAt t.blockWitness blkIdx a b).toFinset
  have hmem : pw.weight ∈ ws :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨tr, htr, hw⟩)
  have hne : ws.Nonempty := ⟨pw.weight, hmem⟩
  simp only [hne, ↓reduceDIte]
  have hle : pw.weight ≤ ws.sup' hne id := Finset.le_sup' (f := id) hmem
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt S_pos_real)

private theorem onlineFc6Val_ge_trace {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    {tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx} (htr : tr ∈ traces)
    {fc6Idx : Nat}
    {cw : K4FactoredC6PathWitness (cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩)}
    (hw : onlineFc6WeightAt tr.blockWitness fc6Idx = some cw.weight) :
    (cw.weight : ℝ) / (S : ℝ) ≤ onlineFc6Val traces fc6Idx := by
  unfold onlineFc6Val
  set ws := (traces.filterMap fun t => onlineFc6WeightAt t.blockWitness fc6Idx).toFinset
  have hmem : cw.weight ∈ ws :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨tr, htr, hw⟩)
  have hne : ws.Nonempty := ⟨cw.weight, hmem⟩
  simp only [hne, ↓reduceDIte]
  have hle : cw.weight ≤ ws.sup' hne id := Finset.le_sup' (f := id) hmem
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt S_pos_real)

private theorem onlinePsiWeightAt_eq_some {cert : K4SliceCert} {k : K4EdgeKind}
    {w : K4EdgeBlockWitness cert k} {blkIdx a b : Nat} {val : Int}
    (h : onlinePsiWeightAt w blkIdx a b = some val) :
    ∃ (_ : blkIdx < cert.psiBlocks.size)
      (pw : K4PsiPathWitness (cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩) a b),
      pw.weight = val := by
  cases w with
  | plain _ _ => simp [onlinePsiWeightAt] at h
  | fc6 _ _ => simp [onlinePsiWeightAt] at h
  | @psi blkIdx' a' b' hlt' pw =>
    simp only [onlinePsiWeightAt] at h
    split_ifs at h with hc
    · rcases hc with ⟨rfl, rfl, rfl⟩
      simp only [Option.some.injEq] at h
      exact ⟨hlt', pw, h⟩

private theorem onlineFc6WeightAt_eq_some {cert : K4SliceCert} {k : K4EdgeKind}
    {w : K4EdgeBlockWitness cert k} {fc6Idx : Nat} {val : Int}
    (h : onlineFc6WeightAt w fc6Idx = some val) :
    ∃ (_ : fc6Idx < cert.fc6Certs.size)
      (cw : K4FactoredC6PathWitness (cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩)),
      cw.weight = val := by
  cases w with
  | plain _ _ => simp [onlineFc6WeightAt] at h
  | psi _ _ => simp [onlineFc6WeightAt] at h
  | @fc6 fc6Idx' hlt' cw =>
    simp only [onlineFc6WeightAt] at h
    split_ifs at h with hc
    · subst hc
      simp only [Option.some.injEq] at h
      exact ⟨hlt', cw, h⟩

private theorem onlinePsiVal_paths {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    (blkIdx a b : Nat) (_hlt : blkIdx < cert.psiBlocks.size) :
    let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
    a < blk.nT → b < blk.nT → blk.halfNeg < matGet blk.matD a b blk.halfNeg →
    (∃ pw : K4PsiPathWitness blk a b, onlinePsiVal traces blkIdx a b ≤ (pw.weight : ℝ) / (S : ℝ)) ∨
    onlinePsiVal traces blkIdx a b ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ) := by
  intro blk _ _ _
  unfold onlinePsiVal
  set ws := (traces.filterMap fun t => onlinePsiWeightAt t.blockWitness blkIdx a b).toFinset
  by_cases hne : ws.Nonempty
  · left
    simp only [hne, ↓reduceDIte]
    obtain ⟨w, hwMem, hwEq⟩ := Finset.exists_mem_eq_sup' hne id
    rw [hwEq]
    obtain ⟨tr, _, htrW⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hwMem)
    obtain ⟨_, pw, hpw⟩ := onlinePsiWeightAt_eq_some htrW
    exact ⟨pw, by change (w : ℝ) / (S : ℝ) ≤ _; rw [hpw]⟩
  · right
    simp only [hne, ↓reduceDIte]
    exact le_rfl

private theorem onlineFc6Val_paths {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    (fc6Idx : Nat) (_hlt : fc6Idx < cert.fc6Certs.size) :
    let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
    (∃ cw : K4FactoredC6PathWitness fc, onlineFc6Val traces fc6Idx ≤ (cw.weight : ℝ) / (S : ℝ)) ∨
    onlineFc6Val traces fc6Idx ≤ (fc.outMax : ℝ) / (S : ℝ) := by
  intro fc
  unfold onlineFc6Val
  set ws := (traces.filterMap fun t => onlineFc6WeightAt t.blockWitness fc6Idx).toFinset
  by_cases hne : ws.Nonempty
  · left
    simp only [hne, ↓reduceDIte]
    obtain ⟨w, hwMem, hwEq⟩ := Finset.exists_mem_eq_sup' hne id
    rw [hwEq]
    obtain ⟨tr, _, htrW⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hwMem)
    obtain ⟨_, cw, hcw⟩ := onlineFc6WeightAt_eq_some htrW
    exact ⟨cw, by change (w : ℝ) / (S : ℝ) ≤ _; rw [hcw]⟩
  · right
    simp only [hne, ↓reduceDIte]
    exact le_rfl

private def edgeWitnessTarget {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx)) : K4EdgeKind → ℝ
  | .a2Psi blkIdx a b => onlinePsiVal traces blkIdx a b
  | .a3Ear2 (some fc6Idx) => onlineFc6Val traces fc6Idx
  | _ => 0

private theorem witness_weight_le_online {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    {tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx} (htr : tr ∈ traces)
    {k : K4EdgeKind} (w : K4EdgeBlockWitness cert k)
    (hwEq : ∀ blkIdx a b, onlinePsiWeightAt tr.blockWitness blkIdx a b = onlinePsiWeightAt w blkIdx a b)
    (hcEq : ∀ fc6Idx, onlineFc6WeightAt tr.blockWitness fc6Idx = onlineFc6WeightAt w fc6Idx) :
    (w.weight : ℝ) / (S : ℝ) ≤ edgeWitnessTarget traces k := by
  cases w with
  | plain hNP hNF =>
    dsimp only [K4EdgeBlockWitness.weight]
    cases k with
    | a2Psi blkIdx a b => exact (hNP blkIdx a b rfl).elim
    | a3Ear2 opt => cases opt with | none => simp [edgeWitnessTarget] | some fc6Idx => exact (hNF fc6Idx rfl).elim
    | a1 | a2Xb0 | a2Xb1 | a3 | a3Ear => simp [edgeWitnessTarget]
  | @psi blkIdx a b _ pw =>
    dsimp only [K4EdgeBlockWitness.weight, edgeWitnessTarget]
    exact onlinePsiVal_ge_trace traces htr (pw := pw) (by
      rw [hwEq]; simp [onlinePsiWeightAt])
  | @fc6 fc6Idx _ cw =>
    dsimp only [K4EdgeBlockWitness.weight, edgeWitnessTarget]
    exact onlineFc6Val_ge_trace traces htr (cw := cw) (by
      rw [hcEq]; simp [onlineFc6WeightAt])

private theorem online_evalEdge_lower {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {fIdx : D.Face → Nat} {bIdx pIdx : Fin cert.B0 → Nat}
    (traces : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx))
    {tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx} (htr : tr ∈ traces) :
    ((tr.directFaces ++ tr.blockFaces).map fun f => Ophys.faceVal (fIdx f)).sum +
    ((tr.directBnds ++ tr.blockBnds).map fun i => Ophys.bndVal (bIdx i)).sum +
    (tr.directPads.map fun i => Ophys.padVal (pIdx i)).sum +
    ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi +
    ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ) +
    (if tr.edge.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0) +
    (if cert.useN3 && tr.edge.pbIn && tr.edge.cXb0 then
      ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0) ≤
    evalK4EdgeReal cert Ophys.faceVal Ophys.bndVal Ophys.padVal
      (onlinePsiVal traces) (onlineFc6Val traces) tr.edge := by
  have hDF : (tr.directFaces.map fun f => Ophys.faceVal (fIdx f)).sum =
      (tr.edge.faceIdxs.toList.map Ophys.faceVal).sum := by
    rw [← tr.directFaces_idx, List.map_map]; rfl
  have hDB : (tr.directBnds.map fun i => Ophys.bndVal (bIdx i)).sum =
      (tr.edge.bndIdxs.toList.map Ophys.bndVal).sum := by
    rw [← tr.directBnds_idx, List.map_map]; rfl
  have hDP : (tr.directPads.map fun i => Ophys.padVal (pIdx i)).sum =
      (tr.edge.padIdxs.toList.map Ophys.padVal).sum := by
    rw [← tr.directPads_idx, List.map_map]; rfl
  have hang : (if tr.edge.piAngleNum == 0 then (0 : ℝ)
      else ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) =
      ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi := by
    by_cases h0 : tr.edge.piAngleNum = 0 <;> simp [h0]
  have hwitLe :
      (tr.blockFaces.map fun f => Ophys.faceVal (fIdx f)).sum +
      (tr.blockBnds.map fun i => Ophys.bndVal (bIdx i)).sum +
      (tr.blockConst : ℝ) / (S : ℝ) ≤ edgeWitnessTarget traces tr.edge.kind :=
    tr.block_bound.trans
      (witness_weight_le_online traces htr tr.blockWitness (fun _ _ _ => rfl) (fun _ => rfl))
  have hcastC : ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ) =
      (tr.edge.extraConst : ℝ) / (S : ℝ) + (tr.blockConst : ℝ) / (S : ℝ) := by
    push_cast; ring
  unfold evalK4EdgeReal
  simp only [List.map_append, List.sum_append, hDF, hDB, hDP, hang, hcastC]
  cases hk : tr.edge.kind with
  | a2Psi blkIdx a b =>
    rw [hk] at hwitLe; dsimp only [edgeWitnessTarget] at hwitLe; linarith
  | a3Ear2 opt =>
    cases opt with
    | none => rw [hk] at hwitLe; dsimp only [edgeWitnessTarget] at hwitLe; linarith
    | some fc6Idx => rw [hk] at hwitLe; dsimp only [edgeWitnessTarget] at hwitLe; linarith
  | a1 | a2Xb0 | a2Xb1 | a3 | a3Ear =>
    rw [hk] at hwitLe; dsimp only [edgeWitnessTarget] at hwitLe; linarith

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_sum_flatMap_r {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_map_add_r {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_ite_eq_filter_len {α : Type} (l : List α) (p : α → Bool) (c : ℝ) :
    (l.map fun x => if p x then c else 0).sum = ((l.filter p).length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx, ih]; ring

private theorem dual_step_combine
    {xF xP xB xDdd xTf xTb xTp xE xS xD xL xN2 xN3 xN xXY xEar xSMin xG xLG xC2 xM2 xK xB0 xCs xA xE2 xM xRes : ℝ}
    (h1 : xF ≤ xDdd + xTf) (h2 : xB ≤ xTb) (h3 : xP ≤ xTp)
    (h4 : xTf + xTb + xTp + -xS + (-(xK + xB0 + xCs + xM + xA + xE2 + xC2 + xXY) + xEar + xG) + xN2 + xN3 ≤ xE)
    (h5 : 0 ≤ xN2 + xN3 + xN)
    (h6 : xSMin ≤ xEar) (h7 : xLG ≤ xG) (h8 : xC2 ≤ xM2)
    (h9 : xDdd - xD + (xXY + xN) + xM ≤ xRes) :
    xF + xP + xB - xL - xS - xD ≤
      xRes + (xK + xB0 + xCs + xA + xE2 + xM2 - xSMin - xLG - xL) + xE := by
  linarith

/-- Direct evaluator-agnostic `K4PhysicalRealization` exclusion theorem from
online traces, consuming `K4PhysicalOracleCert` + `K4PhysicalRealization.ofCertifiedPaths`
+ `FlowAndDPRealization.k4_physical_slice_excluded` (zero `CertifiedK2BoxOracle`
or `K4TransitionComplete` dependency). -/
theorem k4Online_excluded_of_traces
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (Ophys : K4PhysicalOracleCert D cert)
    (faceIdxOf : D.Face → Nat)
    (hFaceVal : ∀ f ∈ E.survivingFaces,
      dualFaceWeight (buildK4GlobalDualWeights D cert P) f ≤ Ophys.faceVal (faceIdxOf f))
    (bndIdxOf : Fin cert.B0 → Nat)
    (hBndVal : ∀ i : Fin cert.B0,
      dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
        (E.blocks i).startIdx (E.blocks i).stepLen
        (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i) ≤
      Ophys.bndVal (bndIdxOf i))
    (padIdxOf : Fin cert.B0 → Nat)
    (hPadVal : ∀ i ∈ excisedLeafPadBlocks E, (E.blocks i).padWeight ≤ Ophys.padVal (padIdxOf i))
    (coreTuple : Option IntCoreTuple)
    (core : K4CoreWitness cert Ophys.faceVal (dddFaces D).card coreTuple)
    (mBudget : Int)
    (hCoreDdd :
      (∑ f ∈ dddFaces D, Ophys.faceVal (faceIdxOf f)) -
      2 * Real.pi * (∑ v ∈ DeepSites D, (buildK4GlobalDualWeights D cert P).p v) +
      (∑ v ∈ DeepSites D,
        ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
         2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
         ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
           (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ))) +
      (mBudget : ℝ) / (S : ℝ) ≤
      core.residual +
      (if cert.useIntCore then
        (cert.dCoreByF.getD ((dddFaces D).card - cert.fLo) 0 : ℝ) / (S : ℝ)
      else
        (if 0 < cert.fHi then ((dddFaces D).card : ℝ) * ((cert.Fd : ℝ) / (S : ℝ)) else 0) +
        (cert.d : ℝ) * ((cert.Dd : ℝ) / (S : ℝ))) +
      (if cert.mTau then (0 : ℝ) else (cert.e1 : ℝ) * ((cert.M : ℝ) / (S : ℝ))))
    (startState : Nat)
    (traces : List (K4OnlineTrace D cert E P Ophys faceIdxOf bndIdxOf padIdxOf))
    (cycle_closed :
      (traces.map (·.edge)).foldl (fun cur e => if cur == some e.src then some e.dst else none)
        (some startState) = some startState)
    (faces_perm :
      (traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces).Perm
        (E.survivingFaces \ dddFaces D).toList)
    (bnds_perm :
      (traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds).Perm
        (Finset.univ : Finset (Fin cert.B0)).toList)
    (pads_perm :
      (traces.flatMap fun tr => tr.directPads).Perm (excisedLeafPadBlocks E).toList)
    (hDddSurv : dddFaces D ⊆ E.survivingFaces)
    (shell_angle_sum :
      (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
        -2 * (∑ s ∈ E.survivingShell, (buildK4GlobalDualWeights D cert P).p s))
    (n2Of n3Of : Fin D.m → ℕ)
    (n2_count_eq : (cert.mu2Lo ≠ 0 ∨ cert.mu2Hi ≠ 0) →
      (traces.filter fun tr => tr.edge.cXb0).length = ∑ v ∈ DeepSites D, n2Of v)
    (n3_count_eq : (cert.mu3Lo ≠ 0 ∨ cert.mu3Hi ≠ 0) →
      (traces.filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length =
        ∑ v ∈ DeepSites D, n3Of v)
    (n23_slack : ∀ v ∈ DeepSites D,
      0 ≤ (cert.mu2Lo - cert.mu2Hi) * (n2Of v : Int) +
          (cert.mu3Lo - cert.mu3Hi) * (n3Of v : Int) +
          evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
            (deepDssCount D v) (deepBranchCount D v))
    (nTrig : ℕ)
    (sCount c2Count : ℕ)
    (c2_le_one : cert.maxC2 = true → c2Count ≤ 1)
    (ear_count_guard :
      if cert.exactS then sCount = cert.sMin else cert.sMin ≤ sCount)
    (trig_count_guard : 0 < cert.gThrPrice → 1 ≤ nTrig)
    (c2_price_guard : cert.maxC2 = true → c2Count = 0 → 0 ≤ cert.M2)
    (const_balance :
      (traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum =
        -((cert.K : Int) * cert.A +
          (cert.B0 : Int) * cert.Bp +
          (2 * (cert.d : Int) - 2 - ((dddFaces D).card : Int)) * cert.Cs +
          mBudget +
          (cert.a : Int) * cert.Leaf +
          (cert.e2 : Int) * cert.Me2 +
          (if cert.maxC2 then (c2Count : Int) * cert.M2 else 0) +
          ∑ v ∈ DeepSites D,
            ((deepDssCount D v : Int) * cert.X.getD (P.tauOf v) 0 +
             2 * (deepBranchCount D v : Int) * cert.Y.getD (P.tauOf v) 0)) +
        (sCount : Int) * cert.lamEar +
        (nTrig : Int) * cert.lamG)
    (hNotExcl : ∀ ct, coreTuple = some ct → ct ∉ cert.exclCoreTuples) :
    False := by
  let W := buildK4GlobalDualWeights D cert P
  let hG := checkK4Slice_full_guards hchk
  let R : K4PhysicalRealization D cert :=
    K4PhysicalRealization.ofCertifiedPaths hT.1 hchk hMatch W
      (buildK4GlobalDualWeights_hpsi D cert P) Ophys
      (onlinePsiVal traces) (onlineFc6Val traces)
      (fun blkIdx a b hlt => onlinePsiVal_paths traces blkIdx a b hlt)
      (fun fc6Idx hlt => onlineFc6Val_paths traces fc6Idx hlt)
      coreTuple core startState (traces.map (·.edge))
      (fun e he => by obtain ⟨tr, _, rfl⟩ := List.mem_map.mp he; exact tr.edge_mem)
      cycle_closed
      (by
        have hCons := (multi_excision_telescoping_conservation D hT.1 E W P.cp
          (buildK4GlobalDualWeights_wL D cert P)
          (buildK4GlobalDualWeights_wR D cert P) hBal).1
        have hSumFaces :
            (∑ f ∈ E.survivingFaces, dualFaceWeight W f) ≤
            (∑ f ∈ dddFaces D, Ophys.faceVal (faceIdxOf f)) +
            ((traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces).map
              fun f => Ophys.faceVal (faceIdxOf f)).sum := by
          have hSplit := Finset.sum_sdiff hDddSurv (f := dualFaceWeight W)
          rw [← hSplit]
          have h1 : (∑ f ∈ dddFaces D, dualFaceWeight W f) ≤
              ∑ f ∈ dddFaces D, Ophys.faceVal (faceIdxOf f) :=
            Finset.sum_le_sum fun f hf => hFaceVal f (hDddSurv hf)
          have h2 : (∑ f ∈ E.survivingFaces \ dddFaces D, dualFaceWeight W f) ≤
              ∑ f ∈ E.survivingFaces \ dddFaces D, Ophys.faceVal (faceIdxOf f) :=
            Finset.sum_le_sum fun f hf => hFaceVal f (Finset.mem_sdiff.mp hf).1
          have h3 : (∑ f ∈ E.survivingFaces \ dddFaces D, Ophys.faceVal (faceIdxOf f)) =
              ((traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces).map
                fun f => Ophys.faceVal (faceIdxOf f)).sum := by
            rw [(faces_perm.map (fun f => Ophys.faceVal (faceIdxOf f))).sum_eq,
              ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            rfl
          linarith only [hSplit, h1, h2, h3]
        have hSumBnds :
            (∑ i : Fin cert.B0, dualStepBoundaryWeight W (E.blocks i).startIdx
              (E.blocks i).stepLen (eq17LeftWeight E.cutBit P.cp i)
              (eq17RightWeight E.cutBit P.cp i)) ≤
            ((traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds).map
              fun i => Ophys.bndVal (bndIdxOf i)).sum := by
          have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin cert.B0)))
            (fun i _ => hBndVal i)
          have h2 : (∑ i : Fin cert.B0, Ophys.bndVal (bndIdxOf i)) =
              ((traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds).map
                fun i => Ophys.bndVal (bndIdxOf i)).sum := by
            rw [(bnds_perm.map (fun i => Ophys.bndVal (bndIdxOf i))).sum_eq,
              ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            rfl
          linarith only [h1, h2]
        have hSumPads :
            (∑ i : Fin cert.B0, (E.blocks i).padWeight) ≤
            ((traces.flatMap fun tr => tr.directPads).map
              fun i => Ophys.padVal (padIdxOf i)).sum := by
          have hSub : (∑ i : Fin cert.B0, (E.blocks i).padWeight) =
              ∑ i ∈ excisedLeafPadBlocks E, (E.blocks i).padWeight := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro i _ hi
            cases hb : E.blocks i with
            | ordinary _ | singleEar _ _ | forwardQuad _ _ | backwardQuad _ _ =>
              simp [K4ExcisionBlock.padWeight]
            | leaf4 _ _ | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
              exfalso; apply hi
              rw [excisedLeafPadBlocks, Finset.mem_filter]
              exact ⟨Finset.mem_univ i, by simp [blockIsLeafPad, hb]⟩
          rw [hSub]
          have h1 := Finset.sum_le_sum hPadVal
          have h2 : (∑ i ∈ excisedLeafPadBlocks E, Ophys.padVal (padIdxOf i)) =
              ((traces.flatMap fun tr => tr.directPads).map
                fun i => Ophys.padVal (padIdxOf i)).sum := by
            rw [(pads_perm.map (fun i => Ophys.padVal (padIdxOf i))).sum_eq,
              ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            rfl
          linarith only [hSub, h1, h2]
        have hSumEdges :
            ((traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces).map
              fun f => Ophys.faceVal (faceIdxOf f)).sum +
            ((traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds).map
              fun i => Ophys.bndVal (bndIdxOf i)).sum +
            ((traces.flatMap fun tr => tr.directPads).map
              fun i => Ophys.padVal (padIdxOf i)).sum +
            (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum * Real.pi +
            (((traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum : Int) : ℝ) / (S : ℝ) +
            ((traces.filter fun tr => tr.edge.cXb0).length : ℝ) *
              (((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ)) +
            ((traces.filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length : ℝ) *
              (((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ)) ≤
            ((traces.map (·.edge)).map
              (evalK4EdgeReal cert Ophys.faceVal Ophys.bndVal Ophys.padVal
                (onlinePsiVal traces) (onlineFc6Val traces))).sum := by
          rw [list_sum_flatMap_r, list_sum_flatMap_r, list_sum_flatMap_r, List.map_map]
          have hMulPi : (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum * Real.pi =
              (traces.map fun tr => ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi).sum := by
            have haux : ∀ l : List (K4OnlineTrace D cert E P Ophys faceIdxOf bndIdxOf padIdxOf),
                (l.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum * Real.pi =
                (l.map fun tr => ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi).sum := by
              intro l; induction l with
              | nil => simp
              | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith
            exact haux traces
          have hDivS : (((traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum : Int) : ℝ) / (S : ℝ) =
              (traces.map fun tr => ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ)).sum := by
            have haux : ∀ l : List (K4OnlineTrace D cert E P Ophys faceIdxOf bndIdxOf padIdxOf),
                (((l.map fun tr => tr.edge.extraConst + tr.blockConst).sum : Int) : ℝ) / (S : ℝ) =
                (l.map fun tr => ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ)).sum := by
              intro l; induction l with
              | nil => simp
              | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
            exact haux traces
          rw [hMulPi, hDivS,
            ← list_sum_ite_eq_filter_len traces (fun tr => tr.edge.cXb0),
            ← list_sum_ite_eq_filter_len traces (fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0)]
          simp only [← list_map_add_r]
          exact list_sum_map_le traces _ _ (fun tr htr => online_evalEdge_lower traces htr)
        have hN2Term :
            (∑ v ∈ DeepSites D, (n2Of v : ℝ) * (((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ))) =
            ((traces.filter fun tr => tr.edge.cXb0).length : ℝ) *
              (((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ)) := by
          by_cases h0 : cert.mu2Lo = 0 ∧ cert.mu2Hi = 0
          · simp [h0.1, h0.2]
          · have hOr : cert.mu2Lo ≠ 0 ∨ cert.mu2Hi ≠ 0 := by tauto
            rw [n2_count_eq hOr, Nat.cast_sum, Finset.sum_mul]
        have hN3Term :
            (∑ v ∈ DeepSites D, (n3Of v : ℝ) * (((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ))) =
            ((traces.filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length : ℝ) *
              (((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ)) := by
          by_cases h0 : cert.mu3Lo = 0 ∧ cert.mu3Hi = 0
          · simp [h0.1, h0.2]
          · have hOr : cert.mu3Lo ≠ 0 ∨ cert.mu3Hi ≠ 0 := by tauto
            rw [n3_count_eq hOr, Nat.cast_sum, Finset.sum_mul]
        have hN23Sum :
            0 ≤ ∑ v ∈ DeepSites D,
              ((n2Of v : ℝ) * (((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ)) +
               (n3Of v : ℝ) * (((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ)) +
               ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
                 (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ)) := by
          refine Finset.sum_nonneg fun v hv => ?_
          have hInt := n23_slack v hv
          have hReal : (0 : ℝ) ≤ (((cert.mu2Lo - cert.mu2Hi) * (n2Of v : Int) +
              (cert.mu3Lo - cert.mu3Hi) * (n3Of v : Int) +
              evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
                (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ) :=
            div_nonneg (by exact_mod_cast hInt) (le_of_lt S_pos_real)
          calc (0 : ℝ) ≤ _ := hReal
            _ = _ := by push_cast; ring
        have hEarNonneg :
            (cert.sMin : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) ≤
            (sCount : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) := by
          cases hex : cert.exactS with
          | true => simp only [hex, ↓reduceIte] at ear_count_guard; rw [ear_count_guard]
          | false =>
            simp only [hex, Bool.false_eq_true, ↓reduceIte] at ear_count_guard
            have hL0 : 0 ≤ cert.lamEar := hG.exactS_false hex
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast ear_count_guard)
              (div_nonneg (by exact_mod_cast hL0) (le_of_lt S_pos_real))
        have hTrigNonneg :
            (cert.lamG : ℝ) / (S : ℝ) ≤ (nTrig : ℝ) * ((cert.lamG : ℝ) / (S : ℝ)) := by
          by_cases hg : cert.gThrPrice = 0
          · simp [hG.gThr_zero hg]
          · have hgPos : 0 < cert.gThrPrice := by omega
            have h1 : 1 ≤ nTrig := trig_count_guard hgPos
            have hL0 : 0 ≤ cert.lamG := hG.gThr_pos hgPos
            calc (cert.lamG : ℝ) / (S : ℝ) = 1 * ((cert.lamG : ℝ) / (S : ℝ)) := by ring
              _ ≤ (nTrig : ℝ) * ((cert.lamG : ℝ) / (S : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast h1)
                  (div_nonneg (by exact_mod_cast hL0) (le_of_lt S_pos_real))
        have hC2Nonneg :
            (if cert.maxC2 then (c2Count : ℝ) * ((cert.M2 : ℝ) / (S : ℝ)) else 0) ≤
            (if cert.maxC2 then (cert.M2 : ℝ) / (S : ℝ) else 0) := by
          cases hmc : cert.maxC2 with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            by_cases hc0 : c2Count = 0
            · rw [hc0]; simp only [Nat.cast_zero, zero_mul]
              exact div_nonneg (Int.cast_nonneg_iff.mpr (c2_price_guard hmc hc0)) (le_of_lt S_pos_real)
            · have hc1 : c2Count = 1 := by
                have := c2_le_one hmc; omega
              rw [hc1]; simp
        have hConstR :
            (((traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum : Int) : ℝ) / (S : ℝ) =
            -((cert.K : ℝ) * ((cert.A : ℝ) / (S : ℝ)) +
              (cert.B0 : ℝ) * ((cert.Bp : ℝ) / (S : ℝ)) +
              (2 * (cert.d : ℝ) - 2 - ((dddFaces D).card : ℝ)) * ((cert.Cs : ℝ) / (S : ℝ)) +
              (mBudget : ℝ) / (S : ℝ) +
              (cert.a : ℝ) * ((cert.Leaf : ℝ) / (S : ℝ)) +
              (cert.e2 : ℝ) * ((cert.Me2 : ℝ) / (S : ℝ)) +
              (if cert.maxC2 then (c2Count : ℝ) * ((cert.M2 : ℝ) / (S : ℝ)) else 0) +
              ∑ v ∈ DeepSites D,
                ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
                 2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)))) +
            (sCount : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) +
            (nTrig : ℝ) * ((cert.lamG : ℝ) / (S : ℝ)) := by
          rw [const_balance]
          cases cert.maxC2 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_mul,
              Int.cast_neg, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero,
              add_div, Finset.sum_div, mul_div_assoc, neg_div, zero_div]
        have hWL : W.L = (cert.L : ℝ) / (cert.den : ℝ) := buildK4GlobalDualWeights_L D cert P
        have hAngR :
            (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum * Real.pi =
            -2 * Real.pi * (∑ s ∈ E.survivingShell, W.p s) := by
          rw [shell_angle_sum]; ring
        have hN23Split :
            (∑ v ∈ DeepSites D,
              ((n2Of v : ℝ) * (((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ)) +
               (n3Of v : ℝ) * (((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ)) +
               ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
                 (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ))) =
            (∑ v ∈ DeepSites D, (n2Of v : ℝ) * (((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ))) +
            (∑ v ∈ DeepSites D, (n3Of v : ℝ) * (((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ))) +
            (∑ v ∈ DeepSites D, ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
              (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ)) := by
          simp [Finset.sum_add_distrib]
        have hBgtEq : evalK4BudgetReal cert (dddFaces D).card =
            (cert.K : ℝ) * ((cert.A : ℝ) / (S : ℝ)) +
            (cert.B0 : ℝ) * ((cert.Bp : ℝ) / (S : ℝ)) +
            (2 * (cert.d : ℝ) - 2 - ((dddFaces D).card : ℝ)) * ((cert.Cs : ℝ) / (S : ℝ)) +
            (if cert.useIntCore then
              (cert.dCoreByF.getD ((dddFaces D).card - cert.fLo) 0 : ℝ) / (S : ℝ)
            else
              (if 0 < cert.fHi then ((dddFaces D).card : ℝ) * ((cert.Fd : ℝ) / (S : ℝ)) else 0) +
              (cert.d : ℝ) * ((cert.Dd : ℝ) / (S : ℝ))) +
            (if cert.mTau then 0 else (cert.e1 : ℝ) * ((cert.M : ℝ) / (S : ℝ))) +
            (cert.a : ℝ) * ((cert.Leaf : ℝ) / (S : ℝ)) +
            (cert.e2 : ℝ) * ((cert.Me2 : ℝ) / (S : ℝ)) +
            (if cert.maxC2 then (cert.M2 : ℝ) / (S : ℝ) else 0) -
            (cert.sMin : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) -
            (cert.lamG : ℝ) / (S : ℝ) -
            2 * Real.pi * ((cert.L : ℝ) / (cert.den : ℝ)) := by
          unfold evalK4BudgetReal; dsimp only; ring
        rw [hBgtEq]
        rw [← hCons, hWL]
        have hXYN :
            (∑ v ∈ DeepSites D,
              ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
               2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
               ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
                 (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ))) =
            (∑ v ∈ DeepSites D,
              ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
               2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)))) +
            (∑ v ∈ DeepSites D,
              ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
                (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ)) := by
          simp [Finset.sum_add_distrib]
        have hE := hSumEdges
        rw [hAngR, hConstR, ← hN2Term, ← hN3Term] at hE
        rw [show -2 * Real.pi * (∑ s ∈ E.survivingShell, W.p s) =
            -(2 * Real.pi * (∑ s ∈ E.survivingShell, W.p s)) by ring] at hE
        have hN23 := hN23Sum
        rw [hN23Split] at hN23
        have hCore' := hCoreDdd
        rw [hXYN] at hCore'
        have hFin := dual_step_combine (xL := 2 * Real.pi * ((cert.L : ℝ) / (cert.den : ℝ)))
          hSumFaces hSumBnds hSumPads hE hN23 hEarNonneg hTrigNonneg hC2Nonneg hCore'
        refine le_trans hFin (le_of_eq ?_)
        ring)
  exact k4_physical_slice_excluded D hT hchk R hNotExcl

/-! ### 2C. Direct Finite-Domain Consumer for `K4OnlineTransitionComplete` -/

/-- Helper: build `K4OnlineTrace` for step `A2` (`xb ∈ {0, 1, 2}`) directly from
the finite-domain `K4OnlineTransitionComplete` (including `Psi`-block path witness
construction via `FlowDuality.k4_psi_block_path_le`). -/
private theorem online_eval_fc6_path_witness
    {fc : K4FactoredC6Cert}
    (hnonempty : ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty))
    (m : Nat) (hLen : fc.stepLayers.size = m - 1) (hmPos : 1 ≤ m)
    (stateAt : Nat → Nat) (weightAt : Nat → Int)
    (hInit : (stateAt 0, weightAt 0) ∈ fc.initWeights.toList)
    (hw0 : fc.halfNeg < weightAt 0)
    (hStep : ∀ t < m - 1,
      (stateAt t, stateAt (t + 1), weightAt (t + 1)) ∈ (fc.stepLayers.getD t #[]).toList ∧
      fc.halfNeg < weightAt (t + 1)) :
    ∃ cw : K4FactoredC6PathWitness fc,
      cw.weight = ((List.range m).map weightAt).sum := by
  let steps : List (Nat × Nat × Int) :=
    (List.range (m - 1)).map fun t => (stateAt t, stateAt (t + 1), weightAt (t + 1))
  have hstepsLen : steps.length = fc.stepLayers.size := by simp [steps, hLen]
  have hmem : ∀ (t : Nat) (ht : t < steps.length),
      steps[t] ∈ (fc.stepLayers.getD t #[]).toList ∧ fc.halfNeg < steps[t].2.2 := by
    intro t ht
    have htm : t < m - 1 := by simpa [steps] using ht
    simpa [steps] using hStep t htm
  have hwalk : steps.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none)
      (some (stateAt 0)) = some (stateAt (m - 1)) := by
    have haux : ∀ k ≤ m - 1,
        ((List.range k).map fun t => (stateAt t, stateAt (t + 1), weightAt (t + 1))).foldl
          (fun cur e => if cur == some e.1 then some e.2.1 else none)
          (some (stateAt 0)) = some (stateAt k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
        simp
    exact haux (m - 1) le_rfl
  let cw : K4FactoredC6PathWitness fc := {
    hNonempty := hnonempty
    s0 := stateAt 0
    w0 := weightAt 0
    hInit := hInit
    hw0 := hw0
    steps := steps
    sEnd := stateAt (m - 1)
    hLen := hstepsLen
    hMem := hmem
    hWalk := hwalk
  }
  refine ⟨cw, ?_⟩
  change weightAt 0 + (steps.map fun e => e.2.2).sum = ((List.range m).map weightAt).sum
  have hrange : List.range m = 0 :: (List.range (m - 1)).map (· + 1) := by
    cases m with
    | zero => omega
    | succ k => simp [List.range_succ_eq_map]
  rw [hrange, List.map_cons, List.sum_cons, List.map_map]
  simp [List.map_map, Function.comp_def]

/-- Helper: build `K4PsiPathWitness` from `ddsChain` of length ≥ 2 and `a2_psi_complete`
stage edges, deriving reachability automatically from `FlowDuality.k4_psi_block_path_le`. -/
private theorem online_eval_psi_path_witness
    {blk : K4PsiBlock} (hchk : checkK4PsiBlock blk = true)
    (len : Nat) (hLen : 2 ≤ len)
    (tauAt : Nat → Nat) (wAt : Nat → Int)
    (hFirst : (tauAt 0, tauAt 1, wAt 0) ∈ blk.firstEdges.toList)
    (hMid : ∀ r, 1 ≤ r → r + 1 < len → (tauAt r, tauAt (r + 1), wAt r) ∈ blk.midEdges.toList)
    (hLast : (tauAt (len - 1), tauAt len, wAt (len - 1)) ∈ blk.lastEdges.toList) :
    blk.halfNeg < matGet blk.matD (tauAt 0) (tauAt len) blk.halfNeg ∧
    ∃ pw : K4PsiPathWitness blk (tauAt 0) (tauAt len),
      pw.weight = ((List.range len).map wAt).sum := by
  let midPath : List (Nat × Nat × Int) :=
    (List.range (len - 2)).map fun k => (tauAt (k + 1), tauAt (k + 2), wAt (k + 1))
  have hMidMem : ∀ p ∈ midPath, p ∈ blk.midEdges.toList := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hkLt : k < len - 2 := List.mem_range.mp hk
    exact hMid (k + 1) (by omega) (by omega)
  have hWalk : midPath.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none)
      (some (tauAt 1)) = some (tauAt (len - 1)) := by
    have haux : ∀ m ≤ len - 2,
        ((List.range m).map fun k => (tauAt (k + 1), tauAt (k + 2), wAt (k + 1))).foldl
          (fun cur e => if cur == some e.1 then some e.2.1 else none)
          (some (tauAt 1)) = some (tauAt (m + 1)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
        simp
    simpa [show len - 2 + 1 = len - 1 by omega] using haux (len - 2) le_rfl
  have hReach := (k4_psi_block_path_le hchk hFirst hMidMem hWalk hLast).1
  let pw : K4PsiPathWitness blk (tauAt 0) (tauAt len) := {
    u := tauAt 1
    v := tauAt (len - 1)
    wFirst := wAt 0
    wLast := wAt (len - 1)
    midPath := midPath
    hFirst := hFirst
    hMid := hMidMem
    hWalk := hWalk
    hLast := hLast
  }
  refine ⟨hReach, pw, ?_⟩
  change wAt 0 + (midPath.map fun e => e.2.2).sum + wAt (len - 1) =
    ((List.range len).map wAt).sum
  have hsplit1 : List.range len = List.range (len - 1) ++ [len - 1] := by
    have h1 : len = (len - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact List.range_succ
  have hsplit2 : List.range (len - 1) = 0 :: (List.range (len - 2)).map (· + 1) := by
    have h1 : len - 1 = (len - 2) + 1 := by omega
    conv_lhs => rw [h1]
    exact List.range_succ_eq_map
  rw [hsplit1, hsplit2, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  simp only [midPath, List.map_map, Function.comp_def, List.map_singleton, List.sum_singleton]

private theorem k4CorridorDecomp_psi_mid_face_eq
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length) :
    ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)) ∈ CD.ddsVerts j ∧
    ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)) ∈ CD.ddsVerts j :=
  ⟨List.getElem_mem _, List.getElem_mem _⟩

private theorem list_sum_range_int_eq (m : Nat) (f : Nat → Int) :
    ((List.range m).map f).sum = ∑ r ∈ Finset.range m, f r := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem list_sum_map_cast_int {α : Type} (l : List α) (f : α → Int) :
    ((l.map f).sum : ℝ) / (S : ℝ) = (l.map fun x => (f x : ℝ) / (S : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]

private theorem list_map_sub_int_s {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_map_add_int_s {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_map_mul_const_int_s {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_finRange_eq_sum_univ_int {n : Nat} (f : Fin n → Int) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Fin.sum_univ_def]

private theorem sum_finRange_eq_sum_univ_nat {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Fin.sum_univ_def]

private theorem list_flatMap_length {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem list_filter_length_flatMap_s {α β : Type} (l : List α) (f : α → List β)
    (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun x => ((f x).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

private theorem finset_filter_card_of_perm_list_s {α : Type} [DecidableEq α]
    (l : List α) (s : Finset α) (p : α → Bool) (hp : l.Perm s.toList) :
    (l.filter p).length = (s.filter fun x => p x = true).card := by
  have h1 : (l.filter p).Perm (s.toList.filter p) := hp.filter p
  rw [h1.length_eq, ← Finset.length_toList]
  have h2 : (s.toList.filter p).Perm (s.filter fun x => p x = true).toList := by
    rw [List.perm_ext_iff_of_nodup ((Finset.nodup_toList s).filter _) (Finset.nodup_toList _)]
    intro x; simp [List.mem_filter, Finset.mem_filter]
  exact h2.length_eq

/-- Clean helper capturing the exact finite-domain corridor obligations for
`k4Online_slice_excluded_of_excised` (supports `mTau ∈ {false, true}`,
all `xb ∈ {0, 1, 2}`, and both unfactored and factored `C6` double-pocket steps). -/
structure K4OnlineCorridorDomain
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert)
    (sch : K4AutomatonSchema) (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E) : Prop where
  pTau_eq : cert.pTau = env.certPTau
  X_eq : cert.X = env.certX
  Y_eq : cert.Y = env.certY
  Z_eq : cert.Z = env.certZ
  pTau_sz_eq_X : cert.pTau.size = cert.X.size
  pTau_sz_eq_Y : cert.pTau.size = cert.Y.size
  psiBlocks_eq : cert.psiBlocks = env.psiBlks
  isD1Prune_false : 1 < cert.d → env.isD1Prune = false
  a3Ear2_fac_faceSlots_empty : env.p.factoredC6 = 1 →
    ∀ s1 s2 tau orient gT gM ck pL pR,
      (sch.a3Ear2Slots s1 s2 tau orient gT gM [] pL pR).1 =
      (sch.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1
  tauAll_eq_imp_eq : ∀ i j : Nat, i < cert.pTau.size → j < cert.pTau.size →
    env.tauAll.getD i default = env.tauAll.getD j default → i = j
  condC_mem : cert.useIntCore = false → ∀ v ∈ DeepSites D,
    (env.tauAll.getD (P.tauOf v) default,
      deepDssCount D v, deepBranchCount D v, deepDddCount D v) ∈ condCItems env
  intCore_mem : cert.useIntCore = true →
    ∃ (ct : IntCoreTuple) (r : ICRow),
      ct.dddFaces = (dddFaces D).card ∧
      r ∈ intCoreItems env ∧
      r.toIntCoreTuple = ct ∧
      r.fv = (dddFaces D).card ∧
      List.Perm (r.dddFs.toList.map env.faceSlotOf) ((dddFaces D).toList.map (schemaFaceIdxOf CD P sch)) ∧
      (∀ i < cert.d, ∃ v ∈ DeepSites D,
        r.taus.getD i default = env.tauAll.getD (P.tauOf v) default ∧
        r.tVec.getD i 0 = deepDssCount D v ∧
        r.bVec.getD i 0 = deepBranchCount D v) ∧
      (∑ i ∈ Finset.range cert.d,
        (((-2 * (cert.pTau.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ)) /
          (cert.den : ℝ)) * Real.pi +
         (r.tVec.getD i 0 : ℝ) *
           ((cert.X.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
         2 * (r.bVec.getD i 0 : ℝ) *
           ((cert.Y.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
         ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
           (r.tVec.getD i 0) (r.bVec.getD i 0) : Int) : ℝ) / (S : ℝ))) =
      -2 * Real.pi * (∑ v ∈ DeepSites D, (buildK4GlobalDualWeights D cert P).p v) +
      ∑ v ∈ DeepSites D,
        ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
         2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
         ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
           (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ)) ∧
      (∀ i < cert.d, ∀ ti < cert.pTau.size,
        env.tauAll.getD ti default = r.taus.getD i default →
        env.tauAll.toList.idxOf (r.taus.getD i default) = ti) ∧
      (cert.mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
        (if isXb0 then 2 else 1) ≤ deepDssCount D v →
        sch.mAlphaIdxOf (P.tauOf v) isXb0 < cert.mAlphaList.size ∧
        mAlphaAdmissible env.p.degCap (sch.mAlphaIdxOf (P.tauOf v) isXb0) r = true) ∧
      (ct ∉ cert.exclCoreTuples)
  a1_in_items : ∀ j : Fin CD.R,
    let s := DPState.ofShellSig (CD.core_sig j)
    let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    let pat := cutPatFromKinds s.isLp s.gL ck pL pR
    (corridorPbIn CD j, s, CD.gbPrev j, CD.gbNext j, pat,
      env.tauAll.getD (P.tauOf (CD.deepLeft j)) default) ∈ a1Items env
  a2_xb0_in_items : ∀ j : Fin CD.R, (CD.core_sig j).xb = 0 →
    let s := DPState.ofShellSig (CD.core_sig j)
    let pR := cutPairAt E (CD.stepStartPos j)
    (corridorPbIn CD j, s, CD.gbNext j,
      env.tauAll.getD (P.tauOf (CD.deepLeft j)) default,
      pairIdxOf env.c.pairs (cutPairToPair pR)) ∈ a2Xb0Items env ∧
    pairToCutPair (env.c.pairs.getD (pairIdxOf env.c.pairs (cutPairToPair pR)) (0, 0)) = pR
  a2_xb1_in_items : ∀ j : Fin CD.R, (CD.core_sig j).xb = 1 →
    let s := DPState.ofShellSig (CD.core_sig j)
    let pR := cutPairAt E (CD.stepStartPos j)
    (corridorPbIn CD j, s, CD.gbNext j,
      env.tauAll.getD (P.tauOf (CD.deepLeft j)) default,
      env.tauAll.getD (P.tauOf (CD.deepRight j)) default,
      pairIdxOf env.c.pairs (cutPairToPair pR)) ∈ a2Xb1Items env ∧
    pairToCutPair (env.c.pairs.getD (pairIdxOf env.c.pairs (cutPairToPair pR)) (0, 0)) = pR
  a2_psi_in_items : ∀ j : Fin CD.R, (CD.core_sig j).xb = 2 →
    let s := DPState.ofShellSig (CD.core_sig j)
    let pR := cutPairAt E (CD.stepStartPos j)
    (corridorPbIn CD j, s, CD.gbNext j, P.tauOf (CD.deepLeft j), P.tauOf (CD.deepRight j),
      pairIdxOf env.c.pairs (cutPairToPair pR)) ∈ a2PsiItems env ∧
    (∀ v ∈ CD.ddsVerts j, P.tauOf v < env.c.nT ∧
      env.tauBnd.getD (P.tauOf v) default = env.tauAll.getD (P.tauOf v) default) ∧
    pairToCutPair (env.c.pairs.getD (pairIdxOf env.c.pairs (cutPairToPair pR)) (0, 0)) = pR
  a3_in_items : ∀ j : Fin CD.R,
    match CD.step j with
    | .directSSO _ =>
      let s1 := DPState.ofShellSig (CD.core_sig j)
      let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      let pR := cutPairAt E (CD.stepStartPos j)
      (corridorPbOut CD j, s1, s2,
        env.tauAll.getD (P.tauOf (CD.deepRight j)) default,
        pairIdxOf env.c.pairs (cutPairToPair pR)) ∈ a3Items env ∧
      pairToCutPair (env.c.pairs.getD (pairIdxOf env.c.pairs (cutPairToPair pR)) (0, 0)) = pR
    | .singlePocket _ tipSig _ _ _ _ fanB _ =>
      env.c.allowS1 = true ∧
      let s1 := DPState.ofShellSig (CD.core_sig j)
      let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      let tip := DPState.ofShellSig tipSig
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      let pat := cutPatFromKinds tip.isLp tip.gL ck pL pR
      (corridorPbOut CD j, s1, s2, tip, pat,
        env.tauAll.getD (P.tauOf (CD.deepRight j)) default) ∈ a3EarItems env
    | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
      env.c.maxC2 = true ∧
      let s1 := DPState.ofShellSig (CD.core_sig j)
      let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      if env.p.factoredC6 == 1 then
        ∃ (idx : Nat) (hidx : idx < entries.length),
          (corridorPbOut CD j, idx, env.tauAll.getD (P.tauOf (CD.deepRight j)) default) ∈
            a3Ear2FacItems env entries ∧
          let ent := entries[idx]'hidx
          ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
          pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)) = pL ∧
          pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)) = pR ∧
          let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
          pL.2 = cb.getD 0 false ∧
          pR.1 = cb.getD (gT + gM - 1) false ∧
          (ck.filter (· == .ear1)).length ≤ cert.e1 ∧
          (ck.filter (· == .quad2)).length ≤ cert.e2 ∧
          (cert.e1 + cert.e2 = 1 →
            (pL.1 = true → pL.2 = false ∧
              (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length = 0) ∧
            (pR.2 = true → pR.1 = false ∧ pL.1 = false ∧
              (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length = 0) ∧
            (∀ t < gT + gM - 1, ¬(cb.getD t false = true ∧ cb.getD (t + 1) false = true))) ∧
          (∀ t < gT + gM,
            let bp := if t == 0 then (if pL.1 then 1 else 0)
                      else (if cb.getD (t - 1) false then 1 else 0)
            let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                      else (if pR.2 then 1 else 0)
            (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
              fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
      else
        (corridorPbOut CD j, s1, s2, orient, gT, gM, cutPatFromKinds false 0 ck pL pR,
          env.tauAll.getD (P.tauOf (CD.deepRight j)) default) ∈ a3Ear2UnfacItems env
  dds_slots_aligned : ∀ (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length),
    let stage : Nat :=
      if (CD.ddsChain j).length = 1 then 0
      else if r = 0 then 1
      else if r + 1 = (CD.ddsChain j).length then 3
      else 2
    let ta := P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))
    let tb := P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))
    schemaFaceIdxOf CD P sch ((CD.ddsChain j)[r]'hr) = sch.ddsSlot (CD.core_sig j) stage ta tb
  a1_slots_aligned : ∀ j : Fin CD.R,
    let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    let (fIdxs, bIdxs, pIdxs) := sch.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR
    (CD.coreFanFaces j).map (schemaFaceIdxOf CD P sch) = fIdxs ∧
    (CD.coreFanBnds j).map (schemaBndIdxOf CD P sch) = bIdxs ∧
    (CD.coreFanPads j).map (schemaPadIdxOf CD P sch) = pIdxs
  step_slots_aligned : ∀ j : Fin CD.R,
    let s1 := CD.core_sig j
    let s2 := CD.core_sig (finRotate CD.R j)
    let tau := P.tauOf (CD.deepRight j)
    let pL := cutPairAt E (CD.stepStartPos j)
    let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
    match CD.step j with
    | .directSSO fSso =>
        let (fDss, fSsoS) := sch.a3Slots s1 s2 tau
        schemaFaceIdxOf CD P sch (CD.dssFace j) = fDss ∧
        schemaFaceIdxOf CD P sch fSso = fSsoS
    | .singlePocket _ tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let (fIdxs, bIdxs, pIdxs) := sch.a3EarSlots s1 s2 tau tipSig ck pL pR
        ((CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map (schemaFaceIdxOf CD P sch)) = fIdxs ∧
        fanB.map (schemaBndIdxOf CD P sch) = bIdxs ∧
        fanP.map (schemaPadIdxOf CD P sch) = pIdxs
    | .doublePocket orient _ _ gT gM _ f1 f2 s1f s2f s3f fanF fanB =>
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let (fIdxs, bIdxs) := sch.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR
        ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map (schemaFaceIdxOf CD P sch)) = fIdxs ∧
        fanB.map (schemaBndIdxOf CD P sch) = bIdxs
  padBlocks_perm :
    ((List.finRange CD.R).flatMap fun j => CD.coreFanPads j ++ (CD.step j).fanPads).Perm
      (excisedLeafPadBlocks E).toList
  a3_ear2_fac_zero_pads : ∀ j : Fin CD.R,
    match CD.step j with
    | .doublePocket .. => (CD.step j).fanPads = []
    | _ => True
  a3_ear2_g_pos : ∀ j : Fin CD.R,
    match CD.step j with
    | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => 1 ≤ gT + gM
    | _ => True
  cert_allowS1_eq : cert.allowS1 = env.c.allowS1
  cert_maxC2_eq : cert.maxC2 = env.c.maxC2

/-- **Evaluator-Agnostic Online Corridor Exclusion Theorem (`K4OnlineTransitionComplete`)**:
directly consumes the finite-domain 10-clause `Bridges.FlowDualityOnline.K4OnlineTransitionComplete`
and ANY `CertifiedK2Oracle` (including `Bridges.FlowDualityOnline.sliceCertifiedK2Oracle`),
builds `K4PhysicalRealization` via `K4PhysicalRealization.ofCertifiedPaths`
(with automatic `Psi`-block reachability via `k4_psi_block_path_le` and factored-`C6`
paths via `k4_factored_c6_path_le`), and deduces `False` via `k4_physical_slice_excluded`. -/
private theorem list_sum_div_int_r (l : List Nat) (f : Nat → Int) (den : Int) :
    (((l.map f).sum : Int) : ℝ) / (den : ℝ) = (l.map fun t => (f t : ℝ) / (den : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]

private theorem cutKind_mPen_sum (cert : K4SliceCert) (l : List K4CutKind) :
    (l.map fun k => k.mPen cert).sum =
      ((l.filter (· == .ear1)).length : Int) * cert.M +
      ((l.filter (· == .quad2)).length : Int) * cert.Me2 := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases k with
    | ord =>
      simp only [List.filter_cons, K4CutKind.mPen,
        show (K4CutKind.ord == K4CutKind.ear1) = false from rfl,
        show (K4CutKind.ord == K4CutKind.quad2) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, zero_add]
    | ear1 =>
      simp only [List.filter_cons, K4CutKind.mPen, beq_self_eq_true,
        show (K4CutKind.ear1 == K4CutKind.quad2) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    | quad2 =>
      simp only [List.filter_cons, K4CutKind.mPen,
        show (K4CutKind.quad2 == K4CutKind.ear1) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring

private theorem k4Online_a3_ear2_fac_trace
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {Ophys : K4PhysicalOracleCert D cert}
    {O : CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds}
    {sch : K4AutomatonSchema} {env : SliceEnv} {entries : List Fc6PortEntry}
    {CD : K4CorridorDecomp D cert E}
    (hOnline : K4OnlineTransitionComplete cert sch env entries)
    (_hPShell : K4PShellAligned D cert E P sch CD)
    (hCompat : K4SchemaOracleCompat D E P O sch CD)
    (hDom : K4OnlineCorridorDomain D cert E P sch env entries CD)
    (hOracleBnd : ∀ idx < cert.bndBounds.size,
      Ophys.bndVal idx ≤ (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ))
    (j : Fin CD.R) (orient : K4Ear2Orient) (sT sM : Fin D.m) (gT gM : Nat)
    (hgT : 1 ≤ gT) (f1 f2 s1f s2f s3f : D.Face) (fanF : List D.Face) (fanB : List (Fin cert.B0))
    (hst : CD.step j = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB)
    (hZeroP : (CD.step j).fanPads = [])
    (hGPos : 1 ≤ gT + gM)
    (hLen : fanB.length = gT + gM)
    (hPS3 : P.pShell sT + P.pShell sM = (sch.pEar2Num orient gT gM : ℝ) / (cert.den : ℝ))
    (hFac : env.p.factoredC6 = 1)
    (hSlots3 :
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      let (fIdxs, bIdxs) := sch.a3Ear2Slots (CD.core_sig j) (CD.core_sig (finRotate CD.R j))
        (P.tauOf (CD.deepRight j)) orient gT gM ck pL pR
      ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map (schemaFaceIdxOf CD P sch)) = fIdxs ∧
      fanB.map (schemaBndIdxOf CD P sch) = bIdxs)
    (hIn3 :
      let s1 := DPState.ofShellSig (CD.core_sig j)
      let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      env.c.maxC2 = true ∧
      ∃ (idx : Nat) (hidx : idx < entries.length),
        (corridorPbOut CD j, idx, env.tauAll.getD (P.tauOf (CD.deepRight j)) default) ∈
          a3Ear2FacItems env entries ∧
        let ent := entries[idx]'hidx
        ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
        pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)) = pL ∧
        pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)) = pR ∧
        let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
        pL.2 = cb.getD 0 false ∧
        pR.1 = cb.getD (gT + gM - 1) false ∧
        (ck.filter (· == .ear1)).length ≤ cert.e1 ∧
        (ck.filter (· == .quad2)).length ≤ cert.e2 ∧
        (cert.e1 + cert.e2 = 1 →
          (pL.1 = true → pL.2 = false ∧
            (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length = 0) ∧
          (pR.2 = true → pR.1 = false ∧ pL.1 = false ∧
            (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length = 0) ∧
          (∀ t < gT + gM - 1, ¬(cb.getD t false = true ∧ cb.getD (t + 1) false = true))) ∧
        (∀ t < gT + gM,
          let bp := if t == 0 then (if pL.1 then 1 else 0)
                    else (if cb.getD (t - 1) false then 1 else 0)
          let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                    else (if pR.2 then 1 else 0)
          (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
            fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
              ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))) :
    ∃ tr : K4OnlineTrace D cert E P Ophys
        (schemaFaceIdxOf CD P sch) (schemaBndIdxOf CD P sch) (schemaPadIdxOf CD P sch),
      tr.edge.src = sch.stateId ⟨.l2, corridorPbOut CD j, CD.core_sig j,
        P.tauOf (CD.deepRight j), DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev cert.a (CD.core_sig (finRotate CD.R j)) (CD.step j), cutPairAt E (CD.stepStartPos j)⟩ ∧
      tr.edge.dst = sch.stateId ⟨.l0, corridorPbOut CD j, CD.core_sig (finRotate CD.R j),
        P.tauOf (CD.deepRight j), DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext cert.a (CD.core_sig j) (CD.step j), cutPairAt E (CD.coreStartPos (finRotate CD.R j))⟩ ∧
      tr.directFaces ++ tr.blockFaces = CD.dssFace j :: (CD.step j).nonDssFaces ∧
      tr.directBnds ++ tr.blockBnds = (CD.step j).fanBnds ∧
      tr.directPads = (CD.step j).fanPads ∧
      ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) =
        -2 * (((CD.step j).shellSites).map P.pShell).sum ∧
      tr.edge.cXb0 = false ∧
      tr.edge.extraConst + tr.blockConst =
        (if (CD.step j).isSinglePocket then cert.lamEar else 0) +
        (corridorTrigStep CD j : Int) * cert.lamG -
          (cert.X.getD (P.tauOf (CD.deepRight j)) 0 +
           ((CD.step j).shellSites.length : Int) * cert.A +
           ((CD.step j).fanBnds.length : Int) * cert.Bp +
           ((CD.step j).fanPads.length : Int) * cert.Leaf +
           corridorMCostA3 P sch CD j +
           (corridorNc2Of E (CD.step j).fanBnds : Int) * cert.Me2 +
           (if (CD.step j).isDoublePocket then cert.M2 else 0)) := by
  let fIdx := schemaFaceIdxOf CD P sch
  let bIdx := schemaBndIdxOf CD P sch
  let pIdx := schemaPadIdxOf CD P sch
  let s1 := DPState.ofShellSig (CD.core_sig j)
  let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  let ck := fanB.map fun i => blockCutKind (E.blocks i)
  obtain ⟨hMaxC2, idx, hidx, hMemFac, hs1Eq, hs2Eq, horEq, hgTEq, hgMEq,
    hpLiEq, hpRiEq, hcb0, hcbLast, hC1Le, hC2Le, hSingle, hNoUnder⟩ := hIn3
  obtain ⟨ti, htiLt, htiEq, hidxCert, hmem, hNonempty, hStepSz, hPathAll⟩ :=
    hOnline.a3_ear2_fac_complete (hDom.cert_maxC2_eq.trans hMaxC2) hFac
      (corridorPbOut CD j) idx (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) hMemFac hidx
  have htiP : ti = P.tauOf (CD.deepRight j) :=
    hDom.tauAll_eq_imp_eq ti (P.tauOf (CD.deepRight j))
      (by rw [hDom.pTau_sz_eq_X]; exact htiLt) (P.tau_lt _ (CD.deepRight_mem j)).1 htiEq
  rw [htiP] at hmem hPathAll
  set ent := entries[idx]'hidx
  set fc := cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩
  let cb : List Bool := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
  have hckLen : ck.length = ent.gT + ent.gM := by simp [ck, hLen, hgTEq, hgMEq]
  have hcbLen : cb.length = ent.gT + ent.gM := by simp [cb, hLen, hgTEq, hgMEq]
  have hcbEq : ∀ t < ent.gT + ent.gM,
      cb.getD t false = (ck.getD t .ord != .ord) := by
    intro t ht
    have htF : t < fanB.length := by omega
    simp [cb, ck, List.getD, List.getElem?_eq_getElem htF]
    cases blockCutKind (E.blocks fanB[t]) <;> simp
  obtain ⟨hInit, hw0, hSteps⟩ := hPathAll ck cb hckLen hcbLen hcbEq
    hC1Le hC2Le (by rwa [hpLiEq]) (by rw [hpRiEq, hgTEq, hgMEq]; exact hcbLast)
    (by intro h1
        have hS := hSingle h1
        rw [hpLiEq, hpRiEq]
        exact ⟨hS.1, hS.2.1, fun t ht => hS.2.2 t (by omega)⟩)
    (by intro t ht; simpa only [hpLiEq, hpRiEq, hgTEq, hgMEq] using hNoUnder t (by omega))
  let bIdxs := (sch.a3Ear2Slots ent.s1.toShellSig ent.s2.toShellSig
    (P.tauOf (CD.deepRight j)) ent.orient ent.gT ent.gM ck
    (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
    (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)))).2
  let c1At (t : Nat) : Nat := ((ck.take (t + 1)).filter (· == .ear1)).length
  let c2At (t : Nat) : Nat := ((ck.take (t + 1)).filter (· == .quad2)).length
  let bitAt (t : Nat) : Bool :=
    if t < cb.length then cb.getD t false
    else (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))).2
  let stateAt (t : Nat) : Nat :=
    fc6StateIdx cert.e1 cert.e2 (bitAt t) (bitAt (t + 1)) (c1At t) (c2At t)
  let weightAt (t : Nat) : Int :=
    cert.bndBounds.getD (bIdxs.getD t 0) 0 - (ck.getD t .ord).mPen cert
  obtain ⟨cw, hcwW⟩ := online_eval_fc6_path_witness hNonempty
    (ent.gT + ent.gM) hStepSz (by omega) stateAt weightAt hInit hw0 hSteps
  have hbIdxsAlign : fanB.map bIdx = bIdxs := by
    have h2 := hSlots3.2
    change fanB.map bIdx =
      (sch.a3Ear2Slots (CD.core_sig j) (CD.core_sig (finRotate CD.R j))
        (P.tauOf (CD.deepRight j)) orient gT gM ck pL pR).2 at h2
    rw [h2]; dsimp only [bIdxs, s1, s2]
    rw [hs1Eq, hs2Eq, horEq, hgTEq, hgMEq, hpLiEq, hpRiEq,
      DPState.toShellSig_ofShellSig, DPState.toShellSig_ofShellSig]
  have hBlkBound :
      (([] : List D.Face).map fun f => Ophys.faceVal (fIdx f)).sum +
      (fanB.map fun i => Ophys.bndVal (bIdx i)).sum +
      (-((corridorNc1Of E fanB : Int) * cert.M + (corridorNc2Of E fanB : Int) * cert.Me2) : Int) /
        (S : ℝ) ≤
      (cw.weight : ℝ) / (S : ℝ) := by
    have hBndLe : (fanB.map fun i => Ophys.bndVal (bIdx i)).sum ≤
        ((List.range (ent.gT + ent.gM)).map fun t =>
          (cert.bndBounds.getD (bIdxs.getD t 0) 0 : ℝ) / (S : ℝ)).sum := by
      have hListEq : fanB.map bIdx =
          (List.range (ent.gT + ent.gM)).map fun t => bIdxs.getD t 0 := by
        rw [hbIdxsAlign]
        have hlenB : bIdxs.length = ent.gT + ent.gM := by
          rw [← hbIdxsAlign, List.length_map, hLen, hgTEq, hgMEq]
        apply List.ext_getElem (by simp [hlenB])
        intro t ht1 _; simp [List.getD, List.getElem?_eq_getElem ht1]
      rw [show (fanB.map fun i => Ophys.bndVal (bIdx i)) = (fanB.map bIdx).map Ophys.bndVal from
        (List.map_map ..).symm, hListEq, List.map_map]
      refine list_sum_map_le _ _ _ fun t ht => ?_
      dsimp only [Function.comp_apply]
      have htLt : t < ent.gT + ent.gM := List.mem_range.mp ht
      have htF : t < fanB.length := by omega
      have hget : bIdxs.getD t 0 = bIdx (fanB[t]'htF) := by
        have hlenB : bIdxs.length = ent.gT + ent.gM := by
          rw [← hbIdxsAlign, List.length_map, hLen, hgTEq, hgMEq]
        have h1 : bIdxs.getD t 0 = bIdxs[t]'(by omega) := by
          simp only [List.getD, List.getElem?_eq_getElem (show t < bIdxs.length by omega),
            Option.getD_some]
        have h2 : (fanB.map bIdx)[t]'(by simp [htF]) = bIdxs[t]'(by omega) :=
          List.getElem_of_eq hbIdxsAlign _
        rw [h1, ← h2, List.getElem_map]
      rw [hget]
      exact hOracleBnd (bIdx (fanB[t]'htF)) (hCompat.bndIdx_lt _)
    have hPenSum : ((List.range (ent.gT + ent.gM)).map fun t => (ck.getD t .ord).mPen cert).sum =
        (corridorNc1Of E fanB : Int) * cert.M + (corridorNc2Of E fanB : Int) * cert.Me2 := by
      have hEq : (List.range (ent.gT + ent.gM)).map (fun t => (ck.getD t .ord).mPen cert) =
          ck.map (fun k => k.mPen cert) := by
        apply List.ext_getElem (by simp [hckLen])
        intro t _ ht2
        rw [List.getElem_map, List.getElem_range, List.getElem_map]
        congr 1
        have htc : t < ck.length := by simpa using ht2
        change (ck[t]?.getD K4CutKind.ord) = ck[t]'htc
        rw [List.getElem?_eq_getElem htc]; rfl
      rw [hEq, cutKind_mPen_sum]
      simp only [ck, corridorNc1Of, corridorNc2Of]
    have hWsum : ((List.range (ent.gT + ent.gM)).map weightAt).sum =
        ((List.range (ent.gT + ent.gM)).map fun t => cert.bndBounds.getD (bIdxs.getD t 0) 0).sum -
        ((corridorNc1Of E fanB : Int) * cert.M + (corridorNc2Of E fanB : Int) * cert.Me2) := by
      dsimp only [weightAt]; rw [list_map_sub_int_s, hPenSum]
    rw [hcwW, hWsum]
    have hDivSum := list_sum_div_int_r (List.range (ent.gT + ent.gM))
      (fun t => cert.bndBounds.getD (bIdxs.getD t 0) 0) S
    have hLhsZero : (([] : List D.Face).map fun f => Ophys.faceVal (fIdx f)).sum = 0 := rfl
    rw [hLhsZero, zero_add, Int.cast_sub, sub_div, hDivSum, Int.cast_neg, neg_div]
    linarith
  let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
    edge := {
      src := sch.stateId ⟨.l2, corridorPbOut CD j, ent.s1.toShellSig, P.tauOf (CD.deepRight j),
        ent.orient.ga1 ent.gT ent.gM, pairToCutPair (env.c.pairs.getD ent.pLi (0, 0))⟩
      dst := sch.stateId ⟨.l0, corridorPbOut CD j, ent.s2.toShellSig, P.tauOf (CD.deepRight j),
        ent.orient.gb2 ent.gT ent.gM, pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))⟩
      kind := .a3Ear2 (some idx)
      faceIdxs := (sch.a3Ear2Slots ent.s1.toShellSig ent.s2.toShellSig
        (P.tauOf (CD.deepRight j)) ent.orient ent.gT ent.gM []
        (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
        (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)))).1.toArray
      bndIdxs := #[], padIdxs := #[],
      piAngleNum := -2 * sch.pEar2Num ent.orient ent.gT ent.gM
      extraConst := a3Ear2FactoredExtraConst cert (P.tauOf (CD.deepRight j)) ent.gT ent.gM
      cXb0 := false, pbIn := false }
    edge_mem := hmem
    directFaces := CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF
    directFaces_idx := by
      have hfaceEmpty : (sch.a3Ear2Slots ent.s1.toShellSig ent.s2.toShellSig
          (P.tauOf (CD.deepRight j)) ent.orient ent.gT ent.gM []
          (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
          (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)))).1 =
          (sch.a3Ear2Slots (CD.core_sig j) (CD.core_sig (finRotate CD.R j))
            (P.tauOf (CD.deepRight j)) orient gT gM ck pL pR).1 := by
        rw [hs1Eq, hs2Eq, horEq, hgTEq, hgMEq, hpLiEq, hpRiEq,
          DPState.toShellSig_ofShellSig, DPState.toShellSig_ofShellSig]
        exact hDom.a3Ear2_fac_faceSlots_empty hFac _ _ _ _ _ _ _ _ _
      rw [hfaceEmpty]
      dsimp only [fIdx]
      exact hSlots3.1
    directBnds := [], directBnds_idx := rfl, directPads := [], directPads_idx := rfl,
    blockFaces := [], blockBnds := fanB,
    blockConst := -((corridorNc1Of E fanB : Int) * cert.M + (corridorNc2Of E fanB : Int) * cert.Me2),
    blockWitness := .fc6 hidxCert cw
    block_bound := hBlkBound
  }
  refine ⟨tr, ?_, ?_, by simp [tr, hst, K4CorridorStep.nonDssFaces],
    by simp [tr, hst, K4CorridorStep.fanBnds], by simp [tr, hZeroP], ?_, rfl, ?_⟩
  · dsimp only [tr, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev]
    rw [hst, hs1Eq, horEq, hgTEq, hgMEq, hpLiEq]
    dsimp only [s1, pL]; rw [DPState.toShellSig_ofShellSig]
  · dsimp only [tr, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext]
    rw [hst, hs2Eq, horEq, hgTEq, hgMEq, hpRiEq]
    dsimp only [s2, pR]; rw [DPState.toShellSig_ofShellSig]
  · dsimp only [tr, K4CorridorStep.shellSites]
    rw [hst, horEq, hgTEq, hgMEq, List.map_cons, List.map_singleton, List.sum_cons,
      List.sum_singleton, hPS3]
    push_cast; ring
  · dsimp only [tr, a3Ear2FactoredExtraConst, K4CorridorStep.isSinglePocket,
      K4CorridorStep.isDoublePocket, corridorTrigStep, K4CorridorStep.triggersG,
      K4CorridorStep.shellSites, K4CorridorStep.fanBnds, corridorMCostA3]
    rw [hst, hgTEq, hgMEq, hLen,
      show (K4CorridorStep.doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB).fanPads = []
        from by simpa [hst] using hZeroP]
    simp only [List.length_cons, List.length_nil]
    by_cases htg : 0 < cert.gThrPrice ∧ (cert.gThrPrice ≤ gT ∨ cert.gThrPrice ≤ gM)
    · have hor : (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM)) = true := by
        rw [Bool.or_eq_true]; exact htg.2.imp decide_eq_true decide_eq_true
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (if (decide (0 < cert.gThrPrice) && (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = true
          then cert.lamG else 0) = cert.lamG by simp [htg.1, hor]]
      simp [htg]; ring
    · have htgB : (decide (0 < cert.gThrPrice) && (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = false := by
        rw [Bool.and_eq_false_iff]; by_contra h; push Not at h
        have h1 : 0 < cert.gThrPrice := by
          cases hx : decide (0 < cert.gThrPrice) with
          | true => exact of_decide_eq_true hx
          | false => exact absurd hx h.1
        have h2 : (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM)) = true := by
          cases hx : (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM)) with
          | true => rfl
          | false => exact absurd hx h.2
        rw [Bool.or_eq_true] at h2
        exact htg ⟨h1, h2.imp of_decide_eq_true of_decide_eq_true⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (if (decide (0 < cert.gThrPrice) && (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = true
          then cert.lamG else 0) = 0 by simp [htgB]]
      simp [htg]; ring

theorem k4Online_slice_excluded_of_excised
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds)
    (sch : K4AutomatonSchema) (env : SliceEnv) (entries : List Fc6PortEntry)
    (hOnline : K4OnlineTransitionComplete cert sch env entries)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hPShell : K4PShellAligned D cert E P sch CD)
    (hCompat : K4SchemaOracleCompat D E P O sch CD)
    (hDom : K4OnlineCorridorDomain D cert E P sch env entries CD) :
    False := by
  have hG := checkK4Slice_full_guards hchk
  have hPsiAll : cert.psiBlocks.toList.all checkK4PsiBlock = true := by
    have hchkParts := hchk
    unfold checkK4Slice at hchkParts
    simp only [Bool.and_eq_true] at hchkParts
    exact hchkParts.1.1.1.1.2
  let fIdx := schemaFaceIdxOf CD P sch
  let bIdx := schemaBndIdxOf CD P sch
  let pIdx := schemaPadIdxOf CD P sch
  let Ophys := k4PhysicalOracleCert_of_schema D hT E P O sch CD hCompat
  let hSpec := DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.k4PhysicalOracleCert_of_cover_spec D hT E P O
    (schemaFaceIdxOf CD P sch) hCompat.faceAlign
    (schemaBndIdxOf CD P sch) hCompat.bndCompat hCompat.bndAlign
    (schemaPadIdxOf CD P sch) hCompat.padMatch
  have hFaceVal := hSpec.2.1
  have hBndVal := hSpec.2.2.1
  have hPadVal := hSpec.2.2.2
  have hOracleFace : ∀ idx < cert.faceBounds.size,
      Ophys.faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ) :=
    hSpec.1.face_le
  have hOracleBnd : ∀ idx < cert.bndBounds.size,
      Ophys.bndVal idx ≤ (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ) :=
    hSpec.1.bnd_le
  -- 1. Resolve unique `mTau` anchor if `cert.mTau = true`
  let mTauData : Option (Fin CD.R × Bool) :=
    if hm : cert.mTau = true then
      let hex := exists_unique_mTau_anchor hchk CD hm
      some (hex.choose, hex.choose_spec.choose)
    else none
  let mBudget : Int :=
    if hm : cert.mTau = true then
      let hex := exists_unique_mTau_anchor hchk CD hm
      let j0 := hex.choose
      let inCore := hex.choose_spec.choose
      cert.mAlphaList.getD
        (sch.mAlphaIdxOf (P.tauOf (if inCore then CD.deepLeft j0 else CD.deepRight j0))
          (inCore && (CD.ddsChain j0).isEmpty)) 0
    else (cert.e1 : Int) * cert.M
  -- 2. Construct `K4CoreWitness` directly from `hOnline.condB_complete`, `condC_complete`, `intCore_complete`
  have hCorePkg : ∃ (coreTuple : Option IntCoreTuple)
      (core : K4CoreWitness cert Ophys.faceVal (dddFaces D).card coreTuple),
      (∀ ct, coreTuple = some ct → ct ∉ cert.exclCoreTuples) ∧
      ((∑ f ∈ dddFaces D, Ophys.faceVal (fIdx f)) -
        2 * Real.pi * (∑ v ∈ DeepSites D, (buildK4GlobalDualWeights D cert P).p v) +
        (∑ v ∈ DeepSites D,
          ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
           2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
           ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
             (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ))) +
        (mBudget : ℝ) / (S : ℝ) ≤
        core.residual +
        (if cert.useIntCore then
          (cert.dCoreByF.getD ((dddFaces D).card - cert.fLo) 0 : ℝ) / (S : ℝ)
        else
          (if 0 < cert.fHi then ((dddFaces D).card : ℝ) * ((cert.Fd : ℝ) / (S : ℝ)) else 0) +
          (cert.d : ℝ) * ((cert.Dd : ℝ) / (S : ℝ))) +
        (if cert.mTau then (0 : ℝ) else (cert.e1 : ℝ) * ((cert.M : ℝ) / (S : ℝ)))) := by
    by_cases hIC : cert.useIntCore = true
    · obtain ⟨ct, r, hctF, hrMem, hrTuple, hrFv, hrDdd, hrSpecs, hrSum, hrIdx, hrAdm, hctNotEx⟩ :=
        hDom.intCore_mem hIC
      obtain ⟨row, hrowMem, hrowTuple, hrowFv, hrowDdd, hrowDsSz, hrowDs, hrowAdm⟩ :=
        hOnline.intCore_complete hIC r hrMem
      let aiOpt : Option Nat :=
        if hm : cert.mTau = true then
          let hex := exists_unique_mTau_anchor hchk CD hm
          let j0 := hex.choose
          let inCore := hex.choose_spec.choose
          some (sch.mAlphaIdxOf (P.tauOf (if inCore then CD.deepLeft j0 else CD.deepRight j0))
            (inCore && (CD.ddsChain j0).isEmpty))
        else none
      have hAlphaOk : cert.mTau = true → ∃ ai, aiOpt = some ai ∧ ai ∈ row.admAlphas.toList := by
        intro hm
        let hex := exists_unique_mTau_anchor hchk CD hm
        let j0 := hex.choose
        let inCore := hex.choose_spec.choose
        let v := if inCore then CD.deepLeft j0 else CD.deepRight j0
        let isXb0 := inCore && (CD.ddsChain j0).isEmpty
        have hvDeep : v ∈ DeepSites D := hex.choose_spec.choose_spec.2.1
        have hvT : (if isXb0 then 2 else 1) ≤ deepDssCount D v := hex.choose_spec.choose_spec.2.2
        have ⟨hLt, hAdm⟩ := hrAdm hm v hvDeep isXb0 hvT
        exact ⟨sch.mAlphaIdxOf (P.tauOf v) isXb0,
          by dsimp only [aiOpt, v, isXb0]; rw [dite_eq_left hm],
          hrowAdm hm _ hLt hAdm⟩
      let core := K4CoreWitness.ofIntCore (faceVal := Ophys.faceVal) (fVal := (dddFaces D).card)
        (ct := ct) hIC row aiOpt (fun _ => hrowMem) hAlphaOk
      refine ⟨some ct, core, fun ct' hEq => by cases hEq; exact hctNotEx, ?_⟩
      simp only [hIC, ↓reduceIte]
      have hfSumEq : (row.dddFaces.toList.map Ophys.faceVal).sum =
          ∑ f ∈ dddFaces D, Ophys.faceVal (fIdx f) := by
        rw [hrowDdd, (hrDdd.map _).sum_eq, List.map_map]
        change ((dddFaces D).toList.map (fun f => Ophys.faceVal (fIdx f))).sum = _
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      have hdSumEq : (row.deepSpecs.toList.map fun ds =>
          ((-2 * (cert.pTau.getD ds.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi +
          (ds.tVal : ℝ) * ((cert.X.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          2 * (ds.bVal : ℝ) * ((cert.Y.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal : Int) : ℝ) / (S : ℝ)).sum =
          ∑ i ∈ Finset.range cert.d,
            (((-2 * (cert.pTau.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ)) /
              (cert.den : ℝ)) * Real.pi +
             (r.tVec.getD i 0 : ℝ) *
               ((cert.X.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
             2 * (r.bVec.getD i 0 : ℝ) *
               ((cert.Y.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
             ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (r.tVec.getD i 0) (r.bVec.getD i 0) : Int) : ℝ) / (S : ℝ)) := by
        have hlen : row.deepSpecs.toList.length = cert.d := by simpa using hrowDsSz
        have hlist : row.deepSpecs.toList =
            (List.range cert.d).map (fun i => row.deepSpecs.getD i ⟨0, 0, 0⟩) := by
          apply List.ext_getElem (by simp [hlen])
          intro i hi1 hi2
          have hi : i < cert.d := by simpa using hi2
          simp [Array.getD, hi, hrowDsSz]
        rw [hlist, List.map_map]
        dsimp only [Function.comp_def]
        have hcongr : ∀ i ∈ List.range cert.d,
            ((fun ds : K4DeepSpec =>
               ((-2 * (cert.pTau.getD ds.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi +
               (ds.tVal : ℝ) * ((cert.X.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
               2 * (ds.bVal : ℝ) * ((cert.Y.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
               ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal : Int) : ℝ) / (S : ℝ))
              (row.deepSpecs.getD i ⟨0, 0, 0⟩)) =
            (((-2 * (cert.pTau.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ)) /
              (cert.den : ℝ)) * Real.pi +
             (r.tVec.getD i 0 : ℝ) *
               ((cert.X.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
             2 * (r.bVec.getD i 0 : ℝ) *
               ((cert.Y.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
             ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (r.tVec.getD i 0) (r.bVec.getD i 0) : Int) : ℝ) / (S : ℝ)) := by
          intro i hi
          have hiLt : i < cert.d := List.mem_range.mp hi
          obtain ⟨ti, htiLt, htiEq, hdsEq⟩ := hrowDs i hiLt
          dsimp only
          rw [hdsEq, hrIdx i hiLt ti htiLt htiEq]
        rw [List.map_congr_left hcongr]
        generalize (fun i : Nat =>
            ((-2 * (cert.pTau.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ)) /
              (cert.den : ℝ)) * Real.pi +
             (r.tVec.getD i 0 : ℝ) *
               ((cert.X.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
             2 * (r.bVec.getD i 0 : ℝ) *
               ((cert.Y.getD (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
             ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (r.tVec.getD i 0) (r.bVec.getD i 0) : Int) : ℝ) / (S : ℝ)) = g
        induction cert.d with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, Finset.sum_range_succ, ih]
      change _ ≤ evalK4IntCoreRowReal cert Ophys.faceVal row aiOpt + _ + _
      unfold evalK4IntCoreRowReal
      rw [hrowFv, hrFv, hfSumEq, hdSumEq, hrSum]
      by_cases hm : cert.mTau = true
      · simp only [aiOpt, mBudget, hm, ↓reduceDIte, ↓reduceIte, add_zero]
        linarith
      · simp only [aiOpt, mBudget, hm, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
          Int.cast_mul, Int.cast_natCast, mul_div_assoc]
        linarith
    · have hNoIC : cert.useIntCore = false := Bool.eq_false_iff.mpr hIC
      have hmFalse : cert.mTau = false := by
        cases hm : cert.mTau with
        | false => rfl
        | true => exact (hIC (hG.mTau_true hm).1).elim
      let bRowOf (f : D.Face) : K4CondB :=
        if hf : f ∈ dddFaces D then
          let h3 := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P hf
          let v0 := h3.choose
          let v1 := h3.choose_spec.choose
          let v2 := h3.choose_spec.choose_spec.choose
          ⟨P.tauOf v0, P.tauOf v1, P.tauOf v2, fIdx f⟩
        else ⟨0, 0, 0, 0⟩
      let cRowOf (v : Fin D.m) : K4CondC :=
        ⟨P.tauOf v, deepDssCount D v, deepBranchCount D v, deepDddCount D v⟩
      have hbMem : ∀ r ∈ (dddFaces D).toList.map bRowOf, r ∈ cert.condB.toList := by
        intro r hr
        obtain ⟨f, hfL, rfl⟩ := List.mem_map.mp hr
        have hf : f ∈ dddFaces D := Finset.mem_toList.mp hfL
        have hdGt1 : 1 < cert.d := by
          by_contra hle; push Not at hle
          have hdLe2 : deepCount D ≤ 2 := by rw [hMatch.d_eq]; omega
          have hEmp := DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces_empty_of_deepCount_le_two D hdLe2
          rw [hEmp] at hf; exact Finset.notMem_empty _ hf
        have hfHiPos : 0 < cert.fHi := by
          have hpos : 0 < (dddFaces D).card := Finset.card_pos.mpr ⟨f, hf⟩
          have := hMatch.f_le; omega
        let h3 := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P hf
        let v0 := h3.choose
        let v1 := h3.choose_spec.choose
        let v2 := h3.choose_spec.choose_spec.choose
        have hsp := h3.choose_spec.choose_spec.choose_spec
        have hlt2 : P.tauOf v2 < cert.Z.size := (P.tau_lt v2 hsp.2.2.2.2.2.1).2.2.2
        have hmem := hOnline.condB_complete hNoIC hdGt1 (Or.inr hfHiPos)
          (hDom.isD1Prune_false hdGt1) (P.tauOf v0) (P.tauOf v1) (P.tauOf v2)
          hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2 hlt2
        have hfEq : fIdx f = sch.dddSlot (P.tauOf v0) (P.tauOf v1) (P.tauOf v2) := by
          dsimp only [fIdx, schemaFaceIdxOf, v0, v1, v2, h3]
          simp only [hf, ↓reduceDIte]
        have hbEq : bRowOf f = ⟨P.tauOf v0, P.tauOf v1, P.tauOf v2, fIdx f⟩ := by
          dsimp only [bRowOf, v0, v1, v2, h3]
          simp only [hf, ↓reduceDIte]
        rw [hbEq, hfEq]; exact hmem
      have hcMem : ∀ r ∈ (DeepSites D).toList.map cRowOf, r ∈ cert.condC.toList := by
        intro r hr
        obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp hr
        have hv : v ∈ DeepSites D := Finset.mem_toList.mp hvL
        obtain ⟨ti, htiLt, htiEq, hmem⟩ := hOnline.condC_complete hNoIC
          (env.tauAll.getD (P.tauOf v) default,
            deepDssCount D v, deepBranchCount D v, deepDddCount D v)
          (hDom.condC_mem hNoIC v hv)
        have htiP : ti = P.tauOf v :=
          hDom.tauAll_eq_imp_eq ti (P.tauOf v) htiLt (P.tau_lt v hv).1 htiEq
        rw [htiP] at hmem
        exact hmem
      let core := K4CoreWitness.ofCondBC (faceVal := Ophys.faceVal) (fVal := (dddFaces D).card)
        hNoIC ((dddFaces D).toList.map bRowOf) hbMem ((DeepSites D).toList.map cRowOf) hcMem
      refine ⟨none, core, (fun _ h => nomatch h), ?_⟩
      simp only [hNoIC, Bool.false_eq_true, ↓reduceIte, hmFalse, mBudget]
      have hBsum : (((dddFaces D).toList.map bRowOf).map (evalK4CondBReal cert Ophys.faceVal)).sum =
          (∑ f ∈ dddFaces D, Ophys.faceVal (fIdx f)) -
          (if 0 < cert.fHi then ((dddFaces D).card : ℝ) * ((cert.Fd : ℝ) / (S : ℝ))
           else ((dddFaces D).card : ℝ) * ((cert.Cs : ℝ) / (S : ℝ))) -
          ∑ v ∈ DeepSites D, (deepDddCount D v : ℝ) * ((cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) := by
        rw [List.map_map]
        have hfSum : (((dddFaces D).toList.map ((evalK4CondBReal cert Ophys.faceVal) ∘ bRowOf)).sum) =
            ∑ f ∈ dddFaces D, evalK4CondBReal cert Ophys.faceVal (bRowOf f) := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hfSum]
        have hEach : ∀ f ∈ dddFaces D,
            evalK4CondBReal cert Ophys.faceVal (bRowOf f) =
              Ophys.faceVal (fIdx f) -
              (if 0 < cert.fHi then (cert.Fd : ℝ) / (S : ℝ) else (cert.Cs : ℝ) / (S : ℝ)) -
              ∑ v ∈ DeepSites D, if v ∈ f.val then (cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ) else 0 := by
          intro f hf
          have h3 := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P hf
          let v0 := h3.choose
          let v1 := h3.choose_spec.choose
          let v2 := h3.choose_spec.choose_spec.choose
          have hsp := h3.choose_spec.choose_spec.choose_spec
          have h01 := hsp.1; have h12 := hsp.2.1; have h20 := hsp.2.2.1
          have hd0 := hsp.2.2.2.1; have hd1 := hsp.2.2.2.2.1; have hd2 := hsp.2.2.2.2.2.1
          have hfv := hsp.2.2.2.2.2.2.1
          have hbEq : bRowOf f = ⟨P.tauOf v0, P.tauOf v1, P.tauOf v2, fIdx f⟩ := by
            change (if hf' : f ∈ dddFaces D then _ else _) = _
            rw [dite_eq_left hf]
          have hfilt : (DeepSites D).filter (fun v => v ∈ f.val) = {v0, v1, v2} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            rw [hfv]; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl | rfl <;> assumption, h⟩⟩
          rw [hbEq]; unfold evalK4CondBReal
          rw [← Finset.sum_filter, hfilt,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h20.symm⟩),
            Finset.sum_pair h12]
          by_cases hfh : 0 < cert.fHi
          · simp only [hfh, ↓reduceIte, Array.getD]; ring
          · simp only [hfh, ↓reduceIte, Array.getD]; ring
        rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
        have hZ : ∑ v ∈ DeepSites D, ∑ f ∈ dddFaces D,
            (if v ∈ f.val then (cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ) else 0) =
            ∑ v ∈ DeepSites D, (deepDddCount D v : ℝ) * ((cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; congr 1; unfold deepDddCount incidentFaces; congr 1
          ext f; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨hd, hv⟩ => ⟨⟨(Finset.mem_filter.mp hd).1, hv⟩, hd⟩,
            fun ⟨⟨_, hv⟩, hd⟩ => ⟨hd, hv⟩⟩
        rw [hZ]
        by_cases hfh : 0 < cert.fHi <;> simp [hfh]
      have hCsum : (((DeepSites D).toList.map cRowOf).map (evalK4CondCReal cert)).sum =
          -2 * Real.pi * (∑ v ∈ DeepSites D, (buildK4GlobalDualWeights D cert P).p v) +
          (∑ v ∈ DeepSites D,
            ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
             2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
             ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ))) +
          (∑ v ∈ DeepSites D, (deepDddCount D v : ℝ) * ((cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ))) -
          (cert.d : ℝ) * ((cert.Dd : ℝ) / (S : ℝ)) := by
        rw [List.map_map]
        have hs : ((DeepSites D).toList.map (evalK4CondCReal cert ∘ cRowOf)).sum =
            ∑ v ∈ DeepSites D, evalK4CondCReal cert (cRowOf v) := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hs]
        have hEach : ∀ v ∈ DeepSites D,
            evalK4CondCReal cert (cRowOf v) =
              -2 * Real.pi * (buildK4GlobalDualWeights D cert P).p v +
              ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
               2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
               ((evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
                 (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ)) +
              (deepDddCount D v : ℝ) * ((cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) -
              (cert.Dd : ℝ) / (S : ℝ) := by
          intro v hv
          rw [buildK4GlobalDualWeights_p_deep D cert P hv]
          unfold evalK4CondCReal; dsimp only [cRowOf]; ring
        rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          DeepSites_card, hMatch.d_eq]
      have hfHi0_emp : ¬ 0 < cert.fHi → (dddFaces D).card = 0 := fun h0 => by
        have := hMatch.f_le; omega
      change _ ≤ ((((dddFaces D).toList.map bRowOf).map (evalK4CondBReal cert Ophys.faceVal)).sum +
        (((DeepSites D).toList.map cRowOf).map (evalK4CondCReal cert)).sum) + _ + _
      rw [hBsum, hCsum]
      by_cases hfh : 0 < cert.fHi
      · simp only [hfh, ↓reduceIte, dite_false, Int.cast_mul, Int.cast_natCast, mul_div_assoc]; linarith
      · simp only [hfh, ↓reduceIte, dite_false, hfHi0_emp hfh, Nat.cast_zero, zero_mul, sub_zero,
          Int.cast_mul, Int.cast_natCast, mul_div_assoc]; linarith
  obtain ⟨coreTuple, core, hNotExcl, hCoreDdd⟩ := hCorePkg
  -- 3. Build online `trA1`, `trA2`, `trA3` traces directly from `K4OnlineTransitionComplete`
  have hA1Ex : ∀ j : Fin CD.R,
      ∃ tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx,
        tr.edge.src = sch.stateId ⟨.l0, corridorPbIn CD j, CD.core_sig j,
          P.tauOf (CD.deepLeft j), CD.gbPrev j, cutPairAt E (CD.coreStartPos j)⟩ ∧
        tr.edge.dst = sch.stateId ⟨.l1, corridorPbIn CD j, CD.core_sig j,
          P.tauOf (CD.deepLeft j), CD.gbNext j, cutPairAt E (CD.stepStartPos j)⟩ ∧
        tr.directFaces ++ tr.blockFaces = CD.coreFanFaces j ∧
        tr.directBnds ++ tr.blockBnds = CD.coreFanBnds j ∧
        tr.directPads = CD.coreFanPads j ∧
        tr.edge.piAngleNum = -2 * sch.pShellNum (CD.core_sig j) ∧
        tr.edge.cXb0 = false ∧
        tr.edge.extraConst + tr.blockConst =
          (corridorTrigCore CD j : Int) * cert.lamG -
            (cert.A + ((CD.coreFanBnds j).length : Int) * cert.Bp +
             ((CD.coreFanPads j).length : Int) * cert.Leaf +
             corridorMCostA1 P sch CD j + (corridorNc2Of E (CD.coreFanBnds j) : Int) * cert.Me2) := by
    intro j
    let s := DPState.ofShellSig (CD.core_sig j)
    let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    let pat := cutPatFromKinds s.isLp s.gL ck pL pR
    obtain ⟨ti, htiLt, htiEq, hmem⟩ :=
      hOnline.a1_complete (corridorPbIn CD j) s (CD.gbPrev j) (CD.gbNext j) pat
        (env.tauAll.getD (P.tauOf (CD.deepLeft j)) default) (hDom.a1_in_items j) ck pL pR rfl
    have htiP : ti = P.tauOf (CD.deepLeft j) :=
      hDom.tauAll_eq_imp_eq ti (P.tauOf (CD.deepLeft j)) htiLt (P.tau_lt _ (CD.deepLeft_mem j)).1 htiEq
    rw [htiP] at hmem
    have hsl := hDom.a1_slots_aligned j
    let nc1 := (ck.filter (· == .ear1)).length
    let nc2 := (ck.filter (· == .quad2)).length
    let ai : Option Nat :=
      if cert.mTau && nc1 == 1 then some (sch.mAlphaIdxOf (P.tauOf (CD.deepLeft j)) ((CD.core_sig j).xb == 0))
      else none
    let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
      edge := {
        src := sch.stateId ⟨.l0, corridorPbIn CD j, s.toShellSig,
          P.tauOf (CD.deepLeft j), CD.gbPrev j, pL⟩
        dst := sch.stateId ⟨.l1, corridorPbIn CD j, s.toShellSig,
          P.tauOf (CD.deepLeft j), CD.gbNext j, pR⟩
        kind := .a1
        faceIdxs := (sch.a1Slots s.toShellSig (CD.gbPrev j) (CD.gbNext j) ck pL pR).1.toArray
        bndIdxs := (sch.a1Slots s.toShellSig (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.1.toArray
        padIdxs := (sch.a1Slots s.toShellSig (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.2.toArray
        piAngleNum := -2 * sch.pShellNum s.toShellSig
        extraConst := a1ExtraConst cert s.toShellSig.fanBlocks s.toShellSig.leafCount nc1 nc2 ai
        cXb0 := false
        pbIn := false }
      edge_mem := by simpa [s, ck, pL, pR, nc1, nc2, ai, DPState.toShellSig_ofShellSig] using hmem
      directFaces := CD.coreFanFaces j
      directFaces_idx := by simpa [s, ck, pL, pR, fIdx, DPState.toShellSig_ofShellSig] using hsl.1
      directBnds := CD.coreFanBnds j
      directBnds_idx := by simpa [s, ck, pL, pR, bIdx, DPState.toShellSig_ofShellSig] using hsl.2.1
      directPads := CD.coreFanPads j
      directPads_idx := by simpa [s, ck, pL, pR, pIdx, DPState.toShellSig_ofShellSig] using hsl.2.2
      blockFaces := []
      blockBnds := []
      blockConst := 0
      blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      block_bound := by simp [K4EdgeBlockWitness.weight]
    }
    refine ⟨tr, ?_, ?_, by simp [tr], by simp [tr], rfl, ?_, rfl, ?_⟩
    · simp [tr, s, pL, DPState.toShellSig_ofShellSig]
    · simp [tr, s, pR, DPState.toShellSig_ofShellSig]
    · simp [tr, s, DPState.toShellSig_ofShellSig]
    · dsimp only [tr, a1ExtraConst, corridorTrigCore, corridorMCostA1, corridorNc1Of,
        corridorNc2Of, nc1, nc2, ai, s, ck]
      rw [DPState.toShellSig_ofShellSig, CD.coreFanBnds_len j, CD.coreFanPads_len j]
      by_cases htg : 0 < cert.gThrPrice ∧ cert.gThrPrice ≤ (CD.core_sig j).fanBlocks
      · simp [htg.1, htg.2]
      · simp [htg]
  have hA2Ex : ∀ j : Fin CD.R,
      ∃ tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx,
        tr.edge.src = sch.stateId ⟨.l1, corridorPbIn CD j, CD.core_sig j,
          P.tauOf (CD.deepLeft j), CD.gbNext j, cutPairAt E (CD.stepStartPos j)⟩ ∧
        tr.edge.dst = sch.stateId ⟨.l2, corridorPbOut CD j, CD.core_sig j,
          P.tauOf (CD.deepRight j), CD.gbNext j, cutPairAt E (CD.stepStartPos j)⟩ ∧
        tr.directFaces ++ tr.blockFaces = CD.ddsChain j ∧
        tr.directBnds ++ tr.blockBnds = [] ∧
        tr.directPads = [] ∧
        tr.edge.piAngleNum = 0 ∧
        tr.edge.cXb0 = (CD.ddsChain j).isEmpty ∧
        (tr.edge.cXb0 = true → tr.edge.pbIn = corridorPbIn CD j) ∧
        tr.edge.extraConst + tr.blockConst =
          -(((CD.ddsChain j).length : Int) * cert.Cs + corridorA2Ysum P CD j) := by
    intro j
    have hxb_eq := CD.core_xb_eq j
    have hVertsLen := CD.ddsVerts_len j
    by_cases h0 : (CD.core_sig j).xb = 0
    · have hEmpty : CD.ddsChain j = [] := by
        cases hc : CD.ddsChain j with
        | nil => rfl
        | cons _ _ => rw [hc] at hxb_eq; simp [h0] at hxb_eq; omega
      have hLR : CD.deepLeft j = CD.deepRight j := by
        have hh := CD.ddsVerts_head j; have hl := CD.ddsVerts_last j
        have hlen1 : (CD.ddsVerts j).length = 1 := by rw [hVertsLen, hEmpty]; rfl
        cases hv : CD.ddsVerts j with
        | nil => rw [hv] at hlen1; cases hlen1
        | cons a rest =>
          cases rest with
          | nil => rw [hv] at hh hl; simp at hh hl; exact hh.symm.trans hl
          | cons _ _ => rw [hv] at hlen1; cases hlen1
      let s := DPState.ofShellSig (CD.core_sig j)
      let pR := cutPairAt E (CD.stepStartPos j)
      obtain ⟨hIn, hPR⟩ := hDom.a2_xb0_in_items j h0
      obtain ⟨ti, htiLt, htiEq, _, hmem⟩ :=
        hOnline.a2_xb0_complete (corridorPbIn CD j) s (CD.gbNext j)
          (env.tauAll.getD (P.tauOf (CD.deepLeft j)) default)
          (pairIdxOf env.c.pairs (cutPairToPair pR)) hIn
      have htiP : ti = P.tauOf (CD.deepLeft j) :=
        hDom.tauAll_eq_imp_eq ti (P.tauOf (CD.deepLeft j)) htiLt (P.tau_lt _ (CD.deepLeft_mem j)).1 htiEq
      rw [htiP, hPR] at hmem
      let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
        edge := {
          src := sch.stateId ⟨.l1, corridorPbIn CD j, s.toShellSig, P.tauOf (CD.deepLeft j), CD.gbNext j, pR⟩
          dst := sch.stateId ⟨.l2, cert.useN3, s.toShellSig, P.tauOf (CD.deepLeft j), CD.gbNext j, pR⟩
          kind := .a2Xb0, faceIdxs := #[], bndIdxs := #[], padIdxs := #[],
          piAngleNum := 0, extraConst := 0, cXb0 := true, pbIn := corridorPbIn CD j }
        edge_mem := hmem
        directFaces := [], directFaces_idx := rfl, directBnds := [], directBnds_idx := rfl,
        directPads := [], directPads_idx := rfl, blockFaces := [], blockBnds := [],
        blockConst := 0,
        blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        block_bound := by simp [K4EdgeBlockWitness.weight]
      }
      refine ⟨tr, ?_, ?_, by simp [tr, hEmpty], rfl, rfl, rfl, by simp [tr, hEmpty],
        fun _ => rfl, ?_⟩
      · simp [tr, s, pR, DPState.toShellSig_ofShellSig]
      · simp [tr, s, pR, hLR, corridorPbOut, hEmpty, DPState.toShellSig_ofShellSig]
      · simp [tr, hEmpty, corridorA2Ysum]
    · by_cases h1 : (CD.core_sig j).xb = 1
      · have hLen1 : (CD.ddsChain j).length = 1 := by
          have := hxb_eq; omega
        let f0 := (CD.ddsChain j)[0]'(by omega)
        have hChEq : CD.ddsChain j = [f0] := by
          apply List.ext_getElem (by simp [hLen1])
          intro r hr1 _; have hr0 : r = 0 := by omega
          subst hr0; simp [f0]
        have hv0 : (CD.ddsVerts j)[0]'(by omega) = CD.deepLeft j := by
          have hh : (CD.ddsVerts j)[0]? = some (CD.deepLeft j) := by
            rw [← List.head?_eq_getElem?]; exact CD.ddsVerts_head j
          rw [List.getElem?_eq_getElem (by omega)] at hh
          exact Option.some.inj hh
        have hv1 : (CD.ddsVerts j)[1]'(by omega) = CD.deepRight j := by
          have hl : (CD.ddsVerts j)[(CD.ddsVerts j).length - 1]? = some (CD.deepRight j) := by
            rw [← List.getLast?_eq_getElem?]; exact CD.ddsVerts_last j
          rw [show (CD.ddsVerts j).length - 1 = 1 by omega,
            List.getElem?_eq_getElem (by omega)] at hl
          exact Option.some.inj hl
        let s := DPState.ofShellSig (CD.core_sig j)
        let pR := cutPairAt E (CD.stepStartPos j)
        obtain ⟨hIn, hPR⟩ := hDom.a2_xb1_in_items j h1
        obtain ⟨tiL, htiLLt, tiR, htiRLt, htiLEq, htiREq, _, hmem⟩ :=
          hOnline.a2_xb1_complete (corridorPbIn CD j) s (CD.gbNext j)
            (env.tauAll.getD (P.tauOf (CD.deepLeft j)) default)
            (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
            (pairIdxOf env.c.pairs (cutPairToPair pR)) hIn
        have htiLP : tiL = P.tauOf (CD.deepLeft j) :=
          hDom.tauAll_eq_imp_eq tiL (P.tauOf (CD.deepLeft j))
            (by rw [hDom.pTau_sz_eq_Y]; exact htiLLt) (P.tau_lt _ (CD.deepLeft_mem j)).1 htiLEq
        have htiRP : tiR = P.tauOf (CD.deepRight j) :=
          hDom.tauAll_eq_imp_eq tiR (P.tauOf (CD.deepRight j))
            (by rw [hDom.pTau_sz_eq_Y]; exact htiRLt) (P.tau_lt _ (CD.deepRight_mem j)).1 htiREq
        rw [htiLP, htiRP, hPR] at hmem
        have hfSlot : fIdx f0 = sch.ddsSlot (CD.core_sig j) 0 (P.tauOf (CD.deepLeft j)) (P.tauOf (CD.deepRight j)) := by
          have hs := hDom.dds_slots_aligned j 0 (by omega)
          simpa [hLen1, hv0, hv1, fIdx, f0] using hs
        let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
          edge := {
            src := sch.stateId ⟨.l1, corridorPbIn CD j, s.toShellSig, P.tauOf (CD.deepLeft j), CD.gbNext j, pR⟩
            dst := sch.stateId ⟨.l2, false, s.toShellSig, P.tauOf (CD.deepRight j), CD.gbNext j, pR⟩
            kind := .a2Xb1
            faceIdxs := #[sch.ddsSlot s.toShellSig 0 (P.tauOf (CD.deepLeft j)) (P.tauOf (CD.deepRight j))]
            bndIdxs := #[], padIdxs := #[], piAngleNum := 0
            extraConst := a2Xb1ExtraConst cert (P.tauOf (CD.deepLeft j)) (P.tauOf (CD.deepRight j))
            cXb0 := false, pbIn := false }
          edge_mem := hmem
          directFaces := [f0]
          directFaces_idx := by simp [hfSlot, s, DPState.toShellSig_ofShellSig]
          directBnds := [], directBnds_idx := rfl, directPads := [], directPads_idx := rfl,
          blockFaces := [], blockBnds := [], blockConst := 0,
          blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
          block_bound := by simp [K4EdgeBlockWitness.weight]
        }
        refine ⟨tr, ?_, ?_, by simp [tr, hChEq], rfl, rfl, rfl, by simp [tr, hChEq],
          (fun h => by cases h), ?_⟩
        · simp [tr, s, pR, DPState.toShellSig_ofShellSig]
        · simp [tr, s, pR, corridorPbOut, hChEq, DPState.toShellSig_ofShellSig]
        · simp [tr, a2Xb1ExtraConst, hLen1, corridorA2Ysum, hv0, hv1]; ring
      · have h2 : (CD.core_sig j).xb = 2 := by omega
        have hLen2 : 2 ≤ (CD.ddsChain j).length := by omega
        let s := DPState.ofShellSig (CD.core_sig j)
        let pR := cutPairAt E (CD.stepStartPos j)
        obtain ⟨hIn, hVertTau, hPR⟩ := hDom.a2_psi_in_items j h2
        obtain ⟨_, hblkLt, hEdgeBranch, hStages⟩ :=
          hOnline.a2_psi_complete (corridorPbIn CD j) s (CD.gbNext j)
            (P.tauOf (CD.deepLeft j)) (P.tauOf (CD.deepRight j))
            (pairIdxOf env.c.pairs (cutPairToPair pR)) hIn
        set blkIdx := sch.psiBlkOf s.toShellSig
        set blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
        have hblkOk : checkK4PsiBlock blk = true := by
          have hm : cert.psiBlocks[blkIdx]'hblkLt ∈ cert.psiBlocks.toList :=
            Array.getElem_mem_toList hblkLt
          simpa [blk, Array.getD, hblkLt] using List.all_eq_true.mp hPsiAll _ hm
        let len := (CD.ddsChain j).length
        let tauAt (r : Nat) : Nat :=
          if hr : r < (CD.ddsVerts j).length then P.tauOf ((CD.ddsVerts j)[r]'hr) else 0
        have htau0 : tauAt 0 = P.tauOf (CD.deepLeft j) := by
          have hh : (CD.ddsVerts j)[0]? = some (CD.deepLeft j) := by
            rw [← List.head?_eq_getElem?]; exact CD.ddsVerts_head j
          have h0lt : 0 < (CD.ddsVerts j).length := by omega
          rw [List.getElem?_eq_getElem h0lt] at hh
          simp only [tauAt, h0lt, ↓reduceDIte, Option.some.inj hh]
        have htauLen : tauAt len = P.tauOf (CD.deepRight j) := by
          have hl : (CD.ddsVerts j)[(CD.ddsVerts j).length - 1]? = some (CD.deepRight j) := by
            rw [← List.getLast?_eq_getElem?]; exact CD.ddsVerts_last j
          have hllt : len < (CD.ddsVerts j).length := by omega
          rw [show (CD.ddsVerts j).length - 1 = len by omega,
            List.getElem?_eq_getElem hllt] at hl
          simp only [tauAt, hllt, ↓reduceDIte, Option.some.inj hl]
        let stageOf (r : Nat) : Nat := if r = 0 then 1 else if r + 1 = len then 3 else 2
        let wAt (r : Nat) : Int :=
          cert.faceBounds.getD (sch.ddsSlot s.toShellSig (stageOf r) (tauAt r) (tauAt (r + 1))) 0 -
            cert.Cs - cert.Y.getD (tauAt r) 0 - cert.Y.getD (tauAt (r + 1)) 0
        have hStepEdge (r : Nat) (hr : r < len) :
            ∃ (e : Nat × Nat × Int),
              e = (tauAt r, tauAt (r + 1), wAt r) ∧
              (if r = 0 then e ∈ blk.firstEdges.toList
               else if r + 1 = len then e ∈ blk.lastEdges.toList
               else e ∈ blk.midEdges.toList) := by
          have hrA : r < (CD.ddsVerts j).length := by omega
          have hrB : r + 1 < (CD.ddsVerts j).length := by omega
          have hA := hVertTau _ (List.getElem_mem hrA)
          have hB := hVertTau _ (List.getElem_mem hrB)
          obtain ⟨tiA, tiALt, tiB, tiBLt, htiAEq, htiBEq, hF, hM, hL⟩ :=
            hStages (tauAt r) (by simpa [tauAt, hrA] using hA.1)
              (tauAt (r + 1)) (by simpa [tauAt, hrB] using hB.1)
          have htiAP : tiA = tauAt r := by
            have h1 : env.tauAll.getD tiA default = env.tauAll.getD (tauAt r) default := by
              rw [htiAEq]; simpa [tauAt, hrA] using hA.2
            exact hDom.tauAll_eq_imp_eq tiA (tauAt r)
              (by rw [hDom.pTau_sz_eq_Y]; exact tiALt)
              (by simpa [tauAt, hrA] using (P.tau_lt _ (CD.ddsVerts_mem j _ (List.getElem_mem hrA))).1) h1
          have htiBP : tiB = tauAt (r + 1) := by
            have h1 : env.tauAll.getD tiB default = env.tauAll.getD (tauAt (r + 1)) default := by
              rw [htiBEq]; simpa [tauAt, hrB] using hB.2
            exact hDom.tauAll_eq_imp_eq tiB (tauAt (r + 1))
              (by rw [hDom.pTau_sz_eq_Y]; exact tiBLt)
              (by simpa [tauAt, hrB] using (P.tau_lt _ (CD.ddsVerts_mem j _ (List.getElem_mem hrB))).1) h1
          rw [htiAP, htiBP] at hF hM hL
          refine ⟨(tauAt r, tauAt (r + 1), wAt r), rfl, ?_⟩
          by_cases h0r : r = 0
          · subst h0r; simpa [stageOf, wAt] using hF
          · by_cases hlr : r + 1 = len
            · simpa [stageOf, h0r, hlr, wAt] using hL
            · simpa [stageOf, h0r, hlr, wAt] using hM
        have hFirst : (tauAt 0, tauAt 1, wAt 0) ∈ blk.firstEdges.toList := by
          obtain ⟨e, he, hm⟩ := hStepEdge 0 (by omega); simpa [he] using hm
        have hMid : ∀ r, 1 ≤ r → r + 1 < len → (tauAt r, tauAt (r + 1), wAt r) ∈ blk.midEdges.toList := by
          intro r h1r hlr
          obtain ⟨e, he, hm⟩ := hStepEdge r (by omega)
          have hne0 : r ≠ 0 := by omega
          have hneL : r + 1 ≠ len := by omega
          simpa [he, hne0, hneL] using hm
        have hLast : (tauAt (len - 1), tauAt len, wAt (len - 1)) ∈ blk.lastEdges.toList := by
          obtain ⟨e, he, hm⟩ := hStepEdge (len - 1) (by omega)
          have hne0 : len - 1 ≠ 0 := by omega
          have heqL : len - 1 + 1 = len := by omega
          simpa [he, hne0, heqL] using hm
        obtain ⟨hReach, pw0, hpwW⟩ :=
          online_eval_psi_path_witness hblkOk len hLen2 tauAt wAt hFirst hMid hLast
        rw [htau0, htauLen] at hReach
        let pw : K4PsiPathWitness blk (P.tauOf (CD.deepLeft j)) (P.tauOf (CD.deepRight j)) :=
          htau0 ▸ htauLen ▸ pw0
        have hpwW' : pw.weight = ((List.range len).map wAt).sum := by
          have hwCast : ∀ {a1 a2 b1 b2 : Nat} (ha : a1 = a2) (hb : b1 = b2)
              (q : K4PsiPathWitness blk a1 b1), (ha ▸ hb ▸ q).weight = q.weight := by
            intro _ _ _ _ ha hb q; subst ha; subst hb; rfl
          exact (hwCast htau0 htauLen pw0).trans hpwW
        obtain ⟨tiU, htiULt, tiV, htiVLt, htiUEq, htiVEq, hEdgeOpt⟩ := hEdgeBranch
        have hU0 := hVertTau (CD.deepLeft j) (by
          have hh : (CD.ddsVerts j)[0]? = some (CD.deepLeft j) := by
            rw [← List.head?_eq_getElem?]; exact CD.ddsVerts_head j
          have h0lt : 0 < (CD.ddsVerts j).length := by omega
          rw [List.getElem?_eq_getElem h0lt] at hh
          rw [← Option.some.inj hh]; exact List.getElem_mem h0lt)
        have hV0 := hVertTau (CD.deepRight j) (List.mem_of_getLast? (CD.ddsVerts_last j))
        have htiUP : tiU = P.tauOf (CD.deepLeft j) :=
          hDom.tauAll_eq_imp_eq tiU _ (by rw [hDom.pTau_sz_eq_Y]; exact htiULt)
            (P.tau_lt _ (CD.deepLeft_mem j)).1 (htiUEq.trans hU0.2)
        have htiVP : tiV = P.tauOf (CD.deepRight j) :=
          hDom.tauAll_eq_imp_eq tiV _ (by rw [hDom.pTau_sz_eq_Y]; exact htiVLt)
            (P.tau_lt _ (CD.deepRight_mem j)).1 (htiVEq.trans hV0.2)
        have hmemEdge := hEdgeOpt hReach
        rw [htiUP, htiVP, hPR] at hmemEdge
        have hBlkBound :
            ((CD.ddsChain j).map fun f => Ophys.faceVal (fIdx f)).sum +
            (([] : List (Fin cert.B0)).map fun i => Ophys.bndVal (bIdx i)).sum +
            (-((len : Int) * cert.Cs + corridorA2Ysum P CD j) : Int) / (S : ℝ) ≤
            (pw.weight : ℝ) / (S : ℝ) := by
          have hFaceLe :
              ((CD.ddsChain j).map fun f => Ophys.faceVal (fIdx f)).sum ≤
              ((List.range len).map fun r =>
                (cert.faceBounds.getD
                  (sch.ddsSlot s.toShellSig (stageOf r) (tauAt r) (tauAt (r + 1))) 0 : ℝ) / (S : ℝ)).sum := by
            have hListEq : (CD.ddsChain j) = (List.range len).map fun r =>
                if hr : r < len then (CD.ddsChain j)[r]'hr else CD.dssFace j := by
              apply List.ext_getElem (by simp [len])
              intro r hr1 _; have hrl : r < len := hr1; simp [hrl]
            rw [hListEq, List.map_map]
            refine list_sum_map_le (List.range len) _ _ fun r hr => ?_
            have hrl : r < len := List.mem_range.mp hr
            simp only [Function.comp_apply, hrl, ↓reduceDIte]
            have hAlign := hDom.dds_slots_aligned j r hrl
            have hStageEq : (if len = 1 then 0 else if r = 0 then 1 else if r + 1 = len then 3 else 2) = stageOf r := by
              have hne1 : len ≠ 1 := by omega
              simp [stageOf, hne1]
            have hSlot : fIdx ((CD.ddsChain j)[r]'hrl) =
                sch.ddsSlot s.toShellSig (stageOf r) (tauAt r) (tauAt (r + 1)) := by
              have hA : r < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
              have hB : r + 1 < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
              dsimp only [fIdx, s, tauAt]
              rw [DPState.toShellSig_ofShellSig, ← hStageEq, dite_eq_left hA, dite_eq_left hB]
              dsimp only at hAlign
              exact hAlign
            rw [hSlot]
            by_cases hltF : sch.ddsSlot s.toShellSig (stageOf r) (tauAt r) (tauAt (r + 1)) < cert.faceBounds.size
            · exact hOracleFace _ hltF
            · rw [← hSlot] at hltF
              have hfMem : (CD.ddsChain j)[r]'hrl ∈ E.survivingFaces :=
                (Finset.mem_sdiff.mp (Finset.mem_toList.mp
                  (CD.faces_perm.subset (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
                    List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hrl))⟩)))).1
              exact absurd (hCompat.faceIdx_lt _ hfMem) hltF
          have hSumEq : ((List.range len).map wAt).sum =
              ((List.range len).map fun r =>
                cert.faceBounds.getD
                  (sch.ddsSlot s.toShellSig (stageOf r) (tauAt r) (tauAt (r + 1))) 0).sum -
              ((len : Int) * cert.Cs + corridorA2Ysum P CD j) := by
            have hYeq : ((List.range len).map fun r =>
                cert.Y.getD (tauAt r) 0 + cert.Y.getD (tauAt (r + 1)) 0).sum =
                corridorA2Ysum P CD j := by
              unfold corridorA2Ysum
              apply congrArg List.sum
              apply List.map_congr_left
              intro r hr
              have hrl : r < len := List.mem_range.mp hr
              have hA : r < (CD.ddsVerts j).length := by omega
              have hB : r + 1 < (CD.ddsVerts j).length := by omega
              dsimp only [tauAt]
              rw [dite_eq_left hA, dite_eq_left hB, dite_eq_left hrl]
            have hwEq : ∀ r, wAt r =
                cert.faceBounds.getD
                  (sch.ddsSlot s.toShellSig (stageOf r) (tauAt r) (tauAt (r + 1))) 0 -
                (cert.Cs + (cert.Y.getD (tauAt r) 0 + cert.Y.getD (tauAt (r + 1)) 0)) := by
              intro r; dsimp only [wAt]; ring
            rw [List.map_congr_left fun r _ => hwEq r, list_map_sub_int_s, list_map_add_int_s, hYeq]
            simp
          rw [hpwW', hSumEq]
          have hDiv := list_sum_div_int_r (List.range len)
            (fun r => cert.faceBounds.getD
              (sch.ddsSlot s.toShellSig (stageOf r) (tauAt r) (tauAt (r + 1))) 0) S
          simp only [List.map_nil, List.sum_nil, add_zero, Int.cast_sub, Int.cast_neg,
            sub_div, neg_div, hDiv]
          linarith
        let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
          edge := {
            src := sch.stateId ⟨.l1, corridorPbIn CD j, s.toShellSig, P.tauOf (CD.deepLeft j), CD.gbNext j, pR⟩
            dst := sch.stateId ⟨.l2, false, s.toShellSig, P.tauOf (CD.deepRight j), CD.gbNext j, pR⟩
            kind := .a2Psi blkIdx (P.tauOf (CD.deepLeft j)) (P.tauOf (CD.deepRight j))
            faceIdxs := #[], bndIdxs := #[], padIdxs := #[],
            piAngleNum := 0, extraConst := 0, cXb0 := false, pbIn := false }
          edge_mem := hmemEdge
          directFaces := [], directFaces_idx := rfl, directBnds := [], directBnds_idx := rfl,
          directPads := [], directPads_idx := rfl, blockFaces := CD.ddsChain j, blockBnds := [],
          blockConst := -((len : Int) * cert.Cs + corridorA2Ysum P CD j),
          blockWitness := .psi hblkLt pw
          block_bound := hBlkBound
        }
        have hNE : ¬ (CD.ddsChain j).isEmpty := by
          cases hc : CD.ddsChain j with
          | nil => rw [hc] at hLen2; cases hLen2
          | cons _ _ => simp
        refine ⟨tr, ?_, ?_, by simp [tr], rfl, rfl, rfl, by simp [tr, hNE],
          fun h => by simp [tr] at h, ?_⟩
        · simp [tr, s, pR, DPState.toShellSig_ofShellSig]
        · simp [tr, s, pR, corridorPbOut, hNE, DPState.toShellSig_ofShellSig]
        · simp [tr, len]
  -- 4. Build online `trA3` traces across `.directSSO`, `.singlePocket`, and `.doublePocket` (unfactored & factored `C6`)
  have hA3Ex : ∀ j : Fin CD.R,
      ∃ tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx,
        tr.edge.src = sch.stateId ⟨.l2, corridorPbOut CD j, CD.core_sig j,
          P.tauOf (CD.deepRight j), DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev cert.a (CD.core_sig (finRotate CD.R j)) (CD.step j), cutPairAt E (CD.stepStartPos j)⟩ ∧
        tr.edge.dst = sch.stateId ⟨.l0, corridorPbOut CD j, CD.core_sig (finRotate CD.R j),
          P.tauOf (CD.deepRight j), DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext cert.a (CD.core_sig j) (CD.step j), cutPairAt E (CD.coreStartPos (finRotate CD.R j))⟩ ∧
        tr.directFaces ++ tr.blockFaces = CD.dssFace j :: (CD.step j).nonDssFaces ∧
        tr.directBnds ++ tr.blockBnds = (CD.step j).fanBnds ∧
        tr.directPads = (CD.step j).fanPads ∧
        ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) =
          -2 * (((CD.step j).shellSites).map P.pShell).sum ∧
        tr.edge.cXb0 = false ∧
        tr.edge.extraConst + tr.blockConst =
          (if (CD.step j).isSinglePocket then cert.lamEar else 0) +
          (corridorTrigStep CD j : Int) * cert.lamG -
            (cert.X.getD (P.tauOf (CD.deepRight j)) 0 +
             ((CD.step j).shellSites.length : Int) * cert.A +
             ((CD.step j).fanBnds.length : Int) * cert.Bp +
             ((CD.step j).fanPads.length : Int) * cert.Leaf +
             corridorMCostA3 P sch CD j +
             (corridorNc2Of E (CD.step j).fanBnds : Int) * cert.Me2 +
             (if (CD.step j).isDoublePocket then cert.M2 else 0)) := by
    intro j
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let pL := cutPairAt E (CD.stepStartPos j)
    let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
    have hIn3 := hDom.a3_in_items j
    have hSlots3 := hDom.step_slots_aligned j
    have hPS3 := hPShell.pShell_step_eq j
    cases hst : CD.step j with
    | directSSO fSso =>
      rw [hst] at hIn3 hSlots3 hPS3
      obtain ⟨hMem3, hPR⟩ := hIn3
      obtain ⟨ti, htiLt, htiEq, hmem⟩ :=
        hOnline.a3_complete (corridorPbOut CD j) s1 s2
          (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
          (pairIdxOf env.c.pairs (cutPairToPair pL)) hMem3
      have htiP : ti = P.tauOf (CD.deepRight j) :=
        hDom.tauAll_eq_imp_eq ti (P.tauOf (CD.deepRight j))
          (by rw [hDom.pTau_sz_eq_X]; exact htiLt) (P.tau_lt _ (CD.deepRight_mem j)).1 htiEq
      rw [htiP, hPR] at hmem
      have hga1 : s2.toShellSig.gbL cert.a = DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev cert.a (CD.core_sig (finRotate CD.R j)) (CD.step j) := by
        simp [hst, s2, DPState.toShellSig_ofShellSig, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev]
      have hgb2 : s1.toShellSig.gbR cert.a = DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext cert.a (CD.core_sig j) (CD.step j) := by
        simp [hst, s1, DPState.toShellSig_ofShellSig, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext]
      have hstepEq : pL = pR := by
        have h := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.coreStartPos_next CD j
        rw [hst] at h
        simpa [pL, pR, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.fanBnds] using congrArg (cutPairAt E) h
      let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
        edge := {
          src := sch.stateId ⟨.l2, corridorPbOut CD j, s1.toShellSig, P.tauOf (CD.deepRight j),
            s2.toShellSig.gbL cert.a, pL⟩
          dst := sch.stateId ⟨.l0, corridorPbOut CD j, s2.toShellSig, P.tauOf (CD.deepRight j),
            s1.toShellSig.gbR cert.a, pL⟩
          kind := .a3
          faceIdxs := #[(sch.a3Slots s1.toShellSig s2.toShellSig (P.tauOf (CD.deepRight j))).1,
                       (sch.a3Slots s1.toShellSig s2.toShellSig (P.tauOf (CD.deepRight j))).2]
          bndIdxs := #[], padIdxs := #[], piAngleNum := 0
          extraConst := a3ExtraConst cert (P.tauOf (CD.deepRight j))
          cXb0 := false, pbIn := false }
        edge_mem := hmem
        directFaces := [CD.dssFace j, fSso]
        directFaces_idx := by
          simp [fIdx, s1, s2, DPState.toShellSig_ofShellSig, hSlots3.1, hSlots3.2]
        directBnds := [], directBnds_idx := rfl, directPads := [], directPads_idx := rfl,
        blockFaces := [], blockBnds := [], blockConst := 0,
        blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        block_bound := by simp [K4EdgeBlockWitness.weight]
      }
      refine ⟨tr, ?_, ?_, by simp [tr, K4CorridorStep.nonDssFaces], rfl, rfl, ?_, rfl, ?_⟩
      · simp [tr, hst, s1, pL, hga1, DPState.toShellSig_ofShellSig]
      · simp [tr, hst, s2, pL, pR, hgb2, hstepEq, DPState.toShellSig_ofShellSig]
      · simp [tr, K4CorridorStep.shellSites]
      · simp [tr, a3ExtraConst, K4CorridorStep.isSinglePocket, K4CorridorStep.isDoublePocket,
          corridorTrigStep, K4CorridorStep.triggersG, K4CorridorStep.shellSites,
          K4CorridorStep.fanBnds, K4CorridorStep.fanPads, corridorMCostA3, hst, corridorNc2Of]
    | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      rw [hst] at hIn3 hSlots3 hPS3
      obtain ⟨hAllow, hMem3⟩ := hIn3
      let tip := DPState.ofShellSig tipSig
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      let pat := cutPatFromKinds tip.isLp tip.gL ck pL pR
      obtain ⟨ti, htiLt, htiEq, hmem⟩ :=
        hOnline.a3_ear_complete (hDom.cert_allowS1_eq.trans hAllow)
          (corridorPbOut CD j) s1 s2 tip pat
          (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) hMem3 ck pL pR rfl
      have htiP : ti = P.tauOf (CD.deepRight j) :=
        hDom.tauAll_eq_imp_eq ti (P.tauOf (CD.deepRight j))
          (by rw [hDom.pTau_sz_eq_X]; exact htiLt) (P.tau_lt _ (CD.deepRight_mem j)).1 htiEq
      rw [htiP] at hmem
      have hLen := CD.step_len_ok j
      rw [hst] at hLen
      let nc1 := (ck.filter (· == .ear1)).length
      let nc2 := (ck.filter (· == .quad2)).length
      let ai : Option Nat :=
        if cert.mTau && nc1 == 1 then some (sch.mAlphaIdxOf (P.tauOf (CD.deepRight j)) false) else none
      let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
        edge := {
          src := sch.stateId ⟨.l2, corridorPbOut CD j, s1.toShellSig, P.tauOf (CD.deepRight j),
            tip.toShellSig.gbL cert.a, pL⟩
          dst := sch.stateId ⟨.l0, corridorPbOut CD j, s2.toShellSig, P.tauOf (CD.deepRight j),
            tip.toShellSig.gbR cert.a, pR⟩
          kind := .a3Ear
          faceIdxs := (sch.a3EarSlots s1.toShellSig s2.toShellSig (P.tauOf (CD.deepRight j))
            tip.toShellSig ck pL pR).1.toArray
          bndIdxs := (sch.a3EarSlots s1.toShellSig s2.toShellSig (P.tauOf (CD.deepRight j))
            tip.toShellSig ck pL pR).2.1.toArray
          padIdxs := (sch.a3EarSlots s1.toShellSig s2.toShellSig (P.tauOf (CD.deepRight j))
            tip.toShellSig ck pL pR).2.2.toArray
          piAngleNum := -2 * sch.pTipNum tip.toShellSig
          extraConst := a3EarExtraConst cert (P.tauOf (CD.deepRight j))
            tip.toShellSig.fanBlocks tip.toShellSig.leafCount nc1 nc2 ai
          cXb0 := false, pbIn := false }
        edge_mem := by simpa [s1, s2, tip, ck, pL, pR, nc1, nc2, ai, DPState.toShellSig_ofShellSig] using hmem
        directFaces := CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF
        directFaces_idx := by simpa [fIdx, s1, s2, tip, ck, pL, pR, DPState.toShellSig_ofShellSig] using hSlots3.1
        directBnds := fanB
        directBnds_idx := by simpa [bIdx, s1, s2, tip, ck, pL, pR, DPState.toShellSig_ofShellSig] using hSlots3.2.1
        directPads := fanP
        directPads_idx := by simpa [pIdx, s1, s2, tip, ck, pL, pR, DPState.toShellSig_ofShellSig] using hSlots3.2.2
        blockFaces := [], blockBnds := [], blockConst := 0,
        blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
        block_bound := by simp [K4EdgeBlockWitness.weight]
      }
      refine ⟨tr, ?_, ?_, by simp [tr, K4CorridorStep.nonDssFaces], by simp [tr, K4CorridorStep.fanBnds],
        by simp [tr, K4CorridorStep.fanPads], ?_, rfl, ?_⟩
      · simp [tr, s1, tip, pL, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DPState.toShellSig_ofShellSig]
      · simp [tr, s2, tip, pR, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DPState.toShellSig_ofShellSig]
      · dsimp only [tr, K4CorridorStep.shellSites, tip]
        rw [List.map_singleton, List.sum_singleton, hPS3, DPState.toShellSig_ofShellSig]
        push_cast; ring
      · have hnc1Eq : nc1 = corridorNc1Of E fanB := by simp [nc1, ck, corridorNc1Of]
        have hnc2Eq : nc2 = corridorNc2Of E fanB := by simp [nc2, ck, corridorNc2Of]
        dsimp only [tr, a3EarExtraConst, K4CorridorStep.isSinglePocket, K4CorridorStep.isDoublePocket,
          corridorTrigStep, K4CorridorStep.triggersG, K4CorridorStep.shellSites,
          K4CorridorStep.fanBnds, K4CorridorStep.fanPads, corridorMCostA3, tip]
        rw [DPState.toShellSig_ofShellSig, hst, hLen.1, hLen.2.1, hnc1Eq, hnc2Eq]
        by_cases htg : 0 < cert.gThrPrice ∧ cert.gThrPrice ≤ tipSig.fanBlocks
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (if (decide (0 < cert.gThrPrice) && decide (cert.gThrPrice ≤ tipSig.fanBlocks)) = true
              then cert.lamG else 0) = cert.lamG by simp [htg.1, htg.2]]
          dsimp only [mAlphaCost, nc1, ai, ck, corridorNc1Of]
          by_cases hmt : (cert.mTau && (List.filter (fun x => x == K4CutKind.ear1)
              (fanB.map fun i => blockCutKind (E.blocks i))).length == 1) = true
          · simp [htg, hmt]
          · simp [htg, hmt]
        · have htgB : (decide (0 < cert.gThrPrice) && decide (cert.gThrPrice ≤ tipSig.fanBlocks)) = false := by
            rw [Bool.and_eq_false_iff]; by_contra h; push Not at h
            exact htg ⟨of_decide_eq_true (by cases h1 : decide (0 < cert.gThrPrice) <;> simp_all),
                       of_decide_eq_true (by cases h2 : decide (cert.gThrPrice ≤ tipSig.fanBlocks) <;> simp_all)⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (if (decide (0 < cert.gThrPrice) && decide (cert.gThrPrice ≤ tipSig.fanBlocks)) = true
              then cert.lamG else 0) = 0 by simp [htgB]]
          dsimp only [mAlphaCost, nc1, ai, ck, corridorNc1Of]
          by_cases hmt : (cert.mTau && (List.filter (fun x => x == K4CutKind.ear1)
              (fanB.map fun i => blockCutKind (E.blocks i))).length == 1) = true
          · simp [htg, hmt]
          · simp [htg, hmt]
    | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
      rw [hst] at hIn3 hSlots3 hPS3
      have hZeroP := hDom.a3_ear2_fac_zero_pads j
      have hGPos := hDom.a3_ear2_g_pos j
      rw [hst] at hZeroP hGPos
      have hLen := CD.step_len_ok j
      rw [hst] at hLen
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      have hZeroP' : (K4CorridorStep.doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB).fanPads = [] :=
        by dsimp only at hZeroP; exact hZeroP
      by_cases hFac : env.p.factoredC6 = 1
      · simp only [hFac, beq_self_eq_true, ↓reduceIte] at hIn3
        have hres := k4Online_a3_ear2_fac_trace hOnline hPShell hCompat hDom hOracleBnd
          j orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB hst (by rw [hst]; exact hZeroP') hGPos hLen hPS3 hFac
          hSlots3 hIn3
        simpa [hst] using hres
      · have hFacNe : (env.p.factoredC6 == 1) = false := by
          cases h : env.p.factoredC6 == 1 with
          | false => rfl
          | true => exact (hFac (beq_iff_eq.mp h)).elim
        simp only [hFacNe, Bool.false_eq_true, ↓reduceIte] at hIn3
        obtain ⟨hMaxC2, hMemUnfac⟩ := hIn3
        let pat := cutPatFromKinds false 0 ck pL pR
        obtain ⟨ti, htiLt, htiEq, _, hmem⟩ :=
          hOnline.a3_ear2_unfac_complete (hDom.cert_maxC2_eq.trans hMaxC2) hFac
            (corridorPbOut CD j) s1 s2 orient gT gM pat
            (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) hMemUnfac ck pL pR rfl
        have htiP : ti = P.tauOf (CD.deepRight j) :=
          hDom.tauAll_eq_imp_eq ti (P.tauOf (CD.deepRight j))
            (by rw [hDom.pTau_sz_eq_X]; exact htiLt) (P.tau_lt _ (CD.deepRight_mem j)).1 htiEq
        rw [htiP] at hmem
        let nc1 := (ck.filter (· == .ear1)).length
        let nc2 := (ck.filter (· == .quad2)).length
        let tr : K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx := {
          edge := {
            src := sch.stateId ⟨.l2, corridorPbOut CD j, s1.toShellSig, P.tauOf (CD.deepRight j),
              orient.ga1 gT gM, pL⟩
            dst := sch.stateId ⟨.l0, corridorPbOut CD j, s2.toShellSig, P.tauOf (CD.deepRight j),
              orient.gb2 gT gM, pR⟩
            kind := .a3Ear2 none
            faceIdxs := (sch.a3Ear2Slots s1.toShellSig s2.toShellSig
              (P.tauOf (CD.deepRight j)) orient gT gM ck pL pR).1.toArray
            bndIdxs := (sch.a3Ear2Slots s1.toShellSig s2.toShellSig
              (P.tauOf (CD.deepRight j)) orient gT gM ck pL pR).2.toArray
            padIdxs := #[], piAngleNum := -2 * sch.pEar2Num orient gT gM
            extraConst := a3Ear2UnfactoredExtraConst cert (P.tauOf (CD.deepRight j)) gT gM nc1 nc2
            cXb0 := false, pbIn := false }
          edge_mem := hmem
          directFaces := CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF
          directFaces_idx := by
            dsimp only [fIdx, s1, s2] at hSlots3 ⊢
            rw [DPState.toShellSig_ofShellSig, DPState.toShellSig_ofShellSig]
            exact hSlots3.1
          directBnds := fanB
          directBnds_idx := by
            dsimp only [bIdx, s1, s2] at hSlots3 ⊢
            rw [DPState.toShellSig_ofShellSig, DPState.toShellSig_ofShellSig]
            exact hSlots3.2
          directPads := [], directPads_idx := rfl, blockFaces := [], blockBnds := [],
          blockConst := 0,
          blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
          block_bound := by simp [K4EdgeBlockWitness.weight]
        }
        refine ⟨tr, ?_, ?_, by simp [tr, K4CorridorStep.nonDssFaces], by simp [tr, K4CorridorStep.fanBnds],
          by simp [tr, hZeroP'], ?_, rfl, ?_⟩
        · dsimp only [tr, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, s1, pL]
          rw [DPState.toShellSig_ofShellSig]
        · dsimp only [tr, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, s2, pR]
          rw [DPState.toShellSig_ofShellSig]
        · dsimp only [tr, K4CorridorStep.shellSites]
          rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, hPS3]
          push_cast; ring
        · have hnc1Eq : nc1 = corridorNc1Of E fanB := by simp [nc1, ck, corridorNc1Of]
          have hnc2Eq : nc2 = corridorNc2Of E fanB := by simp [nc2, ck, corridorNc2Of]
          dsimp only [tr, a3Ear2UnfactoredExtraConst, K4CorridorStep.isSinglePocket,
            K4CorridorStep.isDoublePocket, corridorTrigStep, K4CorridorStep.triggersG,
            K4CorridorStep.shellSites, K4CorridorStep.fanBnds, corridorMCostA3]
          rw [hst, hLen, hZeroP', hnc1Eq, hnc2Eq]
          simp only [List.length_cons, List.length_nil]
          by_cases htg : 0 < cert.gThrPrice ∧ (cert.gThrPrice ≤ gT ∨ cert.gThrPrice ≤ gM)
          · have hor : (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM)) = true := by
              rw [Bool.or_eq_true]; exact htg.2.imp decide_eq_true decide_eq_true
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (if (decide (0 < cert.gThrPrice) && (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = true
                then cert.lamG else 0) = cert.lamG by simp [htg.1, hor]]
            simp [htg]
          · have htgB : (decide (0 < cert.gThrPrice) && (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = false := by
              rw [Bool.and_eq_false_iff]; by_contra h; push Not at h
              have h1 : 0 < cert.gThrPrice := by
                cases hx : decide (0 < cert.gThrPrice) with
                | true => exact of_decide_eq_true hx
                | false => exact absurd hx h.1
              have h2 : (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM)) = true := by
                cases hx : (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM)) with
                | true => rfl
                | false => exact absurd hx h.2
              rw [Bool.or_eq_true] at h2
              exact htg ⟨h1, h2.imp of_decide_eq_true of_decide_eq_true⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (if (decide (0 < cert.gThrPrice) && (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = true
                then cert.lamG else 0) = 0 by simp [htgB]]
            simp [htg]
  -- 5. Assemble the 3R-step cyclic trace list & discharge `k4Online_excluded_of_traces`
  let trA1 (j : Fin CD.R) := (hA1Ex j).choose
  let trA2 (j : Fin CD.R) := (hA2Ex j).choose
  let trA3 (j : Fin CD.R) := (hA3Ex j).choose
  have h1Sp (j : Fin CD.R) := (hA1Ex j).choose_spec
  have h2Sp (j : Fin CD.R) := (hA2Ex j).choose_spec
  have h3Sp (j : Fin CD.R) := (hA3Ex j).choose_spec
  let stepTraces (j : Fin CD.R) : List (K4OnlineTrace D cert E P Ophys fIdx bIdx pIdx) :=
    [trA1 j, trA2 j, trA3 j]
  let traces := (List.finRange CD.R).flatMap stepTraces
  let startState := (trA1 ⟨0, CD.hR_pos⟩).edge.src
  have hBndsPerm := corridorBndsPerm CD
  have hCycleClosed :
      (traces.map (·.edge)).foldl (fun cur e => if cur == some e.src then some e.dst else none)
        (some startState) = some startState := by
    have hmapFlat : traces.map (·.edge) =
        (List.finRange CD.R).flatMap fun j => [(trA1 j).edge, (trA2 j).edge, (trA3 j).edge] := by
      simp [traces, stepTraces, List.map_flatMap]
    rw [hmapFlat]
    exact foldl_flatMap_finRange_cycle CD.hR_pos
      (fun j => [(trA1 j).edge, (trA2 j).edge, (trA3 j).edge])
      (fun j => (trA1 j).edge.src)
      (fun j => by
        have hc12 : (trA1 j).edge.dst = (trA2 j).edge.src :=
          (h1Sp j).2.1.trans (h2Sp j).1.symm
        have hc23 : (trA2 j).edge.dst = (trA3 j).edge.src := by
          rw [(h2Sp j).2.1, (h3Sp j).1]
          have hga : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev cert.a (CD.core_sig (finRotate CD.R j)) (CD.step j) = CD.gbNext j := rfl
          rw [hga]
        have hc31 : (trA3 j).edge.dst = (trA1 (finRotate CD.R j)).edge.src := by
          rw [(h3Sp j).2.1, (h1Sp (finRotate CD.R j)).1, CD.deep_chained j]
          have hgb : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext cert.a (CD.core_sig j) (CD.step j) = CD.gbPrev (finRotate CD.R j) := by
            unfold K4CorridorDecomp.gbPrev
            rw [Equiv.symm_apply_apply]
          have hpb : corridorPbOut CD j = corridorPbIn CD (finRotate CD.R j) := by
            unfold corridorPbOut corridorPbIn
            rw [Equiv.symm_apply_apply]
          rw [hgb, hpb]
        simp only [List.foldl_cons, List.foldl_nil, beq_self_eq_true, ↓reduceIte,
          hc12, hc23, hc31])
  have hFacesPerm :
      (traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces).Perm
        (E.survivingFaces \ dddFaces D).toList := by
    have hflat : (traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces) =
        (List.finRange CD.R).flatMap fun j =>
          CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces) := by
      dsimp only [traces]; rw [List.flatMap_assoc]
      apply congrArg List.flatten
      apply List.map_congr_left; intro j _
      simp only [stepTraces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [(h1Sp j).2.2.1, (h2Sp j).2.2.1, (h3Sp j).2.2.1, List.append_assoc]
    rw [hflat]; exact CD.faces_perm
  have hBndsPermT :
      (traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds).Perm
        (Finset.univ : Finset (Fin cert.B0)).toList := by
    have hflat : (traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds) =
        (List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds := by
      dsimp only [traces]; rw [List.flatMap_assoc]
      apply congrArg List.flatten
      apply List.map_congr_left; intro j _
      simp only [stepTraces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [(h1Sp j).2.2.2.1, (h2Sp j).2.2.2.1, (h3Sp j).2.2.2.1, List.nil_append]
    rw [hflat]; exact hBndsPerm
  have hPadsPermT :
      (traces.flatMap fun tr => tr.directPads).Perm (excisedLeafPadBlocks E).toList := by
    have hflat : (traces.flatMap fun tr => tr.directPads) =
        (List.finRange CD.R).flatMap fun j => CD.coreFanPads j ++ (CD.step j).fanPads := by
      dsimp only [traces]; rw [List.flatMap_assoc]
      apply congrArg List.flatten
      apply List.map_congr_left; intro j _
      simp only [stepTraces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [(h1Sp j).2.2.2.2.1, (h2Sp j).2.2.2.2.1, (h3Sp j).2.2.2.2.1, List.nil_append]
    rw [hflat]; exact hDom.padBlocks_perm
  have hShellAngle :
      (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
        -2 * (∑ s ∈ E.survivingShell, (buildK4GlobalDualWeights D cert P).p s) := by
    have hStepAng (j : Fin CD.R) :
        ((stepTraces j).map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
          -2 * ((CD.core j :: (CD.step j).shellSites).map P.pShell).sum := by
      have h1 : ((trA1 j).edge.piAngleNum : ℝ) / (cert.den : ℝ) = -2 * P.pShell (CD.core j) := by
        rw [(h1Sp j).2.2.2.2.2.1, hPShell.pShell_core_eq j]; push_cast; ring
      have h2 : ((trA2 j).edge.piAngleNum : ℝ) / (cert.den : ℝ) = 0 := by
        rw [(h2Sp j).2.2.2.2.2.1]; simp
      have h3 := (h3Sp j).2.2.2.2.2.1
      simp only [stepTraces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1, h2, h3]; ring
    have hW_p : ∀ s ∈ E.survivingShell, (buildK4GlobalDualWeights D cert P).p s = P.pShell s :=
      fun s hs => buildK4GlobalDualWeights_p_shell D cert P (Finset.mem_sdiff.mp hs).1
    rw [Finset.sum_congr rfl hW_p]
    have htraceSum : (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
        ((List.finRange CD.R).map fun j =>
          ((stepTraces j).map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum).sum := by
      dsimp only [traces]; rw [List.map_flatMap]
      have haux : ∀ l : List (Fin CD.R),
          (l.flatMap fun j => (stepTraces j).map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
          (l.map fun j => ((stepTraces j).map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
      exact haux _
    rw [htraceSum, List.map_congr_left fun j _ => hStepAng j]
    have hmul : ∀ (l : List (Fin CD.R)) (f : Fin CD.R → ℝ),
        (l.map fun x => -2 * f x).sum = -2 * (l.map f).sum := by
      intro l f; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith
    rw [hmul]; congr 1
    have hfm : ((List.finRange CD.R).map fun j =>
        ((CD.core j :: (CD.step j).shellSites).map P.pShell).sum).sum =
        (((List.finRange CD.R).flatMap fun j => CD.core j :: (CD.step j).shellSites).map P.pShell).sum := by
      rw [list_sum_flatMap_r]
    rw [hfm, (CD.shell_perm.map P.pShell).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe,
      Finset.coe_toList]; rfl
  let nTrig : ℕ :=
    ((List.finRange CD.R).map fun j => corridorTrigCore CD j + corridorTrigStep CD j).sum
  have hTrigGuard : 0 < cert.gThrPrice → 1 ≤ nTrig := by
    intro hgPos
    obtain ⟨j, hj⟩ := CD.gThr_surv hgPos
    have hpos : 1 ≤ corridorTrigCore CD j + corridorTrigStep CD j := by
      rcases hj with hc | hs
      · have : corridorTrigCore CD j = 1 := by simp [corridorTrigCore, hgPos, hc]
        omega
      · have : corridorTrigStep CD j = 1 := by simp [corridorTrigStep, hs]
        omega
    have hle : corridorTrigCore CD j + corridorTrigStep CD j ≤ nTrig := by
      dsimp only [nTrig]; rw [sum_finRange_eq_sum_univ_nat]
      exact Finset.single_le_sum (f := fun j' => corridorTrigCore CD j' + corridorTrigStep CD j')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hN2Count : (traces.filter fun tr => tr.edge.cXb0).length =
      ∑ v ∈ DeepSites D, corridorN2Of CD v := by
    rw [show traces = (List.finRange CD.R).flatMap stepTraces from rfl, list_filter_length_flatMap_s]
    have hstep (j : Fin CD.R) :
        ((stepTraces j).filter fun tr => tr.edge.cXb0).length =
          if (CD.ddsChain j).isEmpty then 1 else 0 := by
      simp only [stepTraces, List.filter_cons, List.filter_nil]
      rw [(h1Sp j).2.2.2.2.2.2.1, (h2Sp j).2.2.2.2.2.2.1, (h3Sp j).2.2.2.2.2.2.1]
      cases (CD.ddsChain j).isEmpty <;> simp
    rw [List.map_congr_left fun j _ => hstep j, sum_finRange_eq_sum_univ_nat]
    calc (∑ j : Fin CD.R, if (CD.ddsChain j).isEmpty = true then 1 else 0)
        = ∑ j : Fin CD.R, ∑ v ∈ DeepSites D,
            if CD.deepRight j = v ∧ (CD.ddsChain j).isEmpty = true then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases (CD.ddsChain j).isEmpty <;> simp [CD.deepRight_mem j]
      _ = ∑ v ∈ DeepSites D, ∑ j : Fin CD.R,
            if CD.deepRight j = v ∧ (CD.ddsChain j).isEmpty = true then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ DeepSites D, corridorN2Of CD v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [corridorN2Of, Finset.card_filter]
  have hN3Count : (cert.mu3Lo ≠ 0 ∨ cert.mu3Hi ≠ 0) →
      (traces.filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length =
        ∑ v ∈ DeepSites D, corridorN3Of CD v := by
    intro hmu3
    have hUseN3 : cert.useN3 = true := by
      apply hG.mu3_requires_useN3
      have h1 := hG.mu3Lo_nonneg; have h2 := hG.mu3Hi_nonneg
      rcases hmu3 with h | h <;> [left; right] <;> omega
    rw [show traces = (List.finRange CD.R).flatMap stepTraces from rfl, list_filter_length_flatMap_s]
    have hstep (j : Fin CD.R) :
        ((stepTraces j).filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length =
          if (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty then 1 else 0 := by
      have h1 : (cert.useN3 && (trA1 j).edge.pbIn && (trA1 j).edge.cXb0) = false := by
        rw [(h1Sp j).2.2.2.2.2.2.1, Bool.and_false]
      have h3 : (cert.useN3 && (trA3 j).edge.pbIn && (trA3 j).edge.cXb0) = false := by
        rw [(h3Sp j).2.2.2.2.2.2.1, Bool.and_false]
      have h2 : (cert.useN3 && (trA2 j).edge.pbIn && (trA2 j).edge.cXb0) =
          ((CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty) := by
        cases hxb : (CD.ddsChain j).isEmpty with
        | false => rw [(h2Sp j).2.2.2.2.2.2.1, hxb, Bool.and_false, Bool.and_false]
        | true =>
          have hc : (trA2 j).edge.cXb0 = true := by rw [(h2Sp j).2.2.2.2.2.2.1, hxb]
          rw [hc, (h2Sp j).2.2.2.2.2.2.2.1 hc, hUseN3]
          simp [corridorPbIn, hUseN3]
      simp only [stepTraces, List.filter_cons, List.filter_nil, h1, h2, h3,
        Bool.false_eq_true, ↓reduceIte]
      cases ((CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty) <;> simp
    rw [List.map_congr_left fun j _ => hstep j, sum_finRange_eq_sum_univ_nat]
    calc (∑ j : Fin CD.R,
            if ((CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty) = true
            then 1 else 0)
        = ∑ j : Fin CD.R, ∑ v ∈ DeepSites D,
            if CD.deepRight j = v ∧
              (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty = true ∧
              (CD.ddsChain j).isEmpty = true
            then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty <;>
              cases (CD.ddsChain j).isEmpty <;> simp [CD.deepRight_mem j]
      _ = ∑ v ∈ DeepSites D, ∑ j : Fin CD.R,
            if CD.deepRight j = v ∧
              (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty = true ∧
              (CD.ddsChain j).isEmpty = true
            then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ DeepSites D, corridorN3Of CD v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [corridorN3Of, Finset.card_filter]
  have hConstBalance :
      (traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum =
        -((cert.K : Int) * cert.A +
          (cert.B0 : Int) * cert.Bp +
          (2 * (cert.d : Int) - 2 - ((dddFaces D).card : Int)) * cert.Cs +
          mBudget +
          (cert.a : Int) * cert.Leaf +
          (cert.e2 : Int) * cert.Me2 +
          (if cert.maxC2 then (CD.c2Count : Int) * cert.M2 else 0) +
          ∑ v ∈ DeepSites D,
            ((deepDssCount D v : Int) * cert.X.getD (P.tauOf v) 0 +
             2 * (deepBranchCount D v : Int) * cert.Y.getD (P.tauOf v) 0)) +
        (CD.sCount : Int) * cert.lamEar +
        (nTrig : Int) * cert.lamG := by
    have hSumK : ((List.finRange CD.R).map fun j => (1 + ((CD.step j).shellSites.length : Int))).sum =
        (cert.K : Int) := by
      have hNat : ((List.finRange CD.R).map fun j => 1 + (CD.step j).shellSites.length).sum = cert.K := by
        have hlen := CD.shell_perm.length_eq
        rw [list_flatMap_length, Finset.length_toList] at hlen
        have hsub : E.excisedLeafSites ⊆ ShellSites D := fun x hx => by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx; exact E.leaves_subset_shell i hi
        have hLeafCard : E.excisedLeafSites.card = cert.a := by
          rw [K4ExcisedComplex.excisedLeafSites, Finset.card_biUnion E.leaves_disjoint]
          have h1 : ∀ i : Fin cert.B0, (E.blocks i).excisedLeaves.card =
              if isLeafBlock (E.blocks i) then 1 else 0 := fun i => by
            cases E.blocks i <;> simp [K4ExcisionBlock.excisedLeaves, isLeafBlock]
          rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.card_filter]
          exact CD.leaf_blocks_count
        have hs := Finset.card_union_of_disjoint
          (disjoint_sdiff_self_left (x := E.excisedLeafSites) (y := ShellSites D))
        rw [Finset.sdiff_union_of_subset hsub, ShellSites_card, hMatch.K_eq, hLeafCard] at hs
        have hSurvCard : E.survivingShell.card = cert.K := by
          unfold K4ExcisedComplex.survivingShell; omega
        rw [hSurvCard] at hlen
        simpa [Nat.add_comm] using hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => (1 + ((CD.step j).shellSites.length : Int))).sum =
          ((l.map fun j => 1 + (CD.step j).shellSites.length).sum : Int) := fun l => by
        induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    have hSumB0 : ((List.finRange CD.R).map fun j =>
        (((CD.coreFanBnds j).length : Int) + ((CD.step j).fanBnds.length : Int))).sum = (cert.B0 : Int) := by
      have hNat : ((List.finRange CD.R).map fun j =>
          (CD.coreFanBnds j).length + (CD.step j).fanBnds.length).sum = cert.B0 := by
        have hlen := hBndsPerm.length_eq
        rw [list_flatMap_length, Finset.length_toList, Finset.card_univ, Fintype.card_fin] at hlen
        simpa [List.length_append] using hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => (((CD.coreFanBnds j).length : Int) + ((CD.step j).fanBnds.length : Int))).sum =
          ((l.map fun j => (CD.coreFanBnds j).length + (CD.step j).fanBnds.length).sum : Int) := fun l => by
        induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    have hSumA : ((List.finRange CD.R).map fun j =>
        (((CD.coreFanPads j).length : Int) + ((CD.step j).fanPads.length : Int))).sum = (cert.a : Int) := by
      have hNat : ((List.finRange CD.R).map fun j =>
          (CD.coreFanPads j).length + (CD.step j).fanPads.length).sum = cert.a := by
        have hlen := CD.pads_perm.length_eq
        rw [list_flatMap_length, Finset.length_toList, CD.leaf_blocks_count] at hlen
        simpa [List.length_append] using hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => (((CD.coreFanPads j).length : Int) + ((CD.step j).fanPads.length : Int))).sum =
          ((l.map fun j => (CD.coreFanPads j).length + (CD.step j).fanPads.length).sum : Int) := fun l => by
        induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    have hSumE2 : ((List.finRange CD.R).map fun j =>
        ((corridorNc2Of E (CD.coreFanBnds j) : Int) + (corridorNc2Of E (CD.step j).fanBnds : Int))).sum =
        (cert.e2 : Int) := by
      have hnc2Eq : ∀ l : List (Fin cert.B0),
          corridorNc2Of E l = (l.filter fun i => isQuadBlock (E.blocks i)).length := fun l => by
        unfold corridorNc2Of; rw [List.filter_map, List.length_map]; congr 1
        apply List.filter_congr; intro i _; dsimp only [Function.comp_apply]; cases E.blocks i <;> rfl
      have hNat : ((List.finRange CD.R).map fun j =>
          corridorNc2Of E (CD.coreFanBnds j) + corridorNc2Of E (CD.step j).fanBnds).sum = cert.e2 := by
        have h1 := finset_filter_card_of_perm_list_s _ Finset.univ
          (fun i => isQuadBlock (E.blocks i)) hBndsPerm
        rw [CD.quad2_blocks_count, list_filter_length_flatMap_s] at h1
        simpa [hnc2Eq, List.filter_append] using h1
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => ((corridorNc2Of E (CD.coreFanBnds j) : Int) +
            (corridorNc2Of E (CD.step j).fanBnds : Int))).sum =
          ((l.map fun j => corridorNc2Of E (CD.coreFanBnds j) +
            corridorNc2Of E (CD.step j).fanBnds).sum : Int) := fun l => by
        induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    have hSumM : ((List.finRange CD.R).map fun j =>
        corridorMCostA1 P sch CD j + corridorMCostA3 P sch CD j).sum = mBudget := by
      have hnc1Eq : ∀ l : List (Fin cert.B0),
          corridorNc1Of E l = (l.filter fun i => isSingleEarBlock (E.blocks i)).length := fun l => by
        unfold corridorNc1Of; rw [List.filter_map, List.length_map]; congr 1
        apply List.filter_congr; intro i _; dsimp only [Function.comp_apply]; cases E.blocks i <;> rfl
      by_cases hm : cert.mTau = true
      · have hM0 : cert.M = 0 := (hG.mTau_true hm).2.2.2.2.2.1
        have hNoC2 : cert.maxC2 = false := (hG.mTau_true hm).2.2.2.2.1
        let hex := exists_unique_mTau_anchor hchk CD hm
        let j0 := hex.choose
        let inCore := hex.choose_spec.choose
        have hUniq := hex.choose_spec.choose_spec.1
        have hEach (j : Fin CD.R) :
            corridorMCostA1 P sch CD j + corridorMCostA3 P sch CD j =
              if j = j0 then mBudget else 0 := by
          have hu := hUniq j
          have h1 : corridorNc1Of E (CD.coreFanBnds j) = if inCore && j == j0 then 1 else 0 := by
            rw [hnc1Eq]; exact hu.1
          have h2 : corridorNc1Of E (CD.step j).fanBnds = if !inCore && j == j0 then 1 else 0 := by
            rw [hnc1Eq]; exact hu.2
          have hxbEq : ((CD.core_sig j).xb == 0) = (CD.ddsChain j).isEmpty := by
            rw [CD.core_xb_eq j]; cases CD.ddsChain j <;> simp
          have hA1v : corridorMCostA1 P sch CD j =
              if inCore && j == j0 then
                cert.mAlphaList.getD (sch.mAlphaIdxOf (P.tauOf (CD.deepLeft j)) (CD.ddsChain j).isEmpty) 0
              else 0 := by
            unfold corridorMCostA1; rw [h1, hxbEq]
            cases hin : inCore <;> by_cases hjj : j = j0 <;> simp [hm, hM0, mAlphaCost, hjj]
          have hA3v : corridorMCostA3 P sch CD j =
              if !inCore && j == j0 then
                cert.mAlphaList.getD (sch.mAlphaIdxOf (P.tauOf (CD.deepRight j)) false) 0
              else 0 := by
            unfold corridorMCostA3
            cases hst : CD.step j with
            | directSSO _ =>
              rw [hst] at h2
              simp only [K4CorridorStep.fanBnds, corridorNc1Of, List.map_nil, List.filter_nil,
                List.length_nil] at h2
              cases hin : inCore <;> by_cases hjj : j = j0 <;> simp [hin, hjj] at h2 ⊢
            | singlePocket _ _ _ _ _ _ fanB _ =>
              rw [hst] at h2; dsimp only [K4CorridorStep.fanBnds] at h2 ⊢; rw [h2]
              cases inCore <;> by_cases hjj : j = j0 <;> simp [hm, hM0, mAlphaCost, hjj]
            | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              exfalso
              have h0 := hGuards.c2_zero hNoC2
              have hpos : 0 < CD.c2Count := by
                rw [← CD.doublePocket_count_eq]
                exact List.length_pos_of_mem (List.mem_filter.mpr
                  ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩)
              omega
          rw [hA1v, hA3v]
          have hMbudEq : mBudget = cert.mAlphaList.getD
              (sch.mAlphaIdxOf (P.tauOf (if inCore then CD.deepLeft j0 else CD.deepRight j0))
                (inCore && (CD.ddsChain j0).isEmpty)) 0 := by
            dsimp only [mBudget]; rw [dite_eq_left hm]
          rw [hMbudEq]
          by_cases hjj : j = j0
          · subst hjj; cases inCore <;> simp
          · simp [hjj]
        rw [List.map_congr_left fun j _ => hEach j, sum_finRange_eq_sum_univ_int]; simp
      · have hmf : cert.mTau = false := Bool.eq_false_iff.mpr hm
        have hBudEq : mBudget = (cert.e1 : Int) * cert.M := by simp [mBudget, hmf]
        rw [hBudEq]
        have hEach (j : Fin CD.R) :
            corridorMCostA1 P sch CD j + corridorMCostA3 P sch CD j =
              ((corridorNc1Of E (CD.coreFanBnds j) : Int) +
               (corridorNc1Of E (CD.step j).fanBnds : Int)) * cert.M := by
          have h1 : corridorMCostA1 P sch CD j = (corridorNc1Of E (CD.coreFanBnds j) : Int) * cert.M := by
            simp [corridorMCostA1, mAlphaCost, hmf]
          have h2 : corridorMCostA3 P sch CD j = (corridorNc1Of E (CD.step j).fanBnds : Int) * cert.M := by
            unfold corridorMCostA3
            cases CD.step j <;> simp [K4CorridorStep.fanBnds, corridorNc1Of, mAlphaCost, hmf]
          rw [h1, h2]; ring
        rw [List.map_congr_left fun j _ => hEach j, list_map_mul_const_int_s]
        congr 1
        have hNat : ((List.finRange CD.R).map fun j =>
            corridorNc1Of E (CD.coreFanBnds j) + corridorNc1Of E (CD.step j).fanBnds).sum = cert.e1 := by
          have h1 := finset_filter_card_of_perm_list_s _ Finset.univ
            (fun i => isSingleEarBlock (E.blocks i)) hBndsPerm
          rw [CD.ear1_blocks_count, list_filter_length_flatMap_s] at h1
          simpa [hnc1Eq, List.filter_append] using h1
        have hcast : ∀ l : List (Fin CD.R),
            (l.map fun j => ((corridorNc1Of E (CD.coreFanBnds j) : Int) +
              (corridorNc1Of E (CD.step j).fanBnds : Int))).sum =
            ((l.map fun j => corridorNc1Of E (CD.coreFanBnds j) +
              corridorNc1Of E (CD.step j).fanBnds).sum : Int) := fun l => by
          induction l with | nil => simp | cons x xs ih => simp [ih]
        rw [hcast, hNat]
    have hSumDds : ((List.finRange CD.R).map fun j => ((CD.ddsChain j).length : Int)).sum =
        2 * (cert.d : Int) - 2 - ((dddFaces D).card : Int) := by
      have hNat : ((List.finRange CD.R).map fun j => (CD.ddsChain j).length).sum = (ddsFaces D).card := by
        have hlen := CD.dds_perm.length_eq
        rw [list_flatMap_length, Finset.length_toList] at hlen; exact hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => ((CD.ddsChain j).length : Int)).sum =
          ((l.map fun j => (CD.ddsChain j).length).sum : Int) := fun l => by
        induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat, ← hMatch.d_eq]
      exact deep_dds_count_euler (CD.deep_euler.imp (fun h => hMatch.d_eq.trans h) (fun h => h.1))
    have hSumX : ((List.finRange CD.R).map fun j => cert.X.getD (P.tauOf (CD.deepRight j)) 0).sum =
        ∑ v ∈ DeepSites D, (deepDssCount D v : Int) * cert.X.getD (P.tauOf v) 0 := by
      rw [sum_finRange_eq_sum_univ_int]
      calc (∑ j : Fin CD.R, cert.X.getD (P.tauOf (CD.deepRight j)) 0)
          = ∑ j : Fin CD.R, ∑ v ∈ DeepSites D,
              if CD.deepRight j = v then cert.X.getD (P.tauOf v) 0 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_; simp [CD.deepRight_mem j]
        _ = ∑ v ∈ DeepSites D, ∑ j : Fin CD.R,
              if CD.deepRight j = v then cert.X.getD (P.tauOf v) 0 else 0 := Finset.sum_comm
        _ = ∑ v ∈ DeepSites D, (deepDssCount D v : Int) * cert.X.getD (P.tauOf v) 0 := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                deepDssCount_eq_filter_card CD hv]
    have hSumY : ((List.finRange CD.R).map (corridorA2Ysum P CD)).sum =
        ∑ v ∈ DeepSites D, 2 * (deepBranchCount D v : Int) * cert.Y.getD (P.tauOf v) 0 := by
      let faceY (f : D.Face) : Int :=
        ∑ v ∈ DeepSites D, if v ∈ f.val then cert.Y.getD (P.tauOf v) 0 else 0
      have hStepY (j : Fin CD.R) : corridorA2Ysum P CD j = ((CD.ddsChain j).map faceY).sum := by
        have hmap : ((CD.ddsChain j).map faceY) =
            (List.range (CD.ddsChain j).length).map fun r =>
              if hr : r < (CD.ddsChain j).length then
                cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))) 0 +
                cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))) 0
              else 0 := by
          apply List.ext_getElem (by simp)
          intro r hr1 _
          have hrm : r < (CD.ddsChain j).length := by simpa using hr1
          simp only [List.getElem_map, List.getElem_range, hrm, ↓reduceDIte]
          set f := (CD.ddsChain j)[r]'hrm
          set u := (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)
          set w := (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)
          have hfv : f.val = {CD.core j, u, w} := CD.ddsChain_face_verts j r hrm
          have hu : u ∈ DeepSites D := CD.ddsVerts_mem j u (List.getElem_mem _)
          have hw : w ∈ DeepSites D := CD.ddsVerts_mem j w (List.getElem_mem _)
          have hcND : CD.core j ∉ DeepSites D :=
            Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_sdiff.mp (CD.core_surv j)).1
          have huw : u ≠ w := fun heq => by
            have hfc := f.card; rw [hfv, heq] at hfc
            have hle2 : ({CD.core j, w, w} : Finset (Fin D.m)).card ≤ 2 := by
              calc _ = ({CD.core j, w} : Finset (Fin D.m)).card := by congr 1; ext x; simp
                _ ≤ 2 := Finset.card_le_two
            omega
          have hfilt : (DeepSites D).filter (fun v => v ∈ f.val) = {u, w} := by
            ext v; simp only [Finset.mem_filter, hfv, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hv, h⟩ => h.elim (fun he => (hcND (he ▸ hv)).elim) id,
              fun h => ⟨by rcases h with rfl | rfl <;> assumption, Or.inr h⟩⟩
          dsimp only [faceY]; rw [← Finset.sum_filter, hfilt, Finset.sum_pair huw]
        rw [hmap]; rfl
      rw [List.map_congr_left fun j _ => hStepY j]
      have hflat : ((List.finRange CD.R).map fun j => ((CD.ddsChain j).map faceY).sum).sum =
          (((List.finRange CD.R).flatMap CD.ddsChain).map faceY).sum := by
        induction (List.finRange CD.R) with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [hflat, (CD.dds_perm.map faceY).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]
      change (∑ f ∈ ddsFaces D, ∑ v ∈ DeepSites D,
        if v ∈ f.val then cert.Y.getD (P.tauOf v) 0 else 0) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcnt : ((ddsFaces D).filter fun f => v ∈ f.val).card = 2 * deepBranchCount D v := by
        have heq : (ddsFaces D).filter (fun f => v ∈ f.val) = incidentFaces D v ∩ ddsFaces D := by
          ext f; simp [incidentFaces, actualDelaunayFaces, Finset.mem_inter, and_comm]
        rw [heq]; exact (deep_dss_run_n2_n3_on_cover D hv).1
      rw [hcnt]; push_cast; ring
    have hSumEar : ((List.finRange CD.R).map fun j =>
        if (CD.step j).isSinglePocket then cert.lamEar else 0).sum =
        (CD.sCount : Int) * cert.lamEar := by
      have haux : ∀ l : List (Fin CD.R),
          (l.map fun j => if (CD.step j).isSinglePocket then cert.lamEar else 0).sum =
          ((l.filter fun j => (CD.step j).isSinglePocket).length : Int) * cert.lamEar := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => cases hsp : (CD.step x).isSinglePocket <;> simp [hsp, ih]; ring
      rw [haux, CD.singlePocket_count_eq]
    have hSumC2 : ((List.finRange CD.R).map fun j =>
        if (CD.step j).isDoublePocket then cert.M2 else 0).sum =
        if cert.maxC2 then (CD.c2Count : Int) * cert.M2 else 0 := by
      have haux : ∀ l : List (Fin CD.R),
          (l.map fun j => if (CD.step j).isDoublePocket then cert.M2 else 0).sum =
          ((l.filter fun j => (CD.step j).isDoublePocket).length : Int) * cert.M2 := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => cases hdp : (CD.step x).isDoublePocket <;> simp [hdp, ih]; ring
      rw [haux, CD.doublePocket_count_eq]
      cases hmc : cert.maxC2 <;> simp [hGuards.c2_zero, hmc]
    have hSumG : ((List.finRange CD.R).map fun j =>
        ((corridorTrigCore CD j : Int) + (corridorTrigStep CD j : Int))).sum = (nTrig : Int) := by
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => ((corridorTrigCore CD j : Int) + (corridorTrigStep CD j : Int))).sum =
          ((l.map fun j => corridorTrigCore CD j + corridorTrigStep CD j).sum : Int) := fun l => by
        induction l with | nil => simp | cons x xs ih => simp [ih]
      exact hcast (List.finRange CD.R)
    have hTraceConst : (traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum =
        ((List.finRange CD.R).map fun j =>
          ((trA1 j).edge.extraConst + (trA1 j).blockConst) +
          ((trA2 j).edge.extraConst + (trA2 j).blockConst) +
          ((trA3 j).edge.extraConst + (trA3 j).blockConst)).sum := by
      have haux : ∀ l : List (Fin CD.R),
          ((l.flatMap stepTraces).map fun tr => tr.edge.extraConst + tr.blockConst).sum =
          (l.map fun j => ((trA1 j).edge.extraConst + (trA1 j).blockConst) +
            ((trA2 j).edge.extraConst + (trA2 j).blockConst) +
            ((trA3 j).edge.extraConst + (trA3 j).blockConst)).sum := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, stepTraces, ih]; ring
      exact haux (List.finRange CD.R)
    rw [hTraceConst]
    have hPerJ (j : Fin CD.R) :
        ((trA1 j).edge.extraConst + (trA1 j).blockConst) +
        ((trA2 j).edge.extraConst + (trA2 j).blockConst) +
        ((trA3 j).edge.extraConst + (trA3 j).blockConst) =
          (if (CD.step j).isSinglePocket then cert.lamEar else 0) +
          (((corridorTrigCore CD j : Int) + (corridorTrigStep CD j : Int)) * cert.lamG) -
          ((1 + ((CD.step j).shellSites.length : Int)) * cert.A +
           (((CD.coreFanBnds j).length : Int) + ((CD.step j).fanBnds.length : Int)) * cert.Bp +
           ((CD.ddsChain j).length : Int) * cert.Cs +
           (corridorMCostA1 P sch CD j + corridorMCostA3 P sch CD j) +
           (((CD.coreFanPads j).length : Int) + ((CD.step j).fanPads.length : Int)) * cert.Leaf +
           ((corridorNc2Of E (CD.coreFanBnds j) : Int) + (corridorNc2Of E (CD.step j).fanBnds : Int)) * cert.Me2 +
           (if (CD.step j).isDoublePocket then cert.M2 else 0) +
           (cert.X.getD (P.tauOf (CD.deepRight j)) 0 + corridorA2Ysum P CD j)) := by
      rw [(h1Sp j).2.2.2.2.2.2.2, (h2Sp j).2.2.2.2.2.2.2.2, (h3Sp j).2.2.2.2.2.2.2]; ring
    rw [List.map_congr_left fun j _ => hPerJ j, list_map_sub_int_s, list_map_add_int_s,
      list_map_add_int_s, list_map_add_int_s, list_map_add_int_s, list_map_add_int_s,
      list_map_add_int_s, list_map_add_int_s, list_map_add_int_s,
      list_map_mul_const_int_s, list_map_mul_const_int_s, list_map_mul_const_int_s,
      list_map_mul_const_int_s, list_map_mul_const_int_s, list_map_mul_const_int_s,
      list_map_add_int_s (List.finRange CD.R) (fun j => cert.X.getD (P.tauOf (CD.deepRight j)) 0)
        (corridorA2Ysum P CD),
      hSumEar, hSumG, hSumK, hSumB0, hSumDds, hSumM, hSumA, hSumE2, hSumC2, hSumX, hSumY,
      Finset.sum_add_distrib]
    ring
  exact k4Online_excluded_of_traces D hT hchk hMatch E P hBal Ophys
    fIdx hFaceVal bIdx hBndVal pIdx hPadVal coreTuple core mBudget hCoreDdd
    startState traces hCycleClosed hFacesPerm hBndsPermT hPadsPermT CD.ddd_surv
    hShellAngle (corridorN2Of CD) (corridorN3Of CD) (fun _ => hN2Count) hN3Count
    (corridor_n23_slack hchk CD) nTrig CD.sCount CD.c2Count hGuards.c2_le_one
    (by
      cases hex : cert.exactS with
      | true => simp only [↓reduceIte]; rw [hGuards.exactS_eq hex, hG.exactS_true hex]
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hGuards.sMin_le)
    hTrigGuard hGuards.c2_price_guard hConstBalance hNotExcl

/-- `CertifiedK2BoxOracle` specialization of `k4Online_slice_excluded_of_excised`. -/
theorem k4Online_slice_excluded_of_box_and_k2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (sch : K4AutomatonSchema) (env : SliceEnv) (entries : List Fc6PortEntry)
    (hOnline : K4OnlineTransitionComplete cert sch env entries)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hPShell : K4PShellAligned D cert E P sch CD)
    (hK2 : K4SchemaK2Compat D E P O sch CD)
    (hDom : K4OnlineCorridorDomain D cert E P sch env entries CD) :
    False :=
  k4Online_slice_excluded_of_excised D hT hchk hMatch E P hBal
    O.toCertifiedK2Oracle sch env entries hOnline CD hGuards hPShell
    (k4SchemaOracleCompat_of_k2Compat hK2) hDom

/-! ## Section 3: Online Index Maps, Schema Alignment & `DeepGraphConnected` Dispatch -/

/-! ### 3A. Recovering `FastMapWF` Directly from `initSliceTables` & `initSliceEnv` -/

/-- Recover `FastMapWF` for `faceIdxMap`, `padIdxMap`, and `bndIdxMap` directly from
`Bridges.FlowDualityOnline.initSliceTables`. -/
theorem initSliceTables_indexMaps_wf {cache : K2VerifiedCache} {pr : SlicePrep}
    {tb : SliceTables} (htb : initSliceTables cache pr = some tb) :
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < tb.faceKeys.size ∧
      tb.faceKeys.getD v.toNat default = k) tb.faceIdxMap ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < tb.padKeys.size ∧
      tb.padKeys.getD v.toNat default = k) tb.padIdxMap ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < tb.bndKeys.size ∧
      tb.bndKeys.getD v.toNat default = k) tb.bndIdxMap := by
  have hwf_idx {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
      {arr : Array K} {m : FastMap K} (hm : buildIndexMap arr = some m) :
      FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < arr.size ∧ arr.getD v.toNat default = k) m := by
    unfold buildIndexMap at hm
    by_cases hcap : arr.size < 2 ^ 65
    · simp only [hcap, ↓reduceIte] at hm
      refine DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap_wf hcap (fun i hi => ?_) hm
      have hval : (((List.range arr.size).toArray.map fun j : Nat => (j : Int)).getD i 0) = (i : Int) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]), Option.getD_some]; simp
      rw [hval]
      refine ⟨Int.natCast_nonneg i, by simpa using hi, ?_⟩
      rw [Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    · simp only [hcap, ↓reduceIte] at hm; cases hm
  unfold initSliceTables at htb; dsimp only at htb
  set fKeys := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey
  set faceKeys := fKeys.filter fun f => f.tag != tPAD
  set padKeys := fKeys.filter fun f => f.tag == tPAD
  set bndKeys := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).2.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec
  cases hFB : faceKeys.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den) with
  | none => rw [hFB] at htb; cases htb
  | some faceBounds =>
    cases hPB : padKeys.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den) with
    | none => rw [hFB, hPB] at htb; cases htb
    | some padBounds =>
      cases hBB : bndKeys.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified cache pr.bun pr.dm) with
      | none => rw [hFB, hPB, hBB] at htb; cases htb
      | some bndBounds =>
        cases hFM : buildIndexMap faceKeys with
        | none => rw [hFB, hPB, hBB, hFM] at htb; cases htb
        | some faceIdxMap =>
          cases hPM : buildIndexMap padKeys with
          | none => rw [hFB, hPB, hBB, hFM, hPM] at htb; cases htb
          | some padIdxMap =>
            cases hBM : buildIndexMap bndKeys with
            | none => rw [hFB, hPB, hBB, hFM, hPM, hBM] at htb; cases htb
            | some bndIdxMap =>
              cases hTM : buildIndexMap pr.tauAll with
              | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM] at htb; cases htb
              | some tauAllIdx =>
                cases hQM : buildIndexMap pr.keptQBs with
                | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM] at htb; cases htb
                | some qbIdxMap =>
                  cases hEx : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 pr.pot with
                  | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM, hEx] at htb; cases htb
                  | some piPair =>
                    rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM, hEx] at htb
                    simp only [Option.some.injEq] at htb
                    subst htb
                    exact ⟨hwf_idx hFM, hwf_idx hPM, hwf_idx hBM⟩

/-- Recover `FastMapWF` for `env.faceIdxMap`, `env.padIdxMap`, and `env.bndIdxMap`
directly from `Bridges.FlowDualityOnline.initSliceEnv`. -/
theorem initSliceEnv_indexMaps_wf {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.faceKeys.size ∧
      env.faceKeys.getD v.toNat default = k) env.faceIdxMap ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.padKeys.size ∧
      env.padKeys.getD v.toNat default = k) env.padIdxMap ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.bndKeys.size ∧
      env.bndKeys.getD v.toNat default = k) env.bndIdxMap := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      have hW := initSliceTables_indexMaps_wf htb
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize hSKg : buildIndexMap svKeys = optSK at hinit
        generalize hPsig : (List.range svKeys.size).toArray.mapM
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
              (fun t => do
                let v ← tb.tauAllIdx.getOpt t
                if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
              (fun f => do
                let v ← tb.faceIdxMap.getOpt f
                if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
              psiSigs svKeys) = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some skMap =>
          cases optPsi with
          | none => cases hinit
          | some psiBlks =>
            simp only [Option.some.injEq] at hinit
            subst hinit; exact hW

/-! ### 3B. Slot-Length Preservation, `onlineDualPriceData` & Boundary Spec Alignment -/

theorem splitFaceSlots_len (env : SliceEnv) (fks : List FKey) :
    (splitFaceSlots env fks).1.length = (fks.filter fun fk => fk.tag != tPAD).length ∧
    (splitFaceSlots env fks).2.length = (fks.filter fun fk => fk.tag == tPAD).length := by
  induction fks with
  | nil => simp [splitFaceSlots]
  | cons fk rest ih =>
    unfold splitFaceSlots
    cases htag : (fk.tag == tPAD)
    · have hne : (fk.tag != tPAD) = true := by
        simp [bne_iff_ne]; exact beq_eq_false_iff_ne.mp htag
      simp [htag, hne, ih.1, ih.2]
    · have heq : (fk.tag != tPAD) = false := by
        simp [bne_eq_false_iff_eq]; exact beq_iff_eq.mp htag
      simp [htag, heq, ih.1, ih.2]

theorem applyFanCutPat_len (ooCutSep off : Nat) (fs : Array FKey) (bs : Array BBase)
    (pat : CutPat) :
    (applyFanCutPat ooCutSep off fs bs pat).1.length = fs.size ∧
    (applyFanCutPat ooCutSep off fs bs pat).2.length = bs.size := by
  unfold applyFanCutPat
  refine ⟨?_, by simp⟩
  by_cases h0 : ooCutSep == 0
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Array.length_toList]
    have hfold : ∀ (idxs : List Nat) (arr : Array FKey),
        (idxs.foldl (init := arr) fun a idx =>
          let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
          let oldB := bs.getD idx default
          let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
          if nek != oldB.ek then
            a.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek)
          else a).size = arr.size := by
      intro idxs; induction idxs with
      | nil => intro arr; rfl
      | cons i rest ih =>
        intro arr; simp only [List.foldl_cons]
        rw [ih]; split_ifs <;> simp
    exact hfold (List.range bs.size) fs

def stepIsSingleAt {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (v : Fin D.m) : Prop :=
  match CD.step j with
  | .singlePocket tip _ _ _ _ _ _ _ => tip = v
  | _ => False

def stepIsDoubleAt {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (v : Fin D.m) : Prop :=
  match CD.step j with
  | .doublePocket _ sT _ _ _ _ _ _ _ _ _ _ _ => sT = v
  | _ => False

/-- Canonical `K4DualPriceData` built from `env: SliceEnv` and `onlineAutomatonSchema`,
assigning `pShell` directly to the schema's rational shell price numerals on every
core, single-pocket tip, and double-pocket site so `K4PShellAligned` holds directly. -/
def onlineDualPriceData (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E)
    (tauOf : Fin D.m → Nat)
    (tau_lt : ∀ v ∈ DeepSites D,
      tauOf v < cert.pTau.size ∧ tauOf v < cert.X.size ∧
      tauOf v < cert.Y.size ∧ tauOf v < cert.Z.size)
    (pBnd : Fin D.B → ℝ)
    (lx : Fin D.m × Fin D.m → ℝ) (lx_antisymm : ∀ e, lx e.swap = -lx e)
    (le : Fin D.m × Fin D.m → ℝ) (le_antisymm : ∀ e, le e.swap = -le e)
    (phi1 phi2 : Fin D.m → ℝ) (cp : ℝ) : K4DualPriceData D cert where
  tauOf := tauOf
  tau_lt := tau_lt
  pShell := fun v =>
    let sch := onlineAutomatonSchema env entries
    if h : ∃ j : Fin CD.R, CD.core j = v then
      (sch.pShellNum (CD.core_sig h.choose) : ℝ) / (cert.den : ℝ)
    else if h1 : ∃ j : Fin CD.R, stepIsSingleAt CD j v then
      match CD.step h1.choose with
      | .singlePocket _ tipSig _ _ _ _ _ _ => (sch.pTipNum tipSig : ℝ) / (cert.den : ℝ)
      | _ => 0
    else if h2 : ∃ j : Fin CD.R, stepIsDoubleAt CD j v then
      match CD.step h2.choose with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ => (sch.pEar2Num orient gT gM : ℝ) / (cert.den : ℝ)
      | _ => 0
    else 0
  pBnd := pBnd
  lx := lx
  lx_antisymm := lx_antisymm
  le := le
  le_antisymm := le_antisymm
  phi1 := phi1
  phi2 := phi2
  cp := cp

/-- `K4PShellAligned` holds directly for `onlineDualPriceData` and `onlineAutomatonSchema`. -/
theorem k4PShellAligned_of_online (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E)
    (tauOf : Fin D.m → Nat)
    (tau_lt : ∀ v ∈ DeepSites D,
      tauOf v < cert.pTau.size ∧ tauOf v < cert.X.size ∧
      tauOf v < cert.Y.size ∧ tauOf v < cert.Z.size)
    (pBnd : Fin D.B → ℝ)
    (lx : Fin D.m × Fin D.m → ℝ) (lx_antisymm : ∀ e, lx e.swap = -lx e)
    (le : Fin D.m × Fin D.m → ℝ) (le_antisymm : ∀ e, le e.swap = -le e)
    (phi1 phi2 : Fin D.m → ℝ) (cp : ℝ) :
    K4PShellAligned D cert E
      (onlineDualPriceData D cert E env entries CD tauOf tau_lt pBnd lx lx_antisymm le le_antisymm phi1 phi2 cp)
      (onlineAutomatonSchema env entries) CD := by
  have hNd : ((List.finRange CD.R).flatMap fun j => CD.core j :: (CD.step j).shellSites).Nodup :=
    CD.shell_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hDisjPair (j1 j2 : Fin CD.R) (hne : j1 ≠ j2)
      (v : Fin D.m) (hv1 : v ∈ CD.core j1 :: (CD.step j1).shellSites)
      (hv2 : v ∈ CD.core j2 :: (CD.step j2).shellSites) : False := by
    have hpw := (List.nodup_flatMap.mp hNd).2
    rw [List.pairwise_iff_getElem] at hpw
    have h1 : j1.val < (List.finRange CD.R).length := by simp
    have h2 : j2.val < (List.finRange CD.R).length := by simp
    by_cases hlt : j1.val < j2.val
    · exact (by simpa [List.getElem_finRange] using hpw j1.val j2.val h1 h2 hlt : List.Disjoint _ _) hv1 hv2
    · have hgt : j2.val < j1.val := by
        have : j1.val ≠ j2.val := fun he => hne (Fin.ext he); omega
      exact (by simpa [List.getElem_finRange] using hpw j2.val j1.val h2 h1 hgt : List.Disjoint _ _) hv2 hv1
  have hCoreInj : Function.Injective CD.core := fun j1 j2 hEq => by
    by_contra hne
    exact hDisjPair j1 j2 hne (CD.core j1) (List.mem_cons_self ..) (hEq ▸ List.mem_cons_self ..)
  have hStepNd (j : Fin CD.R) : (CD.core j :: (CD.step j).shellSites).Nodup :=
    (List.nodup_flatMap.mp hNd).1 _ (List.mem_finRange j)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hex : ∃ j' : Fin CD.R, CD.core j' = CD.core j := ⟨j, rfl⟩
    dsimp only [onlineDualPriceData]; simp only [hex, ↓reduceDIte]
    rw [hCoreInj hex.choose_spec]
  · cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket tip tipSig _ _ _ _ _ _ =>
      have hnoC : ¬ ∃ j' : Fin CD.R, CD.core j' = tip := by
        rintro ⟨j', hj'⟩
        by_cases he : j' = j
        · subst he; have hn := hStepNd j'; rw [hst] at hn; simp [K4CorridorStep.shellSites, hj'] at hn
        · exact hDisjPair j' j he tip (hj' ▸ List.mem_cons_self ..)
            (by rw [hst]; simp [K4CorridorStep.shellSites])
      have h1 : ∃ j' : Fin CD.R, stepIsSingleAt CD j' tip := ⟨j, by simp [stepIsSingleAt, hst]⟩
      have hchoose : h1.choose = j := by
        by_contra hne
        have hstep_mem : ∀ j', stepIsSingleAt CD j' tip →
            tip ∈ CD.core j' :: (CD.step j').shellSites := by
          intro j' hs
          cases h2 : CD.step j' with
          | singlePocket t _ _ _ _ _ _ _ =>
            simp only [stepIsSingleAt, h2] at hs; simp [K4CorridorStep.shellSites, hs]
          | directSSO _ => simp only [stepIsSingleAt, h2] at hs
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [stepIsSingleAt, h2] at hs
        exact hDisjPair h1.choose j hne tip (hstep_mem h1.choose h1.choose_spec)
          (by rw [hst]; simp [K4CorridorStep.shellSites])
      dsimp only [onlineDualPriceData]
      rw [dite_eq_right hnoC, dite_eq_left h1, hchoose, hst]
    | doublePocket orient sT sM gT gM _ _ _ _ _ _ _ _ =>
      have hnoCT : ¬ ∃ j' : Fin CD.R, CD.core j' = sT := by
        rintro ⟨j', hj'⟩
        by_cases he : j' = j
        · subst he; have hn := hStepNd j'; rw [hst] at hn; simp [K4CorridorStep.shellSites, hj'] at hn
        · exact hDisjPair j' j he sT (hj' ▸ List.mem_cons_self ..)
            (by rw [hst]; simp [K4CorridorStep.shellSites])
      have hnoCM : ¬ ∃ j' : Fin CD.R, CD.core j' = sM := by
        rintro ⟨j', hj'⟩
        by_cases he : j' = j
        · subst he; have hn := hStepNd j'; rw [hst] at hn; simp [K4CorridorStep.shellSites, hj'] at hn
        · exact hDisjPair j' j he sM (hj' ▸ List.mem_cons_self ..)
            (by rw [hst]; simp [K4CorridorStep.shellSites])
      have hno1T : ¬ ∃ j' : Fin CD.R, stepIsSingleAt CD j' sT := by
        rintro ⟨j', hj'⟩; unfold stepIsSingleAt at hj'
        have hmem : sT ∈ CD.core j' :: (CD.step j').shellSites := by
          cases h2 : CD.step j' with
          | singlePocket t _ _ _ _ _ _ _ => rw [h2] at hj'; simp [K4CorridorStep.shellSites, hj']
          | directSSO _ => rw [h2] at hj'; exact hj'.elim
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [h2] at hj'; exact hj'.elim
        by_cases he : j' = j
        · subst he; rw [hst] at hj'; exact hj'.elim
        · exact hDisjPair j' j he sT hmem (by rw [hst]; simp [K4CorridorStep.shellSites])
      have hno1M : ¬ ∃ j' : Fin CD.R, stepIsSingleAt CD j' sM := by
        rintro ⟨j', hj'⟩; unfold stepIsSingleAt at hj'
        have hmem : sM ∈ CD.core j' :: (CD.step j').shellSites := by
          cases h2 : CD.step j' with
          | singlePocket t _ _ _ _ _ _ _ => rw [h2] at hj'; simp [K4CorridorStep.shellSites, hj']
          | directSSO _ => rw [h2] at hj'; exact hj'.elim
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [h2] at hj'; exact hj'.elim
        by_cases he : j' = j
        · subst he; rw [hst] at hj'; exact hj'.elim
        · exact hDisjPair j' j he sM hmem (by rw [hst]; simp [K4CorridorStep.shellSites])
      have h2T : ∃ j' : Fin CD.R, stepIsDoubleAt CD j' sT := ⟨j, by simp [stepIsDoubleAt, hst]⟩
      have hchooseT : h2T.choose = j := by
        by_contra hne
        have hstep_mem : ∀ j', stepIsDoubleAt CD j' sT →
            sT ∈ CD.core j' :: (CD.step j').shellSites := by
          intro j' hs
          cases h2 : CD.step j' with
          | doublePocket _ t _ _ _ _ _ _ _ _ _ _ _ =>
            simp only [stepIsDoubleAt, h2] at hs; simp [K4CorridorStep.shellSites, hs]
          | directSSO _ => simp only [stepIsDoubleAt, h2] at hs
          | singlePocket _ _ _ _ _ _ _ _ => simp only [stepIsDoubleAt, h2] at hs
        exact hDisjPair h2T.choose j hne sT (hstep_mem h2T.choose h2T.choose_spec)
          (by rw [hst]; simp [K4CorridorStep.shellSites])
      have hno2M : ¬ ∃ j' : Fin CD.R, stepIsDoubleAt CD j' sM := by
        rintro ⟨j', hj'⟩; unfold stepIsDoubleAt at hj'
        by_cases he : j' = j
        · subst he; rw [hst] at hj'
          have hn := hStepNd j'; rw [hst] at hn; simp [K4CorridorStep.shellSites, hj'] at hn
        · have hmem : sM ∈ CD.core j' :: (CD.step j').shellSites := by
            cases h2 : CD.step j' with
            | doublePocket _ t _ _ _ _ _ _ _ _ _ _ _ => rw [h2] at hj'; simp [K4CorridorStep.shellSites, hj']
            | directSSO _ => rw [h2] at hj'; exact hj'.elim
            | singlePocket _ _ _ _ _ _ _ _ => rw [h2] at hj'; exact hj'.elim
          exact hDisjPair j' j he sM hmem (by rw [hst]; simp [K4CorridorStep.shellSites])
      dsimp only [onlineDualPriceData]
      rw [dite_eq_right hnoCT, dite_eq_right hno1T, dite_eq_left h2T, hchooseT, hst,
          dite_eq_right hnoCM, dite_eq_right hno1M, dite_eq_right hno2M, add_zero]

/-- `K4SchemaSlotLengths` proof for `onlineAutomatonSchema` directly from the
exact fan/face list-length invariants of `applyFanCutPat` and `splitFaceSlots`. -/
theorem k4SchemaSlotLengths_of_online (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E)
    (hA1Len : ∀ j : Fin CD.R,
      let s := DPState.ofShellSig (CD.core_sig j)
      let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.coreStartPos j)
      let pR := cutPairAt E (CD.stepStartPos j)
      let pat := cutPatFromKinds s.isLp s.gL ck pL pR
      let (fsBase, bsAll, _, _, _) := a1FanOf env s (CD.gbPrev j) (CD.gbNext j)
      let fks := (applyFanCutPat env.p.ooCutSep 0 fsBase bsAll pat).1
      (fks.filter fun fk => fk.tag != tPAD).length = (CD.coreFanFaces j).length ∧
      bsAll.size = (CD.coreFanBnds j).length ∧
      (fks.filter fun fk => fk.tag == tPAD).length = (CD.coreFanPads j).length)
    (hStepLen : ∀ j : Fin CD.R,
      let s1 := DPState.ofShellSig (CD.core_sig j)
      let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      match CD.step j with
      | .directSSO _ => True
      | .singlePocket _ tipSig _ _ _ fanF fanB fanP =>
          let tip := DPState.ofShellSig tipSig
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pat := cutPatFromKinds tip.isLp tip.gL ck pL pR
          let (_, ekSS, fsBase, bsAll, _, _, _, _, _) := a3EarShapeOf env s1 s2 tip
          let fksTail := (applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 fsBase bsAll pat).1
          let fDss := mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) ekSS
          ((fDss :: fksTail).filter fun fk => fk.tag != tPAD).length = fanF.length + 4 ∧
          bsAll.size = fanB.length ∧
          ((fDss :: fksTail).filter fun fk => fk.tag == tPAD).length = fanP.length
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ fanF fanB =>
          let sh := buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
          sh.fsBase.size = fanF.length + 5 ∧ sh.bsBase.size = fanB.length) :
    K4SchemaSlotLengths D cert E P (onlineAutomatonSchema env entries) CD where
  a1_len j := by
    have h := hA1Len j
    dsimp only at h
    dsimp only [onlineAutomatonSchema]
    have hsp := splitFaceSlots_len env
      (applyFanCutPat env.p.ooCutSep 0
        (a1FanOf env (DPState.ofShellSig (CD.core_sig j)) (CD.gbPrev j) (CD.gbNext j)).1
        (a1FanOf env (DPState.ofShellSig (CD.core_sig j)) (CD.gbPrev j) (CD.gbNext j)).2.1
        (cutPatFromKinds (DPState.ofShellSig (CD.core_sig j)).isLp
          (DPState.ofShellSig (CD.core_sig j)).gL
          ((CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i))
          (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))).1
    have hap := applyFanCutPat_len env.p.ooCutSep 0
      (a1FanOf env (DPState.ofShellSig (CD.core_sig j)) (CD.gbPrev j) (CD.gbNext j)).1
      (a1FanOf env (DPState.ofShellSig (CD.core_sig j)) (CD.gbPrev j) (CD.gbNext j)).2.1
      (cutPatFromKinds (DPState.ofShellSig (CD.core_sig j)).isLp
        (DPState.ofShellSig (CD.core_sig j)).gL
        ((CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i))
        (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))
    exact ⟨hsp.1.trans h.1, by simp only [List.length_map, hap.2]; exact h.2.1, hsp.2.trans h.2.2⟩
  step_len j := by
    have h := hStepLen j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket _ tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      rw [hst] at h; dsimp only at h
      dsimp only [onlineAutomatonSchema]
      have hsp := splitFaceSlots_len env
        (mkDSSFace env.p (DPState.ofShellSig (CD.core_sig j))
          (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
          (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
          (a3EarShapeOf env (DPState.ofShellSig (CD.core_sig j))
            (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
            (DPState.ofShellSig tipSig)).2.1 ::
         (applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3
           (a3EarShapeOf env (DPState.ofShellSig (CD.core_sig j))
             (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
             (DPState.ofShellSig tipSig)).2.2.1
           (a3EarShapeOf env (DPState.ofShellSig (CD.core_sig j))
             (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
             (DPState.ofShellSig tipSig)).2.2.2.1
           (cutPatFromKinds (DPState.ofShellSig tipSig).isLp (DPState.ofShellSig tipSig).gL
             (fanB.map fun i => blockCutKind (E.blocks i))
             (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1)
      have hap := applyFanCutPat_len (if env.c.a == 1 then 0 else env.p.ooCutSep) 3
        (a3EarShapeOf env (DPState.ofShellSig (CD.core_sig j))
          (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
          (DPState.ofShellSig tipSig)).2.2.1
        (a3EarShapeOf env (DPState.ofShellSig (CD.core_sig j))
          (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
          (DPState.ofShellSig tipSig)).2.2.2.1
        (cutPatFromKinds (DPState.ofShellSig tipSig).isLp (DPState.ofShellSig tipSig).gL
          (fanB.map fun i => blockCutKind (E.blocks i))
          (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))
      exact ⟨by exact hsp.1.trans h.1, by simp only [List.length_map, hap.2]; exact h.2.1, hsp.2.trans h.2.2⟩
    | doublePocket orient _ _ gT gM _ f1 f2 s1f s2f s3f fanF fanB =>
      rw [hst] at h; dsimp only at h
      dsimp only [onlineAutomatonSchema]
      by_cases hf : env.p.factoredC6 == 1
      · simp only [hf, ↓reduceIte]
        have hap0 := applyFanCutPat_len 0 5
          (buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
            (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).fsBase
          (buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
            (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).bsBase
          (cutPatFromKinds false 0 (fanB.map fun i => blockCutKind (E.blocks i))
            (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))
        exact ⟨by simp only [List.length_map, List.length_cons, Array.length_toList]; omega,
          by simp only [List.length_map, hap0.2]; exact h.2⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hap1 := applyFanCutPat_len env.p.ooCutSep 5
          (buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
            (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).fsBase
          (buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
            (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).bsBase
          (cutPatFromKinds false 0 (fanB.map fun i => blockCutKind (E.blocks i))
            (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))
        exact ⟨by simp only [List.length_map, List.length_cons, hap1.1]; omega,
          by simp only [List.length_map, hap1.2]; exact h.2⟩

/-- Direct proof of `Oracles.OracleAdapter.BlockBoundarySpecCompat` from
`Bridges.FlowDualityOnline.toUnshiftedBoundarySpec`. -/
theorem blockBoundarySpecCompat_of_toUnshiftedBoundarySpec
    {D : RadialStrictVoronoiCover 30 radius} (blk : K4ExcisionBlock D)
    {bun : K4RawBundle} {dm : DonorMaps} {sp : BSpec} {bsp : BoundarySpec}
    (hbsp : toUnshiftedBoundarySpec bun dm sp = some bsp)
    (hFlag : match blk with
      | .ordinary _ => True
      | .singleEar _ _ => (sp.bs.isLeaf = 1 ∧ dm.ptMode ≠ 4) ∨ (sp.bs.isLeaf ≠ 1 ∧ sp.ck = 1)
      | .forwardQuad _ _ | .backwardQuad _ _ =>
          (sp.bs.isLeaf = 1 ∧ dm.ptMode = 4) ∨ (sp.bs.isLeaf ≠ 1 ∧ sp.ck = 2)
      | .leaf4 _ _ => sp.bs.isLeaf = 1
      | .leaf4Cm4 .. => sp.bs.isLeaf = 1 ∧ dm.ptMode = 4) :
    BlockBoundarySpecCompat blk bsp := by
  unfold toUnshiftedBoundarySpec at hbsp
  simp only [Option.bind_eq_bind] at hbsp
  cases hpi : dm.pMap.getOpt sp.bs.ou with
  | none => simp [hpi] at hbsp
  | some pi =>
    cases hpj : dm.pMap.getOpt sp.bs.ov with
    | none => simp [hpi, hpj] at hbsp
    | some pj =>
      cases hlx : dm.lxMap.getOpt sp.bs.ek with
      | none => simp [hpi, hpj, hlx] at hbsp
      | some lx =>
        cases hle : dm.leMap.getOpt sp.bs.ek with
        | none => simp [hpi, hpj, hlx, hle] at hbsp
        | some le =>
          cases hp1i : dm.p1Map.getOpt sp.bs.ou with
          | none => simp [hpi, hpj, hlx, hle, hp1i] at hbsp
          | some p1i =>
            cases hp1j : dm.p1Map.getOpt sp.bs.ov with
            | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j] at hbsp
            | some p1j =>
              cases hp2i : dm.p2Map.getOpt sp.bs.ou with
              | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i] at hbsp
              | some p2i =>
                cases hp2j : dm.p2Map.getOpt sp.bs.ov with
                | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j] at hbsp
                | some p2j =>
                  simp only [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j,
                    Option.bind_some, Option.some.injEq] at hbsp
                  subst hbsp
                  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec bndFlagOf
                  cases blk with
                  | ordinary _ =>
                    dsimp only [BlockBoundarySpecCompat]
                    by_cases h1 : sp.bs.isLeaf == 1 <;> by_cases h2 : dm.ptMode == 4 <;>
                      by_cases h3 : sp.ck == 2 <;> by_cases h4 : sp.ck == 1 <;>
                      simp [h1, h2, h3, h4] <;> norm_num
                  | singleEar _ _ =>
                    dsimp only [BlockBoundarySpecCompat]
                    rcases hFlag with ⟨hl, hm⟩ | ⟨hl, hc⟩
                    · have hm' : (dm.ptMode == 4) = false := by simp [hm]
                      simp [hl, hm']; norm_num
                    · have hl' : (sp.bs.isLeaf == 1) = false := by simp [hl]
                      simp [hl', hc]; norm_num
                  | forwardQuad _ _ | backwardQuad _ _ =>
                    dsimp only [BlockBoundarySpecCompat]
                    rcases hFlag with ⟨hl, hm⟩ | ⟨hl, hc⟩
                    · simp [hl, hm]; norm_num
                    · have hl' : (sp.bs.isLeaf == 1) = false := by simp [hl]
                      simp [hl', hc]; norm_num
                  | leaf4 _ _ =>
                    dsimp only [BlockBoundarySpecCompat]
                    by_cases hm : dm.ptMode == 4 <;> simp [hFlag, hm] <;> norm_num
                  | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
                    dsimp only [BlockBoundarySpecCompat]
                    simp [hFlag.1, hFlag.2]; norm_num

/-- Exact `(L, wi, wj, qNum, qDen)` alignment directly from
`Bridges.FlowDualityOnline.toUnshiftedBoundarySpec`. -/
theorem boundaryWeight_L_wL_wR_of_toUnshiftedBoundarySpec
    {bun : K4RawBundle} {dm : DonorMaps} {sp : BSpec} {bsp : BoundarySpec}
    (hbsp : toUnshiftedBoundarySpec bun dm sp = some bsp)
    (hden : 0 < bun.den) :
    bsp.qNum = bun.uDen ∧
    bsp.qDen = bun.uNum ∧
    (bsp.L : ℝ) = (dm.L : ℝ) / (bun.den : ℝ) ∧
    (bsp.wi : ℝ) = ((sp.ci * dm.cp : Int) : ℝ) / (bun.den : ℝ) ∧
    (bsp.wj : ℝ) = ((sp.cj * dm.cp : Int) : ℝ) / (bun.den : ℝ) := by
  have hRat (x : Int) : ((mkRat x bun.den.toNat : ℚ) : ℝ) = (x : ℝ) / (bun.den : ℝ) := by
    rw [Rat.mkRat_eq_div]
    have hdn : (bun.den.toNat : ℝ) = (bun.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
    push_cast; rw [hdn]
  unfold toUnshiftedBoundarySpec at hbsp
  simp only [Option.bind_eq_bind] at hbsp
  cases hpi : dm.pMap.getOpt sp.bs.ou with
  | none => simp [hpi] at hbsp
  | some pi =>
    cases hpj : dm.pMap.getOpt sp.bs.ov with
    | none => simp [hpi, hpj] at hbsp
    | some pj =>
      cases hlx : dm.lxMap.getOpt sp.bs.ek with
      | none => simp [hpi, hpj, hlx] at hbsp
      | some lx =>
        cases hle : dm.leMap.getOpt sp.bs.ek with
        | none => simp [hpi, hpj, hlx, hle] at hbsp
        | some le =>
          cases hp1i : dm.p1Map.getOpt sp.bs.ou with
          | none => simp [hpi, hpj, hlx, hle, hp1i] at hbsp
          | some p1i =>
            cases hp1j : dm.p1Map.getOpt sp.bs.ov with
            | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j] at hbsp
            | some p1j =>
              cases hp2i : dm.p2Map.getOpt sp.bs.ou with
              | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i] at hbsp
              | some p2i =>
                cases hp2j : dm.p2Map.getOpt sp.bs.ov with
                | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j] at hbsp
                | some p2j =>
                  simp only [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j,
                    Option.bind_some, Option.some.injEq] at hbsp
                  subst hbsp
                  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec
                  exact ⟨rfl, rfl, hRat dm.L, hRat (sp.ci * dm.cp), hRat (sp.cj * dm.cp)⟩

/-- Combined online schema-alignment export bundling `FastMapWF` recovery,
`K4SchemaSlotLengths`, `K4PShellAligned`, and `K4SchemaOracleCompat` for
`sliceCertifiedK2Oracle hwf` and `onlineAutomatonSchema env entries`. -/
theorem k4SchemaAlignment_of_online
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv} {entries : List Fc6PortEntry}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert)
    (hFaceEq : cert.faceBounds = env.faceBounds)
    (hBndEq : cert.bndBounds = env.bndBounds)
    (hPadEq : cert.padBounds = env.padBounds)
    (hPShell : K4PShellAligned D cert E P (onlineAutomatonSchema env entries) CD)
    (hLen : K4SchemaSlotLengths D cert E P (onlineAutomatonSchema env entries) CD)
    (hCompat : K4SchemaOracleCompat D E P
      (hFaceEq ▸ hBndEq ▸ hPadEq ▸ sliceCertifiedK2Oracle (initSliceEnv_wf hcache hinit).1)
      (onlineAutomatonSchema env entries) CD) :
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.faceKeys.size ∧
      env.faceKeys.getD v.toNat default = k) env.faceIdxMap ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.padKeys.size ∧
      env.padKeys.getD v.toNat default = k) env.padIdxMap ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.bndKeys.size ∧
      env.bndKeys.getD v.toNat default = k) env.bndIdxMap ∧
    K4SchemaSlotLengths D cert E P (onlineAutomatonSchema env entries) CD ∧
    K4PShellAligned D cert E P (onlineAutomatonSchema env entries) CD ∧
    Nonempty (K4SchemaOracleCompat D E P
      (hFaceEq ▸ hBndEq ▸ hPadEq ▸ sliceCertifiedK2Oracle (initSliceEnv_wf hcache hinit).1)
      (onlineAutomatonSchema env entries) CD) :=
  let hW := initSliceEnv_indexMaps_wf hinit
  ⟨hW.1, hW.2.1, hW.2.2, hLen, hPShell, ⟨hCompat⟩⟩

/-! ### 3C. `DeepGraphConnected` Dispatch (`d = 1`, `d = 2` Split, `d ≥ 3`) -/

/-- Exact 3-way dispatch for the deep subgraph of any `D: RadialStrictVoronoiCover 30 radius`
with `1 ≤ deepCount D`:
- `d = 1`: **zero-assumption** `DeepGraphConnected D` (`deepGraphConnected_of_d1`),
- `d = 2`: **exact** adjacent (`DeepGraphConnected D` via `deepGraphConnected_of_d2_adj`)
  vs `NonAdjacentTwoDeep D` split via `TwoDeep.ForwardRealization.twoDeepDecomposition_of_cover`,
- `3 ≤ d`: explicit `3 ≤ deepCount D` branch. -/
theorem deepGraphDispatch_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hdPos : 1 ≤ deepCount D) :
    DeepGraphConnected D ∨ Nonempty (NonAdjacentTwoDeep D) ∨ (3 ≤ deepCount D) := by
  by_cases hd1 : deepCount D = 1
  · exact Or.inl (deepGraphConnected_of_d1 D hd1)
  · by_cases hd2 : deepCount D = 2
    · cases twoDeepDecomposition_of_cover D hd2 with
      | adjacent br =>
        exact Or.inl (deepGraphConnected_of_d2_adj D hd2
          (by rw [br.deep_eq]; simp) (by rw [br.deep_eq]; simp) br.deep_adj)
      | nonAdjacent sep =>
        exact Or.inr (Or.inl ⟨sep⟩)
    · exact Or.inr (Or.inr (by omega))

/-- Clean `DeepGraphConnected D ∨ Nonempty (NonAdjacentTwoDeep D)` reduction assuming only
connectivity of multi-deep cores (`3 ≤ deepCount D → DeepGraphConnected D`). -/
theorem deepGraphConnected_or_nonAdjD2_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hdPos : 1 ≤ deepCount D)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D) :
    DeepGraphConnected D ∨ Nonempty (NonAdjacentTwoDeep D) := by
  rcases deepGraphDispatch_of_cover D hdPos with hc | hna | h3
  · exact Or.inl hc
  · exact Or.inr hna
  · exact Or.inl (hMultiDeep h3)

/-! ## Section 4: `CompactStream.Payload`-Parameterized Top-Level Exports -/

private theorem local_array_mapM_some {α β : Type}
    {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    ∃ hsz : ys.size = xs.size,
      ∀ (i : Nat) (hi : i < xs.size), f xs[i] = some (ys[i]'(hsz ▸ hi)) := by
  have hL : xs.toList.mapM f = some ys.toList := by
    rw [Array.mapM_eq_mapM_toList] at h
    cases hm : xs.toList.mapM f with
    | none => simp [hm] at h
    | some l =>
      simp only [hm, Option.map_eq_map, Option.map, Option.some.injEq] at h
      subst h; simp
  have hgo : ∀ (l : List α) (r : List β), l.mapM f = some r →
      ∃ hln : r.length = l.length,
        ∀ (i : Nat) (hi : i < l.length), f l[i] = some (r[i]'(hln ▸ hi)) := by
    intro l
    induction l with
    | nil =>
      intro r hr
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hr
      subst hr; exact ⟨rfl, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro r hr
      rw [List.mapM_cons] at hr
      cases hf : f a with
      | none => simp [hf] at hr
      | some b =>
        cases hrest : rest.mapM f with
        | none => simp [hf, hrest] at hr
        | some bs =>
          simp only [hf, hrest, bind, Option.bind, pure, Option.some.injEq] at hr
          subst hr
          obtain ⟨hln, hget⟩ := ih bs hrest
          refine ⟨by simp [hln], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hf
          | succ k => exact hget k (by simp at hi; omega)
  obtain ⟨hln, hget⟩ := hgo xs.toList ys.toList hL
  refine ⟨by simpa using hln, fun i hi => ?_⟩
  exact hget i (by simpa using hi)

/-- Extract per-bundle `checkK4OnlineBundlePayload cache bunPayloads[bi] potPayloads[bi] = true`
and `K2CacheVerified eval cache` directly from `checkK4OnlineShardPayloads = true`. -/
theorem checkK4OnlineShardPayloads_bundle_ok (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true) :
    bunPayloads.size = potPayloads.size ∧
    ∃ cache : K2VerifiedCache,
      K2CacheVerified eval cache ∧
      ∀ (bi : Nat) (hb : bi < bunPayloads.size) (hp : bi < potPayloads.size),
        checkK4OnlineBundlePayload cache bunPayloads[bi] potPayloads[bi] = true := by
  unfold checkK4OnlineShardPayloads at hok
  cases hRB : bunPayloads.mapM Payload.decode with
  | none => rw [hRB] at hok; cases hok
  | some rawBuns =>
    cases hRP : potPayloads.mapM Payload.decode with
    | none => rw [hRB, hRP] at hok; cases hok
    | some rawPots =>
      cases hHA : hintPayload.decode with
      | none => rw [hRB, hRP, hHA] at hok; cases hok
      | some hintArr =>
        rw [hRB, hRP, hHA] at hok; dsimp only at hok
        unfold checkK4OnlineShardBool at hok
        by_cases hne : (rawBuns.size != rawPots.size) = true
        · simp only [hne, ↓reduceIte] at hok; cases hok
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
          cases hH : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK2HintTable hintArr with
          | none => rw [hH] at hok; cases hok
          | some hints =>
            cases hB : rawBuns.mapM decodeK4RawBundle with
            | none => rw [hH, hB] at hok; cases hok
            | some buns =>
              cases hP : rawPots.mapM decodeK4Pot with
              | none => rw [hH, hB, hP] at hok; cases hok
              | some potArrs =>
                rw [hH, hB, hP] at hok; dsimp only at hok
                cases hC : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.verifyShardK2Hints eval buns hints with
                | none => rw [hC] at hok; cases hok
                | some cache =>
                  rw [hC] at hok; dsimp only at hok
                  obtain ⟨hRBsz, hRBget⟩ := local_array_mapM_some hRB
                  obtain ⟨hRPsz, hRPget⟩ := local_array_mapM_some hRP
                  obtain ⟨hBsz, hBget⟩ := local_array_mapM_some hB
                  obtain ⟨hPsz, hPget⟩ := local_array_mapM_some hP
                  have hszRaw : rawBuns.size = rawPots.size := by
                    cases he : rawBuns.size == rawPots.size <;> simp_all
                  have hcache := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.verifyShardK2Hints_sound eval hC
                  refine ⟨by omega, cache, hcache, fun bi hbi hpi => ?_⟩
                  have hdB : bunPayloads[bi].decode = some (rawBuns[bi]'(hRBsz.symm ▸ hbi)) :=
                    hRBget bi hbi
                  have hdP : potPayloads[bi].decode = some (rawPots[bi]'(hRPsz.symm ▸ hpi)) :=
                    hRPget bi hpi
                  have hdecB : decodeK4RawBundle (rawBuns[bi]'(hRBsz.symm ▸ hbi)) =
                      some (buns[bi]'(by omega)) :=
                    hBget bi (by omega)
                  have hdecP : decodeK4Pot (rawPots[bi]'(hRPsz.symm ▸ hpi)) =
                      some (potArrs[bi]'(by omega)) :=
                    hPget bi (by omega)
                  have hbiOk : checkK4OnlineBundleBool cache (buns[bi]'(by omega))
                      (potArrs[bi]'(by omega)) = true := by
                    simpa [Array.getD, show bi < buns.size by omega,
                      show bi < potArrs.size by omega] using
                      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hok bi (by omega)
                  unfold checkK4OnlineBundlePayload
                  rw [hdB, hdP]; dsimp only
                  rw [hdecB, hdecP]; dsimp only
                  exact hbiOk

/-- **Top-Level Single-Slice `CompactStream.Payload` Exclusion Theorem**:
given ANY verified `K2VerifiedCache` (from ANY sound `K2EvaluatorSpec`), a single
accepted `CompactStream.Payload` bundle pair `(bunPayload, potPayload)`, a raw
slice matching `box: DomainBox` containing `extractDomainPoint D`, and the
explicit geometric excision / online-domain obligations (dispatching
`DeepGraphConnected D` automatically for `d = 1` and adjacent `d = 2`, while
isolating `NonAdjacentTwoDeep D` and `3 ≤ deepCount D`), concludes `False`. -/
theorem k4_slice_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (bunPayload potPayload : Payload)
    (hcache : K2CacheVerified eval cache)
    (hok : checkK4OnlineBundlePayload cache bunPayload potPayload = true)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDecB : bunPayload.decode = some rawBun)
    (hDecP : potPayload.decode = some rawPot)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hPots : decodeK4Pot rawPot = some pots)
    (si : Nat) (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hMem : extractDomainPoint D ∈ box)
    (hdPos : 1 ≤ deepCount D)
    (hNonAdjD2 : NonAdjacentTwoDeep D → False)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hC2Price : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      let cert := materializeK4SliceCert env pi1 entries
      cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2)
    (hGeom :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
        let cert := materializeK4SliceCert env pi1 entries
        let sch := onlineAutomatonSchema env entries
        (hwf : SliceEnvWF eval env) →
        (hchk : checkK4Slice cert = true) →
        K4OnlineTransitionComplete cert sch env entries →
        (hMatch : MatchesK4Family D cert) →
        (hGuards : K4PocketAndFanGuards D cert) →
        (hConn : DeepGraphConnected D) →
        ∃ (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert),
          (∀ i : Fin cert.B0,
            (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P)) ∧
          ∃ (hCoreE : ExcisedCoreBlockCover D E)
            (hWF : K4ExcisedWellFormed D cert E)
            (hNoP3 : ∀ v ∈ survivingPureShell D E,
              (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
            (hNo00 : K4No00Guard D cert),
            let CD := k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
            K4PocketGuardsAt D cert CD.sCount CD.c2Count ∧
            K4PShellAligned D cert E P sch CD ∧
            Nonempty (K4SchemaOracleCompat D E P
              (show CertifiedK2Oracle env.faceBounds env.bndBounds env.padBounds from
                sliceCertifiedK2Oracle hwf) sch CD) ∧
            K4OnlineCorridorDomain D cert E P sch env entries CD) :
    False := by
  rcases deepGraphConnected_or_nonAdjD2_of_cover D hdPos hMultiDeep with hConn | hNonAdj
  · unfold checkK4OnlineBundlePayload at hok
    rw [hDecB, hDecP] at hok; dsimp only at hok
    rw [hBun, hPots] at hok; dsimp only at hok
    unfold checkK4OnlineBundleBool at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hSlOk : checkK4OnlineSliceBool cache bun (bun.slices.getD si default) (pots.getD si default) = true :=
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hok.2 si hsi
    unfold checkK4OnlineSliceBool at hSlOk
    cases hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none with
    | none => rw [hinit] at hSlOk; cases hSlOk
    | some env =>
      rw [hinit] at hSlOk
      have hwf := (initSliceEnv_wf hcache hinit).1
      obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
      have hOnline := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
      have hBoxCert : checkK4SliceMatchesBox (materializeK4SliceCert env pi1 entries) box = true := by
        rw [checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox hcache hinit box]; exact hBox
      have hMatch := (matchesK4Family_of_domainBox D hT hchk hBoxCert hMem).1
      have hGuards := k4PocketAndFanGuards_of_domainBox D hT hchk hBoxCert hMem
        (hC2Price env pi1 entries)
      obtain ⟨E, P, hBal, hCoreE, hWF, hNoP3, hNo00, hGuardsAt, hPShell, ⟨hCompat⟩, hDom⟩ :=
        hGeom env pi1 entries hwf hchk hOnline hMatch hGuards hConn
      exact k4Online_slice_excluded_of_excised D hT hchk hMatch E P hBal
        (sliceCertifiedK2Oracle hwf) (onlineAutomatonSchema env entries) env entries
        hOnline
        (k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00)
        hGuardsAt hPShell hCompat hDom
  · exact hNonAdj.elim hNonAdjD2

/-- **Top-Level Box-Union `CompactStream.Payload` Exclusion Theorem**:
given shard `CompactStream.Payload` arrays passing `checkK4OnlineShardPayloads`,
a `targetBox` covered by `boxes` (`checkBoxUnionCovers targetBox boxes = true`),
and a slice assignment covering every `box ∈ boxes`, excludes every competitor
`D` with `extractDomainPoint D ∈ targetBox`. -/
theorem k4_box_union_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true)
    (targetBox : DomainBox) (boxes : List DomainBox)
    (hCover : checkBoxUnionCovers targetBox boxes = true)
    (hMem : extractDomainPoint D ∈ targetBox)
    (hdPos : 1 ≤ deepCount D)
    (hNonAdjD2 : NonAdjacentTwoDeep D → False)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hC2Price : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      let cert := materializeK4SliceCert env pi1 entries
      cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2)
    (hAssign : ∀ box ∈ boxes, ∀ (cache : K2VerifiedCache), K2CacheVerified eval cache →
      ∃ (bi si : Nat) (hbi : bi < bunPayloads.size) (hpi : bi < potPayloads.size)
        (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
        bunPayloads[bi].decode = some rawBun ∧
        potPayloads[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧
        decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        (∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
          let cert := materializeK4SliceCert env pi1 entries
          let sch := onlineAutomatonSchema env entries
          (hwf : SliceEnvWF eval env) →
          (hchk : checkK4Slice cert = true) →
          K4OnlineTransitionComplete cert sch env entries →
          (hMatch : MatchesK4Family D cert) →
          (hGuards : K4PocketAndFanGuards D cert) →
          (hConn : DeepGraphConnected D) →
          ∃ (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert),
            (∀ i : Fin cert.B0,
              (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P)) ∧
            ∃ (hCoreE : ExcisedCoreBlockCover D E)
              (hWF : K4ExcisedWellFormed D cert E)
              (hNoP3 : ∀ v ∈ survivingPureShell D E,
                (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
              (hNo00 : K4No00Guard D cert),
              let CD := k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
              K4PocketGuardsAt D cert CD.sCount CD.c2Count ∧
              K4PShellAligned D cert E P sch CD ∧
              Nonempty (K4SchemaOracleCompat D E P
                (show CertifiedK2Oracle env.faceBounds env.bndBounds env.padBounds from
                  sliceCertifiedK2Oracle hwf) sch CD) ∧
              K4OnlineCorridorDomain D cert E P sch env entries CD)) :
    False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok eval bunPayloads potPayloads hintPayload hok
  obtain ⟨box, hboxMem, hMemBox⟩ := checkBoxUnionCovers_sound hCover (extractDomainPoint D) hMem
  obtain ⟨bi, si, hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, hsi, hBox, hGeom⟩ :=
    hAssign box hboxMem cache hcache
  exact k4_slice_payload_excluded_of_cover D hT bunPayloads[bi] potPayloads[bi] hcache
    (hBunOk bi hbi hpi) hdB hdP hB hP si hsi box hBox hMemBox hdPos hNonAdjD2 hMultiDeep hC2Price hGeom

/-- **Top-Level Core-Peel `CompactStream.Payload` Exclusion Theorem (`CorePeelRecord` Adapter)**:
handles all peeled complement-set cells from `ActivePartitionTable.corePeelTable`,
splitting `rec.parentTuples` into `rec.peeledTuples` (discharged by `hPeelRefuted`)
and `rec.exclTuples` (verified directly by an accepted `CompactStream.Payload`
complement-set shard). -/
theorem k4_core_peel_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true)
    (rec : CorePeelRecord)
    (hDisj : checkExactDisjointPeel rec.parentTuples rec.peeledTuples rec.exclTuples = true)
    (bi si : Nat) (hbi : bi < bunPayloads.size) (hpi : bi < potPayloads.size)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDecB : bunPayloads[bi].decode = some rawBun)
    (hDecP : potPayloads[bi].decode = some rawPot)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hPots : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hMem : extractDomainPoint D ∈ box)
    (coreTupleOf : SliceEnv → Array Int → List Fc6PortEntry → List Nat)
    (hInParent : ∀ env pi1 entries, coreTupleOf env pi1 entries ∈ rec.parentTuples)
    (hPeelRefuted : ∀ env pi1 entries, coreTupleOf env pi1 entries ∈ rec.peeledTuples → False)
    (hExclEq : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      coreTupleOf env pi1 entries ∈ rec.exclTuples →
      ∀ ct ∈ (materializeK4SliceCert env pi1 entries).exclCoreTuples,
        ct.degs.toList ≠ coreTupleOf env pi1 entries)
    (hdPos : 1 ≤ deepCount D)
    (hNonAdjD2 : NonAdjacentTwoDeep D → False)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hC2Price : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      let cert := materializeK4SliceCert env pi1 entries
      cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2)
    (hGeom :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
        let cert := materializeK4SliceCert env pi1 entries
        let sch := onlineAutomatonSchema env entries
        (hwf : SliceEnvWF eval env) →
        (hchk : checkK4Slice cert = true) →
        K4OnlineTransitionComplete cert sch env entries →
        (hMatch : MatchesK4Family D cert) →
        (hGuards : K4PocketAndFanGuards D cert) →
        (hConn : DeepGraphConnected D) →
        coreTupleOf env pi1 entries ∈ rec.exclTuples →
        (∀ ct ∈ cert.exclCoreTuples, ct.degs.toList ≠ coreTupleOf env pi1 entries) →
        ∃ (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert),
          (∀ i : Fin cert.B0,
            (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P)) ∧
          ∃ (hCoreE : ExcisedCoreBlockCover D E)
            (hWF : K4ExcisedWellFormed D cert E)
            (hNoP3 : ∀ v ∈ survivingPureShell D E,
              (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
            (hNo00 : K4No00Guard D cert),
            let CD := k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
            K4PocketGuardsAt D cert CD.sCount CD.c2Count ∧
            K4PShellAligned D cert E P sch CD ∧
            Nonempty (K4SchemaOracleCompat D E P
              (show CertifiedK2Oracle env.faceBounds env.bndBounds env.padBounds from
                sliceCertifiedK2Oracle hwf) sch CD) ∧
            K4OnlineCorridorDomain D cert E P sch env entries CD) :
    False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok eval bunPayloads potPayloads hintPayload hok
  exact k4_slice_payload_excluded_of_cover D hT bunPayloads[bi] potPayloads[bi] hcache
    (hBunOk bi hbi hpi) hDecB hDecP hBun hPots si hsi box hBox hMem hdPos hNonAdjD2 hMultiDeep hC2Price
    (fun env pi1 entries hwf hchk hOnline hMatch hGuards hConn => by
      have hSplit := (checkExactDisjointPeel_sound hDisj).1 (coreTupleOf env pi1 entries) |>.mp
        (hInParent env pi1 entries)
      rcases hSplit with hPeel | hExcl
      · exact (hPeelRefuted env pi1 entries hPeel).elim
      · exact hGeom env pi1 entries hwf hchk hOnline hMatch hGuards hConn hExcl
          (hExclEq env pi1 entries hExcl))

end
end DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
