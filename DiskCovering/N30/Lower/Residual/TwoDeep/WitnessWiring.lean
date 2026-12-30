module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
public import DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
public import DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Final caller-side witness and online-K2 oracle alignment closure for ALL `d = 2`
residual lower-bound obligations (`60` two-sector DP bundles across single-bundle,
`12`-bundle mirror-only, and `33`-bundle canonical split partitions), universally
parameterized over `CompactStream.Payload` and `Bridges.CyclicDPOnline.OnlineK2Oracle`:

1. **Unconditional `d = 2` Deep-Site Adjacency, Frontend/Shell Inputs, & `NoAdjZeroCoreEdge`**:
   - Discharges `NonAdjacentTwoDeep D → False` and extracts `TwoDeepBridge D`
     unconditionally from `Frontend.OverflowBounds.d2_deepSites_adjacent_of_cover`.
   - Discharges `CleanSingleEarLayout D` (`D2OuterBoundaryRegime D e1Flag`) from
     `quadCapCount D = 0` via `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`,
     and pocket conservation `singlePocketCount D + 2 * doublePocketCount D = |pureShellSites D|`
     unconditionally via `Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover`.
   - Discharges `NoAdjZeroCoreEdge` (`cert.hd.fc200 = true`) unconditionally in BOTH
     branches: `2 * K ≤ B + 2 ∧ gmc ≤ 2 ∧ gmt ≤ 2` via
     `CoveragePartition.zeroFanCount_le_one_of_budget`, and `!ac4 ∧ !ac6` (`B ≠ 16`)
     via the 6-face patch area bound `6 A_0 - 4 > 92/25` on `innerFaces D`.
2. **Pure Computable `checkK302AuxGuards` & Strong `checkK302OnlineFromPayload` Unpacking**:
   - Verifies Eq. (8) arc-band enclosure (`dLoRaw/S ≤ 2π - (B0 - k) 2α_max` or `0`,
     `k · 2α_max ≤ dHiRaw/S`) via `FixedIv` interval arithmetic, together with
     `e1f ≠ 0 → gamEntries.isEmpty` and `!(fc200 ∧ !ac4 ∧ !ac6 ∧ B == 16)`.
   - Unpacks `checkK302OnlineFromPayload oracle payload = true` retaining the exact
     `evalUsedFaces302_spec` and `evalUsedBnds302_spec` equations for every live
     face and ordinary/cut boundary slot.
3. **Exact `k302` Automaton Atom Alignment & Physical Online-K2 Oracle Closure**:
   - Translates `TwoDeep.AutomatonSpec` symbolic labels directly into `Bridges.SectorDPOnline`
     (`V302`, `E302`, `IE302`, `D2DualTable`), constructs balanced dual weights `W` via
     `TwoDeep.AutomatonSpec.{d2_rim_outer_labels_exist, d2_balanced_dual_weights_exist}`,
     proves exact atom-list correspondence of `buildOneBucket302` along the physical
     sector walk, and discharges `D2OracleMatchesPhysical` uniformly for BOTH
     `gam = 0` and `gam > 0` (`constM` radial-floor cancellation +
     `Oracles.OracleAdapter.d2_gamEntry_midpoint_cut_nonneg`).
4. **Zero-Geometry-Gap Dispatch-Ready Closures (`d2_bundle_final_closed`,
   `d2_mirror_pair_final_closed`, `d2_split_pair_final_closed`,
   `d2_split33_all_pairs_final_closed`)**:
   - Parameterized over `CompactStream.Payload` and `OnlineK2Oracle`, taking only
     raw `D`, `hT`, `hReg`, `ha0: attachedLeafCount D = 0`, `hq0: quadCapCount D = 0`,
     and checked `SectorDP` payloads.
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring

open DiskCovering (Point sqDist)
open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid directedEdges
   directed_or_swap_iff directed_edge_owners directed_edge_unique face_vertices_of_three)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 ResidualTarget rho_pos upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount site_decomposition adjacent_of_face
   mem_interiorSites_iff interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds face_deficit_nonneg)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec alphaMax)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (alpha30Iv alpha30Iv_contains)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledNormRadius scaledPolarGap lemma_B3_scaled lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (GlobalDualWeights dualFaceWeight dualBoundaryWeight
   ownerPrev ownerStep alphaMax_Q0_eq scaledFootprintHalfAngle_mem
   voronoiAdjacent_sqDist_le)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   oooBoundaryEdges shellBoundaryEdges fanDegree zeroFanCount maxFanDegree
   singleEarCount quadCapCount attachedLeafCount pureShellSites deepShellSites
   singlePocketCount doublePocketCount RegimeD2 totalAreaDeficit)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (checkNo00Immune zeroFanCount_le_one_of_budget maxCoreFanDegree maxTipFanDegree)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D2SplitPairPartition d2Split33Table d2Split33_1551_exact_ok
   checkD2SplitPairExact checkD2SplitPairExact_sound selectOwned)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout innerFaces innerAreaDeficit
   unconditional_e0_innerAreaDeficit_le unconditional_b15_ooo_empty
   unconditional_b15_totalAreaDeficit_le)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (cleanSingleEarLayout_of_cover d2_deepSites_adjacent_of_cover
   pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData supIdx owner_supIdx)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2BucketDP D2BundleCert D2BlockKind D2Eq8Row D2GamEntry D2CutOption
   D2SectorTrans D2EndpointFan D2JoinSpec D2NodeFlux applySparseDelta
   checkD2Eq8Row checkD2GamEntry checkD2BucketDP checkD2Bundle checkD2BundlePartition
   validD2Flags hasSecTag hasXySplit hasTieC6Ie hasKeepO3Gb)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (TwoDeepBridge checkD2FamilyComplement)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (NonAdjacentTwoDeep TwoDeepDecomposition twoDeepDecomposition_of_cover
   TwoDeepSectorData enumerateD2Buckets enumerateD2Buckets_sound
   PhysicalD2SectorLayout evalD2StepReal evalD2EndpointFanReal
   D2CutPlacement attachCutAt delaunay_opposite_angle_sum_le_pi)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (D2StepGeometry extractStepGeo0 extractStepGeo1 stepGeo_partition_and_centralFaces
   D2OuterBoundaryRegime SingleEarCutData extractSingleEarCutData
   physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data
   D2PhysicalSectorTrace D2GeneratedTransitionsContain D2OracleMatchesPhysical)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
  (D2OutOpt mkOutOpt D2SiteSig D2OuterLabel D2VertLabel D2SdTag D2SoTag
   D2EdgeLabel D2IeLabel d2XyOn svOf oBetween o3Label soKey portFanOL portFanOR
   c2IeKey c4IeKey c6IeKey D2DualTable M0Q M0Q_cast
   D2SymCorner D2SymFace D2SymBnd FaceSpecPermEquiv BndSpecWeightsEq
   D2StepState D2EndState D2DagNode D2StepChoice D2SymFanSpec D2SymStepSpec
   buildD2SooFan buildD2PortFanSpec buildD2BaseSddFaces buildD2BasePiAngleNum
   buildD2StepSpec d2StepAdmissible
   D2BucketGeneratorComplete D2BundleGeneratorComplete
   physicalEffFan extractStepRimData0 extractStepRimData1
   physGNxt0 physCh0 physGNxt1 physCh1 physSingleEarCutPos
   d2_physical_telescoping_partition_of_data ssoFaces_sum_by_step shellSites_sum_by_step
   walkNode walkStepSpec walkNode_invariants_and_admissible walkNode_prevO_eq
   physicalTriangleWeight_sub_dualFaceWeight boundaryEdgeWeight_sub_dualBoundaryWeight
   rim_boundary_cycle_coords rimCum_sector_offsets
   D2RimEntry stepRimCoreEntry stepRimEntries stepRimEntries_length
   d2_rim_outer_labels_exist stepIeLabel d2_balanced_dual_weights_exist)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert d2_gamEntry_midpoint_cut_nonneg)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (OnlineK2Oracle K2Map K2MapFullWF k2Map_empty_fullWF k2Map_find?_eq_some_iff
   k2Map_insert_fullWF
   allArray allArray_iff allArray_eq_toList_all
   array_getD_eq_getElem)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
  (K302FullHdr K302FullCert K302FullMother K302FullTE decodeK302FullCert
   V302 E302 IE302 Corner302 FSpecKey302 BSpecKey302 Sig302
   D2NdKey2 D2RawTrans D2RawFan D2BuiltBkt D2BuilderState
   D2BuilderStateWF D2BuilderStateExt d2BuilderStateExt_refl d2BuilderStateExt_trans
   GamMeta302 ResolvedTid302 RoleIdxMaps302 TidChecked302 K2Memo302 K2Memo302Sound
   k2Memo302_empty_sound BndRatBoundSound ceilRatS64 ceilRatS64_ge
   svOf302 oBetween302 o3Label302 soKey302 sdKey302
   sortCorners3 sortRatPairs ratDiv
   buildSooCost302Step buildSooCost302 getC2_302 getC4_302
   getC6_302_ies getC6_302_diag getC6_302
   SectorBuildAcc JoinAcc302 emitCand302
   sectorStepC2_302 sectorStepC4Body_302 sectorStepC4_302
   sectorStepC6Dg_302 sectorStepC6B_302 sectorStepC6_302
   sectorStepSNxt_302 sectorStepSrc_302 sectorLayer302 pruneSector302
   joinInnerStep302
   buildOneSector302Exact buildOneBucket302 buildOneBucket302_wf_eq auditBucketCons302
   SectorLayerInv SectorAccExt sectorAccExt_refl sectorAccExt_trans
   emitCand302_spec RawAtomListsWF RawTransWF
   allUniqueBuckets bucketKey302 bucketKey302_injective
   buildGamMetaLoop302 buildAllBucketsByBi302 buildAllBucketsByBi302_spec
   buildRoleIdxMaps302 collectUsedTid302 collectUsedTid302_spec
   evalCorner302 evalFaceSpec302 evalBndSpecAndConstM302
   evalUsedFaces302 evalUsedFaces302_spec evalUsedBnds302 evalUsedBnds302_spec
   mkCheckedBucketDP302 mkTidD2Cert302 checkK302ProcessTid checkK302TidLoop
   checkK302FullWithMemo checkK302FullFromArray checkK302OnlineFromPayload
   enumerateD2BucketsArr enumerateD2BucketsArr_eq checkD2GamEntryArr
   checkD2BucketDPArr checkD2BucketDPArr_eq
   D2SectorChoiceKind D2SectorStepInput D2SectorChoiceValid
   sectorStepsEars sectorStepsOuter sectorStepsHasH3
   BuiltBktWF D2CertifiedK2Oracle302 defaultBucketDP)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (d2OuterBoundaryRegime_of_cleanSingleEarLayout regimeD2_of_m30_d2
   hgMaxCore_of_bound hMinMaxSite_of_core_or_tip physicalEffFan_le_fan_add
   NoAdjZeroCoreEdge noAdjZeroCoreEdge_of_zeroFanCount_le_one
   toCovBucket ofCovBucket ofCovBucket_toCovBucket
   mem_activePartition_enumerateD2Buckets_iff
   optReflectCover optReflectCover_residualTarget optReflectCover_regimeD2
   optReflectCover_m optReflectCover_B optReflectCover_deepCount
   optReflectCover_attachedLeafCount optReflectCover_singlePocketCount
   optReflectCover_doublePocketCount optReflectCover_pockets
   optReflectCover_d2OuterBoundaryRegime optReflectCover_maxCoreFanDegree
   optReflectCover_maxTipFanDegree reflectCover_fanDegree reflectCover_pureShellSites
   exists_reflected_canonical_gX_le_gY)
open scoped BigOperators Classical

private theorem finset3_swap23 {α : Type _} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem finset3_rot1 {α : Type _} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem finset3_rot2 {α : Type _} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem finset3_swap12 {α : Type _} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem array_getD_push_lt {α : Type _} (a : Array α) (x d : α)
    {i : Nat} (hi : i < a.size) : (a.push x).getD i d = a.getD i d := by
  have hi' : i < (a.push x).size := by rw [Array.size_push]; omega
  rw [array_getD_eq_getElem _ hi', array_getD_eq_getElem _ hi, Array.getElem_push_lt hi]

private theorem array_getD_push_eq {α : Type _} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  have hi' : a.size < (a.push x).size := by rw [Array.size_push]; omega
  rw [array_getD_eq_getElem _ hi', Array.getElem_push_eq]

/-! ## Section 1: Unconditional `d = 2` Adjacency, Frontend/Shell Closures, & `NoAdjZeroCoreEdge` -/

/-- **Unconditional `NonAdjacentTwoDeep` Exclusion**:
no `m = 30, d = 2` competitor `D` (`ResidualTarget D`) can have two non-adjacent
deep sites (`Frontend.OverflowBounds.d2_deepSites_adjacent_of_cover`). -/
theorem nonAdjacentTwoDeep_excluded_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (N : NonAdjacentTwoDeep D) : False :=
  N.not_adj (d2_deepSites_adjacent_of_cover D hT hm30 hd2
    (by rw [N.deep_eq]; simp) (by rw [N.deep_eq]; simp) N.d0_ne_d1)

/-- **Unconditional `TwoDeepBridge D` Extraction**:
every `m = 30, d = 2` competitor `D` (`ResidualTarget D`) canonically admits an
adjacent two-deep bridge `TwoDeepBridge D`. -/
noncomputable def twoDeepBridge_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) :
    TwoDeepBridge D :=
  match twoDeepDecomposition_of_cover D hd2 with
  | .adjacent bridge => bridge
  | .nonAdjacent N => (nonAdjacentTwoDeep_excluded_of_cover D hT hm30 hd2 N).elim

/-- **Unconditional `D2OuterBoundaryRegime D e1Flag` from `quadCapCount D = 0`**:
works uniformly across ALL `B` via `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`. -/
theorem d2OuterBoundaryRegime_of_quadCap_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hq0 : quadCapCount D = 0)
    (e1Flag : Bool) (he1 : singleEarCount D = if e1Flag then 1 else 0) :
    D2OuterBoundaryRegime D e1Flag :=
  d2OuterBoundaryRegime_of_cleanSingleEarLayout D
    (cleanSingleEarLayout_of_cover D hT hq0) e1Flag he1

/-- **Branch 1 `NoAdjZeroCoreEdge` Discharge (`2 * K ≤ B + 2 ∧ gmc ≤ 2 ∧ gmt ≤ 2`)**:
unconditionally proves `zeroFanCount D ≤ 1` via `CoveragePartition.zeroFanCount_le_one_of_budget`,
yielding `NoAdjZeroCoreEdge`. -/
theorem noAdjZeroCoreEdge_of_fc200_budget
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (_hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D) (hBnd : D2OuterBoundaryRegime D false)
    (hBudget : 2 * shellCount D ≤ D.B + 2)
    (hgMax2 : ∀ s ∈ ShellSites D, fanDegree D s ≤ 2) :
    NoAdjZeroCoreEdge D hT S hCore hBnd := by
  have hOOO : (oooBoundaryEdges D).card = 0 := by
    have hEmp : oooBoundaryEdges D = ∅ := hBnd
    rw [hEmp, Finset.card_empty]
  have hImm : checkNo00Immune (shellCount D) (D.B - (oooBoundaryEdges D).card) 2 = true := by
    unfold checkNo00Immune
    rw [hOOO, Nat.sub_zero]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  exact noAdjZeroCoreEdge_of_zeroFanCount_le_one D hT S hCore hBnd
    (zeroFanCount_le_one_of_budget D hgMax2 hImm)

/-! ### Branch 2 `NoAdjZeroCoreEdge` (`pureShellSites D = ∅ ∧ oooBoundaryEdges D = ∅`, `B ≠ 16`) -/

private theorem face_ne_of_not_mem_w {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {f g : D.Face} {x : Fin D.m} (hf : x ∈ f.val) (hg : x ∉ g.val) : f ≠ g :=
  fun h => hg (h ▸ hf)

private theorem pair_not_in_boundary_w {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S₆ : Finset D.Face) {f g : D.Face} (hf : f ∈ S₆) (hg : g ∈ S₆) (hfg : f ≠ g)
    {a b : Fin D.m} (hab : a ≠ b)
    (haf : a ∈ f.val) (hbf : b ∈ f.val) (hag : a ∈ g.val) (hbg : b ∈ g.val) :
    (a, b) ∉ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S₆
      (fun t => directedEdges (positiveTriangle t)) ∧
    (b, a) ∉ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S₆
      (fun t => directedEdges (positiveTriangle t)) := by
  have hdirF := (directed_or_swap_iff _ (positiveTriangle f)
    (positiveTriangle_valid D.normalizedCover f) a b).mpr
    ⟨hab, (positiveTriangle_vertices f).symm ▸ haf, (positiveTriangle_vertices f).symm ▸ hbf⟩
  have hdirG := (directed_or_swap_iff _ (positiveTriangle g)
    (positiveTriangle_valid D.normalizedCover g) a b).mpr
    ⟨hab, (positiveTriangle_vertices g).symm ▸ hag, (positiveTriangle_vertices g).symm ▸ hbg⟩
  let allE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S₆
    (fun t => directedEdges (positiveTriangle t))
  have hb : (a, b) ∈ allE ∧ (b, a) ∈ allE := by
    rcases hdirF with hF1 | hF2 <;> rcases hdirG with hG1 | hG2
    · exact (hfg (directed_edge_unique D.normalizedCover f g (a, b) hF1 hG1)).elim
    · exact ⟨Finset.mem_biUnion.mpr ⟨f, hf, hF1⟩, Finset.mem_biUnion.mpr ⟨g, hg, hG2⟩⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨g, hg, hG1⟩, Finset.mem_biUnion.mpr ⟨f, hf, hF2⟩⟩
    · exact (hfg (directed_edge_unique D.normalizedCover f g (b, a) hF2 hG2)).elim
  exact ⟨fun h => (Finset.mem_filter.mp h).2 hb.2, fun h => (Finset.mem_filter.mp h).2 hb.1⟩

/-- General 6-face internal patch area upper bound (`∑_{f ∈ S₆} area f ≤ 4 * D.rho²`)
for ANY 6 distinct sites `{d₁, d₂, u, v, w₁, w₂}` (even when `v` is a boundary site!)
forming the 6-face patch `{d₁,d₂,u}, {d₁,d₂,v}, {d₁,u,w₁}, {d₁,v,w₁}, {d₂,u,w₂}, {d₂,v,w₂}`. -/
private lemma quad_shoelace_le_quarter_perim (a b c d : Point) :
    |cross a b + cross b c + cross c d + cross d a| / 2 ≤
      (sqDist a b + sqDist b c + sqDist c d + sqDist d a) / 4 := by
  have hId : (cross a b + cross b c + cross c d + cross d a) =
      ((c.1 - a.1) * (d.2 - b.2) - (c.2 - a.2) * (d.1 - b.1)) := by
    dsimp [cross]; ring
  have hSq : ((c.1 - a.1) * (d.2 - b.2) - (c.2 - a.2) * (d.1 - b.1)) ^ 2 ≤
      ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) * ((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2) := by
    nlinarith [sq_nonneg ((c.1 - a.1) * (d.1 - b.1) + (c.2 - a.2) * (d.2 - b.2))]
  have hPar : ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) + ((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2) ≤
      sqDist a b + sqDist b c + sqDist c d + sqDist d a := by
    dsimp [sqDist]
    nlinarith [sq_nonneg (a.1 + c.1 - b.1 - d.1), sq_nonneg (a.2 + c.2 - b.2 - d.2)]
  have hAM : 2 * |cross a b + cross b c + cross c d + cross d a| ≤
      ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) + ((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2) := by
    rw [hId]
    have h1 : (2 * ((c.1 - a.1) * (d.2 - b.2) - (c.2 - a.2) * (d.1 - b.1))) ^ 2 ≤
        (((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) + ((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg (((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) - ((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2))]
    have hnn : 0 ≤ ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) + ((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2) := by
      positivity
    have h2 : (2 * |(c.1 - a.1) * (d.2 - b.2) - (c.2 - a.2) * (d.1 - b.1)|) ^ 2 =
        (2 * ((c.1 - a.1) * (d.2 - b.2) - (c.2 - a.2) * (d.1 - b.1))) ^ 2 := by
      rw [mul_pow, sq_abs, ← mul_pow]
    have hSqLe : (2 * |(c.1 - a.1) * (d.2 - b.2) - (c.2 - a.2) * (d.1 - b.1)|) ^ 2 ≤
        (((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) + ((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2)) ^ 2 :=
      h2.trans_le h1
    exact le_of_sq_le_sq hSqLe hnn
  linarith

set_option maxHeartbeats 800000 in
private theorem six_face_patch_area_le_four_rho_sq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    {d₁ d₂ u v w₁ w₂ : Fin D.m}
    (hd₁₂ : d₁ ≠ d₂) (hud₁ : u ≠ d₁) (hud₂ : u ≠ d₂) (hvd₁ : v ≠ d₁) (hvd₂ : v ≠ d₂)
    (huv : u ≠ v) (hw₁d₁ : w₁ ≠ d₁) (hw₁d₂ : w₁ ≠ d₂) (hw₁u : w₁ ≠ u) (hw₁v : w₁ ≠ v)
    (hw₂d₁ : w₂ ≠ d₁) (hw₂d₂ : w₂ ≠ d₂) (hw₂u : w₂ ≠ u) (hw₂v : w₂ ≠ v) (hw₁₂ : w₁ ≠ w₂)
    {fu fv g₁u g₁v g₂u g₂v : D.Face}
    (hfu : fu.val = {d₁, d₂, u}) (hfv : fv.val = {d₁, d₂, v})
    (hg₁u : g₁u.val = {d₁, u, w₁}) (hg₁v : g₁v.val = {d₁, v, w₁})
    (hg₂u : g₂u.val = {d₂, u, w₂}) (hg₂v : g₂v.val = {d₂, v, w₂}) :
    let S₆ : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
    S₆.card = 6 ∧ (∑ f ∈ S₆, area f) ≤ 4 * D.rho ^ 2 := by
  let S₆ : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
  have m3_1 {a b c : Fin D.m} : a ∈ ({a, b, c} : Finset (Fin D.m)) := by simp
  have m3_2 {a b c : Fin D.m} : b ∈ ({a, b, c} : Finset (Fin D.m)) := by simp
  have m3_3 {a b c : Fin D.m} : c ∈ ({a, b, c} : Finset (Fin D.m)) := by simp
  have nm3 {x a b c : Fin D.m} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) :
      x ∉ ({a, b, c} : Finset (Fin D.m)) := by simp [h1, h2, h3]
  have n_fufv : fu ≠ fv := face_ne_of_not_mem_w (hfu ▸ m3_3) (hfv ▸ nm3 hud₁ hud₂ huv)
  have n_fug1u : fu ≠ g₁u := face_ne_of_not_mem_w (hfu ▸ m3_2) (hg₁u ▸ nm3 hd₁₂.symm hud₂.symm hw₁d₂.symm)
  have n_fug1v : fu ≠ g₁v := face_ne_of_not_mem_w (hfu ▸ m3_2) (hg₁v ▸ nm3 hd₁₂.symm hvd₂.symm hw₁d₂.symm)
  have n_fug2u : fu ≠ g₂u := face_ne_of_not_mem_w (hfu ▸ m3_1) (hg₂u ▸ nm3 hd₁₂ hud₁.symm hw₂d₁.symm)
  have n_fug2v : fu ≠ g₂v := face_ne_of_not_mem_w (hfu ▸ m3_1) (hg₂v ▸ nm3 hd₁₂ hvd₁.symm hw₂d₁.symm)
  have n_fvg1u : fv ≠ g₁u := face_ne_of_not_mem_w (hfv ▸ m3_2) (hg₁u ▸ nm3 hd₁₂.symm hud₂.symm hw₁d₂.symm)
  have n_fvg1v : fv ≠ g₁v := face_ne_of_not_mem_w (hfv ▸ m3_2) (hg₁v ▸ nm3 hd₁₂.symm hvd₂.symm hw₁d₂.symm)
  have n_fvg2u : fv ≠ g₂u := face_ne_of_not_mem_w (hfv ▸ m3_1) (hg₂u ▸ nm3 hd₁₂ hud₁.symm hw₂d₁.symm)
  have n_fvg2v : fv ≠ g₂v := face_ne_of_not_mem_w (hfv ▸ m3_1) (hg₂v ▸ nm3 hd₁₂ hvd₁.symm hw₂d₁.symm)
  have n_g1ug1v : g₁u ≠ g₁v := face_ne_of_not_mem_w (hg₁u ▸ m3_2) (hg₁v ▸ nm3 hud₁ huv hw₁u.symm)
  have n_g1ug2u : g₁u ≠ g₂u := face_ne_of_not_mem_w (hg₁u ▸ m3_1) (hg₂u ▸ nm3 hd₁₂ hud₁.symm hw₂d₁.symm)
  have n_g1ug2v : g₁u ≠ g₂v := face_ne_of_not_mem_w (hg₁u ▸ m3_1) (hg₂v ▸ nm3 hd₁₂ hvd₁.symm hw₂d₁.symm)
  have n_g1vg2u : g₁v ≠ g₂u := face_ne_of_not_mem_w (hg₁v ▸ m3_1) (hg₂u ▸ nm3 hd₁₂ hud₁.symm hw₂d₁.symm)
  have n_g1vg2v : g₁v ≠ g₂v := face_ne_of_not_mem_w (hg₁v ▸ m3_1) (hg₂v ▸ nm3 hd₁₂ hvd₁.symm hw₂d₁.symm)
  have n_g2ug2v : g₂u ≠ g₂v := face_ne_of_not_mem_w (hg₂u ▸ m3_2) (hg₂v ▸ nm3 hud₂ huv hw₂u.symm)
  have hCard : S₆.card = 6 := by
    simp only [S₆, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, n_fufv, n_fug1u, n_fug1v, n_fug2u, n_fug2v,
      n_fvg1u, n_fvg1v, n_fvg2u, n_fvg2v, n_g1ug1v, n_g1ug2u, n_g1ug2v,
      n_g1vg2u, n_g1vg2v, n_g2ug2v, not_false_eq_true, and_self]
  refine ⟨hCard, ?_⟩
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
  let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S₆
    (fun f => directedEdges (positiveTriangle f))
  have hS₆_sum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    S₆ (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  have hmemS_fu : fu ∈ S₆ := by simp [S₆]
  have hmemS_fv : fv ∈ S₆ := by simp [S₆]
  have hmemS_g1u : g₁u ∈ S₆ := by simp [S₆]
  have hmemS_g1v : g₁v ∈ S₆ := by simp [S₆]
  have hmemS_g2u : g₂u ∈ S₆ := by simp [S₆]
  have hmemS_g2v : g₂v ∈ S₆ := by simp [S₆]
  have hnb_d1d2 := pair_not_in_boundary_w D S₆ hmemS_fu hmemS_fv n_fufv hd₁₂
    (hfu ▸ m3_1) (hfu ▸ m3_2) (hfv ▸ m3_1) (hfv ▸ m3_2)
  have hnb_d1u := pair_not_in_boundary_w D S₆ hmemS_fu hmemS_g1u n_fug1u hud₁.symm
    (hfu ▸ m3_1) (hfu ▸ m3_3) (hg₁u ▸ m3_1) (hg₁u ▸ m3_2)
  have hnb_d2u := pair_not_in_boundary_w D S₆ hmemS_fu hmemS_g2u n_fug2u hud₂.symm
    (hfu ▸ m3_2) (hfu ▸ m3_3) (hg₂u ▸ m3_1) (hg₂u ▸ m3_2)
  have hnb_d1v := pair_not_in_boundary_w D S₆ hmemS_fv hmemS_g1v n_fvg1v hvd₁.symm
    (hfv ▸ m3_1) (hfv ▸ m3_3) (hg₁v ▸ m3_1) (hg₁v ▸ m3_2)
  have hnb_d2v := pair_not_in_boundary_w D S₆ hmemS_fv hmemS_g2v n_fvg2v hvd₂.symm
    (hfv ▸ m3_2) (hfv ▸ m3_3) (hg₂v ▸ m3_1) (hg₂v ▸ m3_2)
  have hnb_d1w1 := pair_not_in_boundary_w D S₆ hmemS_g1u hmemS_g1v n_g1ug1v hw₁d₁.symm
    (hg₁u ▸ m3_1) (hg₁u ▸ m3_3) (hg₁v ▸ m3_1) (hg₁v ▸ m3_3)
  have hnb_d2w2 := pair_not_in_boundary_w D S₆ hmemS_g2u hmemS_g2v n_g2ug2v hw₂d₂.symm
    (hg₂u ▸ m3_1) (hg₂u ▸ m3_3) (hg₂v ▸ m3_1) (hg₂v ▸ m3_3)
  -- Every boundary edge of `S₆` is one of the 4 outer edges `{u, w₁}, {w₁, v}, {v, w₂}, {w₂, u}`
  let outer8 : Finset (Fin D.m × Fin D.m) :=
    {(u, w₁), (w₁, u), (w₁, v), (v, w₁), (v, w₂), (w₂, v), (w₂, u), (u, w₂)}
  have m8_1 : (u, w₁) ∈ outer8 := by simp [outer8]
  have m8_2 : (w₁, u) ∈ outer8 := by simp [outer8]
  have m8_3 : (w₁, v) ∈ outer8 := by simp [outer8]
  have m8_4 : (v, w₁) ∈ outer8 := by simp [outer8]
  have m8_5 : (v, w₂) ∈ outer8 := by simp [outer8]
  have m8_6 : (w₂, v) ∈ outer8 := by simp [outer8]
  have m8_7 : (w₂, u) ∈ outer8 := by simp [outer8]
  have m8_8 : (u, w₂) ∈ outer8 := by simp [outer8]
  have hBndSub : bndE ⊆ outer8 := by
    rintro ⟨a, b⟩ he
    obtain ⟨f, hfS, hfe⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hfS
    rcases hfS with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact (hnb_d1d2.1 he).elim
        · exact (hnb_d1u.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1d2.2 he).elim
        · exact (hab rfl).elim
        · exact (hnb_d2u.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1u.2 he).elim
        · exact (hnb_d2u.2 he).elim
        · exact (hab rfl).elim
    · rw [hfv] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact (hnb_d1d2.1 he).elim
        · exact (hnb_d1v.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1d2.2 he).elim
        · exact (hab rfl).elim
        · exact (hnb_d2v.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1v.2 he).elim
        · exact (hnb_d2v.2 he).elim
        · exact (hab rfl).elim
    · rw [hg₁u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact (hnb_d1u.1 he).elim
        · exact (hnb_d1w1.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1u.2 he).elim
        · exact (hab rfl).elim
        · exact m8_1
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1w1.2 he).elim
        · exact m8_2
        · exact (hab rfl).elim
    · rw [hg₁v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact (hnb_d1v.1 he).elim
        · exact (hnb_d1w1.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1v.2 he).elim
        · exact (hab rfl).elim
        · exact m8_4
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d1w1.2 he).elim
        · exact m8_3
        · exact (hab rfl).elim
    · rw [hg₂u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact (hnb_d2u.1 he).elim
        · exact (hnb_d2w2.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d2u.2 he).elim
        · exact (hab rfl).elim
        · exact m8_8
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d2w2.2 he).elim
        · exact m8_7
        · exact (hab rfl).elim
    · rw [hg₂v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact (hnb_d2v.1 he).elim
        · exact (hnb_d2w2.1 he).elim
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d2v.2 he).elim
        · exact (hab rfl).elim
        · exact m8_5
      · rcases hb with rfl | rfl | rfl
        · exact (hnb_d2w2.2 he).elim
        · exact m8_6
        · exact (hab rfl).elim
  -- Because `u, w₁, v, w₂` are distinct, `∑ e ∈ bndE, cross e.1 e.2` is `±` the quad shoelace
  -- sum of `(u, w₁, v, w₂)` (note: `g₁u` has one of `(u,w₁)/(w₁,u)` in `bndE` and not the other, etc.)
  have hdir1 := (directed_or_swap_iff _ (positiveTriangle g₁u)
    (positiveTriangle_valid D.normalizedCover g₁u) u w₁).mpr
    ⟨hw₁u.symm, (positiveTriangle_vertices g₁u).symm ▸ (hg₁u ▸ m3_2),
      (positiveTriangle_vertices g₁u).symm ▸ (hg₁u ▸ m3_3)⟩
  have hdir2 := (directed_or_swap_iff _ (positiveTriangle g₁v)
    (positiveTriangle_valid D.normalizedCover g₁v) w₁ v).mpr
    ⟨hw₁v, (positiveTriangle_vertices g₁v).symm ▸ (hg₁v ▸ m3_3),
      (positiveTriangle_vertices g₁v).symm ▸ (hg₁v ▸ m3_2)⟩
  have hdir3 := (directed_or_swap_iff _ (positiveTriangle g₂v)
    (positiveTriangle_valid D.normalizedCover g₂v) v w₂).mpr
    ⟨hw₂v.symm, (positiveTriangle_vertices g₂v).symm ▸ (hg₂v ▸ m3_2),
      (positiveTriangle_vertices g₂v).symm ▸ (hg₂v ▸ m3_3)⟩
  have hdir4 := (directed_or_swap_iff _ (positiveTriangle g₂u)
    (positiveTriangle_valid D.normalizedCover g₂u) w₂ u).mpr
    ⟨hw₂u, (positiveTriangle_vertices g₂u).symm ▸ (hg₂u ▸ m3_3),
      (positiveTriangle_vertices g₂u).symm ▸ (hg₂u ▸ m3_2)⟩
  -- Check that none of the 4 outer edges is shared by a second face in `S₆`
  have hUniqOuter : ∀ {f : D.Face} {a b : Fin D.m}, f ∈ S₆ →
      (a, b) ∈ directedEdges (positiveTriangle f) →
      (∀ g ∈ S₆, g ≠ f → ¬ (a ∈ g.val ∧ b ∈ g.val)) →
      (a, b) ∈ bndE ∧ (b, a) ∉ bndE := by
    intro f a b hfS hfe hno
    have hnotRev : ¬ ∃ g ∈ S₆, (b, a) ∈ directedEdges (positiveTriangle g) := by
      rintro ⟨g, hgS, hge⟩
      have hne : g ≠ f := fun h => by
        subst h
        have hown1 := directed_edge_owners D.normalizedCover g hfe
        have hown2 := directed_edge_owners D.normalizedCover g hge
        have hval := face_vertices_of_three D.normalizedCover g hown1.choose_spec.2.2.2.1
          hown1.choose_spec.2.2.2.2.2.1 hown1.choose_spec.2.2.2.2.1
          hown1.choose_spec.2.1 hown1.choose_spec.2.2.1 hown1.choose_spec.1
        have hw2m : hown2.choose ∈ ({a, b, hown1.choose} : Finset (Fin D.m)) := hval ▸ hown2.choose_spec.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2m
        have hw2eq : hown2.choose = hown1.choose :=
          (hw2m.resolve_left hown2.choose_spec.2.2.2.2.1.symm).resolve_left
            hown2.choose_spec.2.2.2.2.2.1.symm
        have ho1 := hown1.choose_spec.2.2.2.2.2.2
        have ho2 := hw2eq ▸ hown2.choose_spec.2.2.2.2.2.2
        have hneg : DiskCovering.Geometry.Rod.orient (D.center b) (D.center a) (D.center hown1.choose) =
            -DiskCovering.Geometry.Rod.orient (D.center a) (D.center b) (D.center hown1.choose) := by
          dsimp [DiskCovering.Geometry.Rod.orient, cross, DiskCovering.Geometry.Basic.vsub]; ring
        linarith
      have hown := directed_edge_owners D.normalizedCover g hge
      exact hno g hgS hne ⟨hown.choose_spec.2.2.1, hown.choose_spec.2.1⟩
    have hNotAllRev : (b, a) ∉ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S₆
        (fun t => directedEdges (positiveTriangle t)) := fun h => hnotRev (Finset.mem_biUnion.mp h)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hfS, hfe⟩, hNotAllRev⟩, fun h => ?_⟩
    exact hNotAllRev (Finset.mem_filter.mp h).1
  have hno_uw1 : ∀ g ∈ S₆, g ≠ g₁u → ¬ (u ∈ g.val ∧ w₁ ∈ g.val) := by
    intro g hgS hne ⟨hu, hw⟩
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hgS
    rcases hgS with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu] at hw; exact nm3 hw₁d₁ hw₁d₂ hw₁u hw
    · rw [hfv] at hw; exact nm3 hw₁d₁ hw₁d₂ hw₁v hw
    · exact hne rfl
    · rw [hg₁v] at hu; exact nm3 hud₁ huv hw₁u.symm hu
    · rw [hg₂u] at hw; exact nm3 hw₁d₂ hw₁u hw₁₂ hw
    · rw [hg₂v] at hw; exact nm3 hw₁d₂ hw₁v hw₁₂ hw
  have hno_w1v : ∀ g ∈ S₆, g ≠ g₁v → ¬ (w₁ ∈ g.val ∧ v ∈ g.val) := by
    intro g hgS hne ⟨hw, hv⟩
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hgS
    rcases hgS with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu] at hw; exact nm3 hw₁d₁ hw₁d₂ hw₁u hw
    · rw [hfv] at hw; exact nm3 hw₁d₁ hw₁d₂ hw₁v hw
    · rw [hg₁u] at hv; exact nm3 hvd₁ huv.symm hw₁v.symm hv
    · exact hne rfl
    · rw [hg₂u] at hw; exact nm3 hw₁d₂ hw₁u hw₁₂ hw
    · rw [hg₂v] at hw; exact nm3 hw₁d₂ hw₁v hw₁₂ hw
  have hno_vw2 : ∀ g ∈ S₆, g ≠ g₂v → ¬ (v ∈ g.val ∧ w₂ ∈ g.val) := by
    intro g hgS hne ⟨hv, hw⟩
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hgS
    rcases hgS with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu] at hw; exact nm3 hw₂d₁ hw₂d₂ hw₂u hw
    · rw [hfv] at hw; exact nm3 hw₂d₁ hw₂d₂ hw₂v hw
    · rw [hg₁u] at hw; exact nm3 hw₂d₁ hw₂u hw₁₂.symm hw
    · rw [hg₁v] at hw; exact nm3 hw₂d₁ hw₂v hw₁₂.symm hw
    · rw [hg₂u] at hv; exact nm3 hvd₂ huv.symm hw₂v.symm hv
    · exact hne rfl
  have hno_w2u : ∀ g ∈ S₆, g ≠ g₂u → ¬ (w₂ ∈ g.val ∧ u ∈ g.val) := by
    intro g hgS hne ⟨hw, hu⟩
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hgS
    rcases hgS with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu] at hw; exact nm3 hw₂d₁ hw₂d₂ hw₂u hw
    · rw [hfv] at hw; exact nm3 hw₂d₁ hw₂d₂ hw₂v hw
    · rw [hg₁u] at hw; exact nm3 hw₂d₁ hw₂u hw₁₂.symm hw
    · rw [hg₁v] at hw; exact nm3 hw₂d₁ hw₂v hw₁₂.symm hw
    · exact hne rfl
    · rw [hg₂v] at hu; exact nm3 hud₂ huv hw₂u.symm hu
  -- The 4 boundary edges must form a closed cycle (sum of out-degree = in-degree at every vertex):
  -- since `bndE` has exact cardinality 4 (one orientation from each of the 4 pairs), check the 2
  -- cycle orientations using conservation at `w₁`, `v`, `w₂`:
  have hSumEq : (∑ f ∈ S₆, area f) = (∑ e ∈ bndE, wt e) / 2 := by
    have ha : ∀ f : D.Face, area f =
        (∑ e ∈ directedEdges (positiveTriangle f), wt e) / 2 := fun _ => rfl
    simp_rw [ha]
    rw [← Finset.sum_div]
    exact congrArg (· / 2) hS₆_sum
  -- Every vertex has equal in-degree and out-degree in `bndE` because each triangle has balanced edges
  have hBal : ∀ x : Fin D.m,
      (∑ e ∈ bndE, if e.1 = x then (1 : ℝ) else 0) =
      (∑ e ∈ bndE, if e.2 = x then (1 : ℝ) else 0) := by
    intro x
    let ind : Fin D.m × Fin D.m → ℝ := fun e =>
      (if e.1 = x then 1 else 0) - (if e.2 = x then 1 else 0)
    have h0 := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
      S₆ (fun f => directedEdges (positiveTriangle f)) ind
      (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
      (fun e _ => by dsimp [ind]; ring)
    have hFace0 : ∀ f ∈ S₆, (∑ e ∈ directedEdges (positiveTriangle f), ind e) = 0 := by
      intro f _
      let t := positiveTriangle f
      have ht := positiveTriangle_valid D.normalizedCover f
      have h1 : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
      have h2 : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
      have h3 : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
      change (∑ e ∈ ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _), ind e) = 0
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3,
        or_self, not_false_eq_true, Finset.sum_singleton, ind]
      ring
    have hSum0 : (∑ e ∈ bndE, ind e) = 0 := by
      rw [← h0]; exact Finset.sum_eq_zero hFace0
    simp only [ind, Finset.sum_sub_distrib] at hSum0
    linarith
  have hP1 : ((u, w₁) ∈ bndE ∧ (w₁, u) ∉ bndE) ∨ ((w₁, u) ∈ bndE ∧ (u, w₁) ∉ bndE) := by
    rcases hdir1 with h | h
    · exact Or.inl (hUniqOuter hmemS_g1u h hno_uw1)
    · exact Or.inr (hUniqOuter hmemS_g1u h fun g hg hne ⟨hw, hu⟩ => hno_uw1 g hg hne ⟨hu, hw⟩)
  have hP2 : ((w₁, v) ∈ bndE ∧ (v, w₁) ∉ bndE) ∨ ((v, w₁) ∈ bndE ∧ (w₁, v) ∉ bndE) := by
    rcases hdir2 with h | h
    · exact Or.inl (hUniqOuter hmemS_g1v h hno_w1v)
    · exact Or.inr (hUniqOuter hmemS_g1v h fun g hg hne ⟨hv, hw⟩ => hno_w1v g hg hne ⟨hw, hv⟩)
  have hP3 : ((v, w₂) ∈ bndE ∧ (w₂, v) ∉ bndE) ∨ ((w₂, v) ∈ bndE ∧ (v, w₂) ∉ bndE) := by
    rcases hdir3 with h | h
    · exact Or.inl (hUniqOuter hmemS_g2v h hno_vw2)
    · exact Or.inr (hUniqOuter hmemS_g2v h fun g hg hne ⟨hw, hv⟩ => hno_vw2 g hg hne ⟨hv, hw⟩)
  have hP4 : ((w₂, u) ∈ bndE ∧ (u, w₂) ∉ bndE) ∨ ((u, w₂) ∈ bndE ∧ (w₂, u) ∉ bndE) := by
    rcases hdir4 with h | h
    · exact Or.inl (hUniqOuter hmemS_g2u h hno_w2u)
    · exact Or.inr (hUniqOuter hmemS_g2u h fun g hg hne ⟨hu, hw⟩ => hno_w2u g hg hne ⟨hw, hu⟩)
  have hQuadBound := quad_shoelace_le_quarter_perim
  have hAdj_uw1 : VoronoiAdjacent D.center u w₁ := adjacent_of_face D g₁u hw₁u.symm (hg₁u ▸ m3_2) (hg₁u ▸ m3_3)
  have hAdj_w1v : VoronoiAdjacent D.center w₁ v := adjacent_of_face D g₁v hw₁v (hg₁v ▸ m3_3) (hg₁v ▸ m3_2)
  have hAdj_vw2 : VoronoiAdjacent D.center v w₂ := adjacent_of_face D g₂v hw₂v.symm (hg₂v ▸ m3_2) (hg₂v ▸ m3_3)
  have hAdj_w2u : VoronoiAdjacent D.center w₂ u := adjacent_of_face D g₂u hw₂u (hg₂u ▸ m3_3) (hg₂u ▸ m3_2)
  have hD1 := voronoiAdjacent_sqDist_le D hAdj_uw1
  have hD2 := voronoiAdjacent_sqDist_le D hAdj_w1v
  have hD3 := voronoiAdjacent_sqDist_le D hAdj_vw2
  have hD4 := voronoiAdjacent_sqDist_le D hAdj_w2u
  -- Fast 2-case cycle orientation deduction via `hBal` on `w₁`, `v`, `w₂`
  have hStepBal : ∀ {x a b : Fin D.m}, x ≠ a → x ≠ b → a ≠ b →
      (∀ e ∈ bndE, e.1 = x ∨ e.2 = x → e = (a, x) ∨ e = (x, a) ∨ e = (x, b) ∨ e = (b, x)) →
      ((a, x) ∈ bndE ∧ (x, a) ∉ bndE → (x, b) ∈ bndE) ∧
      ((x, a) ∈ bndE ∧ (a, x) ∉ bndE → (b, x) ∈ bndE) := by
    intro x a b hxa hxb hab hInc
    have hSum : ∀ (p : Fin D.m × Fin D.m → Prop) [DecidablePred p],
        (∀ e ∈ bndE, p e → e.1 = x ∨ e.2 = x) →
        (∑ e ∈ bndE, if p e then (1 : ℝ) else 0) =
          (if (a, x) ∈ bndE ∧ p (a, x) then 1 else 0) +
          (if (x, a) ∈ bndE ∧ p (x, a) then 1 else 0) +
          (if (x, b) ∈ bndE ∧ p (x, b) then 1 else 0) +
          (if (b, x) ∈ bndE ∧ p (b, x) then 1 else 0) := by
      intro p _ hp
      let S4 : Finset (Fin D.m × Fin D.m) := {(a, x), (x, a), (x, b), (b, x)}
      have hSub : bndE.filter p ⊆ S4 := fun e he => by
        obtain ⟨heb, hpe⟩ := Finset.mem_filter.mp he
        have hi := hInc e heb (hp e heb hpe)
        simp only [S4, Finset.mem_insert, Finset.mem_singleton]
        exact hi
      have hFlt : bndE.filter p = S4.filter (fun e => e ∈ bndE ∧ p e) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hSub (Finset.mem_filter.mpr h), h⟩, fun h => h.2⟩
      rw [← Finset.sum_filter, hFlt, Finset.sum_filter]
      have n12 : (a, x) ≠ (x, a) := fun h => hxa (congrArg Prod.fst h).symm
      have n13 : (a, x) ≠ (x, b) := fun h => hxa (congrArg Prod.fst h).symm
      have n14 : (a, x) ≠ (b, x) := fun h => hab (congrArg Prod.fst h)
      have n23 : (x, a) ≠ (x, b) := fun h => hab (congrArg Prod.snd h)
      have n24 : (x, a) ≠ (b, x) := fun h => hxb (congrArg Prod.fst h)
      have n34 : (x, b) ≠ (b, x) := fun h => hxb (congrArg Prod.fst h)
      simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, n12, n13, n14,
        n23, n24, n34, or_self, not_false_eq_true, Finset.sum_singleton]
      ring
    have hOut := hSum (fun e => e.1 = x) (fun e _ h => Or.inl h)
    have hIn := hSum (fun e => e.2 = x) (fun e _ h => Or.inr h)
    have hB := hBal x
    rw [hOut, hIn] at hB
    simp only [hxa.symm, hxb.symm, and_false, and_true, ↓reduceIte] at hB
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hnb
      simp only [h1, h2, hnb, ↓reduceIte] at hB
      split_ifs at hB <;> linarith
    · rintro ⟨h1, h2⟩
      by_contra hnb
      simp only [h1, h2, hnb, ↓reduceIte] at hB
      split_ifs at hB <;> linarith
  have hInc_w1 : ∀ e ∈ bndE, e.1 = w₁ ∨ e.2 = w₁ →
      e = (u, w₁) ∨ e = (w₁, u) ∨ e = (w₁, v) ∨ e = (v, w₁) := by
    intro e he h; have h8 := hBndSub he
    simp only [outer8, Finset.mem_insert, Finset.mem_singleton] at h8
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases h with h | h; exact (hw₁v h.symm).elim; exact (hw₁₂ h.symm).elim
    · rcases h with h | h; exact (hw₁₂ h.symm).elim; exact (hw₁v h.symm).elim
    · rcases h with h | h; exact (hw₁₂ h.symm).elim; exact (hw₁u h.symm).elim
    · rcases h with h | h; exact (hw₁u h.symm).elim; exact (hw₁₂ h.symm).elim
  have hInc_v : ∀ e ∈ bndE, e.1 = v ∨ e.2 = v →
      e = (w₁, v) ∨ e = (v, w₁) ∨ e = (v, w₂) ∨ e = (w₂, v) := by
    intro e he h; have h8 := hBndSub he
    simp only [outer8, Finset.mem_insert, Finset.mem_singleton] at h8
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases h with h | h; exact (huv h).elim; exact (hw₁v h).elim
    · rcases h with h | h; exact (hw₁v h).elim; exact (huv h).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases h with h | h; exact (hw₂v h).elim; exact (huv h).elim
    · rcases h with h | h; exact (huv h).elim; exact (hw₂v h).elim
  have hInc_w2 : ∀ e ∈ bndE, e.1 = w₂ ∨ e.2 = w₂ →
      e = (v, w₂) ∨ e = (w₂, v) ∨ e = (w₂, u) ∨ e = (u, w₂) := by
    intro e he h; have h8 := hBndSub he
    simp only [outer8, Finset.mem_insert, Finset.mem_singleton] at h8
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases h with h | h; exact (hw₂u h.symm).elim; exact (hw₁₂ h).elim
    · rcases h with h | h; exact (hw₁₂ h).elim; exact (hw₂u h.symm).elim
    · rcases h with h | h; exact (hw₁₂ h).elim; exact (hw₂v h.symm).elim
    · rcases h with h | h; exact (hw₂v h.symm).elim; exact (hw₁₂ h).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hB_w1 := hStepBal hw₁u hw₁v huv hInc_w1
  have hB_v := hStepBal hw₁v.symm hw₂v.symm hw₁₂ hInc_v
  have hB_w2 := hStepBal hw₂v hw₂u huv.symm hInc_w2
  have hFin : bndE = {(u, w₁), (w₁, v), (v, w₂), (w₂, u)} ∨
      bndE = {(w₁, u), (v, w₁), (w₂, v), (u, w₂)} := by
    rcases hP1 with ⟨h1, hn1⟩ | ⟨h1, hn1⟩
    · have h2 : (w₁, v) ∈ bndE := hB_w1.1 ⟨h1, hn1⟩
      have hn2 : (v, w₁) ∉ bndE := hP2.elim (·.2) (fun h => (h.2 h2).elim)
      have h3 : (v, w₂) ∈ bndE := hB_v.1 ⟨h2, hn2⟩
      have hn3 : (w₂, v) ∉ bndE := hP3.elim (·.2) (fun h => (h.2 h3).elim)
      have h4 : (w₂, u) ∈ bndE := hB_w2.1 ⟨h3, hn3⟩
      have hn4 : (u, w₂) ∉ bndE := hP4.elim (·.2) (fun h => (h.2 h4).elim)
      left; ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun he => ?_, fun he => by
        rcases he with rfl | rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
        · exact h4⟩
      have h8 := hBndSub he
      simp only [outer8, Finset.mem_insert, Finset.mem_singleton] at h8
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hn1 he).elim
      · exact Or.inr (Or.inl rfl)
      · exact (hn2 he).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact (hn3 he).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (hn4 he).elim
    · have h2 : (v, w₁) ∈ bndE := hB_w1.2 ⟨h1, hn1⟩
      have hn2 : (w₁, v) ∉ bndE := hP2.elim (fun h => (h.2 h2).elim) (·.2)
      have h3 : (w₂, v) ∈ bndE := hB_v.2 ⟨h2, hn2⟩
      have hn3 : (v, w₂) ∉ bndE := hP3.elim (fun h => (h.2 h3).elim) (·.2)
      have h4 : (u, w₂) ∈ bndE := hB_w2.2 ⟨h3, hn3⟩
      have hn4 : (w₂, u) ∉ bndE := hP4.elim (fun h => (h.2 h4).elim) (·.2)
      right; ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun he => ?_, fun he => by
        rcases he with rfl | rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
        · exact h4⟩
      have h8 := hBndSub he
      simp only [outer8, Finset.mem_insert, Finset.mem_singleton] at h8
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hn1 he).elim
      · exact Or.inl rfl
      · exact (hn2 he).elim
      · exact Or.inr (Or.inl rfl)
      · exact (hn3 he).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact (hn4 he).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hQ := hQuadBound (D.center u) (D.center w₁) (D.center v) (D.center w₂)
  have h4Sum : (sqDist (D.center u) (D.center w₁) + sqDist (D.center w₁) (D.center v) +
      sqDist (D.center v) (D.center w₂) + sqDist (D.center w₂) (D.center u)) / 4 ≤ 4 * D.rho ^ 2 := by
    linarith
  rcases hFin with hE | hE
  · rw [hSumEq, hE]
    have hsum : (∑ e ∈ ({(u, w₁), (w₁, v), (v, w₂), (w₂, u)} : Finset _), wt e) =
        cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
        cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u) := by
      simp [wt, hw₁u, hw₁v, hw₂u, huv, hw₁₂, hw₁u.symm, hw₂u.symm, huv.symm, add_assoc]
    rw [hsum]
    have hle := le_abs_self (cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
      cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u))
    linarith
  · rw [hSumEq, hE]
    have hsum : (∑ e ∈ ({(w₁, u), (v, w₁), (w₂, v), (u, w₂)} : Finset _), wt e) =
        -(cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
          cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u)) := by
      simp [wt, hw₁u, hw₁v, hw₂u, huv, hw₁₂, hw₁u.symm, hw₂u.symm, huv.symm]
      dsimp [cross]; ring
    rw [hsum]
    have hle := neg_le_abs (cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
      cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u))
    linarith

/-- **Branch 2 `NoAdjZeroCoreEdge` Discharge (`pureShellSites D = ∅ ∧ oooBoundaryEdges D = ∅`,
`D.B ≠ 16`)**:
when no pure-shell pockets exist and `oooBoundaryEdges D = ∅`, any two adjacent
zero-fan internal core sites form a 6-face patch inside `innerFaces D` whose area
deficit is at least `(6 A_0 - 4) ρ² > (92/25) ρ²`, contradicting the unconditional
`e = 0` inner-deficit caps for `B ∈ {15, 17, 18, 19}`. -/
theorem noAdjZeroCoreEdge_of_noPockets_B_ne_16
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hBnd : D2OuterBoundaryRegime D false)
    (hC4 : singlePocketCount D = 0) (hC6 : doublePocketCount D = 0)
    (hBne16 : D.B ≠ 16) :
    NoAdjZeroCoreEdge D hT S hCore hBnd := by
  have hPureEmpty : pureShellSites D = ∅ := Finset.card_eq_zero.mp (by omega)
  have hInnerCap : innerAreaDeficit D ≤ (92 / 25 : ℝ) * D.rho ^ 2 := by
    have hU0 := unconditional_e0_innerAreaDeficit_le D hT hBnd
    have hBmem := hT.2.2.2.2 hReg.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with h15 | h16 | h17 | h18 | h19
    · have h15cap : totalAreaDeficit D ≤ (61 / 25 : ℝ) * D.rho ^ 2 :=
        unconditional_b15_totalAreaDeficit_le D hT hReg.1 h15
      have hSub : innerAreaDeficit D ≤ totalAreaDeficit D := by
        unfold innerAreaDeficit totalAreaDeficit
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => face_deficit_nonneg D.normalizedCover f)
      have hρ2 : 0 ≤ D.rho ^ 2 := sq_nonneg D.rho
      nlinarith
    · exact (hBne16 h16).elim
    · exact hU0.2.1 hReg.1 h17
    · have h := hU0.2.2.1 hReg.1 h18; nlinarith [sq_nonneg D.rho]
    · have h := hU0.2.2.2.1 hReg.1 h19; nlinarith [sq_nonneg D.rho]
  -- Helper proving no adjacent zero-fan internal core pair on sector 0 of any `S'`
  have hSec0 : ∀ {br : TwoDeepBridge D} (S' : TwoDeepSectorData D br)
      (r : Fin S'.a0), 0 < r.val → r.val + 1 < S'.a0 →
      ¬ (physicalEffFan D hT hCore hBnd (S'.core0 r.castSucc) = 0 ∧
         physicalEffFan D hT hCore hBnd (S'.core0 r.succ) = 0) := by
    intro br S' r hr0 hrL ⟨hf1, hf2⟩
    have hf1' : fanDegree D (S'.core0 r.castSucc) = 0 := hf1
    have hf2' : fanDegree D (S'.core0 r.succ) = 0 := hf2
    let P := extractCentralPatchData D hT hCore
    let rPrev : Fin S'.a0 := ⟨r.val - 1, by omega⟩
    let rNext : Fin S'.a0 := ⟨r.val + 1, hrL⟩
    have hAllC2 : ∀ q : Fin S'.a0, (extractStepGeo0 S' hCore hPockets q).kind = .c2 := by
      intro q
      cases hk : (extractStepGeo0 S' hCore hPockets q).kind with
      | c2 => rfl
      | c4 =>
        have h4 := (extractStepGeo0 S' hCore hPockets q).c4_spec hk
        have hm : (extractStepGeo0 S' hCore hPockets q).oppApex ∈ pureShellSites D :=
          (Finset.mem_filter.mp h4.1).1
        rw [hPureEmpty] at hm; cases hm
      | c6 diag =>
        obtain ⟨_, _, _, _, hDbl, _⟩ := (extractStepGeo0 S' hCore hPockets q).c6_spec diag hk
        have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨_, hDbl⟩
        omega
    let rmP := extractStepRimData0 D hT S' hCore hPockets hBnd rPrev
    let rmC := extractStepRimData0 D hT S' hCore hPockets hBnd r
    let rmN := extractStepRimData0 D hT S' hCore hPockets hBnd rNext
    have hP_end : S'.core0 rPrev.succ = S'.core0 r.castSucc := by
      congr 1; apply Fin.ext; dsimp [rPrev]; omega
    have hN_start : S'.core0 rNext.castSucc = S'.core0 r.succ := rfl
    have hiC_eq : finRotate P.size rmP.iStart = rmC.iStart := by
      apply P.vertex.injective
      have h1 := rmP.vEnd_eq
      rw [hAllC2 rPrev] at h1
      change P.vertex (finRotate P.size rmP.iStart) = S'.core0 rPrev.succ at h1
      rw [h1, hP_end, rmC.vStart_eq]
    have hiN_eq : finRotate P.size rmC.iStart = rmN.iStart := by
      apply P.vertex.injective
      have h1 := rmC.vEnd_eq
      rw [hAllC2 r] at h1
      change P.vertex (finRotate P.size rmC.iStart) = S'.core0 r.succ at h1
      rw [h1, ← hN_start, rmN.vStart_eq]
    -- Because `fanDegree = 0` and `oooBoundaryEdges = ∅`, consecutive `P.support` boundary owners agree.
    have hSupEq : ∀ i : Fin P.size, fanDegree D (P.vertex (finRotate P.size i)) = 0 →
        P.support i = P.support (finRotate P.size i) := by
      intro i hfan0
      have hCyc := rim_boundary_cycle_coords D hT hReg S' hCore hPockets hBnd
      obtain ⟨_, _, bndNode, _, _, _, hPrevSup, hCurSup, _⟩ := hCyc
      let iX := (extractStepRimData0 D hT S' hCore hPockets hBnd ⟨0, by have := S'.a0_ge_two; omega⟩).iStart
      let jNext := finRotate P.size i
      let d : ℕ := (jNext.val + P.size - iX.val) % P.size
      have hPPos : 0 < P.size := Fin.pos i
      have hdLt : d < P.size := Nat.mod_lt _ hPPos
      have hRimEq : (finRotate P.size)^[d] iX = jNext := by
        apply Fin.ext
        have hIter : ∀ (m : ℕ) (x : Fin P.size), ((finRotate P.size)^[m] x).val = (x.val + m) % P.size := by
          intro m; induction m with
          | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
          | succ m ihm =>
            intro x
            rw [Function.iterate_succ_apply',
              DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
              ihm x, Nat.mod_add_mod, Nat.add_assoc]
        rw [hIter d iX]
        have hiXLt : iX.val < P.size := iX.isLt
        have hjLt : jNext.val < P.size := jNext.isLt
        rw [Nat.add_mod_mod, show iX.val + (jNext.val + P.size - iX.val) = jNext.val + P.size by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjLt]
      have hPrevEq : (finRotate P.size).symm ((finRotate P.size)^[d] iX) = i := by
        rw [hRimEq]; exact (finRotate P.size).symm_apply_apply i
      have hCumEq : (∑ t ∈ Finset.range (d + 1), physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[t] iX))) =
          (∑ t ∈ Finset.range d, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[t] iX))) := by
        rw [Finset.sum_range_succ, hRimEq]
        change _ + fanDegree D (P.vertex (finRotate P.size i)) = _
        rw [hfan0, add_zero]
      have h1 := hPrevSup d (Nat.le_of_lt hdLt)
      have h2 := hCurSup d hdLt
      dsimp only at h1 h2
      rw [hPrevEq] at h1
      rw [hRimEq, hCumEq] at h2
      have hSupIdxEq : supIdx P i = supIdx P jNext := h1.trans h2.symm
      exact (owner_supIdx P i).symm.trans (by rw [hSupIdxEq]; exact owner_supIdx P jNext)
    have hSup1 : P.support rmP.iStart = P.support rmC.iStart := by
      rw [← hiC_eq]
      exact hSupEq rmP.iStart (by rw [hiC_eq, rmC.vStart_eq]; exact hf1')
    have hSup2 : P.support rmC.iStart = P.support rmN.iStart := by
      rw [← hiN_eq]
      exact hSupEq rmC.iStart (by rw [hiN_eq, rmN.vStart_eq, hN_start]; exact hf2')
    let o := P.support rmC.iStart
    let d₁ := S'.core0 r.castSucc
    let d₂ := S'.core0 r.succ
    let u := br.d0
    let w₁ := S'.core0 rPrev.castSucc
    let w₂ := S'.core0 rNext.succ
    -- The 6 faces of the patch
    let fu := S'.dss0 r
    let fv := P.outsideFace rmC.iStart
    let g₁u := S'.dss0 rPrev
    let g₁v := P.outsideFace rmP.iStart
    let g₂u := S'.dss0 rNext
    let g₂v := P.outsideFace rmN.iStart
    have hfu_val : fu.val = {d₁, d₂, u} :=
      (S'.dss0_val r).trans (finset3_rot1 u d₁ d₂)
    have hg1u_val : g₁u.val = {d₁, u, w₁} :=
      ((S'.dss0_val rPrev).trans (by rw [hP_end])).trans (finset3_rot2 u w₁ d₁)
    have hg2u_val : g₂u.val = {d₂, u, w₂} :=
      ((S'.dss0_val rNext).trans (by rw [hN_start])).trans (finset3_swap12 u d₂ w₂)
    have hfv_val : fv.val = {d₁, d₂, o} := by
      have hv := P.outside_vertices rmC.iStart
      rw [rmC.vStart_eq, hiN_eq, rmN.vStart_eq, hN_start] at hv
      exact hv
    have hg1v_val : g₁v.val = {d₁, o, w₁} := by
      have hv := P.outside_vertices rmP.iStart
      rw [rmP.vStart_eq, hiC_eq, rmC.vStart_eq, hSup1] at hv
      exact hv.trans (finset3_rot1 w₁ d₁ o)
    have hg2v_val : g₂v.val = {d₂, o, w₂} := by
      have hv := P.outside_vertices rmN.iStart
      have hNend := rmN.vEnd_eq
      rw [hAllC2 rNext] at hNend
      change P.vertex (finRotate P.size rmN.iStart) = S'.core0 rNext.succ at hNend
      rw [rmN.vStart_eq, hNend, ← hSup2] at hv
      exact (hv.trans (by rw [hN_start])).trans (finset3_swap23 d₂ w₂ o)
    have hSh : ∀ i : Fin (S'.a0 + 1), S'.core0 i ∈ ShellSites D := S'.core0_shell
    have hoB : o ∈ BoundarySites D := P.support_outer rmC.iStart
    have huD : u ∈ DeepSites D := br.d0_mem_deep
    have hNeShD : ∀ {s}, s ∈ ShellSites D → s ≠ u := fun hs h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) hs (h ▸ huD)
    have hNeShB : ∀ {s}, s ∈ ShellSites D → s ≠ o := fun hs h =>
      Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ hoB) hs
    have hNeDB : u ≠ o := fun h => Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ hoB) huD
    have hd12 : d₁ ≠ d₂ := S'.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have hw1d1 : w₁ ≠ d₁ := S'.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp [rPrev] at this; omega)
    have hw1d2 : w₁ ≠ d₂ := S'.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp [rPrev] at this)
    have hw2d1 : w₂ ≠ d₁ := S'.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp [rNext] at this; omega)
    have hw2d2 : w₂ ≠ d₂ := S'.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp [rNext] at this)
    have hw12 : w₁ ≠ w₂ := S'.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp [rPrev, rNext] at this; omega)
    obtain ⟨hCard6, hAreaLe⟩ := six_face_patch_area_le_four_rho_sq D
      hd12 (hNeShD (hSh _)).symm (hNeShD (hSh _)).symm (hNeShB (hSh _)).symm (hNeShB (hSh _)).symm
      hNeDB hw1d1 hw1d2 (hNeShD (hSh _)) (hNeShB (hSh _))
      hw2d1 hw2d2 (hNeShD (hSh _)) (hNeShB (hSh _)) hw12
      hfu_val hfv_val hg1u_val hg1v_val hg2u_val hg2v_val
    let S₆ : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
    have hSubInner : S₆ ⊆ innerFaces D := by
      intro f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
      have hSubO : f.val ∩ BoundarySites D ⊆ {o} := by
        intro x hx
        obtain ⟨hxf, hxB⟩ := Finset.mem_inter.mp hx
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_deep D) hxB huD).elim
        · rw [hfv_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact Finset.mem_singleton_self o
        · rw [hg1u_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_deep D) hxB huD).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
        · rw [hg1v_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact Finset.mem_singleton_self o
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
        · rw [hg2u_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_deep D) hxB huD).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
        · rw [hg2v_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
          · exact Finset.mem_singleton_self o
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hxB (hSh _)).elim
      exact (Finset.card_le_card hSubO).trans (by simp)
    have hDefLo : (6 * A0 - 4) * D.rho ^ 2 ≤ innerAreaDeficit D := by
      unfold innerAreaDeficit
      have h1 : (∑ f ∈ S₆, (A0 * D.rho ^ 2 - area f)) ≤
          ∑ f ∈ innerFaces D, (A0 * D.rho ^ 2 - area f) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubInner (fun f _ _ => face_deficit_nonneg D.normalizedCover f)
      rw [Finset.sum_sub_distrib, Finset.sum_const, hCard6, nsmul_eq_mul] at h1
      push_cast at h1
      linarith [h1, hAreaLe]
    have hContra : (92 / 25 : ℝ) * D.rho ^ 2 < (6 * A0 - 4) * D.rho ^ 2 := by
      have hA0 : (92 / 25 : ℝ) < 6 * A0 - 4 := by linarith [A0_bounds.1]
      exact mul_lt_mul_of_pos_right hA0 (sq_pos_of_pos (rho_pos D))
    linarith [hDefLo, hInnerCap, hContra]
  exact ⟨hSec0 S, hSec0 S.swapBoth⟩

/-! ## Section 2: Pure Computable `checkK302AuxGuards` & Eq. (8) Band Soundness -/

/-- Pure computable interval check certifying that a `D2Eq8Row` encloses the full
`k`-step boundary polar-arc band `[max 0 (2π - (B0 - k) 2α_max), k · 2α_max]`. -/
def checkD2Eq8BandCovers (B0 : Nat) (row : D2Eq8Row) : Bool :=
  let dLoIv := FixedIv.sub FixedIv.twoPi (FixedIv.scaleInt (2 * Int.ofNat (B0 - row.k)) alpha30Iv)
  let dHiIv := FixedIv.scaleInt (2 * Int.ofNat row.k) alpha30Iv
  (row.dLoRaw == 0 || decide (row.dLoRaw ≤ dLoIv.lo)) &&
  decide (dHiIv.hi ≤ row.dHiRaw)

/-- Soundness of `checkD2Eq8BandCovers`: whenever `checkD2Eq8BandCovers D.B row = true`,
every `row.k`-step boundary polar arc on `D` lies inside `[row.dLoRaw/S, row.dHiRaw/S]`. -/
theorem checkD2Eq8BandCovers_sound (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {row : D2Eq8Row} (hkLe : row.k ≤ D.B)
    (hChk : checkD2Eq8BandCovers D.B row = true) (kStart : Fin D.B) :
    (row.dLoRaw : ℝ) / (S : ℝ) ≤
      ∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart) ∧
    (∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart)) ≤
      (row.dHiRaw : ℝ) / (S : ℝ) := by
  unfold checkD2Eq8BandCovers at hChk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
  have hB4 := lemma_B4_ccw_order D hT.1
  have hGapPos : ∀ k : Fin D.B, 0 ≤ scaledPolarGap D k := fun k => (hB4.2.2.1 k).le
  have hGapLe : ∀ k : Fin D.B, scaledPolarGap D k ≤ 2 * alphaMax Q0 := fun k => by
    have hB3 := lemma_B3_scaled D hT.1 k
    have hb1 := scaledFootprintHalfAngle_mem D hT.1 k
    have hb2 := scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next k)
    linarith [hB3.2]
  have hSumUpper : (∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart)) ≤
      (row.k : ℝ) * (2 * alphaMax Q0) := by
    calc (∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart))
        ≤ ∑ _t : Fin row.k, (2 * alphaMax Q0) := Finset.sum_le_sum fun t _ => hGapLe _
      _ = (row.k : ℝ) * (2 * alphaMax Q0) := by simp
  have hSumLower : 2 * Real.pi - ((D.B - row.k : ℕ) : ℝ) * (2 * alphaMax Q0) ≤
      ∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart) := by
    have hRotSum : (∑ t : Fin D.B, scaledPolarGap D (ownerStep D t.val kStart)) = 2 * Real.pi := by
      have hBij : Function.Bijective (fun t : Fin D.B => ownerStep D t.val kStart) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => ?_, rfl⟩
        exact Fin.ext (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.ownerStep_inj_lt D kStart a.isLt b.isLt hab)
      rw [Fintype.sum_bijective _ hBij _ _ (fun _ => rfl)]
      exact hB4.2.2.2
    have hSplit : (∑ t : Fin D.B, scaledPolarGap D (ownerStep D t.val kStart)) =
        (∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart)) +
        (∑ t : Fin (D.B - row.k), scaledPolarGap D (ownerStep D (row.k + t.val) kStart)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => scaledPolarGap D (ownerStep D i kStart)) D.B,
          Fin.sum_univ_eq_sum_range (fun i => scaledPolarGap D (ownerStep D i kStart)) row.k,
          Fin.sum_univ_eq_sum_range (fun i => scaledPolarGap D (ownerStep D (row.k + i) kStart)) (D.B - row.k)]
      have hAdd : row.k + (D.B - row.k) = D.B := by omega
      conv_lhs => rw [← hAdd]
      exact Finset.sum_range_add (fun i => scaledPolarGap D (ownerStep D i kStart)) row.k (D.B - row.k)
    have hRemLe : (∑ t : Fin (D.B - row.k), scaledPolarGap D (ownerStep D (row.k + t.val) kStart)) ≤
        ((D.B - row.k : ℕ) : ℝ) * (2 * alphaMax Q0) := by
      calc _ ≤ ∑ _t : Fin (D.B - row.k), (2 * alphaMax Q0) := Finset.sum_le_sum fun t _ => hGapLe _
        _ = ((D.B - row.k : ℕ) : ℝ) * (2 * alphaMax Q0) := by simp
    linarith
  have hAlphaC : alpha30Iv.Contains (alphaMax Q0) := by
    rw [alphaMax_Q0_eq]; exact alpha30Iv_contains
  constructor
  · rcases hChk.1 with h0 | hLo
    · rw [h0]; simp only [Int.cast_zero, zero_div]
      exact Finset.sum_nonneg fun t _ => hGapPos _
    · have hSc := FixedIv.scaleInt_contains (2 * Int.ofNat (D.B - row.k)) hAlphaC
      have hSub := FixedIv.sub_contains FixedIv.twoPi_contains hSc
      have hLeR : (row.dLoRaw : ℝ) / (S : ℝ) ≤
          ((FixedIv.sub FixedIv.twoPi
            (FixedIv.scaleInt (2 * Int.ofNat (D.B - row.k)) alpha30Iv)).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hLo) S_pos_real.le
      have hCast : ((2 * Int.ofNat (D.B - row.k) : Int) : ℝ) * alphaMax Q0 =
          ((D.B - row.k : ℕ) : ℝ) * (2 * alphaMax Q0) := by
        rw [Int.ofNat_eq_natCast]; push_cast; ring
      linarith [hSub.1]
  · have hSc := FixedIv.scaleInt_contains (2 * Int.ofNat row.k) hAlphaC
    have hLeR : ((FixedIv.scaleInt (2 * Int.ofNat row.k) alpha30Iv).hi : ℝ) / (S : ℝ) ≤
        (row.dHiRaw : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hChk.2) S_pos_real.le
    have hCast : ((2 * Int.ofNat row.k : Int) : ℝ) * alphaMax Q0 =
        (row.k : ℝ) * (2 * alphaMax Q0) := by
      rw [Int.ofNat_eq_natCast]; push_cast; ring
    linarith [hSc.2]

/-- Pure computable auxiliary guard on a decoded `K302FullCert`:
1. `e1Flag = true → gamEntries = #[]`,
2. `!(fc200 ∧ !ac4 ∧ !ac6 ∧ B == 16)`,
3. when `gamEntries ≠ #[]`, every `eq8Row` encloses the `k`-step polar arc band.
Trivially `true` whenever `gamEntries = #[]` and `!(fc200 ∧ !ac4 ∧ !ac6 ∧ B == 16)`. -/
def checkK302AuxGuards (cert : K302FullCert) : Bool :=
  (cert.hd.e1f == 0 || cert.gamEntries.isEmpty) &&
  !(cert.hd.fc200 && !cert.hd.ac4 && !cert.hd.ac6 && cert.hd.B == 16) &&
  (cert.gamEntries.isEmpty ||
    cert.eq8Rows.all (checkD2Eq8BandCovers (cert.hd.B - cert.hd.e1f)))

/-- Combined `CompactStream.Payload`-level `k302` check (`checkK302OnlineFromPayload`
plus `checkK302AuxGuards`). -/
def checkK302PayloadFull (oracle : OnlineK2Oracle) (payload : Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data =>
    match decodeK302FullCert data with
    | none => false
    | some cert => checkK302FullFromArray oracle data && checkK302AuxGuards cert

/-! ## Section 3: Strong `checkK302FullWithMemo` Unpacking (`K302StrongBundle`) -/

/-- Exact specification of `buildGamMetaLoop302`: relates `gamMeta[gi]` and `bktGams[bi]`
directly back to `cert.gamEntries` and `cert.eq8Rows`. -/
structure GamMetaSpec302 (cert : K302FullCert) (gamMeta : Array GamMeta302)
    (bktGams : Array (List Nat)) : Prop where
  gamMeta_size : gamMeta.size = cert.gamEntries.size
  bktGams_size : bktGams.size = cert.activeBkts.size
  gamMeta_at : ∀ gi (hgi : gi < cert.gamEntries.size),
    let g := cert.gamEntries[gi]'hgi
    ∃ row ∈ cert.eq8Rows.toList,
      row.k = g.k ∧
      cert.eq8Rows.find? (fun r => r.k == g.k) = some row ∧
      gamMeta.getD gi default =
        { bi := g.bktIdx, uX := g.uX, uY := g.uY, side := g.side, k := g.k
          Ak := mkRat row.aNum cert.hd.eqDen.toNat
          B0k := mkRat row.b0Num cert.hd.eqDen.toNat
          ck := mkRat row.cNum cert.hd.eqDen.toNat
          wa := mkRat (Int.ofNat g.wa100) 100, wb := mkRat (Int.ofNat g.wb100) 100
          wc := mkRat (Int.ofNat g.wc100) 100, wd := mkRat (Int.ofNat g.wd100) 100
          gInt := g.gInt }
  bktGams_nodup : ∀ bi < cert.activeBkts.size, (bktGams.getD bi []).Nodup
  bktGams_mem_iff : ∀ bi < cert.activeBkts.size, ∀ gi : Nat,
    gi ∈ bktGams.getD bi [] ↔
      ∃ hgi : gi < cert.gamEntries.size, (cert.gamEntries[gi]'hgi).bktIdx = bi

theorem buildGamMetaLoop302_spec {cert : K302FullCert}
    {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)}
    (hBktLt : ∀ gi (hgi : gi < cert.gamEntries.size),
      (cert.gamEntries[gi]'hgi).bktIdx < cert.activeBkts.size)
    (hRun : buildGamMetaLoop302 cert 0
      (Array.emptyWithCapacity cert.gamEntries.size)
      (Array.replicate cert.activeBkts.size []) = some (gamMeta, bktGams)) :
    GamMetaSpec302 cert gamMeta bktGams := by
  have hLoop : ∀ (gi : Nat) (hgiLe : gi ≤ cert.gamEntries.size) (gm0 : Array GamMeta302) (bg0 : Array (List Nat)),
      gm0.size = gi →
      bg0.size = cert.activeBkts.size →
      (∀ j (hj : j < gi),
        let g := cert.gamEntries[j]'(Nat.lt_of_lt_of_le hj hgiLe)
        ∃ row ∈ cert.eq8Rows.toList,
          row.k = g.k ∧ cert.eq8Rows.find? (fun r => r.k == g.k) = some row ∧
          gm0.getD j default =
            { bi := g.bktIdx, uX := g.uX, uY := g.uY, side := g.side, k := g.k
              Ak := mkRat row.aNum cert.hd.eqDen.toNat
              B0k := mkRat row.b0Num cert.hd.eqDen.toNat
              ck := mkRat row.cNum cert.hd.eqDen.toNat
              wa := mkRat (Int.ofNat g.wa100) 100, wb := mkRat (Int.ofNat g.wb100) 100
              wc := mkRat (Int.ofNat g.wc100) 100, wd := mkRat (Int.ofNat g.wd100) 100
              gInt := g.gInt }) →
      (∀ bi < cert.activeBkts.size, (bg0.getD bi []).Nodup) →
      (∀ bi < cert.activeBkts.size, ∀ j : Nat,
        j ∈ bg0.getD bi [] ↔ ∃ hj : j < gi, (cert.gamEntries[j]'(Nat.lt_of_lt_of_le hj hgiLe)).bktIdx = bi) →
      buildGamMetaLoop302 cert gi gm0 bg0 = some (gamMeta, bktGams) →
      GamMetaSpec302 cert gamMeta bktGams := by
    intro gi
    induction hrem : cert.gamEntries.size - gi generalizing gi with
    | zero =>
      intro hle gm0 bg0 hszG hszB hAt hNd hMem hCall
      have hEq : gi = cert.gamEntries.size := by omega
      subst hEq
      unfold buildGamMetaLoop302 at hCall
      simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl⟩
      exact ⟨hszG, hszB, hAt, hNd, hMem⟩
    | succ rem ih =>
      intro hle gm0 bg0 hszG hszB hAt hNd hMem hCall
      have hlt : gi < cert.gamEntries.size := by omega
      unfold buildGamMetaLoop302 at hCall
      simp only [hlt, ↓reduceDIte] at hCall
      set g := cert.gamEntries[gi]'hlt
      cases hFind : cert.eq8Rows.find? (fun r => r.k == g.k) with
      | none => rw [hFind] at hCall; cases hCall
      | some row =>
        rw [hFind] at hCall
        have hRowMem : row ∈ cert.eq8Rows.toList ∧ row.k = g.k := by
          have hL : cert.eq8Rows.toList.find? (fun r => r.k == g.k) = some row := by
            simpa [Array.find?_toList] using hFind
          have hP := List.find?_some hL
          exact ⟨List.mem_of_find?_eq_some hL, beq_iff_eq.mp hP⟩
        let gm : GamMeta302 :=
          { bi := g.bktIdx, uX := g.uX, uY := g.uY, side := g.side, k := g.k
            Ak := mkRat row.aNum cert.hd.eqDen.toNat
            B0k := mkRat row.b0Num cert.hd.eqDen.toNat
            ck := mkRat row.cNum cert.hd.eqDen.toNat
            wa := mkRat (Int.ofNat g.wa100) 100, wb := mkRat (Int.ofNat g.wb100) 100
            wc := mkRat (Int.ofNat g.wc100) 100, wd := mkRat (Int.ofNat g.wd100) 100
            gInt := g.gInt }
        have hBiLt : g.bktIdx < bg0.size := by rw [hszB]; exact hBktLt gi hlt
        refine ih (gi + 1) (by omega) (by omega) (gm0.push gm) (bg0.set! g.bktIdx (gi :: bg0.getD g.bktIdx []))
          (by simp [hszG]) (by simp [hszB]) ?_ ?_ ?_ hCall
        · intro j hj
          by_cases hje : j = gi
          · subst hje
            refine ⟨row, hRowMem.1, hRowMem.2, hFind, ?_⟩
            have hAtJ : (gm0.push gm).getD j default = gm := by
              rw [← hszG]; exact array_getD_push_eq gm0 gm default
            exact hAtJ
          · have hjLt : j < gi := by omega
            obtain ⟨r0, hr0M, hr0K, hr0F, hr0Eq⟩ := hAt j hjLt
            refine ⟨r0, hr0M, hr0K, hr0F, ?_⟩
            rw [array_getD_push_lt gm0 gm default (by omega)]; exact hr0Eq
        · intro bi hbi
          have hbiSz : bi < (bg0.set! g.bktIdx (gi :: bg0.getD g.bktIdx [])).size := by simp [hszB, hbi]
          by_cases hbeq : bi = g.bktIdx
          · subst hbeq
            have hGet : (bg0.set! g.bktIdx (gi :: bg0.getD g.bktIdx [])).getD g.bktIdx [] =
                gi :: bg0.getD g.bktIdx [] := by
              rw [array_getD_eq_getElem _ hbiSz]
              simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
            rw [hGet]
            refine List.nodup_cons.mpr ⟨fun hIn => ?_, hNd g.bktIdx hbi⟩
            obtain ⟨hlt', _⟩ := (hMem g.bktIdx hbi gi).mp hIn
            omega
          · have hGet : (bg0.set! g.bktIdx (gi :: bg0.getD g.bktIdx [])).getD bi [] =
                bg0.getD bi [] := by
              rw [array_getD_eq_getElem _ hbiSz]
              simp only [Array.set!_eq_setIfInBounds]
              rw [Array.getElem_setIfInBounds_ne (by omega : bi < bg0.size) (Ne.symm hbeq)]
              exact (array_getD_eq_getElem bg0 (by omega) []).symm
            rw [hGet]
            exact hNd bi hbi
        · intro bi hbi j
          have hbiSz : bi < (bg0.set! g.bktIdx (gi :: bg0.getD g.bktIdx [])).size := by simp [hszB, hbi]
          by_cases hbeq : bi = g.bktIdx
          · subst hbeq
            have hGet : (bg0.set! g.bktIdx (gi :: bg0.getD g.bktIdx [])).getD g.bktIdx [] =
                gi :: bg0.getD g.bktIdx [] := by
              rw [array_getD_eq_getElem _ hbiSz]
              simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
            rw [hGet, List.mem_cons, hMem g.bktIdx hbi j]
            constructor
            · rintro (rfl | ⟨hj, hEq⟩)
              · exact ⟨by omega, rfl⟩
              · exact ⟨by omega, hEq⟩
            · rintro ⟨hj, hEq⟩
              by_cases hje : j = gi
              · exact Or.inl hje
              · exact Or.inr ⟨by omega, hEq⟩
          · have hGet : (bg0.set! g.bktIdx (gi :: bg0.getD g.bktIdx [])).getD bi [] =
                bg0.getD bi [] := by
              rw [array_getD_eq_getElem _ hbiSz]
              simp only [Array.set!_eq_setIfInBounds]
              rw [Array.getElem_setIfInBounds_ne (by omega : bi < bg0.size) (Ne.symm hbeq)]
              exact (array_getD_eq_getElem bg0 (by omega) []).symm
            rw [hGet, hMem bi hbi j]
            constructor
            · rintro ⟨hj, hEq⟩; exact ⟨by omega, hEq⟩
            · rintro ⟨hj, hEq⟩
              by_cases hje : j = gi
              · subst hje; exact (hbeq hEq.symm).elim
              · exact ⟨by omega, hEq⟩
  exact hLoop 0 (Nat.zero_le _) _ _ (by simp) (by simp)
    (fun _ hj => by cases hj)
    (fun bi hbi => by
      rw [array_getD_eq_getElem _ (by simp [hbi]), Array.getElem_replicate]
      exact List.nodup_nil)
    (fun bi hbi j => by
      rw [array_getD_eq_getElem _ (by simp [hbi]), Array.getElem_replicate]
      simp)
    hRun

/-- Strong per-`tid` certified check output retaining the exact `evalFaceSpec302`
and `evalBndSpecAndConstM302` oracle equations from `evalUsedFaces302_spec` &
`evalUsedBnds302_spec`. -/
structure StrongTidSpec302 (cert : K302FullCert) (builtAll : Array D2BuiltBkt)
    (st : D2BuilderState) (maps : RoleIdxMaps302) (gamMeta : Array GamMeta302)
    (bktGams : Array (List Nat)) (mFrac : Rat) (locIds : List Nat) (tc : TidChecked302) : Prop where
  d2Cert_den : tc.d2Cert.den = cert.hd.den
  d2Cert_gmm : tc.d2Cert.gMinMax = cert.hd.gmm
  d2Cert_ac4 : tc.d2Cert.allowC4 = cert.hd.ac4
  d2Cert_ac6 : tc.d2Cert.allowC6 = cert.hd.ac6
  d2Cert_e1 : tc.d2Cert.e1Flag = (cert.hd.e1f != 0)
  d2Cert_fb : tc.d2Cert.faceBounds = tc.faceBounds
  d2Cert_bo : tc.d2Cert.bndOrdBounds = tc.bndOrdBounds
  d2Cert_bc : tc.d2Cert.bndCutBounds = tc.bndCutBounds
  usedF_wf : K2MapFullWF tc.usedF
  usedB_wf : K2MapFullWF tc.usedB
  used_spec :
    (∀ lid ∈ locIds,
      let bb := builtAll.getD lid default
      tc.usedF.find? bb.fSddX = some () ∧ tc.usedF.find? bb.fSddY = some () ∧
      (∀ tr ∈ bb.sec0Trans.toList,
        (∀ fi ∈ tr.fs.toList, tc.usedF.find? fi = some ()) ∧
        (∀ bi ∈ tr.bs.toList, tc.usedB.find? bi = some ()) ∧
        (∀ co ∈ tr.cs.toList, tc.usedF.find? co.cutFaceIdx = some () ∧
          tc.usedB.find? co.cutBndIdx = some ())) ∧
      (∀ tr ∈ bb.sec1Trans.toList,
        (∀ fi ∈ tr.fs.toList, tc.usedF.find? fi = some ()) ∧
        (∀ bi ∈ tr.bs.toList, tc.usedB.find? bi = some ()) ∧
        (∀ co ∈ tr.cs.toList, tc.usedF.find? co.cutFaceIdx = some () ∧
          tc.usedB.find? co.cutBndIdx = some ())) ∧
      (∀ fx ∈ bb.fansX.toList,
        (∀ fi ∈ fx.fs.toList, tc.usedF.find? fi = some ()) ∧
        (∀ bi ∈ fx.bs.toList, tc.usedB.find? bi = some ()) ∧
        (∀ co ∈ fx.cs.toList, tc.usedF.find? co.cutFaceIdx = some () ∧
          tc.usedB.find? co.cutBndIdx = some ())) ∧
      (∀ fy ∈ bb.fansY.toList,
        (∀ fi ∈ fy.fs.toList, tc.usedF.find? fi = some ()) ∧
        (∀ bi ∈ fy.bs.toList, tc.usedB.find? bi = some ()) ∧
        (∀ co ∈ fy.cs.toList, tc.usedF.find? co.cutFaceIdx = some () ∧
          tc.usedB.find? co.cutBndIdx = some ())))
  fRemap_wf : K2MapFullWF tc.fRemap
  bOrdRemap_wf : K2MapFullWF tc.bOrdRemap
  bCutRemap_wf : K2MapFullWF tc.bCutRemap
  ilam_nonneg : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0
  face_oracle : ∃ faceSpec : Nat → FaceSpec,
    (∀ idx < tc.faceBounds.size, K2FaceCert (faceSpec idx) (tc.faceBounds.getD idx 0)) ∧
    (∀ fi, tc.usedF.find? fi = some () →
      ∃ idx < tc.faceBounds.size, tc.fRemap.find? fi = some idx ∧
        faceSpec idx = evalFaceSpec302 maps tc.rtb gamMeta cert.hd.den.toNat (st.fList.getD fi default))
  bnd_oracle : ∃ (ordSpec : Nat → BoundarySpec) (ordCM : Nat → Rat)
      (cutSpec : Nat → BoundarySpec) (cutCM : Nat → Rat),
    (∀ idx < tc.bndOrdBounds.size, BndRatBoundSound (ordSpec idx) (ordCM idx) (tc.bndOrdBounds.getD idx 0)) ∧
    (∀ idx < tc.bndCutBounds.size,
      (cutSpec idx).enforceLo = false ∧ 2 ≤ (cutSpec idx).cutMult ∧
      BndRatBoundSound (cutSpec idx) (cutCM idx) (tc.bndCutBounds.getD idx 0)) ∧
    (∀ bId, tc.usedB.find? bId = some () →
      let bsp := st.bList.getD bId default
      let ev := evalBndSpecAndConstM302 maps tc.rtb gamMeta cert.hd.uNum cert.hd.uDen
        cert.hd.den.toNat mFrac bsp
      if bsp.isCut then
        ∃ idx < tc.bndCutBounds.size, tc.bCutRemap.find? bId = some idx ∧
          cutSpec idx = ev.1 ∧ cutCM idx = ev.2
      else
        ∃ idx < tc.bndOrdBounds.size, tc.bOrdRemap.find? bId = some idx ∧
          ordSpec idx = ev.1 ∧ ordCM idx = ev.2)
  bkt_checked : ∀ lid ∈ locIds,
    let bb := builtAll.getD lid default
    bb.joins.isEmpty = false →
    checkD2BucketDP tc.d2Cert
      (mkCheckedBucketDP302 maps tc.rtb gamMeta bktGams cert.hd.den.toNat (mFrac * mFrac)
        tc.fRemap tc.bOrdRemap tc.bCutRemap bb) = true

/-- Strong specification of `checkK302ProcessTid` retaining `evalUsedFaces302_spec`
and `evalUsedBnds302_spec`. -/
theorem checkK302ProcessTid_strong_spec {oracle : OnlineK2Oracle} {cert : K302FullCert}
    {builtAll : Array D2BuiltBkt} {st : D2BuilderState} {maps : RoleIdxMaps302}
    {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)} {mFrac : Rat}
    {tolOrd tolCut : Int} {locIds : List Nat} {te : K302FullTE}
    {memo0 memo1 : K2Memo302} {resOpt : Option TidChecked302}
    (hNum : cert.hd.uNum = 218039432) (hDen : cert.hd.uDen = 1000000000)
    (hMemo : K2Memo302Sound cert.hd.uNum cert.hd.uDen memo0)
    (hRun : checkK302ProcessTid oracle cert builtAll st maps gamMeta bktGams mFrac
      tolOrd tolCut locIds te memo0 = some (resOpt, memo1)) :
    K2Memo302Sound cert.hd.uNum cert.hd.uDen memo1 ∧
    (locIds.isEmpty = false →
      ∃ tc, resOpt = some tc ∧
        StrongTidSpec302 cert builtAll st maps gamMeta bktGams mFrac locIds tc) := by
  unfold checkK302ProcessTid at hRun
  cases hEmp : locIds.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl⟩
    exact ⟨hMemo, fun h => by cases h⟩
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRun
    cases hp : applySparseDelta (cert.mothers.getD te.mid default).p te.dp with
    | none => rw [hp] at hRun; cases hRun
    | some pA =>
      rw [hp] at hRun
      cases hlx : applySparseDelta (cert.mothers.getD te.mid default).lx te.dlx with
      | none => rw [hlx] at hRun; cases hRun
      | some lxA =>
        rw [hlx] at hRun
        cases hle : applySparseDelta (cert.mothers.getD te.mid default).le te.dle with
        | none => rw [hle] at hRun; cases hRun
        | some leA =>
          rw [hle] at hRun
          cases hf1 : applySparseDelta (cert.mothers.getD te.mid default).f1 te.df1 with
          | none => rw [hf1] at hRun; cases hRun
          | some f1A =>
            rw [hf1] at hRun
            cases hf2 : applySparseDelta (cert.mothers.getD te.mid default).f2 te.df2 with
            | none => rw [hf2] at hRun; cases hRun
            | some f2A =>
              rw [hf2] at hRun
              cases hilx : applySparseDelta (cert.mothers.getD te.mid default).ilx te.dilx with
              | none => rw [hilx] at hRun; cases hRun
              | some ilxA =>
                rw [hilx] at hRun
                cases hile : applySparseDelta (cert.mothers.getD te.mid default).ile te.dile with
                | none => rw [hile] at hRun; cases hRun
                | some ileA =>
                  rw [hile] at hRun
                  cases hilam : applySparseDelta (cert.mothers.getD te.mid default).ilam te.dilam with
                  | none => rw [hilam] at hRun; cases hRun
                  | some ilamA =>
                    rw [hilam] at hRun
                    dsimp only [bind, Option.bind] at hRun
                    cases hall : allArray ilamA (0 ≤ ·) with
                    | false => rw [hall] at hRun; simp at hRun
                    | true =>
                      rw [hall] at hRun
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
                      set rtb : ResolvedTid302 :=
                        ⟨(cert.mothers.getD te.mid default).L + te.dL, pA, lxA, leA, f1A, f2A, ilxA, ileA, ilamA⟩
                      have hUsed := collectUsedTid302_spec builtAll locIds
                      generalize hrU : collectUsedTid302 builtAll locIds = rU at hUsed hRun
                      rcases rU with ⟨usedF, usedB⟩
                      dsimp only at hUsed hRun
                      cases hEF : evalUsedFaces302 oracle st maps rtb gamMeta cert.hd.den.toNat tolOrd usedF memo0 with
                      | none => rw [hEF] at hRun; cases hRun
                      | some prF =>
                        rcases prF with ⟨fRemap, faceBounds, m1⟩
                        rw [hEF] at hRun; dsimp only at hRun
                        cases hEB : evalUsedBnds302 oracle st maps rtb gamMeta cert.hd.uNum cert.hd.uDen
                            cert.hd.den.toNat mFrac tolOrd tolCut usedB m1 with
                        | none => rw [hEB] at hRun; cases hRun
                        | some prB =>
                          rcases prB with ⟨bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, m2⟩
                          rw [hEB] at hRun; dsimp only at hRun
                          set d2Cert := mkTidD2Cert302 cert (cert.mothers.getD te.mid default)
                            faceBounds bndOrdBounds bndCutBounds
                          cases hOkB : locIds.all (fun lid =>
                              let bb := builtAll.getD lid default
                              if bb.joins.isEmpty then true
                              else
                                let bktDP := mkCheckedBucketDP302 maps rtb gamMeta bktGams
                                  cert.hd.den.toNat (mFrac * mFrac) fRemap bOrdRemap bCutRemap bb
                                checkD2BucketDPArr d2Cert bktDP) with
                          | false => rw [hOkB] at hRun; simp at hRun
                          | true =>
                            rw [hOkB] at hRun
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Option.some.injEq, Prod.mk.injEq] at hRun
                            rcases hRun with ⟨rfl, rfl⟩
                            have hFS := evalUsedFaces302_spec hUsed.1 hMemo hEF
                            have hBS := evalUsedBnds302_spec hNum hDen hUsed.2.1 hFS.1 hEB
                            refine ⟨hBS.1, fun _ => ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                              hUsed.1, hUsed.2.1, hUsed.2.2, hFS.2.1, hBS.2.1, hBS.2.2.1, ?_,
                              hFS.2.2, hBS.2.2.2, ?_⟩⟩⟩
                            · intro i hi
                              have ha := (allArray_iff ilamA (0 ≤ ·)).mp hall i hi
                              simpa [rtb, array_getD_eq_getElem _ hi] using ha
                            · intro lid hlid
                              dsimp only
                              intro hne
                              have h1 := List.all_eq_true.mp hOkB lid hlid
                              dsimp only at h1
                              rw [hne] at h1
                              simp only [Bool.false_eq_true, ↓reduceIte, checkD2BucketDPArr_eq] at h1
                              exact h1

/-- Strong specification of `checkK302TidLoop`. -/
theorem checkK302TidLoop_strong_spec {oracle : OnlineK2Oracle} {cert : K302FullCert}
    {builtAll : Array D2BuiltBkt} {st : D2BuilderState} {maps : RoleIdxMaps302}
    {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)}
    {bktRangeByTid : Array (List Nat)} {mFrac : Rat} {tolOrd tolCut : Int}
    {memo0 memoFin : K2Memo302} {tidArr : Array (Option TidChecked302)}
    (hNum : cert.hd.uNum = 218039432) (hDen : cert.hd.uDen = 1000000000)
    (hMemo : K2Memo302Sound cert.hd.uNum cert.hd.uDen memo0)
    (hRun : checkK302TidLoop oracle cert builtAll st maps gamMeta bktGams bktRangeByTid
      mFrac tolOrd tolCut 0 (Array.emptyWithCapacity cert.tEnts.size) memo0 =
      some (tidArr, memoFin)) :
    K2Memo302Sound cert.hd.uNum cert.hd.uDen memoFin ∧
    tidArr.size = cert.tEnts.size ∧
    (∀ tid < cert.tEnts.size,
      (bktRangeByTid.getD tid []).isEmpty = false →
      ∃ tc, tidArr.getD tid none = some tc ∧
        StrongTidSpec302 cert builtAll st maps gamMeta bktGams mFrac
          (bktRangeByTid.getD tid []) tc) := by
  have hLoop : ∀ (tid : Nat) (acc : Array (Option TidChecked302)) (m : K2Memo302),
      tid ≤ cert.tEnts.size → acc.size = tid →
      K2Memo302Sound cert.hd.uNum cert.hd.uDen m →
      (∀ t < tid, (bktRangeByTid.getD t []).isEmpty = false →
        ∃ tc, acc.getD t none = some tc ∧
          StrongTidSpec302 cert builtAll st maps gamMeta bktGams mFrac
            (bktRangeByTid.getD t []) tc) →
      checkK302TidLoop oracle cert builtAll st maps gamMeta bktGams bktRangeByTid
        mFrac tolOrd tolCut tid acc m = some (tidArr, memoFin) →
      K2Memo302Sound cert.hd.uNum cert.hd.uDen memoFin ∧
      tidArr.size = cert.tEnts.size ∧
      (∀ t < cert.tEnts.size, (bktRangeByTid.getD t []).isEmpty = false →
        ∃ tc, tidArr.getD t none = some tc ∧
          StrongTidSpec302 cert builtAll st maps gamMeta bktGams mFrac
            (bktRangeByTid.getD t []) tc) := by
    intro tid
    induction hrem : cert.tEnts.size - tid generalizing tid with
    | zero =>
      intro acc m hle hsz hM hInv hCall
      have hEq : tid = cert.tEnts.size := by omega
      subst hEq
      unfold checkK302TidLoop at hCall
      simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl⟩
      exact ⟨hM, hsz, hInv⟩
    | succ rem ih =>
      intro acc m hle hsz hM hInv hCall
      have hlt : tid < cert.tEnts.size := by omega
      unfold checkK302TidLoop at hCall
      simp only [hlt, ↓reduceDIte, bind, Option.bind] at hCall
      cases hP : checkK302ProcessTid oracle cert builtAll st maps gamMeta bktGams mFrac
          tolOrd tolCut (bktRangeByTid.getD tid []) cert.tEnts[tid] m with
      | none => rw [hP] at hCall; cases hCall
      | some pr =>
        rcases pr with ⟨resOpt, m'⟩
        rw [hP] at hCall
        have hPS := checkK302ProcessTid_strong_spec hNum hDen hM hP
        refine ih (tid + 1) (by omega) (acc.push resOpt) m' (by omega) (by simp [hsz]) hPS.1 ?_ hCall
        intro t ht hne
        by_cases hte : t = tid
        · subst hte
          obtain ⟨tc, hrEq, htcSp⟩ := hPS.2 hne
          refine ⟨tc, ?_, htcSp⟩
          rw [← hsz, array_getD_push_eq acc resOpt none, hrEq]
        · have htLt : t < tid := by omega
          obtain ⟨tc, hget, htcSp⟩ := hInv t htLt hne
          refine ⟨tc, ?_, htcSp⟩
          rw [array_getD_push_lt acc resOpt none (by omega)]; exact hget
  exact hLoop 0 _ memo0 (Nat.zero_le _) (by simp) hMemo (fun _ h => by cases h) hRun

/-- Complete strong bundle materialized directly from `checkK302OnlineFromPayload = true`,
retaining the `fc200` guard, `GamMetaSpec302`, `buildAllBucketsByBi302_spec`, and
`StrongTidSpec302` (exact `evalFaceSpec302` & `evalBndSpecAndConstM302` equations). -/
structure K302StrongBundle (cert : K302FullCert) where
  enumBkts : Array D2Bucket
  enum_eq : enumerateD2Buckets cert.aPairs cert.hd.nTarget cert.hd.B
    cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 cert.hd.e1f cert.hd.zm =
    some enumBkts
  hd_d : cert.hd.d = 2
  hd_sum : cert.hd.B + cert.hd.K + 2 = cert.hd.nTarget
  hd_zm : cert.hd.zm = 1
  hd_uNum : cert.hd.uNum = 218039432
  hd_uDen : cert.hd.uDen = 1000000000
  hd_den_pos : 0 < cert.hd.den
  hd_eqDen_pos : 0 < cert.hd.eqDen
  hd_gmc_bounds : 1 ≤ cert.hd.gmc ∧ cert.hd.gmc ≤ 4
  hd_gmt_bounds : 1 ≤ cert.hd.gmt ∧ cert.hd.gmt ≤ 4
  hd_gmm_cases : cert.hd.gmm = 0 ∨ cert.hd.gmm = 3
  hd_flags_valid : validD2Flags cert.hd.flags = true
  hd_e1_le : cert.hd.e1f ≤ 1
  hd_fc200_guard : cert.hd.fc200 = true →
    cert.hd.e1f = 0 ∧
    ((cert.hd.ac4 = false ∧ cert.hd.ac6 = false) ∨
      (2 * cert.hd.K ≤ cert.hd.B + 2 ∧ cert.hd.gmc ≤ 2 ∧ cert.hd.gmt ≤ 2))
  eq8_valid : allArray cert.eq8Rows (checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen) = true
  gam_valid : allArray cert.gamEntries (checkD2GamEntryArr cert.activeBkts cert.eq8Rows) = true
  cov_disj : ∀ b ∈ enumBkts.toList, b ∈ cert.activeBkts.toList ∨ b ∈ cert.exclBkts
  gamMeta : Array GamMeta302
  bktGams : Array (List Nat)
  gamMeta_spec : GamMetaSpec302 cert gamMeta bktGams
  builtAll : Array D2BuiltBkt
  stFin : D2BuilderState
  maps : RoleIdxMaps302
  bktRangeByTid : Array (List Nat)
  tidArr : Array (Option TidChecked302)
  stFin_wf : D2BuilderStateWF stFin
  builtAll_size : builtAll.size = cert.activeBkts.size
  buildAll_eq : ∃ bktRangeByTidRev,
    buildAllBucketsByBi302 cert gamMeta bktGams 0
      (Array.emptyWithCapacity cert.activeBkts.size)
      { ieMap := K2Map.empty 512, ieList := #[]
        fMap := K2Map.empty 4096, fList := #[]
        bMap := K2Map.empty 2048, bList := #[]
        secTag := hasSecTag cert.hd.flags, xySplitReq := hasXySplit cert.hd.flags
        tieC6Ie := hasTieC6Ie cert.hd.flags, keepO3Gb := hasKeepO3Gb cert.hd.flags
        hasH3 := 3 ≤ cert.hd.gmm, e1Flag := cert.hd.e1f != 0,
        forbidC200 := cert.hd.fc200,
        mFrac := mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat }
      (Array.replicate cert.tEnts.size []) = some (builtAll, stFin, bktRangeByTidRev)
  bkt_spec : ∀ bi < cert.activeBkts.size,
    let bb := builtAll.getD bi default
    let tid := cert.bktTid.getD bi 0
    bb.bi = bi ∧
    bb.bkt = cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩ ∧
    BuiltBktWF cert.hd.ac4 cert.hd.ac6 stFin bb ∧
    (∃ stPre, D2BuilderStateWF stPre ∧
      stPre.secTag = hasSecTag cert.hd.flags ∧
      stPre.xySplitReq = hasXySplit cert.hd.flags ∧
      stPre.tieC6Ie = hasTieC6Ie cert.hd.flags ∧
      stPre.keepO3Gb = hasKeepO3Gb cert.hd.flags ∧
      stPre.hasH3 = decide (3 ≤ cert.hd.gmm) ∧
      stPre.e1Flag = (cert.hd.e1f != 0) ∧
      stPre.forbidC200 = cert.hd.fc200 ∧
      stPre.mFrac = mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat ∧
      D2BuilderStateExt stPre stFin ∧
      (buildOneBucket302 stPre cert gamMeta (bktGams.getD bi []) bi
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).1 = bb) ∧
    (∃ tc, tid < cert.tEnts.size ∧
      bi ∈ bktRangeByTid.getD tid [] ∧
      tidArr.getD tid none = some tc ∧
      StrongTidSpec302 cert builtAll stFin maps gamMeta bktGams
        (mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat)
        (bktRangeByTid.getD tid []) tc)

private theorem k2Map_foldl_bucketKey_sound_w (bkts : List D2Bucket) (m0 : K2Map (Array Int) Unit)
    (hwf : K2MapFullWF m0) (h0 : ∀ b, m0.find? (bucketKey302 b) = some () → b ∈ ([] : List D2Bucket)) :
    let m1 := bkts.foldl (fun m b => m.insert (bucketKey302 b) ()) m0
    K2MapFullWF m1 ∧ ∀ b, m1.find? (bucketKey302 b) = some () → b ∈ bkts := by
  have hGen : ∀ (xs : List D2Bucket) (m : K2Map (Array Int) Unit) (S0 : List D2Bucket),
      K2MapFullWF m → (∀ b, m.find? (bucketKey302 b) = some () → b ∈ S0) →
      let m' := xs.foldl (fun m b => m.insert (bucketKey302 b) ()) m
      K2MapFullWF m' ∧ ∀ b, m'.find? (bucketKey302 b) = some () → b ∈ S0 ∨ b ∈ xs := by
    intro xs
    induction xs with
    | nil => intro m S0 hm hS; exact ⟨hm, fun b hb => Or.inl (hS b hb)⟩
    | cons x rest ih =>
      intro m S0 hm hS
      dsimp only [List.foldl_cons]
      have hIns := k2Map_insert_fullWF hm (bucketKey302 x) ()
      have hRec := ih (m.insert (bucketKey302 x) ()) (x :: S0) hIns.1 (fun b hb => by
        by_cases hk : bucketKey302 b = bucketKey302 x
        · exact List.mem_cons.mpr (Or.inl (bucketKey302_injective hk))
        · rw [hIns.2.2 _ hk] at hb
          exact List.mem_cons_of_mem x (hS b hb))
      refine ⟨hRec.1, fun b hb => ?_⟩
      rcases hRec.2 b hb with hIn | hRest
      · rcases List.mem_cons.mp hIn with rfl | hOld
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hOld
      · exact Or.inr (List.mem_cons_of_mem x hRest)
  have hRes := hGen bkts m0 [] hwf h0
  exact ⟨hRes.1, fun b hb => (hRes.2 b hb).elim (fun h => by cases h) id⟩

/-- **Strong Soundness Unpacking of `checkK302OnlineFromPayload`**:
materializes `K302StrongBundle cert` directly from `checkK302OnlineFromPayload oracle payload = true`. -/
theorem checkK302OnlineFromPayload_strong {oracle : OnlineK2Oracle} {payload : Payload}
    (hRun : checkK302OnlineFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert) :
    Nonempty (K302StrongBundle cert) := by
  unfold checkK302OnlineFromPayload at hRun
  rw [hDec] at hRun
  dsimp only at hRun
  unfold checkK302FullFromArray at hRun
  cases hFull : checkK302FullWithMemo oracle data (K2Memo302.empty 8192 4096) with
  | none => rw [hFull] at hRun; cases hRun
  | some res =>
    rcases res with ⟨nE, nA, n8, nG, nT, mFin⟩
    unfold checkK302FullWithMemo at hFull
    simp only [hCert, bind, Option.bind] at hFull
    cases hg1 : (cert.hd.tag != 302 || cert.hd.d != 2 ||
        cert.hd.B + cert.hd.K + cert.hd.d != cert.hd.nTarget || cert.hd.zm != 1) with
    | true => rw [hg1] at hFull; simp at hFull
    | false =>
      rw [hg1] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
      cases hg2 : (cert.hd.uNum != 218039432 || cert.hd.uDen != 1000000000 ||
          cert.hd.den ≤ 0 || cert.hd.eqDen ≤ 0) with
      | true => rw [hg2] at hFull; simp at hFull
      | false =>
        rw [hg2] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
        cases hg3 : (cert.hd.gmc == 0 || cert.hd.gmc > 4 || cert.hd.gmt == 0 || cert.hd.gmt > 4) with
        | true => rw [hg3] at hFull; simp at hFull
        | false =>
          rw [hg3] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
          cases hg4 : (cert.hd.gmm != 0 && cert.hd.gmm != 3) with
          | true => rw [hg4] at hFull; simp at hFull
          | false =>
            rw [hg4] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
            cases hg5 : (!validD2Flags cert.hd.flags) with
            | true => rw [hg5] at hFull; simp at hFull
            | false =>
              rw [hg5] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
              cases hg6 : (cert.hd.fc200 && (cert.hd.e1f != 0 ||
                  !((!cert.hd.ac4 && !cert.hd.ac6) ||
                    (2 * cert.hd.K ≤ cert.hd.B + 2 && cert.hd.gmc ≤ 2 && cert.hd.gmt ≤ 2)))) with
              | true => rw [hg6] at hFull; simp at hFull
              | false =>
                rw [hg6] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                cases hg7 : (cert.bktTid.size != cert.activeBkts.size ||
                    cert.tEnts.isEmpty || cert.mothers.isEmpty) with
                | true => rw [hg7] at hFull; simp at hFull
                | false =>
                  rw [hg7] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                  cases hEnumArr : enumerateD2BucketsArr cert.aPairs cert.hd.nTarget cert.hd.B
                      cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 cert.hd.e1f cert.hd.zm with
                  | none => rw [hEnumArr] at hFull; cases hFull
                  | some enumB =>
                    rw [hEnumArr] at hFull; dsimp only at hFull
                    cases hgUniq : (!allUniqueBuckets cert.activeBkts.toList || !allUniqueBuckets cert.exclBkts) with
                    | true => rw [hgUniq] at hFull; simp at hFull
                    | false =>
                      rw [hgUniq] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                      cases hgLen : (cert.activeBkts.toList.length + cert.exclBkts.length != enumB.size) with
                      | true => rw [hgLen] at hFull; simp at hFull
                      | false =>
                        rw [hgLen] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                        set actSet := cert.activeBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
                          (K2Map.empty (max 64 (cert.activeBkts.size * 2)))
                        set excSet := cert.exclBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
                          (K2Map.empty (max 64 (cert.exclBkts.length * 2)))
                        cases hgBij : (!allArray enumB (fun b =>
                            (actSet.find? (bucketKey302 b)).isSome != (excSet.find? (bucketKey302 b)).isSome)) with
                        | true => rw [hgBij] at hFull; simp at hFull
                        | false =>
                          rw [hgBij] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                          cases hgEq8 : (!allArray cert.eq8Rows (checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen)) with
                          | true => rw [hgEq8] at hFull; simp at hFull
                          | false =>
                            rw [hgEq8] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                            cases hgGam : (!allArray cert.gamEntries (checkD2GamEntryArr cert.activeBkts cert.eq8Rows)) with
                            | true => rw [hgGam] at hFull; simp at hFull
                            | false =>
                              rw [hgGam] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                              cases hgBTid : (!allArray cert.bktTid (fun tid => tid < cert.tEnts.size)) with
                              | true => rw [hgBTid] at hFull; simp at hFull
                              | false =>
                                rw [hgBTid] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                                cases hgTE : (!allArray cert.tEnts (fun te => te.mid < cert.mothers.size)) with
                                | true => rw [hgTE] at hFull; simp at hFull
                                | false =>
                                  rw [hgTE] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                                  cases hGM : buildGamMetaLoop302 cert 0
                                      (Array.emptyWithCapacity cert.gamEntries.size)
                                      (Array.replicate cert.activeBkts.size []) with
                                  | none => rw [hGM] at hFull; cases hFull
                                  | some prGM =>
                                    rcases prGM with ⟨gamMeta, bktGams⟩
                                    rw [hGM] at hFull; dsimp only at hFull
                                    set mFrac : Rat := mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat
                                    set initSt : D2BuilderState := {
                                      ieMap := K2Map.empty 512, ieList := #[]
                                      fMap := K2Map.empty 4096, fList := #[]
                                      bMap := K2Map.empty 2048, bList := #[]
                                      secTag := hasSecTag cert.hd.flags, xySplitReq := hasXySplit cert.hd.flags
                                      tieC6Ie := hasTieC6Ie cert.hd.flags, keepO3Gb := hasKeepO3Gb cert.hd.flags
                                      hasH3 := 3 ≤ cert.hd.gmm, e1Flag := cert.hd.e1f != 0,
                                      forbidC200 := cert.hd.fc200, mFrac }
                                    cases hAllB : buildAllBucketsByBi302 cert gamMeta bktGams 0
                                        (Array.emptyWithCapacity cert.activeBkts.size) initSt
                                        (Array.replicate cert.tEnts.size []) with
                                    | none => rw [hAllB] at hFull; cases hFull
                                    | some prAB =>
                                      rcases prAB with ⟨builtAll, stFin, bktRangeByTidRev⟩
                                      rw [hAllB] at hFull; dsimp only at hFull
                                      set bktRangeByTid := bktRangeByTidRev.map List.reverse
                                      cases hMaps : buildRoleIdxMaps302 cert builtAll stFin with
                                      | none => rw [hMaps] at hFull; cases hFull
                                      | some maps =>
                                        rw [hMaps] at hFull; dsimp only at hFull
                                        cases hLoop : checkK302TidLoop oracle cert builtAll stFin maps
                                            gamMeta bktGams bktRangeByTid mFrac (S / 50000) (S / 1000) 0
                                            (Array.emptyWithCapacity cert.tEnts.size) (K2Memo302.empty 8192 4096) with
                                        | none => rw [hLoop] at hFull; cases hFull
                                        | some prL =>
                                          rcases prL with ⟨tidArr, mFin'⟩
                                          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                                            bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                                            decide_eq_false_iff_not, Bool.not_eq_false',
                                            not_le, not_lt] at hg1 hg2 hg3 hg4 hg5 hg7 hgBij hgEq8 hgGam hgBTid hgTE
                                          have hd2 : cert.hd.d = 2 := hg1.1.1.2
                                          have hSumN : cert.hd.B + cert.hd.K + 2 = cert.hd.nTarget := by
                                            rw [← hd2]; exact hg1.1.2
                                          have hZm : cert.hd.zm = 1 := hg1.2
                                          have hUNum : cert.hd.uNum = 218039432 := hg2.1.1.1
                                          have hUDen : cert.hd.uDen = 1000000000 := hg2.1.1.2
                                          have hEnum : enumerateD2Buckets cert.aPairs cert.hd.nTarget cert.hd.B
                                              cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6
                                              cert.hd.e1f cert.hd.zm = some enumB := by
                                            rw [← enumerateD2BucketsArr_eq]; exact hEnumArr
                                          have hE1Le : cert.hd.e1f ≤ 1 := by
                                            unfold enumerateD2Buckets at hEnum
                                            by_contra hgt
                                            have h1 : (cert.hd.zm != 1 || cert.hd.e1f > 1 ||
                                                cert.hd.B < cert.hd.e1f || cert.hd.nTarget < cert.hd.B + 2) = true := by
                                              simp [show cert.hd.e1f > 1 by omega]
                                            rw [h1] at hEnum; simp at hEnum
                                          have hFC200 : cert.hd.fc200 = true →
                                              cert.hd.e1f = 0 ∧
                                              ((cert.hd.ac4 = false ∧ cert.hd.ac6 = false) ∨
                                                (2 * cert.hd.K ≤ cert.hd.B + 2 ∧ cert.hd.gmc ≤ 2 ∧ cert.hd.gmt ≤ 2)) := by
                                            intro hfc
                                            rw [hfc, Bool.true_and] at hg6
                                            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq,
                                              Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true,
                                              Bool.not_eq_true', decide_eq_true_eq] at hg6
                                            refine ⟨hg6.1, ?_⟩
                                            rcases hg6.2 with ⟨h4, h6⟩ | ⟨⟨h2K, hmc⟩, hmt⟩
                                            · exact Or.inl ⟨h4, h6⟩
                                            · exact Or.inr ⟨h2K, hmc, hmt⟩
                                          have hGamBktLt : ∀ gi (hgi : gi < cert.gamEntries.size),
                                              (cert.gamEntries[gi]'hgi).bktIdx < cert.activeBkts.size := by
                                            intro gi hgi
                                            have h1 := (allArray_iff cert.gamEntries _).mp hgGam gi hgi
                                            unfold checkD2GamEntryArr at h1
                                            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                                            exact h1.1.1.1.1.1.1.1
                                          have hGMSpec := buildGamMetaLoop302_spec hGamBktLt hGM
                                          have hEmptyNone : ∀ {α β : Type} [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.LawfulK2Key α] (cap : Nat) (k : α) (v : β),
                                              (K2Map.empty cap : K2Map α β).find? k = some v → False := by
                                            intro α β _ _ cap k v hf
                                            rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF cap) k v).mp hf with ⟨i, hi, hg⟩
                                            have : (K2Map.empty cap : K2Map α β).buckets[i]'hi = none := by simp [K2Map.empty]
                                            rw [this] at hg; cases hg
                                          have hInitWF : D2BuilderStateWF initSt :=
                                            ⟨k2Map_empty_fullWF 512,
                                             (fun k v h => (hEmptyNone 512 k v h).elim),
                                             k2Map_empty_fullWF 4096,
                                             (fun k v h => (hEmptyNone 4096 k v h).elim),
                                             k2Map_empty_fullWF 2048,
                                             (fun k v h => (hEmptyNone 2048 k v h).elim)⟩
                                          have hBTidLt : ∀ i < cert.bktTid.size, cert.bktTid.getD i 0 < cert.tEnts.size := by
                                            intro i hi
                                            have ha := (allArray_iff cert.bktTid (fun tid => tid < cert.tEnts.size)).mp hgBTid i hi
                                            simpa [array_getD_eq_getElem _ hi] using ha
                                          have hAB := buildAllBucketsByBi302_spec hInitWF hg7.1.1 hBTidLt hAllB
                                          have hMemo0' : K2Memo302Sound cert.hd.uNum cert.hd.uDen (K2Memo302.empty 8192 4096) := by
                                            rw [hUNum, hUDen]; exact k2Memo302_empty_sound 218039432 1000000000 8192 4096
                                          have hTL := checkK302TidLoop_strong_spec hUNum hUDen hMemo0' hLoop
                                          have hActSet : K2MapFullWF actSet ∧
                                              ∀ b, actSet.find? (bucketKey302 b) = some () → b ∈ cert.activeBkts.toList := by
                                            have h := k2Map_foldl_bucketKey_sound_w cert.activeBkts.toList
                                              (K2Map.empty (max 64 (cert.activeBkts.size * 2)))
                                              (k2Map_empty_fullWF _)
                                              (fun b hb => (hEmptyNone _ _ _ hb).elim)
                                            simpa [actSet, Array.foldl_toList] using h
                                          have hExcSet : K2MapFullWF excSet ∧
                                              ∀ b, excSet.find? (bucketKey302 b) = some () → b ∈ cert.exclBkts :=
                                            k2Map_foldl_bucketKey_sound_w cert.exclBkts
                                              (K2Map.empty (max 64 (cert.exclBkts.length * 2)))
                                              (k2Map_empty_fullWF _)
                                              (fun b hb => (hEmptyNone _ _ _ hb).elim)
                                          have hCovDisj : ∀ b ∈ enumB.toList,
                                              b ∈ cert.activeBkts.toList ∨ b ∈ cert.exclBkts := by
                                            intro b hb
                                            have h1 : (enumB.toList.all fun b =>
                                                (actSet.find? (bucketKey302 b)).isSome !=
                                                  (excSet.find? (bucketKey302 b)).isSome) = true := by
                                              rw [← allArray_eq_toList_all]; exact hgBij
                                            have h2 := List.all_eq_true.mp h1 b hb
                                            cases ha : actSet.find? (bucketKey302 b) with
                                            | some u => cases u; exact Or.inl (hActSet.2 b ha)
                                            | none =>
                                              cases he : excSet.find? (bucketKey302 b) with
                                              | some u => cases u; exact Or.inr (hExcSet.2 b he)
                                              | none => rw [ha, he] at h2; simp at h2
                                          refine ⟨{
                                            enumBkts := enumB, enum_eq := hEnum
                                            hd_d := hd2, hd_sum := hSumN, hd_zm := hZm
                                            hd_uNum := hUNum, hd_uDen := hUDen
                                            hd_den_pos := hg2.1.2, hd_eqDen_pos := hg2.2
                                            hd_gmc_bounds := ⟨by omega, by omega⟩
                                            hd_gmt_bounds := ⟨by omega, by omega⟩
                                            hd_gmm_cases := hg4
                                            hd_flags_valid := hg5, hd_e1_le := hE1Le
                                            hd_fc200_guard := hFC200
                                            eq8_valid := hgEq8, gam_valid := hgGam
                                            cov_disj := hCovDisj
                                            gamMeta := gamMeta, bktGams := bktGams
                                            gamMeta_spec := hGMSpec
                                            builtAll := builtAll, stFin := stFin, maps := maps
                                            bktRangeByTid := bktRangeByTid, tidArr := tidArr
                                            stFin_wf := hAB.2.2.1, builtAll_size := hAB.1
                                            buildAll_eq := ⟨bktRangeByTidRev, hAllB⟩
                                            bkt_spec := fun bi hbi => by
                                              have hSpec := hAB.2.2.2.2.1 bi hbi
                                              obtain ⟨stPre, hPW, hPE1, hPE2, hPB⟩ := hSpec.2.2.2.2
                                              set tid := cert.bktTid.getD bi 0
                                              have htidLt : tid < cert.tEnts.size := hBTidLt bi (by omega)
                                              have hmemRev : bi ∈ bktRangeByTidRev.getD tid [] := hSpec.2.2.2.1
                                              have hmem : bi ∈ bktRangeByTid.getD tid [] := by
                                                have hsz : tid < bktRangeByTidRev.size := by rw [hAB.2.1]; exact htidLt
                                                have hsz2 : tid < bktRangeByTid.size := by simp [bktRangeByTid, hsz]
                                                rw [array_getD_eq_getElem _ hsz2]
                                                simp only [bktRangeByTid, Array.getElem_map, List.mem_reverse]
                                                rwa [array_getD_eq_getElem _ hsz] at hmemRev
                                              have hne : (bktRangeByTid.getD tid []).isEmpty = false := by
                                                cases heq : bktRangeByTid.getD tid [] with
                                                | nil => rw [heq] at hmem; cases hmem
                                                | cons _ _ => rfl
                                              obtain ⟨tc, htcEq, htcSp⟩ := hTL.2.2 tid htidLt hne
                                              exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1,
                                                ⟨stPre, hPW, hPE1.secTag_eq, hPE1.xySplitReq_eq,
                                                 hPE1.tieC6Ie_eq, hPE1.keepO3Gb_eq, hPE1.hasH3_eq,
                                                 hPE1.e1Flag_eq, hPE1.forbidC200_eq, hPE1.mFrac_eq, hPE2, hPB⟩,
                                                ⟨tc, htidLt, hmem, htcEq, htcSp⟩⟩
                                          }⟩

/-! ## Section 4: Symbolic Label Translation (`TwoDeep.AutomatonSpec` ↔ `Bridges.SectorDPOnline`)
& Virtual `D2BundleGeneratorComplete` for Unconditional `W` Construction -/

/-- Exact translation from `D2OuterLabel` to `Bridges.SectorDPOnline.V302`. -/
def outerToV302 : D2OuterLabel → V302
  | .ox => ⟨4, []⟩
  | .oxL => ⟨5, []⟩
  | .oxR => ⟨6, []⟩
  | .oy => ⟨7, []⟩
  | .oyL => ⟨8, []⟩
  | .oyR => ⟨9, []⟩
  | .o5 sjt => ⟨3, [Int.ofNat sjt]⟩
  | .o4 secTagged sjt g1 g2 tp1 tp2 =>
      if secTagged then
        ⟨2, [Int.ofNat sjt, Int.ofNat g1, Int.ofNat g2,
             Int.ofNat (if tp1 then 1 else 0), Int.ofNat (if tp2 then 1 else 0)]⟩
      else
        ⟨2, [Int.ofNat g1, Int.ofNat g2,
             Int.ofNat (if tp1 then 1 else 0), Int.ofNat (if tp2 then 1 else 0)]⟩
  | .o3 secTagged sjt pt tp g pos gb0 gb1 =>
      if secTagged then
        ⟨1, [Int.ofNat sjt, Int.ofNat pt, Int.ofNat (if tp then 1 else 0),
             Int.ofNat g, Int.ofNat pos, Int.ofNat gb0, Int.ofNat gb1]⟩
      else
        ⟨1, [Int.ofNat (if tp then 1 else 0),
             Int.ofNat g, Int.ofNat pos, Int.ofNat gb0, Int.ofNat gb1]⟩

/-- Exact translation from `D2VertLabel` to `Bridges.SectorDPOnline.V302`. -/
def vertToV302 : D2VertLabel → V302
  | .deep deg => ⟨0, [Int.ofNat deg]⟩
  | .sx g => ⟨11, [Int.ofNat g]⟩
  | .sy g => ⟨12, [Int.ofNat g]⟩
  | .sPort g => ⟨10, [1, Int.ofNat g]⟩
  | .sCore secTagged sjt g =>
      if secTagged then ⟨10, [Int.ofNat sjt, 0, Int.ofNat g]⟩
      else ⟨10, [0, Int.ofNat g]⟩
  | .sTip secTagged sjt pt g =>
      if secTagged then ⟨13, [Int.ofNat sjt, Int.ofNat pt, Int.ofNat g]⟩
      else ⟨13, [0, Int.ofNat g]⟩
  | .outer o => outerToV302 o

/-- Exact translation from `D2EdgeLabel` to `Bridges.SectorDPOnline.E302`. -/
def edgeToE302 : D2EdgeLabel → E302
  | .sd .sd0 deg => ⟨2, 0, ⟨0, [Int.ofNat deg]⟩, ⟨0, []⟩⟩
  | .sd .sdL deg => ⟨2, 1, ⟨0, [Int.ofNat deg]⟩, ⟨0, []⟩⟩
  | .sd .sdR deg => ⟨2, 2, ⟨0, [Int.ofNat deg]⟩, ⟨0, []⟩⟩
  | .so .soL sv o => ⟨3, 0, vertToV302 sv, outerToV302 o⟩
  | .so .soR sv o => ⟨3, 1, vertToV302 sv, outerToV302 o⟩
  | .so .soIn sv o => ⟨3, 2, vertToV302 sv, outerToV302 o⟩
  | .soZ sv o => ⟨4, 0, vertToV302 sv, outerToV302 o⟩
  | .oo oa ob => ⟨0, 0, outerToV302 oa, outerToV302 ob⟩
  | .ooCut oa ob => ⟨1, 0, outerToV302 oa, outerToV302 ob⟩

/-- Exact translation from `D2IeLabel` to `Bridges.SectorDPOnline.IE302`. -/
def ieToIE302 : D2IeLabel → IE302
  | .c2 tagged sjt sv1 sv2 =>
      let v1 := vertToV302 sv1; let v2 := vertToV302 sv2
      if tagged then ⟨0, true, Int.ofNat sjt, [v1, v2], [], 0, 0⟩
      else ⟨0, false, 0, [], [v1.a.getD 1 0, v2.a.getD 1 0], 0, 0⟩
  | .c4 role tagged sjt sv1 sv2 svT =>
      let tg := match role with | 0 => 3 | 1 => 2 | _ => 1
      let v1 := vertToV302 sv1; let v2 := vertToV302 sv2; let vT := vertToV302 svT
      if tagged then ⟨tg, true, Int.ofNat sjt, [v1, v2, vT], [], 0, 0⟩
      else ⟨tg, false, 0, [], [v1.a.getD 1 0, v2.a.getD 1 0, vT.a.getD 1 0], 0, 0⟩
  | .c6Untied role tagged sjt sv1 sv2 svA svB diag =>
      let v1 := vertToV302 sv1; let v2 := vertToV302 sv2
      let vA := vertToV302 svA; let vB := vertToV302 svB
      let dg : Int := if diag then 1 else 0
      if tagged then ⟨4, true, Int.ofNat sjt, [v1, v2, vA, vB], [], dg, role⟩
      else ⟨4, false, 0, [], [v1.a.getD 1 0, v2.a.getD 1 0, vA.a.getD 1 0, vB.a.getD 1 0], dg, role⟩
  | .c6Tied role _ sjt u v diag =>
      let tg := match role with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | _ => if diag then 10 else 9
      ⟨tg, true, Int.ofNat sjt, [vertToV302 u, vertToV302 v], [], 0, 0⟩

/-- Exact translation from `D2SiteSig` to `Bridges.SectorDPOnline.Sig302`. -/
def sigToSig302 (s : D2SiteSig) : Sig302 :=
  ⟨s.xb, s.g, if s.isTip then 1 else 0, s.sjt, s.pt⟩

theorem svOf302_eq_vertToV302 (secTag xyOn : Bool) (s : D2SiteSig)
    (hpt : s.isTip = false → s.pt = 0) :
    svOf302 secTag xyOn (sigToSig302 s) = vertToV302 (svOf secTag xyOn s) := by
  unfold svOf302 svOf sigToSig302
  rcases s with ⟨xb, g, isTip, sjt, pt⟩
  cases secTag <;> cases xyOn <;> cases isTip <;> simp at hpt ⊢
  all_goals
    by_cases h11 : xb = 11 <;> by_cases h12 : xb = 12 <;> by_cases h1 : xb = 1 <;>
      simp [h11, h12, h1, hpt, vertToV302]

theorem oBetween302_eq_outerToV302 (secTag xyOn : Bool) (b : D2Bucket) (sj : Bool)
    (s1 s2 : D2SiteSig) (lOff : Nat) :
    oBetween302 secTag xyOn (sigToSig302 s1) (sigToSig302 s2)
      (if sj then 1 else 0) lOff (if sj then b.L1 else b.L0) b.gX b.gY =
    outerToV302 (oBetween secTag xyOn b sj s1 s2 lOff) := by
  unfold oBetween302 oBetween sigToSig302
  by_cases h1 : xyOn && !sj && lOff == 0
  · have h1' : (xyOn && (if sj then 1 else 0) == 0 && lOff == 0) = true := by
      cases xyOn <;> cases sj <;> simp_all
    simp only [h1, h1', ↓reduceIte]
    by_cases hgx : b.gX == 0 <;> simp [hgx, outerToV302]
  · have h1' : (xyOn && (if sj then 1 else 0) == 0 && lOff == 0) = false := by
      cases xyOn <;> cases sj <;> simp_all
    simp only [h1, h1', Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : xyOn && sj && lOff == (if sj then b.L1 else b.L0)
    · have h2' : (xyOn && (if sj then 1 else 0) == 1 && lOff == (if sj then b.L1 else b.L0)) = true := by
        cases xyOn <;> cases sj <;> simp_all
      simp only [h2, h2', ↓reduceIte]
      by_cases hgx : b.gX == 0 <;> simp [hgx, outerToV302]
    · have h2' : (xyOn && (if sj then 1 else 0) == 1 && lOff == (if sj then b.L1 else b.L0)) = false := by
        cases xyOn <;> cases sj <;> simp_all
      simp only [h2, h2', Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : xyOn && !sj && lOff == (if sj then b.L1 else b.L0)
      · have h3' : (xyOn && (if sj then 1 else 0) == 0 && lOff == (if sj then b.L1 else b.L0)) = true := by
          cases xyOn <;> cases sj <;> simp_all
        simp only [h3, h3', ↓reduceIte]
        by_cases hgy : b.gY == 0 <;> simp [hgy, outerToV302]
      · have h3' : (xyOn && (if sj then 1 else 0) == 0 && lOff == (if sj then b.L1 else b.L0)) = false := by
          cases xyOn <;> cases sj <;> simp_all
        simp only [h3, h3', Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : xyOn && sj && lOff == 0
        · have h4' : (xyOn && (if sj then 1 else 0) == 1 && lOff == 0) = true := by
            cases xyOn <;> cases sj <;> simp_all
          simp only [h4, h4', ↓reduceIte]
          by_cases hgy : b.gY == 0 <;> simp [hgy, outerToV302]
        · have h4' : (xyOn && (if sj then 1 else 0) == 1 && lOff == 0) = false := by
            cases xyOn <;> cases sj <;> simp_all
          simp only [h4, h4', Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : s1.g == 0 || s2.g == 0
          · simp only [h5, ↓reduceIte]
            by_cases h6 : !xyOn && (lOff == 0 || lOff == (if sj then b.L1 else b.L0))
            · simp [h6, outerToV302]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte, outerToV302]
              cases secTag <;> cases sj <;> rfl
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            cases secTag with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, outerToV302]
            | true =>
              simp only [↓reduceIte]
              have hAtEq :
                  (!xyOn && ((lOff == 0 && (((if sj then 1 else 0) == 0 && b.gX > 0) ||
                    ((if sj then 1 else 0) == 1 && b.gY > 0))) ||
                   (lOff == (if sj then b.L1 else b.L0) && (((if sj then 1 else 0) == 0 && b.gY > 0) ||
                    ((if sj then 1 else 0) == 1 && b.gX > 0))))) =
                  (!xyOn && ((lOff == 0 && ((!sj && 0 < b.gX) || (sj && 0 < b.gY))) ||
                   (lOff == (if sj then b.L1 else b.L0) && ((!sj && 0 < b.gY) || (sj && 0 < b.gX))))) := by
                cases xyOn <;> cases sj <;> simp [gt_iff_lt]
              rw [hAtEq]
              by_cases hAt : !xyOn && ((lOff == 0 && ((!sj && 0 < b.gX) || (sj && 0 < b.gY))) ||
                  (lOff == (if sj then b.L1 else b.L0) && ((!sj && 0 < b.gY) || (sj && 0 < b.gX))))
              · simp only [hAt, ↓reduceIte, outerToV302]
                cases s1.isTip <;> cases s2.isTip <;> rfl
              · simp only [hAt, Bool.false_eq_true, ↓reduceIte, outerToV302]

theorem o3Label302_eq_outerToV302 (secTag keepO3Gb : Bool) (g pos : Nat) (tp : Bool)
    (gbp gbn sjt pt : Nat) :
    o3Label302 secTag keepO3Gb g pos (if tp then 1 else 0) gbp gbn sjt pt =
    outerToV302 (o3Label secTag keepO3Gb g pos tp gbp gbn sjt pt) := by
  unfold o3Label302 o3Label
  cases secTag <;> cases keepO3Gb <;> cases tp <;> simp [outerToV302]

theorem soKey302_eq_edgeToE302 (sv : D2VertLabel) (o : D2OuterLabel) (tag : D2SoTag) (gVal : Nat) :
    soKey302 (match tag with | .soL => 0 | .soR => 1 | .soIn => 2)
      (vertToV302 sv) (outerToV302 o) gVal =
    edgeToE302 (soKey sv o tag gVal) := by
  unfold soKey302 soKey
  cases tag <;> by_cases hg : gVal = 0 <;> simp [hg, edgeToE302]

theorem sdKey302_eq_edgeToE302 (tag : D2SdTag) (deg : Nat) :
    sdKey302 (match tag with | .sd0 => 0 | .sdL => 1 | .sdR => 2) (vertToV302 (.deep deg)) =
    edgeToE302 (.sd tag deg) := by
  cases tag <;> rfl

/-- Construct a `TwoDeep.AutomatonSpec.D2DualTable` directly from `(maps, rtb, st)`. -/
def dualTableOf302 (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (st : D2BuilderState)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0) : D2DualTable where
  LInt := rtb.L_t
  pInt v := rtb.pA.getD ((maps.vIdxMap.find? (vertToV302 v)).getD 0) 0
  lxInt e := rtb.lxA.getD ((maps.eIdxMap.find? (edgeToE302 e)).getD 0) 0
  leInt e := rtb.leA.getD ((maps.eIdxMap.find? (edgeToE302 e)).getD 0) 0
  f1Int o := rtb.f1A.getD ((maps.pIdxMap.find? (outerToV302 o)).getD 0) 0
  f2Int o := rtb.f2A.getD ((maps.pIdxMap.find? (outerToV302 o)).getD 0) 0
  ilxInt ie := rtb.ilxA.getD ((maps.ieIdxMap.find? ((st.ieMap.find? (ieToIE302 ie)).getD 0)).getD 0) 0
  ileInt ie := rtb.ileA.getD ((maps.ieIdxMap.find? ((st.ieMap.find? (ieToIE302 ie)).getD 0)).getD 0) 0
  ilamInt ie := rtb.ilamA.getD ((maps.ieIdxMap.find? ((st.ieMap.find? (ieToIE302 ie)).getD 0)).getD 0) 0
  ilam_nonneg ie := by
    set idx := (maps.ieIdxMap.find? ((st.ieMap.find? (ieToIE302 ie)).getD 0)).getD 0
    by_cases hlt : idx < rtb.ilamA.size
    · exact hIlam idx hlt
    · simp [Array.getD, hlt]

/-! ### Virtual Unpruned `D2BundleGeneratorComplete` for Direct `W` & `outerLbl` Construction -/

private def virtNodeId (aj eTot : Nat) : D2DagNode → Nat
  | .root => 0
  | .mid st => st.t
  | .endNode st => aj + 2 * (min st.eCur (eTot + 1)) + (if st.h3Cur then 1 else 0)

private def virtNodes (aj eTot : Nat) : Array D2NodeFlux :=
  let pref := Array.replicate aj ⟨0, false, #[0]⟩
  let suff := ((List.range (eTot + 2)).flatMap fun e =>
    [⟨e, false, #[0]⟩, ⟨e, true, #[0]⟩]).toArray
  pref ++ suff

private theorem virtNodes_end_spec (aj eTot : Nat) (st : D2EndState) (he : st.eCur ≤ eTot) :
    ((virtNodes aj eTot).getD (virtNodeId aj eTot (.endNode st)) ⟨0, false, #[]⟩).eCur = st.eCur ∧
    ((virtNodes aj eTot).getD (virtNodeId aj eTot (.endNode st)) ⟨0, false, #[]⟩).hasH3 = st.h3Cur := by
  have hmin : min st.eCur (eTot + 1) = st.eCur := Nat.min_eq_left (by omega)
  let suffL : List D2NodeFlux := (List.range (eTot + 2)).flatMap fun e =>
    [⟨e, false, #[0]⟩, ⟨e, true, #[0]⟩]
  have hSuffLen : suffL.length = 2 * (eTot + 2) := by
    have haux : ∀ n : Nat,
        ((List.range n).flatMap fun e => ([⟨e, false, #[0]⟩, ⟨e, true, #[0]⟩] : List D2NodeFlux)).length = 2 * n := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
    exact haux (eTot + 2)
  have hSuffGet : ∀ (e : Nat) (he' : e < eTot + 2) (h : Bool),
      suffL[2 * e + (if h then 1 else 0)]'(by rw [hSuffLen]; cases h <;> simp <;> omega) =
        ⟨e, h, #[0]⟩ := by
    intro e he' h
    have haux : ∀ (n : Nat) (e : Nat) (he' : e < n) (h : Bool),
        (((List.range n).flatMap fun x => ([⟨x, false, #[0]⟩, ⟨x, true, #[0]⟩] : List D2NodeFlux))[2 * e + (if h then 1 else 0)]'(by
          have hl : ((List.range n).flatMap fun x => ([⟨x, false, #[0]⟩, ⟨x, true, #[0]⟩] : List D2NodeFlux)).length = 2 * n := by
            clear he' h e; induction n with
            | zero => simp
            | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
          rw [hl]; cases h <;> simp <;> omega)) = ⟨e, h, #[0]⟩ := by
      intro n
      induction n with
      | zero => intro e he'; cases he'
      | succ k ih =>
        intro e he' h
        have hlenK : ((List.range k).flatMap fun x => ([⟨x, false, #[0]⟩, ⟨x, true, #[0]⟩] : List D2NodeFlux)).length = 2 * k := by
          clear he' h e ih; induction k with
          | zero => simp
          | succ j ihj => rw [List.range_succ, List.flatMap_append, List.length_append, ihj]; simp; omega
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hlt : e < k
        · rw [List.getElem_append_left (by rw [hlenK]; cases h <;> simp <;> omega)]
          exact ih e hlt h
        · have heq : e = k := by omega
          subst heq
          rw [List.getElem_append_right (by rw [hlenK]; omega)]
          simp only [hlenK]
          cases h <;> simp
    exact haux (eTot + 2) e he' h
  let idx := 2 * st.eCur + (if st.h3Cur then 1 else 0)
  have hidxLt : idx < suffL.length := by
    rw [hSuffLen]; dsimp only [idx]; cases st.h3Cur <;> simp <;> omega
  have hTotalLt : aj + idx < (virtNodes aj eTot).size := by
    simp only [virtNodes, Array.size_append, Array.size_replicate, List.size_toArray]
    exact Nat.add_lt_add_left hidxLt aj
  have hNodeEq : (virtNodes aj eTot).getD (virtNodeId aj eTot (.endNode st)) ⟨0, false, #[]⟩ =
      ⟨st.eCur, st.h3Cur, #[0]⟩ := by
    have hIdEq : virtNodeId aj eTot (.endNode st) = aj + idx := by
      simp [virtNodeId, hmin, idx, Nat.add_assoc]
    rw [hIdEq, array_getD_eq_getElem _ hTotalLt]
    simp only [virtNodes, Array.getElem_append_right (by simp : (Array.replicate aj _).size ≤ aj + idx),
      Array.size_replicate, Nat.add_sub_cancel_left, List.getElem_toArray]
    exact hSuffGet st.eCur (by omega) st.h3Cur
  rw [hNodeEq]; exact ⟨rfl, rfl⟩

private lemma buildD2StepSpec_dst_mid (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool)
    (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice) (st' : D2StepState)
    (hAdm : d2StepAdmissible cert b sj src gNxt ch)
    (hdst : (buildD2StepSpec cert bi b sj src gNxt ch).dst = .mid st') :
    st'.t < (if sj then b.a1 else b.a0) := by
  unfold buildD2StepSpec at hdst
  dsimp only at hdst
  cases src with
  | endNode _ => exact hAdm.elim
  | root =>
    dsimp only at hdst
    generalize hLast : decide ((0 + 1 == if sj then b.a1 else b.a0) = true) = isL at hdst
    cases isL with
    | true =>
      simp only [↓reduceIte] at hdst
      cases hdst
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, D2DagNode.mid.injEq] at hdst
      have ht1 : st'.t = 1 := by rw [← hdst]
      have hne : 1 ≠ (if sj then b.a1 else b.a0) := by
        intro heq; simp [heq] at hLast
      have := hAdm.1; omega
  | mid st =>
    dsimp only at hdst
    generalize hLast : decide ((st.t + 1 == if sj then b.a1 else b.a0) = true) = isL at hdst
    cases isL with
    | true =>
      simp only [↓reduceIte] at hdst
      cases hdst
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, D2DagNode.mid.injEq] at hdst
      have ht1 : st'.t = st.t + 1 := by rw [← hdst]
      have hne : st.t + 1 ≠ (if sj then b.a1 else b.a0) := by
        intro heq; simp [heq] at hLast
      have := hAdm.2.1; omega

/-- Noncomputable virtual unpruned `D2BundleGeneratorComplete` for ANY bucket `b` and
dual table `T` (with `gamEntries = #[]`), enabling direct reuse of
`TwoDeep.AutomatonSpec.{d2_rim_outer_labels_exist, d2_balanced_dual_weights_exist}`
without re-proving rim outer-label gluing or conflict-free dual-weight construction. -/
theorem mkVirtualBundleGeneratorComplete
    (B K : Nat) (den eqDen : Int) (gmc gmt gmm : Nat) (ac4 ac6 e1Flag : Bool) (flags : Nat)
    (b : D2Bucket) (T : D2DualTable)
    (hSum : B + K + 2 = 30) (hDen : 0 < den) (hEqDen : 0 < eqDen)
    (hFlags : validD2Flags flags = true)
    (hGmcLt : gmc < B - if e1Flag then 1 else 0)
    (hGmtLt : gmt < B - if e1Flag then 1 else 0)
    (hMaxBound : ∀ v, |T.pInt v| ≤ (T.pInt v).natAbs)
    (hBoundP : ∃ M : Nat, (∀ v, (T.pInt v).natAbs ≤ M) ∧ (∀ e, (T.ilamInt e).natAbs ≤ M)) :
    ∃ (vCert : D2BundleCert) (hGen : D2BundleGeneratorComplete vCert),
      vCert.nTarget = 30 ∧ vCert.B = B ∧ vCert.K = K ∧ vCert.den = den ∧ vCert.eqDen = eqDen ∧
      vCert.gMaxCore = gmc ∧ vCert.gMaxTip = gmt ∧ vCert.gMinMax = gmm ∧
      vCert.allowC4 = ac4 ∧ vCert.allowC6 = ac6 ∧ vCert.e1Flag = e1Flag ∧ vCert.flags = flags ∧
      vCert.gamEntries = #[] ∧
      ∃ h0 : 0 < vCert.bucketDPs.size,
        (vCert.bucketDPs[0]'h0).bucket = b ∧
        (hGen.bktGen 0 h0).T = T := by
  let _ := hMaxBound
  obtain ⟨M, hMP, hMI⟩ := hBoundP
  let eTot := K - b.a0 - b.a1
  let portGe3 := decide (gmm ≤ b.gX ∨ gmm ≤ b.gY)
  let baseCert : D2BundleCert := {
    nTarget := 30, B := B, K := K, den := den, eqDen := eqDen
    gMaxCore := gmc, gMaxTip := gmt, gMinMax := gmm
    allowC4 := ac4, allowC6 := ac6, e1Flag := e1Flag, flags := flags
    exclBkts := [], eq8Rows := #[], gamEntries := #[]
    motherTables := #[], tableEntries := #[]
    faceBounds := #[], bndOrdBounds := #[], bndCutBounds := #[], bucketDPs := #[] }
  let piLo : Int := -(6 * Int.ofNat M + 5 * Int.ofNat M)
  let piSpan : Nat := 2 * (6 * M + 5 * M) + 1
  let maxNF : Nat := 6 + gmc + 2 * gmt + 1
  let maxNB : Nat := gmc + 2 * gmt + 1
  let bks : List D2BlockKind := [.c2, .c4, .c6 false, .c6 true]
  let mkTransList (aj : Nat) : List D2SectorTrans :=
    let nNds := (virtNodes aj eTot).size
    (List.range aj).flatMap fun t =>
      (List.range nNds).flatMap fun dst =>
        bks.flatMap fun bk =>
          (List.range maxNF).flatMap fun nf =>
            (List.range maxNB).flatMap fun nb =>
              (List.range maxNB).flatMap fun nc =>
                (List.range piSpan).map fun pk =>
                  { src := t, dst := dst, blockKind := bk
                    faceIdxs := Array.replicate nf 0
                    bndIdxs := Array.replicate nb 0
                    cutOpts := Array.replicate nc ⟨0, 0, 0, 0⟩
                    piAngleNum := piLo + Int.ofNat pk
                    fluxDelta := #[0] }
  let trs0L := mkTransList b.a0
  let trs1L := mkTransList b.a1
  let fanX0 : D2EndpointFan :=
    { faceIdxs := Array.replicate b.gX 0
      bndIdxs := Array.replicate b.gX 0
      cutOpts := Array.replicate (if e1Flag then b.gX else 0) ⟨0, 0, 0, 0⟩
      fluxDelta := #[0] }
  let fanY0 : D2EndpointFan :=
    { faceIdxs := Array.replicate b.gY 0
      bndIdxs := Array.replicate b.gY 0
      cutOpts := Array.replicate (if e1Flag then b.gY else 0) ⟨0, 0, 0, 0⟩
      fluxDelta := #[0] }
  let nNds0 := (virtNodes b.a0 eTot).size
  let nNds1 := (virtNodes b.a1 eTot).size
  let allJoins : Array D2JoinSpec :=
    ((List.range nNds0).flatMap fun e0 =>
      (List.range nNds1).map fun e1 => ⟨e0, e1, 0, 0⟩).toArray
  let vBktDP : D2BucketDP := {
    bucket := b, eTot := eTot, portGe3 := portGe3, tableEntryId := 0
    baseFaceIdxs := #[0, 0]
    basePiAngleNum := buildD2BasePiAngleNum baseCert b T
    baseB0Raw := 0, baseFlux := #[0]
    sec0Nodes := virtNodes b.a0 eTot, sec0Trans := trs0L.toArray
    sec1Nodes := virtNodes b.a1 eTot, sec1Trans := trs1L.toArray
    fansX := #[fanX0], fansY := #[fanY0], joins := allJoins }
  let vCert : D2BundleCert := { baseCert with bucketDPs := #[vBktDP] }
  -- Helper showing any admissible step matches a concrete index in `mkTransList aj`
  -- inside its exact layer block `t * blockSize`.
  let blockSize (aj : Nat) : Nat :=
    (virtNodes aj eTot).size * 4 * maxNF * maxNB * maxNB * piSpan
  have hLayerIdx : ∀ (sj : Bool) (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice),
      let aj := if sj then b.a1 else b.a0
      d2StepAdmissible vCert b sj src gNxt ch →
      let sp := buildD2StepSpec vCert 0 b sj src gNxt ch
      ∃ (idx : Nat) (hIdx : idx < (mkTransList aj).length),
        src.layer aj * blockSize aj ≤ idx ∧
        idx < (src.layer aj + 1) * blockSize aj ∧
        let tr := (mkTransList aj)[idx]'hIdx
        tr.src = virtNodeId aj eTot src ∧
        tr.dst = virtNodeId aj eTot sp.dst ∧
        tr.blockKind = sp.blockKind ∧
        tr.faceIdxs.toList = sp.faces.map (fun _ => 0) ∧
        tr.bndIdxs.toList = sp.bnds.map (fun _ => 0) ∧
        tr.cutOpts.toList = sp.cutOpts.map (fun _ => ⟨0, 0, 0, 0⟩) ∧
        tr.piAngleNum = sp.piAngleNum T := by
    intro sj src gNxt ch aj hAdm sp
    have hLayerLt : src.layer aj < aj ∧ virtNodeId aj eTot src = src.layer aj := by
      cases src with
      | endNode _ => exact hAdm.elim
      | root => exact ⟨hAdm.1, rfl⟩
      | mid st => exact ⟨hAdm.2.1, rfl⟩
    have hDstLt : virtNodeId aj eTot sp.dst < (virtNodes aj eTot).size := by
      have hSz : (virtNodes aj eTot).size = aj + 2 * (eTot + 2) := by
        simp only [virtNodes, Array.size_append, Array.size_replicate, List.size_toArray]
        have haux : ∀ n : Nat,
            ((List.range n).flatMap fun e => ([⟨e, false, #[0]⟩, ⟨e, true, #[0]⟩] : List D2NodeFlux)).length = 2 * n := by
          intro n; induction n with
          | zero => simp
          | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
        rw [haux]
      rw [hSz]
      cases hdst : sp.dst with
      | root => dsimp [virtNodeId]; omega
      | mid st' =>
        have htLt : st'.t < aj := buildD2StepSpec_dst_mid vCert 0 b sj src gNxt ch st' hAdm hdst
        dsimp [virtNodeId]; omega
      | endNode st' =>
        dsimp [virtNodeId]
        have hmin : min st'.eCur (eTot + 1) ≤ eTot + 1 := Nat.min_le_right _ _
        cases st'.h3Cur
        · simp
        · simp; omega
    have hLengths : sp.faces.length < maxNF ∧ sp.bnds.length < maxNB ∧ sp.cutOpts.length < maxNB ∧
        sp.ieKeys.length ≤ 5 ∧ sp.paidVerts.length ≤ 3 := by
      have hSooLen : ∀ (sig : D2SiteSig) oL oR gbp gbn gL er fr,
          (buildD2SooFan vCert 0 b sig oL oR gbp gbn gL er fr).faces.length = sig.g ∧
          (buildD2SooFan vCert 0 b sig oL oR gbp gbn gL er fr).bnds.length = sig.g ∧
          (buildD2SooFan vCert 0 b sig oL oR gbp gbn gL er fr).cutOpts.length ≤ sig.g := by
        intro sig oL oR gbp gbn gL er fr
        unfold buildD2SooFan
        by_cases hg0 : sig.g = 0
        · simp [hg0]
        · have hne : (sig.g == 0) = false := beq_false_of_ne hg0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range]
          exact ⟨trivial, trivial, (List.length_filterMap_le _ _).trans (by simp)⟩
      have hSooF : ∀ (sig : D2SiteSig) oL oR gbp gbn gL er fr,
          (buildD2SooFan vCert 0 b sig oL oR gbp gbn gL er fr).faces.length = sig.g :=
        fun sig oL oR gbp gbn gL er fr => (hSooLen sig oL oR gbp gbn gL er fr).1
      have hSooB : ∀ (sig : D2SiteSig) oL oR gbp gbn gL er fr,
          (buildD2SooFan vCert 0 b sig oL oR gbp gbn gL er fr).bnds.length = sig.g :=
        fun sig oL oR gbp gbn gL er fr => (hSooLen sig oL oR gbp gbn gL er fr).2.1
      have hSooC : ∀ (sig : D2SiteSig) oL oR gbp gbn gL er fr,
          (buildD2SooFan vCert 0 b sig oL oR gbp gbn gL er fr).cutOpts.length ≤ sig.g :=
        fun sig oL oR gbp gbn gL er fr => (hSooLen sig oL oR gbp gbn gL er fr).2.2
      dsimp only [sp, buildD2StepSpec]
      cases src with
      | endNode _ => exact hAdm.elim
      | root =>
        simp only [Nat.lt_irrefl, ↓reduceIte]
        cases ch with
        | c2 =>
          simp only [maxNF, maxNB, List.length_cons, List.length_nil]
          refine ⟨by omega, by omega, by omega, by omega, by omega⟩
        | c4 gT =>
          have hgT : gT ≤ gmt := hAdm.2.2.1.2.2.1
          simp only [List.length_append, List.length_cons, List.length_nil, hSooF, hSooB]
          refine ⟨by omega, by omega, ?_, by omega, by omega⟩
          exact Nat.lt_of_le_of_lt (hSooC _ _ _ _ _ _ _ _) (by dsimp only; omega)
        | c6 diag gA gB =>
          have hgA : gA ≤ gmt := hAdm.2.2.1.2.1
          have hgB : gB ≤ gmt := hAdm.2.2.1.2.2.1
          simp only [List.length_append, List.length_cons, List.length_nil, hSooF, hSooB]
          refine ⟨by omega, by omega, ?_, by omega, by omega⟩
          have h1 := hSooC ⟨0, gA, true, if hasSecTag vCert.flags then (if sj then 1 else 0) else 0,
            if hasSecTag vCert.flags then 1 else 0⟩
          have h2 := hSooC ⟨0, gB, true, if hasSecTag vCert.flags then (if sj then 1 else 0) else 0,
            if hasSecTag vCert.flags then 2 else 0⟩
          exact Nat.lt_of_le_of_lt (Nat.add_le_add (h1 _ _ _ _ _ _ _) (h2 _ _ _ _ _ _ _)) (by dsimp only; omega)
      | mid st =>
        have htPos : 0 < st.t := hAdm.1
        have hSC : st.gCur ≤ gmc := hAdm.2.2.1
        simp only [htPos, ↓reduceIte, List.length_append, hSooF, hSooB]
        cases ch with
        | c2 =>
          simp only [List.length_cons, List.length_nil, Nat.zero_add]
          refine ⟨by omega, by omega, ?_, by omega, by omega⟩
          exact Nat.lt_of_le_of_lt (hSooC _ _ _ _ _ _ _ _) (by dsimp only; omega)
        | c4 gT =>
          have hgT : gT ≤ gmt := hAdm.2.2.2.2.1.2.2.1
          simp only [List.length_append, List.length_cons, List.length_nil, hSooF, hSooB]
          refine ⟨by omega, by omega, ?_, by omega, by omega⟩
          have h1 := hSooC ⟨0, gT, true, if hasSecTag vCert.flags then (if sj then 1 else 0) else 0, 0⟩
          have h2 := hSooC ⟨0, st.gCur, false, if hasSecTag vCert.flags then (if sj then 1 else 0) else 0, 0⟩
          exact Nat.lt_of_le_of_lt (Nat.add_le_add (h1 _ _ _ _ _ _ _) (h2 _ _ _ _ _ _ _)) (by dsimp only; omega)
        | c6 diag gA gB =>
          have hgA : gA ≤ gmt := hAdm.2.2.2.2.1.2.1
          have hgB : gB ≤ gmt := hAdm.2.2.2.2.1.2.2.1
          simp only [List.length_append, List.length_cons, List.length_nil, hSooF, hSooB]
          refine ⟨by omega, by omega, ?_, by omega, by omega⟩
          have h1 := hSooC ⟨0, gA, true, if hasSecTag vCert.flags then (if sj then 1 else 0) else 0,
            if hasSecTag vCert.flags then 1 else 0⟩
          have h2 := hSooC ⟨0, gB, true, if hasSecTag vCert.flags then (if sj then 1 else 0) else 0,
            if hasSecTag vCert.flags then 2 else 0⟩
          have h3 := hSooC ⟨0, st.gCur, false, if hasSecTag vCert.flags then (if sj then 1 else 0) else 0, 0⟩
          exact Nat.lt_of_le_of_lt
            (Nat.add_le_add (Nat.add_le_add (h1 _ _ _ _ _ _ _) (h2 _ _ _ _ _ _ _)) (h3 _ _ _ _ _ _ _))
            (by dsimp only; omega)
    have hPiRange : piLo ≤ sp.piAngleNum T ∧ sp.piAngleNum T < piLo + Int.ofNat piSpan := by
      have hSumAbs : ∀ {α : Type} (xs : List α) (f : α → Int),
          (∀ x, (f x).natAbs ≤ M) →
          -(Int.ofNat xs.length * Int.ofNat M) ≤ (xs.map f).sum ∧
          (xs.map f).sum ≤ Int.ofNat xs.length * Int.ofNat M := by
        intro α xs f hf
        induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hx : -(Int.ofNat M) ≤ f x ∧ f x ≤ Int.ofNat M := by
            have h1 : Int.ofNat (f x).natAbs ≤ Int.ofNat M := Int.ofNat_le.mpr (hf x)
            have h2 : -(Int.ofNat (f x).natAbs) ≤ f x := by
              rcases f x with n | n
              · simp [Int.natAbs]
              · simp [Int.natAbs]; omega
            have h3 : f x ≤ Int.ofNat (f x).natAbs := Int.le_natAbs
            exact ⟨by linarith, by linarith⟩
          have hLen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
          rw [hLen]
          constructor <;> linarith [ih.1, ih.2, hx.1, hx.2]
      have h1 := hSumAbs sp.ieKeys T.ilamInt hMI
      have h2 := hSumAbs sp.paidVerts T.pInt hMP
      unfold D2SymStepSpec.piAngleNum
      have hL1 : Int.ofNat sp.ieKeys.length ≤ 5 := Int.ofNat_le.mpr hLengths.2.2.2.1
      have hL2 : Int.ofNat sp.paidVerts.length ≤ 3 := Int.ofNat_le.mpr hLengths.2.2.2.2
      have hM0 : (0 : Int) ≤ Int.ofNat M := Int.natCast_nonneg M
      have hB1 : Int.ofNat sp.ieKeys.length * Int.ofNat M ≤ 5 * Int.ofNat M :=
        Int.mul_le_mul_of_nonneg_right hL1 hM0
      have hB2 : Int.ofNat sp.paidVerts.length * Int.ofNat M ≤ 3 * Int.ofNat M :=
        Int.mul_le_mul_of_nonneg_right hL2 hM0
      dsimp only [piLo, piSpan]
      have hSpan : Int.ofNat (2 * (6 * M + 5 * M) + 1) = 2 * (6 * Int.ofNat M + 5 * Int.ofNat M) + 1 := by
        change ((2 * (6 * M + 5 * M) + 1 : Nat) : Int) = 2 * (6 * (M : Int) + 5 * (M : Int)) + 1
        push_cast; ring
      rw [hSpan]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hB1, hB2]
    -- Locate the exact element inside layer `src.layer aj` of `mkTransList aj`
    let fLayer (t : Nat) : List D2SectorTrans :=
      (List.range (virtNodes aj eTot).size).flatMap fun dst =>
        bks.flatMap fun bk =>
          (List.range maxNF).flatMap fun nf =>
            (List.range maxNB).flatMap fun nb =>
              (List.range maxNB).flatMap fun nc =>
                (List.range piSpan).map fun pk =>
                  { src := t, dst := dst, blockKind := bk
                    faceIdxs := Array.replicate nf 0
                    bndIdxs := Array.replicate nb 0
                    cutOpts := Array.replicate nc ⟨0, 0, 0, 0⟩
                    piAngleNum := piLo + Int.ofNat pk
                    fluxDelta := #[0] }
    have hFlatLen : ∀ {α β : Type} (xs : List α) (g : α → List β) (c : Nat),
        (∀ a, (g a).length = c) → (xs.flatMap g).length = xs.length * c := by
      intro α β xs g c hc
      induction xs with
      | nil => simp
      | cons x rest ih => simp [List.flatMap_cons, hc x, ih, Nat.succ_mul, Nat.add_comm]
    have hFLen : ∀ t, (fLayer t).length = blockSize aj := fun t => by
      dsimp only [fLayer, blockSize]
      rw [hFlatLen _ _ (4 * maxNF * maxNB * maxNB * piSpan) (fun _ => by
        rw [hFlatLen _ _ (maxNF * maxNB * maxNB * piSpan) (fun _ => by
          rw [hFlatLen _ _ (maxNB * maxNB * piSpan) (fun _ => by
            rw [hFlatLen _ _ (maxNB * piSpan) (fun _ => by
              rw [hFlatLen _ _ piSpan (fun _ => by simp)]
              simp)]
            simp [Nat.mul_assoc])]
          simp [Nat.mul_assoc])]
        simp only [bks, List.length_cons, List.length_nil, Nat.mul_assoc])]
      simp only [List.length_range, Nat.mul_assoc]
    let target : D2SectorTrans :=
      { src := src.layer aj, dst := virtNodeId aj eTot sp.dst, blockKind := sp.blockKind
        faceIdxs := Array.replicate sp.faces.length 0
        bndIdxs := Array.replicate sp.bnds.length 0
        cutOpts := Array.replicate sp.cutOpts.length ⟨0, 0, 0, 0⟩
        piAngleNum := sp.piAngleNum T
        fluxDelta := #[0] }
    have hTargetMem : target ∈ fLayer (src.layer aj) := by
      dsimp only [fLayer]
      rw [List.mem_flatMap]; refine ⟨virtNodeId aj eTot sp.dst, List.mem_range.mpr hDstLt, ?_⟩
      rw [List.mem_flatMap]; refine ⟨sp.blockKind, by cases sp.blockKind <;> simp [bks], ?_⟩
      rw [List.mem_flatMap]; refine ⟨sp.faces.length, List.mem_range.mpr hLengths.1, ?_⟩
      rw [List.mem_flatMap]; refine ⟨sp.bnds.length, List.mem_range.mpr hLengths.2.1, ?_⟩
      rw [List.mem_flatMap]; refine ⟨sp.cutOpts.length, List.mem_range.mpr hLengths.2.2.1, ?_⟩
      rw [List.mem_map]
      have hDiffNN : 0 ≤ sp.piAngleNum T - piLo := by linarith [hPiRange.1]
      have hToNatEq : Int.ofNat (sp.piAngleNum T - piLo).toNat = sp.piAngleNum T - piLo :=
        Int.toNat_of_nonneg hDiffNN
      have hToNatLt : (sp.piAngleNum T - piLo).toNat < piSpan := by
        have h1 : Int.ofNat (sp.piAngleNum T - piLo).toNat < Int.ofNat piSpan := by
          rw [hToNatEq]; linarith [hPiRange.2]
        exact Int.ofNat_lt.mp h1
      refine ⟨(sp.piAngleNum T - piLo).toNat, List.mem_range.mpr hToNatLt, ?_⟩
      dsimp only [target]
      congr 1; rw [hToNatEq]; ring
    obtain ⟨off, hoffLt, hGetOff⟩ := List.getElem_of_mem hTargetMem
    have hOffB : off < blockSize aj := by rw [← hFLen (src.layer aj)]; exact hoffLt
    let idx := src.layer aj * blockSize aj + off
    have hMkLen : (mkTransList aj).length = aj * blockSize aj := by
      change ((List.range aj).flatMap fLayer).length = aj * blockSize aj
      rw [hFlatLen _ _ (blockSize aj) hFLen, List.length_range]
    have hIdxLt : idx < (mkTransList aj).length := by
      rw [hMkLen]
      have h1 : (src.layer aj + 1) * blockSize aj ≤ aj * blockSize aj :=
        Nat.mul_le_mul_right _ hLayerLt.1
      have h2 : src.layer aj * blockSize aj + blockSize aj = (src.layer aj + 1) * blockSize aj := by ring
      omega
    have hGetIdx : (mkTransList aj)[idx]'hIdxLt = target := by
      change ((List.range aj).flatMap fLayer)[src.layer aj * blockSize aj + off]'hIdxLt = target
      have hSplitRange : List.range aj =
          List.range (src.layer aj) ++ [src.layer aj] ++
            (List.range (aj - src.layer aj - 1)).map (src.layer aj + 1 + ·) := by
        have h1 : aj = src.layer aj + 1 + (aj - src.layer aj - 1) := by omega
        conv_lhs => rw [h1]
        rw [List.range_add, List.range_succ, List.append_assoc]
      have hPrefLen : ((List.range (src.layer aj)).flatMap fLayer).length = src.layer aj * blockSize aj := by
        rw [hFlatLen _ _ (blockSize aj) hFLen, List.length_range]
      have hEqL : (List.range aj).flatMap fLayer =
          (List.range (src.layer aj)).flatMap fLayer ++
          (fLayer (src.layer aj) ++
            ((List.range (aj - src.layer aj - 1)).map (src.layer aj + 1 + ·)).flatMap fLayer) := by
        rw [hSplitRange, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.append_assoc]
      have hGet1 : ((List.range aj).flatMap fLayer)[src.layer aj * blockSize aj + off]'hIdxLt =
          ((List.range (src.layer aj)).flatMap fLayer ++
            (fLayer (src.layer aj) ++
              ((List.range (aj - src.layer aj - 1)).map (src.layer aj + 1 + ·)).flatMap fLayer))[src.layer aj * blockSize aj + off]'(by rw [← hEqL]; exact hIdxLt) := by
        simp only [hEqL]
      rw [hGet1, List.getElem_append_right (by omega)]
      simp only [hPrefLen, Nat.add_sub_cancel_left]
      rw [List.getElem_append_left hoffLt, hGetOff]
    refine ⟨idx, hIdxLt, Nat.le_add_right _ _, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
    rw [hGetIdx]
    refine ⟨hLayerLt.2.symm, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · simp [target, List.map_const']
    · simp [target, List.map_const']
    · simp [target, List.map_const']
  let sec0Idx (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice) : Nat :=
    if h : d2StepAdmissible vCert b false src gNxt ch then (hLayerIdx false src gNxt ch h).choose else 0
  let sec1Idx (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice) : Nat :=
    if h : d2StepAdmissible vCert b true src gNxt ch then (hLayerIdx true src gNxt ch h).choose else 0
  have hFanSpec : ∀ (isY : Bool) (op on : D2OutOpt),
      let sp := buildD2PortFanSpec vCert 0 b isY op on
      let fan := if isY then fanY0 else fanX0
      fan.faceIdxs.toList = sp.faces.map (fun _ => 0) ∧
      fan.bndIdxs.toList = sp.bnds.map (fun _ => 0) ∧
      fan.cutOpts.toList = sp.cutOpts.map (fun _ => ⟨0, 0, 0, 0⟩) := by
    intro isY op on
    unfold buildD2PortFanSpec
    set gP := if isY then b.gY else b.gX
    have hFanEq : (if isY then fanY0 else fanX0) =
        { faceIdxs := Array.replicate gP 0
          bndIdxs := Array.replicate gP 0
          cutOpts := Array.replicate (if e1Flag then gP else 0) ⟨0, 0, 0, 0⟩
          fluxDelta := #[0] } := by
      cases isY <;> rfl
    rw [hFanEq]
    by_cases hg0 : gP = 0
    · unfold buildD2SooFan
      simp only [hg0, Array.toList_replicate, List.replicate_zero]
      cases e1Flag <;> simp
    · have hne : (gP == 0) = false := beq_false_of_ne hg0
      have hSooLen :
          (buildD2SooFan vCert 0 b ⟨if d2XyOn vCert.flags b then (if isY then 12 else 11) else 1, gP, false, 0, 0⟩
            (portFanOL (d2XyOn vCert.flags b) isY gP op)
            (portFanOR (d2XyOn vCert.flags b) isY gP on)
            (max 1 op.gCap) (max 1 on.gCap) 0 (some isY) false).faces.length = gP ∧
          (buildD2SooFan vCert 0 b ⟨if d2XyOn vCert.flags b then (if isY then 12 else 11) else 1, gP, false, 0, 0⟩
            (portFanOL (d2XyOn vCert.flags b) isY gP op)
            (portFanOR (d2XyOn vCert.flags b) isY gP on)
            (max 1 op.gCap) (max 1 on.gCap) 0 (some isY) false).bnds.length = gP ∧
          (buildD2SooFan vCert 0 b ⟨if d2XyOn vCert.flags b then (if isY then 12 else 11) else 1, gP, false, 0, 0⟩
            (portFanOL (d2XyOn vCert.flags b) isY gP op)
            (portFanOR (d2XyOn vCert.flags b) isY gP on)
            (max 1 op.gCap) (max 1 on.gCap) 0 (some isY) false).cutOpts.length =
              (if e1Flag then gP else 0) := by
        unfold buildD2SooFan
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range]
        refine ⟨trivial, trivial, ?_⟩
        cases he1 : e1Flag with
        | false =>
          rw [List.filterMap_map]
          simp [vCert, baseCert, he1]
        | true =>
          rw [List.filterMap_map]
          simp [vCert, baseCert, he1]
      simp only [Array.toList_replicate, List.map_const']
      exact ⟨by rw [hSooLen.1], by rw [hSooLen.2.1], by rw [hSooLen.2.2]⟩
  let bktGen0 : D2BucketGeneratorComplete vCert 0 vBktDP := {
    T := T
    nodeId0 := virtNodeId b.a0 eTot
    nodeId1 := virtNodeId b.a1 eTot
    fanXId := fun _ _ => 0
    fanYId := fun _ _ => 0
    faceSlot := fun _ => 0
    bndOrdSlot := fun _ => 0
    bndCutSlot := fun _ => 0
    sec0Idx := sec0Idx
    sec1Idx := sec1Idx
    eTot_eq := rfl
    portGe3_eq := rfl
    root0_zero := rfl
    root1_zero := rfl
    end0_node := virtNodes_end_spec b.a0 eTot
    end1_node := virtNodes_end_spec b.a1 eTot
    base_faces := by simp [vBktDP, buildD2BaseSddFaces]
    base_pi := rfl
    base_b0 := by simp [vBktDP, vCert, baseCert, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamBaseConstQ, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries]
    sec0_trans_complete := fun src gNxt ch hAdm => by
      have hS := (hLayerIdx false src gNxt ch hAdm).choose_spec
      refine ⟨by simpa [vBktDP, trs0L, sec0Idx, hAdm] using hS.1, ?_⟩
      simpa [vBktDP, trs0L, sec0Idx, hAdm] using hS.2.2.2
    sec0_idx_layer_mono := fun src1 g1 ch1 src2 g2 ch2 h1 h2 hlt => by
      have h1' : d2StepAdmissible vCert b false src1 g1 ch1 := h1
      have h2' : d2StepAdmissible vCert b false src2 g2 ch2 := h2
      have hS1 := (hLayerIdx false src1 g1 ch1 h1').choose_spec
      have hS2 := (hLayerIdx false src2 g2 ch2 h2').choose_spec
      have he1 : sec0Idx src1 g1 ch1 = (hLayerIdx false src1 g1 ch1 h1').choose := by
        simp only [sec0Idx, h1', ↓reduceDIte]
      have he2 : sec0Idx src2 g2 ch2 = (hLayerIdx false src2 g2 ch2 h2').choose := by
        simp only [sec0Idx, h2', ↓reduceDIte]
      rw [he1, he2]
      have hStep : (src1.layer b.a0 + 1) * blockSize b.a0 ≤ src2.layer b.a0 * blockSize b.a0 :=
        Nat.mul_le_mul_right _ hlt
      exact Nat.lt_of_lt_of_le (by simpa using hS1.2.2.1) (hStep.trans (by simpa using hS2.2.1))
    sec1_trans_complete := fun src gNxt ch hAdm => by
      have hS := (hLayerIdx true src gNxt ch hAdm).choose_spec
      refine ⟨by simpa [vBktDP, trs1L, sec1Idx, hAdm] using hS.1, ?_⟩
      simpa [vBktDP, trs1L, sec1Idx, hAdm] using hS.2.2.2
    sec1_idx_layer_mono := fun src1 g1 ch1 src2 g2 ch2 h1 h2 hlt => by
      have h1' : d2StepAdmissible vCert b true src1 g1 ch1 := h1
      have h2' : d2StepAdmissible vCert b true src2 g2 ch2 := h2
      have hS1 := (hLayerIdx true src1 g1 ch1 h1').choose_spec
      have hS2 := (hLayerIdx true src2 g2 ch2 h2').choose_spec
      have he1 : sec1Idx src1 g1 ch1 = (hLayerIdx true src1 g1 ch1 h1').choose := by
        simp only [sec1Idx, h1', ↓reduceDIte]
      have he2 : sec1Idx src2 g2 ch2 = (hLayerIdx true src2 g2 ch2 h2').choose := by
        simp only [sec1Idx, h2', ↓reduceDIte]
      rw [he1, he2]
      have hStep : (src1.layer b.a1 + 1) * blockSize b.a1 ≤ src2.layer b.a1 * blockSize b.a1 :=
        Nat.mul_le_mul_right _ hlt
      exact Nat.lt_of_lt_of_le (by simpa using hS1.2.2.1) (hStep.trans (by simpa using hS2.2.1))
    fanX_complete := fun op on _ _ => ⟨by simp [vBktDP], by simpa [vBktDP] using hFanSpec false op on⟩
    fanY_complete := fun op on _ _ => ⟨by simp [vBktDP], by simpa [vBktDP] using hFanSpec true op on⟩
    joins_complete := fun e0 e1 _ _ _ _ hESum _ => by
      change e0.eCur + e1.eCur = eTot at hESum
      have h0Lt : virtNodeId b.a0 eTot (.endNode e0) < nNds0 := by
        have hSz : nNds0 = b.a0 + 2 * (eTot + 2) := by
          simp only [nNds0, virtNodes, Array.size_append, Array.size_replicate, List.size_toArray]
          have haux : ∀ n : Nat,
              ((List.range n).flatMap fun e => ([⟨e, false, #[0]⟩, ⟨e, true, #[0]⟩] : List D2NodeFlux)).length = 2 * n := by
            intro n; induction n with
            | zero => simp
            | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
          rw [haux]
        rw [hSz]; dsimp [virtNodeId]
        have : min e0.eCur (eTot + 1) ≤ eTot := by omega
        cases e0.h3Cur
        · simp
        · simp; omega
      have h1Lt : virtNodeId b.a1 eTot (.endNode e1) < nNds1 := by
        have hSz : nNds1 = b.a1 + 2 * (eTot + 2) := by
          simp only [nNds1, virtNodes, Array.size_append, Array.size_replicate, List.size_toArray]
          have haux : ∀ n : Nat,
              ((List.range n).flatMap fun e => ([⟨e, false, #[0]⟩, ⟨e, true, #[0]⟩] : List D2NodeFlux)).length = 2 * n := by
            intro n; induction n with
            | zero => simp
            | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
          rw [haux]
        rw [hSz]; dsimp [virtNodeId]
        have : min e1.eCur (eTot + 1) ≤ eTot := by omega
        cases e1.h3Cur
        · simp
        · simp; omega
      simp only [vBktDP, allJoins, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨virtNodeId b.a0 eTot (.endNode e0), h0Lt, virtNodeId b.a1 eTot (.endNode e1), h1Lt, rfl⟩
  }
  let hGen : D2BundleGeneratorComplete vCert := {
    nTarget_eq := rfl
    B_add_K := hSum
    den_pos := hDen
    eqDen_pos := hEqDen
    flags_valid := hFlags
    gMax_lt_B0 := ⟨hGmcLt, hGmtLt⟩
    gam_empty_of_e1 := fun _ => rfl
    bktGen := fun bi hbi => by
      have hbi0 : bi = 0 := by simp [vCert] at hbi; omega
      subst hbi0
      exact bktGen0
  }
  exact ⟨vCert, hGen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [vCert], rfl, rfl⟩

/-! ## Section 5: Exact Atom-List Alignment of `buildOneBucket302` & `evalFaceSpec302`/`evalBndSpecAndConstM302` -/

private lemma mkRat_eq_div_int (a : Int) {den : Int} (hDen : 0 < den) :
    mkRat a den.toNat = (a : ℚ) / (den : ℚ) := by
  have h1 : (den.toNat : Int) = den := Int.toNat_of_nonneg (le_of_lt hDen)
  rw [Rat.mkRat_eq_div]
  simp only [show ((den.toNat : ℕ) : ℚ) = (den : ℚ) by exact_mod_cast h1]

private lemma ratDiv_eq_div_q (a b : ℚ) (hb : b ≠ 0) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv a b = a / b := by
  apply Rat.cast_injective (α := ℝ)
  rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv_cast_real a b hb, Rat.cast_div]

private lemma M0Q_eq_mFrac :
    M0Q = mkRat (1000000000 - 218039432) (218039432 : Int).toNat := by
  unfold M0Q
  rw [Rat.mkRat_eq_div]
  norm_num

/-- Full invariant on `D2BuilderState` adding the reverse `ieMap` lookup completeness
needed to resolve `dualTableOf302.ieIdOf` on every registered `IE302`. -/
structure D2BuilderStateFullWF (st : D2BuilderState) : Prop where
  wf : D2BuilderStateWF st
  ieMap_rev : ∀ i < st.ieList.size, st.ieMap.find? (st.ieList.getD i default) = some i

private lemma initBuilderState_fullWF (secTag xySplitReq tieC6Ie keepO3Gb hasH3 e1Flag forbidC200 : Bool)
    (mFrac : Rat) :
    D2BuilderStateFullWF
      { ieMap := K2Map.empty 512, ieList := #[]
        fMap := K2Map.empty 4096, fList := #[]
        bMap := K2Map.empty 2048, bList := #[]
        secTag, xySplitReq, tieC6Ie, keepO3Gb, hasH3, e1Flag, forbidC200, mFrac } where
  wf := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.initBuilderState_wf secTag xySplitReq tieC6Ie keepO3Gb hasH3 e1Flag forbidC200 mFrac
  ieMap_rev i hi := by simp at hi

private lemma getIE_fullWF {st : D2BuilderState} (h : D2BuilderStateFullWF st) (k : IE302) :
    let res := st.getIE k
    D2BuilderStateFullWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.ieList.size ∧ res.2.ieList.getD res.1 default = k := by
  have hs := D2BuilderState.getIE_spec h.wf k
  refine ⟨⟨hs.1, ?_⟩, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  unfold D2BuilderState.getIE
  cases hf : st.ieMap.find? k with
  | some id =>
    dsimp only; exact h.ieMap_rev
  | none =>
    dsimp only
    intro i hi
    have hSz : (st.ieList.push k).size = st.ieList.size + 1 := by simp
    rw [hSz] at hi
    by_cases heq : i = st.ieList.size
    · subst heq
      rw [array_getD_push_eq st.ieList k default]
      exact (k2Map_insert_fullWF h.wf.ieMap_wf k st.ieList.size).2.1
    · have hlt : i < st.ieList.size := by omega
      rw [array_getD_push_lt st.ieList k default hlt]
      have hne : st.ieList.getD i default ≠ k := by
        intro hEq
        have hr := h.ieMap_rev i hlt
        rw [hEq, hf] at hr; cases hr
      rw [(k2Map_insert_fullWF h.wf.ieMap_wf k st.ieList.size).2.2 _ hne]
      exact h.ieMap_rev i hlt

private lemma regFace_fullWF_and_eval
    {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ft : Nat) (c0 c1 c2 : Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    let res := st.regFace ft c0 c1 c2 gl0
    D2BuilderStateFullWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.fList.size ∧
    ∀ (gamMeta : Array GamMeta302) {den : Int}, 0 < den →
      let sc := sortCorners3 c0 c1 c2
      let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)
      let remap (oi : Nat) : Nat := if oi == sc.2.2.2.1 then 0 else if oi == sc.2.2.2.2.1 then 1 else 2
      let key := res.2.fList.getD res.1 default
      key.c0 = sc.1 ∧ key.c1 = sc.2.1 ∧ key.c2 = sc.2.2.1 ∧
      key.gl.foldl stepF (0, 0, 0) =
        (gl0.map fun (oi, gi, cf) => (remap oi, gi, cf)).foldl stepF (0, 0, 0) := by
  have hs := D2BuilderState.regFace_spec h.wf ft c0 c1 c2 gl0
  have hKeyEq :
      (st.regFace ft c0 c1 c2 gl0).2.ieMap = st.ieMap ∧
      (st.regFace ft c0 c1 c2 gl0).2.ieList = st.ieList ∧
      ∃ (gl : Array (Nat × Nat × Rat)),
        gl = (if gl0.isEmpty then #[]
              else
                let sc := sortCorners3 c0 c1 c2
                let remap (oi : Nat) : Nat := if oi == sc.2.2.2.1 then 0 else if oi == sc.2.2.2.2.1 then 1 else 2
                let mapped := gl0.filterMap fun (oi, gi, cf) =>
                  if cf.num == 0 then none else some (remap oi, gi, cf)
                (mapped.foldl (fun acc x =>
                  D2BuilderState.regFace.go x
                    (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) acc) []).toArray) ∧
        (st.regFace ft c0 c1 c2 gl0).2.fList.getD (st.regFace ft c0 c1 c2 gl0).1 default =
          ⟨ft, (sortCorners3 c0 c1 c2).1, (sortCorners3 c0 c1 c2).2.1, (sortCorners3 c0 c1 c2).2.2.1, gl⟩ := by
    unfold D2BuilderState.regFace
    dsimp only
    set gl : Array (Nat × Nat × Rat) :=
      if gl0.isEmpty then #[]
      else
        let sc := sortCorners3 c0 c1 c2
        let remap (oi : Nat) : Nat := if oi == sc.2.2.2.1 then 0 else if oi == sc.2.2.2.2.1 then 1 else 2
        let mapped := gl0.filterMap fun (oi, gi, cf) =>
          if cf.num == 0 then none else some (remap oi, gi, cf)
        (mapped.foldl (fun acc x =>
          D2BuilderState.regFace.go x
            (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) acc) []).toArray
    set key : FSpecKey302 := ⟨ft, (sortCorners3 c0 c1 c2).1, (sortCorners3 c0 c1 c2).2.1, (sortCorners3 c0 c1 c2).2.2.1, gl⟩
    cases hf : st.fMap.find? key with
    | some id =>
      exact ⟨rfl, rfl, gl, rfl, (h.wf.fMap_val key id hf).2⟩
    | none =>
      exact ⟨rfl, rfl, gl, rfl, array_getD_push_eq st.fList key default⟩
  refine ⟨⟨hs.1, fun i hi => by
      rw [hKeyEq.1, hKeyEq.2.1]; exact h.ieMap_rev i (by rw [← hKeyEq.2.1]; exact hi)⟩,
    hs.2.1, hs.2.2, ?_⟩
  intro gamMeta den _hDen
  obtain ⟨gl, hglDef, hkey⟩ := hKeyEq.2.2
  rw [hkey]
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
    let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
    if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
    else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 + d)
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs
    induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u
      simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]
      dsimp only [stepF, add3]
      split_ifs <;> ext <;> ring
  have hGo : ∀ (x : Nat × Nat × Rat) (le : (Nat × Nat × Rat) → (Nat × Nat × Rat) → Bool)
      (acc : List (Nat × Nat × Rat)),
      (D2BuilderState.regFace.go x le acc).foldl stepF (0, 0, 0) =
      add3 (stepF (0, 0, 0) x) (acc.foldl stepF (0, 0, 0)) := by
    intro x le acc
    induction acc with
    | nil => simp [D2BuilderState.regFace.go, add3]
    | cons y ys ih =>
      unfold D2BuilderState.regFace.go
      split_ifs
      · simp only [List.foldl_cons]
        rw [hStepAdd ys (stepF (stepF (0, 0, 0) x) y), hStepAdd ys (stepF (0, 0, 0) y)]
        dsimp only [stepF, add3]
        split_ifs <;> ext <;> ring
      · simp only [List.foldl_cons]
        rw [hStepAdd (D2BuilderState.regFace.go x le ys) (stepF (0, 0, 0) y), ih,
            hStepAdd ys (stepF (0, 0, 0) y)]
        dsimp only [add3]; ext <;> ring
  have hFoldGo : ∀ (le : (Nat × Nat × Rat) → (Nat × Nat × Rat) → Bool)
      (ys acc : List (Nat × Nat × Rat)),
      (ys.foldl (fun a x => D2BuilderState.regFace.go x le a) acc).foldl stepF (0, 0, 0) =
      add3 (acc.foldl stepF (0, 0, 0)) (ys.foldl stepF (0, 0, 0)) := by
    intro le ys
    induction ys with
    | nil => intro acc; simp [add3]
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (D2BuilderState.regFace.go y le acc), hGo y le acc, hStepAdd rest (stepF (0, 0, 0) y)]
      dsimp only [add3]; ext <;> ring
  have hFilterMap : ∀ (remap : Nat → Nat) (xs : List (Nat × Nat × Rat)),
      (xs.filterMap fun (oi, gi, cf) => if cf.num == 0 then none else some (remap oi, gi, cf)).foldl stepF (0, 0, 0) =
      (xs.map fun (oi, gi, cf) => (remap oi, gi, cf)).foldl stepF (0, 0, 0) := by
    intro remap xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rcases x with ⟨oi, gi, cf⟩
      simp only [List.filterMap_cons, List.map_cons]
      by_cases h0 : cf.num == 0
      · have hcf0 : cf = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp h0)
        simp only [h0, ↓reduceIte, List.foldl_cons]
        rw [ih, hStepAdd _ (stepF (0, 0, 0) (remap oi, gi, cf))]
        dsimp only [stepF, add3]
        rw [hcf0]; simp
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
        rw [hStepAdd _ (stepF (0, 0, 0) (remap oi, gi, cf)), ih,
            hStepAdd _ (stepF (0, 0, 0) (remap oi, gi, cf))]
  rw [hglDef]
  cases gl0 with
  | nil => simp
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have h1 := hFoldGo (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1))
      ((x :: rest).filterMap fun (oi, gi, cf) =>
        if cf.num == 0 then none
        else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
          else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf)) []
    have h2 : List.foldl stepF (0, 0, 0)
        (List.foldl (fun a x_1 => D2BuilderState.regFace.go x_1
            (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) a) []
          ((x :: rest).filterMap fun (oi, gi, cf) =>
            if cf.num == 0 then none
            else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
              else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf))) =
        List.foldl stepF (0, 0, 0)
          ((x :: rest).filterMap fun (oi, gi, cf) =>
            if cf.num == 0 then none
            else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
              else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf)) := by
      simpa [add3] using h1
    change List.foldl stepF (0, 0, 0)
        (List.foldl (fun a x_1 => D2BuilderState.regFace.go x_1
            (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) a) []
          ((x :: rest).filterMap fun (oi, gi, cf) =>
            if cf.num == 0 then none
            else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
              else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf))) = _
    exact h2.trans (hFilterMap (fun oi => if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
      else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2) (x :: rest))

private lemma regBnd_exact_key {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ou ov : V302) (ekOO : E302) (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    let res := st.regBnd ou ov ekOO gL gf1i gf1j isCut
    D2BuilderStateFullWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.bList.size ∧
    res.2.bList.getD res.1 default = ⟨ou, ov, ekOO, sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, isCut⟩ := by
  have hs := D2BuilderState.regBnd_spec h.wf ou ov ekOO gL gf1i gf1j isCut
  dsimp only
  set key : BSpecKey302 := ⟨ou, ov, ekOO, sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, isCut⟩
  have hStep : (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2.ieMap = st.ieMap ∧
      (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2.ieList = st.ieList ∧
      (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2.bList.getD (st.regBnd ou ov ekOO gL gf1i gf1j isCut).1 default = key := by
    unfold D2BuilderState.regBnd
    dsimp only
    cases hf : st.bMap.find? key with
    | some id => exact ⟨rfl, rfl, (h.wf.bMap_val key id hf).2⟩
    | none => exact ⟨rfl, rfl, array_getD_push_eq st.bList key default⟩
  refine ⟨⟨hs.1, fun i hi => by rw [hStep.1, hStep.2.1]; exact h.ieMap_rev i (by rw [← hStep.2.1]; exact hi)⟩,
    hs.2.1, hs.2.2.1, hStep.2.2⟩

/-- Generic insertion-sort preservation of any commutative-associative fold over `ℚ`. -/
private lemma foldl_add_list_eq_sum {α : Type} (xs : List α) (f : α → ℚ) (init : ℚ) :
    xs.foldl (fun a x => a + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma sortRatPairs_sumG (gamMeta : Array GamMeta302) (denN : Nat) (xs : List (Nat × Rat)) :
    (sortRatPairs xs).foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt denN) (mkRat 0 1) =
    xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt denN) (mkRat 0 1) := by
  let val (p : Nat × Rat) : ℚ := p.2 * mkRat (gamMeta.getD p.1 default).gInt denN
  have hGo : ∀ (x : Nat × Rat) (acc : List (Nat × Rat)),
      ((sortRatPairs.go x acc).map val).sum = val x + (acc.map val).sum := by
    intro x acc
    induction acc with
    | nil => simp [sortRatPairs.go]
    | cons y ys ih =>
      unfold sortRatPairs.go
      split_ifs
      · simp [List.map_cons, List.sum_cons]
      · simp only [List.map_cons, List.sum_cons, ih]; ring
  have hFold : ∀ (ys acc : List (Nat × Rat)),
      ((ys.foldl (fun a x => sortRatPairs.go x a) acc).map val).sum = (acc.map val).sum + (ys.map val).sum := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (sortRatPairs.go y acc), hGo y acc]; ring
  unfold sortRatPairs
  rw [← Array.foldl_toList]
  change (xs.foldl (fun a x => sortRatPairs.go x a) []).foldl (fun a p => a + val p) (mkRat 0 1) =
    xs.foldl (fun a p => a + val p) (mkRat 0 1)
  rw [foldl_add_list_eq_sum _ val (mkRat 0 1), foldl_add_list_eq_sum _ val (mkRat 0 1)]
  congr 1
  have h0 := hFold xs []
  simpa using h0

/-- Exact corner evaluation correspondence: `evalCorner302` matches `D2SymCorner.evalCoeffs`
(up to the `gamLx` term, which is folded separately in `evalFaceSpec302`). -/
private lemma evalCorner302_eq_symCorner
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (stFin : D2BuilderState)
    (hFull : D2BuilderStateFullWF stFin)
    {den : Int} (hDen : 0 < den)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (c : D2SymCorner) (cn : Corner302)
    (hv : cn.v = vertToV302 c.vert)
    (hek : cn.ek = c.ek.map edgeToE302)
    (hsgn : cn.sgn = c.ekSgn)
    (hie : match c.ie, cn.ie with
      | none, none => True
      | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl
      | _, _ => False)
    (hies : cn.ies = c.ieSgn) :
    let T := dualTableOf302 maps rtb stFin hIlam
    let (p, lx, le) := evalCorner302 maps rtb den.toNat cn
    let (p', lx', le') := c.evalCoeffs den T
    p = p' ∧ lx + c.gamLx = lx' ∧ le = le' := by
  intro T
  unfold evalCorner302 D2SymCorner.evalCoeffs
  have hP0 : mkRat (rtb.pA.getD ((maps.vIdxMap.find? cn.v).getD 0) 0) den.toNat =
      (T.pInt c.vert : ℚ) / (den : ℚ) := by
    rw [hv, mkRat_eq_div_int _ hDen]; rfl
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  dsimp only
  rw [hP0, hek, hsgn]
  cases hc : c.ie <;> cases hn : cn.ie
  · cases hk : c.ek with
    | none =>
      simp only [Option.map_none, hZero, zero_add, and_self]
    | some k =>
      simp only [Option.map_some]
      by_cases h0 : c.ekSgn = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hZero, Int.cast_zero,
          zero_mul, zero_div, zero_add, and_self]
      · have hne : (c.ekSgn != 0) = true := bne_iff_ne.mpr h0
        simp only [hne, ↓reduceIte, mkRat_eq_div_int _ hDen, Int.cast_mul, add_zero]
        exact ⟨trivial, rfl, rfl⟩
  · simp [hc, hn] at hie
  · simp [hc, hn] at hie
  · rename_i lbl ei
    simp only [hc, hn] at hie
    have hFind : stFin.ieMap.find? (ieToIE302 lbl) = some ei := by
      have hr := hFull.ieMap_rev ei hie.1
      rw [hie.2] at hr; exact hr
    have hIdxEq : (stFin.ieMap.find? (ieToIE302 lbl)).getD 0 = ei := by rw [hFind]; rfl
    have hIlamEq : mkRat (rtb.ilamA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) den.toNat =
        (T.ilamInt lbl : ℚ) / (den : ℚ) := by
      rw [mkRat_eq_div_int _ hDen]; dsimp only [T, dualTableOf302]; rw [hIdxEq]
    have hIlxEq : mkRat (c.ieSgn * rtb.ilxA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) den.toNat =
        (c.ieSgn * T.ilxInt lbl : ℚ) / (den : ℚ) := by
      rw [mkRat_eq_div_int _ hDen]; dsimp only [T, dualTableOf302]; rw [hIdxEq]; push_cast; rfl
    have hIleEq : mkRat (c.ieSgn * rtb.ileA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) den.toNat =
        (c.ieSgn * T.ileInt lbl : ℚ) / (den : ℚ) := by
      rw [mkRat_eq_div_int _ hDen]; dsimp only [T, dualTableOf302]; rw [hIdxEq]; push_cast; rfl
    dsimp only
    rw [hIlamEq, hies]
    cases hk : c.ek with
    | none =>
      simp only [Option.map_none, hZero]
      by_cases h0 : c.ieSgn = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
          zero_mul, zero_div, add_zero, and_self]
      · have hne : (c.ieSgn != 0) = true := bne_iff_ne.mpr h0
        simp only [hne, ↓reduceIte, hIlxEq, hIleEq, and_self]
    | some k =>
      simp only [Option.map_some]
      by_cases h0 : c.ekSgn = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hZero, Int.cast_zero,
          zero_mul, zero_div]
        by_cases hi0 : c.ieSgn = 0
        · simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
            zero_mul, zero_div, add_zero, and_self]
        · have hne : (c.ieSgn != 0) = true := bne_iff_ne.mpr hi0
          simp only [hne, ↓reduceIte, hIlxEq, hIleEq, and_self]
      · have hne : (c.ekSgn != 0) = true := bne_iff_ne.mpr h0
        simp only [hne, ↓reduceIte, mkRat_eq_div_int _ hDen, Int.cast_mul]
        by_cases hi0 : c.ieSgn = 0
        · simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
            zero_mul, zero_div, add_zero]
          exact ⟨trivial, rfl, rfl⟩
        · have hne2 : (c.ieSgn != 0) = true := bne_iff_ne.mpr hi0
          simp only [hne2, ↓reduceIte]
          have hIlxEq' : (c.ieSgn : ℚ) * (rtb.ilxA.getD ((maps.ieIdxMap.find? ei).getD 0) 0 : ℚ) / (den : ℚ) =
              (c.ieSgn * T.ilxInt lbl : ℚ) / (den : ℚ) := by
            dsimp only [T, dualTableOf302]; rw [hIdxEq]
          have hIleEq' : (c.ieSgn : ℚ) * (rtb.ileA.getD ((maps.ieIdxMap.find? ei).getD 0) 0 : ℚ) / (den : ℚ) =
              (c.ieSgn * T.ileInt lbl : ℚ) / (den : ℚ) := by
            dsimp only [T, dualTableOf302]; rw [hIdxEq]
          rw [hIlxEq', hIleEq']
          exact ⟨trivial, rfl, rfl⟩

/-- Exact `FaceSpecPermEquiv` soundness of `evalFaceSpec302` on a `regFace`-generated key:
sorting the 3 corners via `sortCorners3` + insertion-sorting `gl0` preserves the multiset
of 3 evaluated corners `(p, lx, le)`. -/
private lemma evalFaceSpec302_regFace_permEquiv
    {st : D2BuilderState} (hSt : D2BuilderStateFullWF st)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (stFin : D2BuilderState)
    (ft : Nat) (cn0 cn1 cn2 : Corner302) (gl0 : List (Nat × Nat × Rat))
    (hExt : D2BuilderStateExt (st.regFace ft cn0 cn1 cn2 gl0).2 stFin)
    (gamMeta : Array GamMeta302) {den : Int} (hDen : 0 < den)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sf : D2SymFace)
    (hc0 : evalCorner302 maps rtb den.toNat cn0 =
      ((sf.c0.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
       (sf.c0.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - sf.c0.gamLx,
       (sf.c0.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2))
    (hc1 : evalCorner302 maps rtb den.toNat cn1 =
      ((sf.c1.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
       (sf.c1.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - sf.c1.gamLx,
       (sf.c1.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2))
    (hc2 : evalCorner302 maps rtb den.toNat cn2 =
      ((sf.c2.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
       (sf.c2.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - sf.c2.gamLx,
       (sf.c2.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2))
    (hGlLt : ∀ x ∈ gl0, x.1 < 3)
    (hGl0 : gl0.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) =
      (sf.c0.gamLx, sf.c1.gamLx, sf.c2.gamLx)) :
    let fi := (st.regFace ft cn0 cn1 cn2 gl0).1
    FaceSpecPermEquiv
      (evalFaceSpec302 maps rtb gamMeta den.toNat (stFin.fList.getD fi default))
      (sf.toFaceSpec den (dualTableOf302 maps rtb stFin hIlam)) := by
  let T := dualTableOf302 maps rtb stFin hIlam
  let res := st.regFace ft cn0 cn1 cn2 gl0
  have hReg := regFace_fullWF_and_eval hSt ft cn0 cn1 cn2 gl0
  have hKeyFin : stFin.fList.getD res.1 default = res.2.fList.getD res.1 default :=
    hExt.f_eq res.1 hReg.2.2.1
  have hKeySpec := hReg.2.2.2 gamMeta hDen
  let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
    let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
    if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
    else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 + d)
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs
    induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u
      simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]
      dsimp only [stepF, add3]
      split_ifs <;> ext <;> ring
  have hPermRemap : ∀ (i0 i1 : Nat) (xs : List (Nat × Nat × Rat)),
      (∀ x ∈ xs, x.1 < 3) →
      let r := xs.foldl stepF (0, 0, 0)
      let remap (oi : Nat) : Nat := if oi == i0 then 0 else if oi == i1 then 1 else 2
      let m := (xs.map fun (oi, gi, cf) => (remap oi, gi, cf)).foldl stepF (0, 0, 0)
      (i0 = 0 ∧ i1 = 1 → m = (r.1, r.2.1, r.2.2)) ∧
      (i0 = 0 ∧ i1 = 2 → m = (r.1, r.2.2, r.2.1)) ∧
      (i0 = 1 ∧ i1 = 0 → m = (r.2.1, r.1, r.2.2)) ∧
      (i0 = 1 ∧ i1 = 2 → m = (r.2.1, r.2.2, r.1)) ∧
      (i0 = 2 ∧ i1 = 0 → m = (r.2.2, r.1, r.2.1)) ∧
      (i0 = 2 ∧ i1 = 1 → m = (r.2.2, r.2.1, r.1)) := by
    intro i0 i1 xs hLt
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rcases x with ⟨oi, gi, cf⟩
      have hoiLt : oi < 3 := hLt (oi, gi, cf) (List.mem_cons_self ..)
      have ih' := ih (fun y hy => hLt y (List.mem_cons_of_mem _ hy))
      dsimp only at ih' ⊢
      simp only [List.map_cons, List.foldl_cons]
      rw [hStepAdd _ (stepF (0, 0, 0) _), hStepAdd rest (stepF (0, 0, 0) _)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        rintro ⟨rfl, rfl⟩
        try rw [ih'.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.2.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.2.2.2 ⟨rfl, rfl⟩]
        dsimp only [stepF, add3]
        have h3 : oi = 0 ∨ oi = 1 ∨ oi = 2 := by omega
        rcases h3 with rfl | rfl | rfl <;>
          simp only [beq_self_eq_true, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
  have hSortCases :
      let sc := sortCorners3 cn0 cn1 cn2
      (sc = (cn0, cn1, cn2, 0, 1, 2)) ∨
      (sc = (cn0, cn2, cn1, 0, 2, 1)) ∨
      (sc = (cn1, cn0, cn2, 1, 0, 2)) ∨
      (sc = (cn1, cn2, cn0, 1, 2, 0)) ∨
      (sc = (cn2, cn0, cn1, 2, 0, 1)) ∨
      (sc = (cn2, cn1, cn0, 2, 1, 0)) := by
    unfold sortCorners3
    by_cases h1 : (cn0.cmp cn1 != Ordering.gt) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (cn1.cmp cn2 != Ordering.gt) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (cn0.cmp cn1 != Ordering.gt) = true <;> simp [h3]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (cn0.cmp cn2 != Ordering.gt) = true <;> simp [h3]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (cn0.cmp cn2 != Ordering.gt) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (cn1.cmp cn0 != Ordering.gt) = true <;> simp [h3]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (cn1.cmp cn2 != Ordering.gt) = true <;> simp [h3]
  have hB0 : evalCorner302 maps rtb den.toNat cn0 =
      ((sf.c0.evalCoeffs den T).1, (sf.c0.evalCoeffs den T).2.1 - sf.c0.gamLx, (sf.c0.evalCoeffs den T).2.2) := hc0
  have hB1 : evalCorner302 maps rtb den.toNat cn1 =
      ((sf.c1.evalCoeffs den T).1, (sf.c1.evalCoeffs den T).2.1 - sf.c1.gamLx, (sf.c1.evalCoeffs den T).2.2) := hc1
  have hB2 : evalCorner302 maps rtb den.toNat cn2 =
      ((sf.c2.evalCoeffs den T).1, (sf.c2.evalCoeffs den T).2.1 - sf.c2.gamLx, (sf.c2.evalCoeffs den T).2.2) := hc2
  dsimp only
  rw [hKeyFin]
  dsimp only [evalFaceSpec302, D2SymFace.toFaceSpec, FaceSpecPermEquiv]
  rcases hKeySpec with ⟨hC0, hC1, hC2, hGlEq⟩
  dsimp only at hSortCases hC0 hC1 hC2 hGlEq
  generalize sortCorners3 cn0 cn1 cn2 = sc at hSortCases hC0 hC1 hC2 hGlEq
  rw [hC0, hC1, hC2]
  have hGlFold : ∀ (glArr : Array (Nat × Nat × Rat)),
      glArr.foldl stepF (0, 0, 0) =
        (gl0.map fun (oi, gi, cf) =>
          ((if oi == sc.2.2.2.1 then 0
            else if oi == sc.2.2.2.2.1 then 1 else 2), gi, cf)).foldl stepF (0, 0, 0) →
      ∀ u : ℚ × ℚ × ℚ,
        glArr.foldl (fun (a, b, c) (sl, gi, cf) =>
          let gq := mkRat (gamMeta.getD gi default).gInt den.toNat
          let d := cf * gq
          if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) u =
        add3 u ((gl0.map fun (oi, gi, cf) =>
          ((if oi == sc.2.2.2.1 then 0
            else if oi == sc.2.2.2.2.1 then 1 else 2), gi, cf)).foldl stepF (0, 0, 0)) := by
    intro glArr hEq0 u
    change glArr.foldl stepF u = _
    rw [← Array.foldl_toList, hStepAdd glArr.toList u, Array.foldl_toList, hEq0]
  have hGlF := hGlFold (res.2.fList.getD res.1 default).gl hGlEq
  rw [hGlF]
  rcases hSortCases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hB0, hB1, hB2]; dsimp only
    rw [(hPermRemap 0 1 gl0 hGlLt).1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩
  · rw [hB0, hB2, hB1]; dsimp only
    rw [(hPermRemap 0 2 gl0 hGlLt).2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩)
  · rw [hB1, hB0, hB2]; dsimp only
    rw [(hPermRemap 1 0 gl0 hGlLt).2.2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩))
  · rw [hB1, hB2, hB0]; dsimp only
    rw [(hPermRemap 1 2 gl0 hGlLt).2.2.2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩)))
  · rw [hB2, hB0, hB1]; dsimp only
    rw [(hPermRemap 2 0 gl0 hGlLt).2.2.2.2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩))))
  · rw [hB2, hB1, hB0]; dsimp only
    rw [(hPermRemap 2 1 gl0 hGlLt).2.2.2.2.2 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩))))

/-- Exact `BndSpecWeightsEq` + `constM = (sb.f1jShift - sb.f1iShift) * M0Q` soundness of
`evalBndSpecAndConstM302` on a `regBnd`-generated key. -/
private lemma evalBndSpecAndConstM302_regBnd_eq
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (stFin : D2BuilderState)
    (gamMeta : Array GamMeta302) {den : Int} (hDen : 0 < den)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sb : D2SymBnd) (gL gf1i gf1j : List (Nat × Rat))
    (hGL : gL.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.lShift)
    (hGi : gf1i.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1iShift)
    (hGj : gf1j.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1jShift) :
    let key : BSpecKey302 :=
      ⟨outerToV302 sb.ou, outerToV302 sb.ov, edgeToE302 sb.ek,
       sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, sb.isCut⟩
    let res := evalBndSpecAndConstM302 maps rtb gamMeta 218039432 1000000000 den.toNat M0Q key
    BndSpecWeightsEq res.1 (sb.toBndSpec den (dualTableOf302 maps rtb stFin hIlam)) ∧
    res.2 = (sb.f1jShift - sb.f1iShift) * M0Q := by
  intro key res
  dsimp only [res, evalBndSpecAndConstM302, key]
  rw [sortRatPairs_sumG gamMeta den.toNat gL, hGL,
      sortRatPairs_sumG gamMeta den.toNat gf1i, hGi,
      sortRatPairs_sumG gamMeta den.toNat gf1j, hGj]
  refine ⟨?_, rfl⟩
  simp [BndSpecWeightsEq, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bndSpecOfRatKey, D2SymBnd.toBndSpec, dualTableOf302,
    mkRat_eq_div_int _ hDen, outerToV302, vertToV302]

/-- Construct a `D2BundleCert` carrying `cert.eq8Rows` and `cert.gamEntries` (with dead dummy
bucket DPs) whose `checkD2Bundle = true` holds directly from `K302StrongBundle`, unlocking
`Oracles.OracleAdapter.d2_gamEntry_midpoint_cut_nonneg` cleanly. -/
private noncomputable def mkGamCert302 (cert : K302FullCert) (sb : K302StrongBundle cert) :
    { gc : D2BundleCert //
      checkD2Bundle gc = true ∧
      gc.den = cert.hd.den ∧ gc.eqDen = cert.hd.eqDen ∧
      gc.eq8Rows = cert.eq8Rows ∧ gc.gamEntries = cert.gamEntries ∧
      ∃ hSz : gc.bucketDPs.size = cert.activeBkts.size,
      (∀ (i : Nat) (hi : i < cert.activeBkts.size),
        (gc.bucketDPs[i]'(hSz ▸ hi)).bucket = cert.activeBkts[i]'hi) } := by
  let gc : D2BundleCert := {
    nTarget := cert.hd.nTarget, B := cert.hd.B, K := cert.hd.K
    den := cert.hd.den, eqDen := cert.hd.eqDen
    gMaxCore := cert.hd.gmc, gMaxTip := cert.hd.gmt, gMinMax := cert.hd.gmm
    allowC4 := cert.hd.ac4, allowC6 := cert.hd.ac6
    e1Flag := cert.hd.e1f != 0, flags := cert.hd.flags
    exclBkts := []
    motherTables := #[#[]]
    tableEntries := #[⟨0, []⟩]
    faceBounds := #[], bndOrdBounds := #[], bndCutBounds := #[]
    eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
    bucketDPs := cert.activeBkts.map (fun b => DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP b 0 false)
  }
  have hCheck : checkD2Bundle gc = true := by
    rw [← DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BundleArr_eq]
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BundleArr
    have hB0 : gc.B - (if gc.e1Flag then 1 else 0) = cert.hd.B - cert.hd.e1f := by
      dsimp only [gc]
      have hle := sb.hd_e1_le
      have hcases : cert.hd.e1f = 0 ∨ cert.hd.e1f = 1 := by omega
      rcases hcases with h | h <;> simp [h]
    have hEq8 : allArray gc.eq8Rows (checkD2Eq8Row (gc.B - if gc.e1Flag then 1 else 0) gc.eqDen) = true := by
      rw [hB0]; exact sb.eq8_valid
    have hGam : allArray gc.gamEntries (checkD2GamEntryArr (gc.bucketDPs.map D2BucketDP.bucket) gc.eq8Rows) = true := by
      have hMap : gc.bucketDPs.map D2BucketDP.bucket = cert.activeBkts := by
        dsimp only [gc]; apply Array.ext; · simp
        · intro i hi1 hi2; simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP]
      rw [hMap]; exact sb.gam_valid
    have hTEs : allArray gc.tableEntries (fun te => (DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.materializeD2Table gc.motherTables te).isSome) = true := by
      rw [allArray_iff]; intro i hi
      have hi0 : i = 0 := by simp [gc] at hi; omega
      subst hi0
      rfl
    have hBkts : allArray gc.bucketDPs (checkD2BucketDPArr gc) = true := by
      rw [allArray_iff]; intro i hi
      have hlt : i < cert.activeBkts.size := by simpa [gc] using hi
      have hget : gc.bucketDPs[i]'hi = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP (cert.activeBkts[i]'hlt) 0 false := by
        simp [gc]
      rw [hget, checkD2BucketDPArr_eq]
      exact DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BucketDP_mkDeadBucketDP gc (by simp [gc]) (cert.activeBkts[i]'hlt) 0 false
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨sb.hd_den_pos, sb.hd_eqDen_pos⟩, sb.hd_sum⟩, sb.hd_flags_valid⟩, ⟨⟨⟨hEq8, hGam⟩, hTEs⟩, hBkts⟩⟩
  exact ⟨gc, hCheck, rfl, rfl, rfl, rfl, by simp [gc], fun i hi => by simp [gc, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP]⟩

/-- Permutation equivalence between `bktGams.getD bi []` and `activeGamEntries gc bi`
for any additive `ℚ`-valued function of `D2GamEntry`. -/
private lemma foldl_bktGams_eq_activeGamEntries
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hGamEq : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    (f : D2GamEntry → ℚ) :
    let defGam : D2GamEntry := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    (sb.bktGams.getD bi []).foldl (fun acc gi => acc + f (cert.gamEntries.getD gi defGam)) 0 =
    (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun acc g => acc + f g) 0 := by
  intro defGam
  rw [foldl_add_list_eq_sum, foldl_add_list_eq_sum]
  congr 1
  unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries
  rw [hGamEq]
  let idxs : List Nat := (List.range cert.gamEntries.size).filter (fun j => (cert.gamEntries.getD j defGam).bktIdx == bi)
  have hPerm : (sb.bktGams.getD bi []).Perm idxs := by
    refine (List.perm_ext_iff_of_nodup (sb.gamMeta_spec.bktGams_nodup bi hbi)
      (List.Nodup.filter _ List.nodup_range)).mpr (fun j => ?_)
    rw [sb.gamMeta_spec.bktGams_mem_iff bi hbi j]
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hj, hEq⟩
      exact ⟨hj, by rw [array_getD_eq_getElem _ hj defGam]; exact hEq⟩
    · rintro ⟨hj, hEq⟩
      exact ⟨hj, by rw [array_getD_eq_getElem _ hj defGam] at hEq; exact hEq⟩
  have hMapPerm : ((sb.bktGams.getD bi []).map (fun gi => f (cert.gamEntries.getD gi defGam))).Perm
      (idxs.map (fun gi => f (cert.gamEntries.getD gi defGam))) := hPerm.map _
  have hIdxsMap : idxs.map (fun gi => f (cert.gamEntries.getD gi defGam)) =
      (cert.gamEntries.toList.filter (fun g => g.bktIdx == bi)).map f := by
    have hArr : cert.gamEntries.toList = (List.range cert.gamEntries.size).map (fun j => cert.gamEntries.getD j defGam) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hlt : i < cert.gamEntries.size := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range]
        exact (array_getD_eq_getElem cert.gamEntries hlt defGam).symm
    rw [hArr, List.filter_map]
    simp only [idxs, List.map_map, Function.comp_def]
  rw [hMapPerm.sum_eq, hIdxsMap]

/-! ### Section 5B: `D2BuilderStateFullWF` Propagation, 7 `gam` Shift Equalities, & Atomic Builder Exactness -/

private lemma getIE_fullWF_only {st : D2BuilderState} (h : D2BuilderStateFullWF st) (k : IE302) :
    D2BuilderStateFullWF (st.getIE k).2 := (getIE_fullWF h k).1

private lemma regFace_fullWF_only {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ft : Nat) (c0 c1 c2 : Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    D2BuilderStateFullWF (st.regFace ft c0 c1 c2 gl0).2 := (regFace_fullWF_and_eval h ft c0 c1 c2 gl0).1

private lemma regBnd_fullWF_only {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ou ov : V302) (ekOO : E302) (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    D2BuilderStateFullWF (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2 :=
  (regBnd_exact_key h ou ov ekOO gL gf1i gf1j isCut).1

private lemma buildSooCost302Step_fullWF {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (gLC : List (Nat × Rat))
    (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    (fA bA : List Nat) (cA : List D2CutOption) (ai : Nat) :
    D2BuilderStateFullWF
      (buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i
        (fA, bA, cA, st) ai).2.2.2 := by
  unfold buildSooCost302Step; dsimp only
  cases hE1 : ((st.regFace 2 _ _ _ _).2.regBnd _ _ _ _ _ _ false).2.e1Flag
  · simp only [Bool.not_false, ↓reduceIte]
    exact regBnd_fullWF_only (regFace_fullWF_only h 2 _ _ _ _) _ _ _ _ _ _ false
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact regBnd_fullWF_only (regFace_fullWF_only
      (regBnd_fullWF_only (regFace_fullWF_only h 2 _ _ _ _) _ _ _ _ _ _ false)
      2 _ _ _ _) _ _ _ _ _ _ true

private lemma buildSooCost302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sig : Sig302) (oL oR : V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    D2BuilderStateFullWF
      (buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRadGf1i).2.2.2.2 := by
  unfold buildSooCost302; dsimp only
  cases hg : (sig.g == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hFold : ∀ (oSeq : List V302) (xs : List Nat)
        (acc : List Nat × List Nat × List D2CutOption × D2BuilderState),
        D2BuilderStateFullWF acc.2.2.2 →
        D2BuilderStateFullWF (xs.foldl (buildSooCost302Step gamMeta bktGams bkt
          (svOf302 st0.secTag xyOn sig) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac)
          gLC endRole firstRadGf1i) acc).2.2.2 := by
      intro oSeq xs
      induction xs with
      | nil => intro acc ha; exact ha
      | cons x rest ih =>
        intro acc ha; rcases acc with ⟨fA, bA, cA, st⟩
        exact ih _ (buildSooCost302Step_fullWF ha ..)
    exact hFold _ (List.range sig.g) ([], [], [], st0) h
  · simp only [↓reduceIte]; exact h

private lemma getC2_302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (s1 s2 : Sig302) (oR tau : V302) (sj : Nat) (xyOn : Bool) (glSo1 glSo2 : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2).2.2 := by
  unfold getC2_302; dsimp only
  exact regFace_fullWF_only (regFace_fullWF_only (getIE_fullWF_only h _) 0 _ _ _ _) 3 _ _ _ _

private lemma getC4_302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gT : Nat) (oL oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 := by
  unfold getC4_302; dsimp only
  exact buildSooCost302_fullWF
    (regFace_fullWF_only (regFace_fullWF_only (regFace_fullWF_only
      (regFace_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only h _) _) _)
        0 _ _ _ _) 4 _ _ _ _) 3 _ _ _ _) 3 _ _ _ _) ..

private lemma getC6_302_ies_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (sjt diag : Nat) (xyOn : Bool) (sv1 sv2 svA svB : V302) :
    D2BuilderStateFullWF (getC6_302_ies st0 sjt diag xyOn sv1 sv2 svA svB).2.2.2.2.2 := by
  unfold getC6_302_ies; dsimp only
  cases st0.tieC6Ie
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only h _) _) _) _) _
  · simp only [↓reduceIte]
    exact getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only h _) _) _) _) _

private lemma getC6_302_diag_fullWF {st6 : D2BuilderState} (h : D2BuilderStateFullWF st6)
    (diag : Nat) (sv1 sv2 svA svB : V302) (e12 e1A eAB eB2 eDg : Nat) :
    D2BuilderStateFullWF (getC6_302_diag st6 diag sv1 sv2 svA svB e12 e1A eAB eB2 eDg).2.2 := by
  unfold getC6_302_diag; dsimp only
  cases (diag == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact regFace_fullWF_only (regFace_fullWF_only h 4 _ _ _ _) 4 _ _ _ _
  · simp only [↓reduceIte]; exact regFace_fullWF_only (regFace_fullWF_only h 4 _ _ _ _) 4 _ _ _ _

private lemma getC6_302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gA gB diag : Nat) (oL oM oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 := by
  unfold getC6_302; dsimp only
  exact buildSooCost302_fullWF (buildSooCost302_fullWF
    (regFace_fullWF_only (regFace_fullWF_only (regFace_fullWF_only
      (getC6_302_diag_fullWF (regFace_fullWF_only (getC6_302_ies_fullWF h ..) 0 _ _ _ _) ..)
        3 _ _ _ _) 3 _ _ _ _) 3 _ _ _ _) ..) ..

private lemma emitCand302_fullWF {acc : SectorBuildAcc} (h : D2BuilderStateFullWF acc.2.2.2.2.2.2)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (aj t srcId lCur eCur : Nat) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302)
    (xyOn : Bool) (gLC radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (bk : D2BlockKind) (de dl : Nat) (oBlkL oBlkR : V302)
    (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List D2CutOption)
    (ieb : List Nat) (svb : List V302) (h3B : Bool) :
    D2BuilderStateFullWF
      (emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn gLC radScur
        gAddV h3V acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 := by
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  unfold emitCand302; dsimp only at h ⊢
  by_cases ht : t > 0
  · simp only [ht, ↓reduceIte]
    cases (t == aj - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact buildSooCost302_fullWF h ..
    · simp only [↓reduceIte]; exact buildSooCost302_fullWF h ..
  · simp only [ht, ↓reduceIte]
    cases (t == aj - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [↓reduceIte]; exact h

private lemma foldl_sectorAcc_fullWF {α : Type _} (f : SectorBuildAcc → α → SectorBuildAcc)
    (hf : ∀ acc x, D2BuilderStateFullWF acc.2.2.2.2.2.2 → D2BuilderStateFullWF (f acc x).2.2.2.2.2.2)
    (xs : List α) (acc : SectorBuildAcc) (h : D2BuilderStateFullWF acc.2.2.2.2.2.2) :
    D2BuilderStateFullWF (xs.foldl f acc).2.2.2.2.2.2 := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x rest ih => exact ih (f acc x) (hf acc x h)

private lemma ite_sectorAcc_fullWF {c : Prop} [Decidable c] {a b : SectorBuildAcc}
    (ha : D2BuilderStateFullWF a.2.2.2.2.2.2) (hb : D2BuilderStateFullWF b.2.2.2.2.2.2) :
    D2BuilderStateFullWF (if c then a else b).2.2.2.2.2.2 := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private lemma sectorStepC2_302_fullWF (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    {accB : SectorBuildAcc} (h : D2BuilderStateFullWF accB.2.2.2.2.2.2) :
    D2BuilderStateFullWF (sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t
      remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V accB).2.2.2.2.2.2 := by
  unfold sectorStepC2_302
  refine ite_sectorAcc_fullWF h ?_
  dsimp only
  exact ite_sectorAcc_fullWF h (by apply emitCand302_fullWF; dsimp only; apply getC2_302_fullWF; exact h)

private lemma sectorStepC4_302_fullWF (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    {accC : SectorBuildAcc} (h : D2BuilderStateFullWF accC.2.2.2.2.2.2) :
    D2BuilderStateFullWF (sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
      remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accC).2.2.2.2.2.2 := by
  unfold sectorStepC4_302
  refine ite_sectorAcc_fullWF h ?_
  refine foldl_sectorAcc_fullWF _ (fun accX gT0 haX => ?_) _ _ h
  unfold sectorStepC4Body_302; dsimp only
  refine ite_sectorAcc_fullWF haX ?_
  have h4 := getC4_302_fullWF haX gamMeta bktGams bkt sCur sNxt (gT0 + 1)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY)
    tau sj xyOn gLC glSo1 glSo2 radBlk
  generalize hG4 : getC4_302 accX.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt (gT0 + 1)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY)
    tau sj xyOn gLC glSo1 glSo2 radBlk = r4
  rw [hG4] at h4
  apply emitCand302_fullWF; exact h4

private lemma sectorStepC6_302_fullWF (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    {accD : SectorBuildAcc} (h : D2BuilderStateFullWF accD.2.2.2.2.2.2) :
    D2BuilderStateFullWF (sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
      remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accD).2.2.2.2.2.2 := by
  unfold sectorStepC6_302
  refine ite_sectorAcc_fullWF h ?_
  refine foldl_sectorAcc_fullWF _ (fun accA' gA haA' => ?_) _ _ h
  refine foldl_sectorAcc_fullWF _ (fun accX gB haX => ?_) _ _ haA'
  unfold sectorStepC6B_302; dsimp only
  refine ite_sectorAcc_fullWF haX ?_
  refine foldl_sectorAcc_fullWF _ (fun accY dg haY => ?_) _ _ haX
  unfold sectorStepC6Dg_302; dsimp only
  apply emitCand302_fullWF; dsimp only
  apply getC6_302_fullWF; exact haY

private lemma buildOneSector302Exact_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj : Nat) (tau : V302)
    (sStart sEnd : Sig302) (xyOn : Bool) (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    D2BuilderStateFullWF
      (buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn
        gLC gx0Gl gy0Gl radX radY).2.2.2 := by
  unfold buildOneSector302Exact; dsimp only
  refine foldl_sectorAcc_fullWF _ (fun acc t ha => ?_) (List.range aj) _ h
  rcases acc with ⟨nds, trs, mp, vmp, vlist, curIds, s⟩
  unfold sectorLayer302; dsimp only at ha ⊢
  rw [← Array.foldl_toList]
  refine foldl_sectorAcc_fullWF _ (fun accA srcId haA => ?_) _ _ ha
  unfold sectorStepSrc_302; dsimp only
  refine foldl_sectorAcc_fullWF _ (fun accB sNxt haB => ?_) _ _ haA
  unfold sectorStepSNxt_302; dsimp only
  apply sectorStepC6_302_fullWF
  apply sectorStepC4_302_fullWF
  apply sectorStepC2_302_fullWF
  exact haB

private lemma joinInnerStep302_fullWF {acc : JoinAcc302} (h : D2BuilderStateFullWF acc.2.2.2.2.2)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
    (s0N s1N : Array D2NdKey2) (e0Id e1Id : Nat) :
    D2BuilderStateFullWF
      (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id acc e1Id).2.2.2.2.2 := by
  rcases acc with ⟨fxM, fyM, fXs, fYs, jns, sC⟩
  unfold joinInnerStep302; dsimp only at h ⊢
  cases (!((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
      (!sC.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases fxM.find? _
    · cases fyM.find? _
      · exact buildSooCost302_fullWF (buildSooCost302_fullWF h ..) ..
      · exact buildSooCost302_fullWF h ..
    · cases fyM.find? _
      · exact buildSooCost302_fullWF h ..
      · exact h
  · simp only [↓reduceIte]; exact h

private lemma buildOneBucket302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bi : Nat) (bkt : D2Bucket) :
    D2BuilderStateFullWF (buildOneBucket302 st0 cert gamMeta bktGams bi bkt).2 := by
  unfold buildOneBucket302; dsimp only
  have hFold1 : ∀ (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
      (s0N s1N : Array D2NdKey2) (xs : List Nat) (acc : JoinAcc302) (e0Id : Nat),
      D2BuilderStateFullWF acc.2.2.2.2.2 →
      D2BuilderStateFullWF
        (xs.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc).2.2.2.2.2 := by
    intro eTot portGe3 xyOn sX sY s0N s1N xs; induction xs with
    | nil => intro acc _ ha; exact ha
    | cons _ _ ih => intro acc e0Id ha; exact ih _ e0Id (joinInnerStep302_fullWF ha ..)
  have hFold0 : ∀ (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
      (s0N s1N : Array D2NdKey2) (s0E s1E : Array Nat) (acc : JoinAcc302),
      D2BuilderStateFullWF acc.2.2.2.2.2 →
      D2BuilderStateFullWF (s0E.foldl (fun a e0Id =>
        s1E.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a) acc).2.2.2.2.2 := by
    intro eTot portGe3 xyOn sX sY s0N s1N s0E s1E acc ha
    rw [← Array.foldl_toList]
    revert acc
    induction s0E.toList with
    | nil => intro acc ha; exact ha
    | cons x _ ih =>
      intro acc ha; refine ih _ ?_; dsimp only; rw [← Array.foldl_toList]; exact hFold1 _ _ _ _ _ _ _ s1E.toList acc x ha
  refine hFold0 _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only
  exact buildOneSector302Exact_fullWF (buildOneSector302Exact_fullWF
    (regFace_fullWF_only (regFace_fullWF_only h 1 _ _ _ _) 1 _ _ _ _) ..) ..

private lemma buildAllBucketsByBi302_fullWF
    {cert : K302FullCert} {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)}
    {builtAll : Array D2BuiltBkt} {stFin : D2BuilderState} {bktRangeRev : Array (List Nat)}
    {bi0 : Nat} {ba0 : Array D2BuiltBkt} {st0 : D2BuilderState} {br0 : Array (List Nat)}
    (h0 : D2BuilderStateFullWF st0) (hSz : ba0.size = bi0)
    (hRun : buildAllBucketsByBi302 cert gamMeta bktGams bi0 ba0 st0 br0 =
      some (builtAll, stFin, bktRangeRev)) :
    D2BuilderStateFullWF stFin ∧
    ∀ bi, bi0 ≤ bi → bi < cert.activeBkts.size →
      ∃ stPre, D2BuilderStateFullWF stPre ∧
        D2BuilderStateExt st0 stPre ∧
        D2BuilderStateExt stPre stFin ∧
        (buildOneBucket302 stPre cert gamMeta (bktGams.getD bi []) bi
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).1 = builtAll.getD bi default := by
  induction hrem : cert.activeBkts.size - bi0 generalizing bi0 ba0 st0 br0 with
  | zero =>
    have hge : ¬ bi0 < cert.activeBkts.size := by omega
    unfold buildAllBucketsByBi302 at hRun
    simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl, rfl⟩
    exact ⟨h0, fun bi h1 h2 => by omega⟩
  | succ rem ih =>
    have hlt : bi0 < cert.activeBkts.size := by omega
    unfold buildAllBucketsByBi302 at hRun
    simp only [hlt, ↓reduceIte] at hRun
    generalize hB : buildOneBucket302 st0 cert gamMeta (bktGams.getD bi0 []) bi0
      (cert.activeBkts.getD bi0 ⟨0, 0, 0, 0, 0, 0⟩) = pr at hRun
    rcases pr with ⟨bb, sx'⟩
    dsimp only at hRun
    cases hAud : auditBucketCons302 sx' gamMeta (bktGams.getD bi0 []) bb with
    | false => rw [hAud] at hRun; simp at hRun
    | true =>
      rw [hAud] at hRun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
      have hFull' : D2BuilderStateFullWF sx' := by
        have := buildOneBucket302_fullWF h0 cert gamMeta (bktGams.getD bi0 []) bi0
          (cert.activeBkts.getD bi0 ⟨0, 0, 0, 0, 0, 0⟩)
        rwa [hB] at this
      have hExt1 : D2BuilderStateExt st0 sx' :=
        (buildOneBucket302_wf_eq h0.wf cert gamMeta (bktGams.getD bi0 []) bi0
          (cert.activeBkts.getD bi0 ⟨0, 0, 0, 0, 0, 0⟩) hB).2.1
      have hRec := ih hFull' (by simp [hSz]) hRun (by omega)
      have hExtTail : D2BuilderStateExt sx' stFin := by
        by_cases hNext : bi0 + 1 < cert.activeBkts.size
        · obtain ⟨sp, _, he1, he2, _⟩ := hRec.2 (bi0 + 1) le_rfl hNext
          exact d2BuilderStateExt_trans he1 he2
        · have hge2 : ¬ bi0 + 1 < cert.activeBkts.size := hNext
          unfold buildAllBucketsByBi302 at hRun
          simp only [hge2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
          rcases hRun with ⟨_, rfl, _⟩
          exact d2BuilderStateExt_refl sx'
      have hBaAt : builtAll.getD bi0 default = bb := by
        have hPush : ∀ (k : Nat) (ba : Array D2BuiltBkt) (sx : D2BuilderState) (br : Array (List Nat)),
            bi0 < ba.size → ba.getD bi0 default = bb →
            buildAllBucketsByBi302 cert gamMeta bktGams k ba sx br = some (builtAll, stFin, bktRangeRev) →
            builtAll.getD bi0 default = bb := by
          intro k
          induction hr2 : cert.activeBkts.size - k generalizing k with
          | zero =>
            intro ba sx br _ hEq hC
            unfold buildAllBucketsByBi302 at hC
            simp only [show ¬ k < cert.activeBkts.size by omega, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hC
            rcases hC with ⟨rfl, _, _⟩; exact hEq
          | succ r2 ih2 =>
            intro ba sx br hltBa hEq hC
            unfold buildAllBucketsByBi302 at hC
            simp only [show k < cert.activeBkts.size by omega, ↓reduceIte] at hC
            generalize hBk : buildOneBucket302 sx cert gamMeta (bktGams.getD k []) k
              (cert.activeBkts.getD k ⟨0, 0, 0, 0, 0, 0⟩) = prk at hC
            rcases prk with ⟨bbk, sxk⟩; dsimp only at hC
            split_ifs at hC
            exact ih2 (k + 1) (by omega) (ba.push bbk) sxk _ (by simp; omega)
              (by rw [array_getD_push_lt _ _ _ hltBa, hEq]) hC
        exact hPush (bi0 + 1) (ba0.push bb) sx' _ (by simp [hSz])
          (by rw [← hSz, array_getD_push_eq]) hRun
      refine ⟨hRec.1, fun bi hge hltB => ?_⟩
      by_cases hEq : bi = bi0
      · subst hEq
        exact ⟨st0, h0, d2BuilderStateExt_refl st0, d2BuilderStateExt_trans hExt1 hExtTail,
          by rw [hB, hBaAt]⟩
      · obtain ⟨stPre, hPF, hE1, hE2, hEqB⟩ := hRec.2 bi (by omega) hltB
        exact ⟨stPre, hPF, d2BuilderStateExt_trans hExt1 hE1, hE2, hEqB⟩

private lemma strongBundle_stFin_and_stPre_fullWF {cert : K302FullCert} (sb : K302StrongBundle cert) :
    D2BuilderStateFullWF sb.stFin ∧
    ∀ bi < cert.activeBkts.size,
      ∃ stPre, D2BuilderStateFullWF stPre ∧
        stPre.secTag = hasSecTag cert.hd.flags ∧
        stPre.xySplitReq = hasXySplit cert.hd.flags ∧
        stPre.tieC6Ie = hasTieC6Ie cert.hd.flags ∧
        stPre.keepO3Gb = hasKeepO3Gb cert.hd.flags ∧
        stPre.hasH3 = decide (3 ≤ cert.hd.gmm) ∧
        stPre.e1Flag = (cert.hd.e1f != 0) ∧
        stPre.forbidC200 = cert.hd.fc200 ∧
        stPre.mFrac = M0Q ∧
        D2BuilderStateExt stPre sb.stFin ∧
        (buildOneBucket302 stPre cert sb.gamMeta (sb.bktGams.getD bi []) bi
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).1 = sb.builtAll.getD bi default := by
  obtain ⟨brRev, hAllB⟩ := sb.buildAll_eq
  have hInit := initBuilderState_fullWF (hasSecTag cert.hd.flags) (hasXySplit cert.hd.flags)
    (hasTieC6Ie cert.hd.flags) (hasKeepO3Gb cert.hd.flags) (3 ≤ cert.hd.gmm)
    (cert.hd.e1f != 0) cert.hd.fc200 (mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat)
  have hF := buildAllBucketsByBi302_fullWF hInit (by simp) hAllB
  refine ⟨hF.1, fun bi hbi => ?_⟩
  obtain ⟨stPre, hPF, hE0, hEFin, hEq⟩ := hF.2 bi (Nat.zero_le _) hbi
  refine ⟨stPre, hPF, hE0.secTag_eq, hE0.xySplitReq_eq, hE0.tieC6Ie_eq, hE0.keepO3Gb_eq,
    hE0.hasH3_eq, hE0.e1Flag_eq, hE0.forbidC200_eq, ?_, hEFin, hEq⟩
  rw [hE0.mFrac_eq, sb.hd_uNum, sb.hd_uDen, M0Q_eq_mFrac]

/-! #### Exact 7 `gam` Shift Equalities (`Bridges.SectorDPOnline` ↔ `TwoDeep.AutomatonSpec`) -/

private lemma gamMeta_matches_entry {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (_hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) {gi : Nat} (hgiM : gi ∈ sb.bktGams.getD bi []) :
    let defGam : D2GamEntry := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let gm := sb.gamMeta.getD gi default
    let g := cert.gamEntries.getD gi defGam
    gm.uX = g.uX ∧ gm.uY = g.uY ∧ gm.side = g.side ∧ gm.k = g.k ∧ gm.gInt = g.gInt ∧
    (gm.Ak, gm.B0k, gm.ck) = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g ∧
    gm.wa = (g.wa100 : ℚ) / 100 ∧ gm.wb = (g.wb100 : ℚ) / 100 ∧
    gm.wc = (g.wc100 : ℚ) / 100 ∧ gm.wd = (g.wd100 : ℚ) / 100 ∧
    mkRat gm.gInt cert.hd.den.toNat = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc g := by
  intro defGam gm g
  obtain ⟨hgiLt, _⟩ := (sb.gamMeta_spec.bktGams_mem_iff bi hbi gi).mp hgiM
  have hgEq : g = cert.gamEntries[gi]'hgiLt := array_getD_eq_getElem cert.gamEntries hgiLt defGam
  obtain ⟨row, _, _, hFindArr, hGmEq⟩ := sb.gamMeta_spec.gamMeta_at gi hgiLt
  have hFindList : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.lookupEq8Row gc g.k = some row := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.lookupEq8Row
    rw [hEq8, hgEq]
    simpa [Array.find?_toList] using hFindArr
  have hCoeffs : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g =
      ((row.aNum : ℚ) / (cert.hd.eqDen : ℚ), (row.b0Num : ℚ) / (cert.hd.eqDen : ℚ),
       (row.cNum : ℚ) / (cert.hd.eqDen : ℚ)) := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ
    rw [hFindList, hEqDen]
  have h100 : (0 : Int) < 100 := by omega
  have hmk100 : ∀ n : Nat, mkRat (Int.ofNat n) 100 = (n : ℚ) / 100 := fun n => by
    rw [show (100 : Nat) = (100 : Int).toNat from rfl, mkRat_eq_div_int _ h100]; simp
  dsimp only [gm]
  refine ⟨by rw [hGmEq, hgEq], by rw [hGmEq, hgEq], by rw [hGmEq, hgEq], by rw [hGmEq, hgEq],
    by rw [hGmEq, hgEq], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGmEq, hCoeffs, mkRat_eq_div_int _ sb.hd_eqDen_pos, mkRat_eq_div_int _ sb.hd_eqDen_pos,
        mkRat_eq_div_int _ sb.hd_eqDen_pos]
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq, mkRat_eq_div_int _ sb.hd_den_pos]; unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ; rw [hDen]

private lemma gamMeta_weights_ne_zero {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) {gi : Nat} (hgiM : gi ∈ sb.bktGams.getD bi []) :
    let gm := sb.gamMeta.getD gi default
    gm.wa ≠ 0 ∧ gm.wb ≠ 0 ∧ gm.wc ≠ 0 ∧ gm.wd ≠ 0 := by
  have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgiM
  obtain ⟨hgiLt, _⟩ := (sb.gamMeta_spec.bktGams_mem_iff bi hbi gi).mp hgiM
  have hgV := (allArray_iff cert.gamEntries (checkD2GamEntryArr cert.activeBkts cert.eq8Rows)).mp sb.gam_valid gi hgiLt
  unfold checkD2GamEntryArr at hgV
  have hPos : 0 < (cert.gamEntries[gi]'hgiLt).wa100 ∧ 0 < (cert.gamEntries[gi]'hgiLt).wb100 ∧
      0 < (cert.gamEntries[gi]'hgiLt).wc100 ∧ 0 < (cert.gamEntries[gi]'hgiLt).wd100 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgV
    exact ⟨hgV.1.1.1.1.1.2, hgV.1.1.1.1.2, hgV.1.1.1.2, hgV.1.1.2⟩
  have hgEq : cert.gamEntries.getD gi ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = cert.gamEntries[gi]'hgiLt :=
    array_getD_eq_getElem cert.gamEntries hgiLt _
  dsimp only
  rw [hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hgEq]
  exact ⟨by have := hPos.1; positivity, by have := hPos.2.1; positivity,
    by have := hPos.2.2.1; positivity, by have := hPos.2.2.2; positivity⟩

private lemma gamSdd_fold_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) :
    let (glX, glY) := (sb.bktGams.getD bi []).foldl (fun (gx, gy) gi =>
      let gm := sb.gamMeta.getD gi default
      let m1wb := ratDiv (mkRat (-1) 1) gm.wb
      let p2wb := ratDiv (mkRat 2 1) gm.wb
      let m1wc := ratDiv (mkRat (-1) 1) gm.wc
      let p2wc := ratDiv (mkRat 2 1) gm.wc
      ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
       (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], [])
    let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
      let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
      if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
      else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
      else (acc.1, acc.2.1, acc.2.2 + d)
    (∀ x ∈ glX, x.1 < 3) ∧ (∀ x ∈ glY, x.1 < 3) ∧
    glX.foldl stepF (0, 0, 0) = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ gc bi false ∧
    glY.foldl stepF (0, 0, 0) = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ gc bi true := by
  dsimp only
  let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
    let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
    if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
    else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 + d)
  let defGam : D2GamEntry := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs; induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u; simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]; dsimp only [stepF, add3]; split_ifs <;> ext <;> ring
  have hGen : ∀ (xs : List Nat) (gx0 gy0 : List (Nat × Nat × Rat)),
      (∀ gi ∈ xs, gi ∈ sb.bktGams.getD bi []) →
      (∀ x ∈ gx0, x.1 < 3) → (∀ x ∈ gy0, x.1 < 3) →
      let r := xs.foldl (fun (gx, gy) gi =>
        let gm := sb.gamMeta.getD gi default
        let m1wb := ratDiv (mkRat (-1) 1) gm.wb
        let p2wb := ratDiv (mkRat 2 1) gm.wb
        let m1wc := ratDiv (mkRat (-1) 1) gm.wc
        let p2wc := ratDiv (mkRat 2 1) gm.wc
        ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
         (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) (gx0, gy0)
      (∀ x ∈ r.1, x.1 < 3) ∧ (∀ x ∈ r.2, x.1 < 3) ∧
      r.1.foldl stepF (0, 0, 0) = add3 (gx0.foldl stepF (0, 0, 0))
        (xs.foldl (fun a gi =>
          let gm := sb.gamMeta.getD gi default
          let gq := mkRat gm.gInt cert.hd.den.toNat
          (a.1 + (-1 / gm.wb) * gq, a.2.1 + (2 / gm.wb) * gq, a.2.2 + (2 / gm.wb) * gq)) (0, 0, 0)) ∧
      r.2.foldl stepF (0, 0, 0) = add3 (gy0.foldl stepF (0, 0, 0))
        (xs.foldl (fun a gi =>
          let gm := sb.gamMeta.getD gi default
          let gq := mkRat gm.gInt cert.hd.den.toNat
          (a.1 + (-1 / gm.wc) * gq, a.2.1 + (2 / gm.wc) * gq, a.2.2 + (2 / gm.wc) * gq)) (0, 0, 0)) := by
    intro xs
    have hF3 : ∀ (f : Nat → ℚ × ℚ × ℚ) (ys : List Nat) (u : ℚ × ℚ × ℚ),
        ys.foldl (fun a y => add3 a (f y)) u = add3 u (ys.foldl (fun a y => add3 a (f y)) (0, 0, 0)) := by
      intro f ys; induction ys with
      | nil => intro u; simp [add3]
      | cons y rest ih =>
        intro u; simp only [List.foldl_cons]
        rw [ih (add3 u (f y)), ih (add3 (0, 0, 0) (f y))]; dsimp only [add3]; ext <;> ring
    induction xs with
    | nil => intro gx0 gy0 _ hx hy; exact ⟨hx, hy, by simp [add3], by simp [add3]⟩
    | cons gi rest ih =>
      intro gx0 gy0 hxs hx hy
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi (hxs gi List.mem_cons_self)
      simp only [List.foldl_cons]
      have hx' : ∀ x ∈ (0, gi, ratDiv (mkRat (-1) 1) (sb.gamMeta.getD gi default).wb) ::
          (1, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wb) ::
          (2, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wb) :: gx0, x.1 < 3 := by
        intro x hxM; rcases List.mem_cons.mp hxM with rfl | h1
        · omega
        · rcases List.mem_cons.mp h1 with rfl | h2
          · omega
          · rcases List.mem_cons.mp h2 with rfl | h3
            · omega
            · exact hx x h3
      have hy' : ∀ x ∈ (0, gi, ratDiv (mkRat (-1) 1) (sb.gamMeta.getD gi default).wc) ::
          (1, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wc) ::
          (2, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wc) :: gy0, x.1 < 3 := by
        intro x hyM; rcases List.mem_cons.mp hyM with rfl | h1
        · omega
        · rcases List.mem_cons.mp h1 with rfl | h2
          · omega
          · rcases List.mem_cons.mp h2 with rfl | h3
            · omega
            · exact hy x h3
      have hRec := ih _ _ (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hx' hy'
      refine ⟨hRec.1, hRec.2.1, ?_, ?_⟩
      · rw [hRec.2.2.1]
        simp only [List.foldl_cons]
        rw [hStepAdd gx0 _]
        conv_rhs =>
          rw [hF3 (fun j => let gm := sb.gamMeta.getD j default; let gq := mkRat gm.gInt cert.hd.den.toNat; ((-1 / gm.wb) * gq, (2 / gm.wb) * gq, (2 / gm.wb) * gq)) rest _]
        dsimp only [stepF, add3]
        simp only [ratDiv_eq_div_q _ _ hW.2.1, show mkRat (-1) 1 = (-1 : ℚ) by simp [Rat.mkRat_eq_div],
          show mkRat 2 1 = (2 : ℚ) by simp [Rat.mkRat_eq_div], beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          Bool.false_eq_true]
        ext <;> ring
      · rw [hRec.2.2.2]
        simp only [List.foldl_cons]
        rw [hStepAdd gy0 _]
        conv_rhs =>
          rw [hF3 (fun j => let gm := sb.gamMeta.getD j default; let gq := mkRat gm.gInt cert.hd.den.toNat; ((-1 / gm.wc) * gq, (2 / gm.wc) * gq, (2 / gm.wc) * gq)) rest _]
        dsimp only [stepF, add3]
        simp only [ratDiv_eq_div_q _ _ hW.2.2.1, show mkRat (-1) 1 = (-1 : ℚ) by simp [Rat.mkRat_eq_div],
          show mkRat 2 1 = (2 : ℚ) by simp [Rat.mkRat_eq_div], beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          Bool.false_eq_true]
        ext <;> ring
  have hG := hGen (sb.bktGams.getD bi []) [] [] (fun _ h => h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hFold3 : ∀ (f1 f2 f3 : D2GamEntry → ℚ) (xs : List D2GamEntry),
      xs.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) (0, 0, 0) =
      (xs.foldl (fun a g => a + f1 g) 0, xs.foldl (fun a g => a + f2 g) 0, xs.foldl (fun a g => a + f3 g) 0) := by
    intro f1 f2 f3 xs
    have hA : ∀ (ys : List D2GamEntry) (u : ℚ × ℚ × ℚ),
        ys.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) u =
        (ys.foldl (fun a g => a + f1 g) u.1, ys.foldl (fun a g => a + f2 g) u.2.1, ys.foldl (fun a g => a + f3 g) u.2.2) := by
      intro ys; induction ys with
      | nil => intro u; rfl
      | cons y rest ih => intro u; exact ih _
    exact hA xs (0, 0, 0)
  have hFold3Nat : ∀ (f1 f2 f3 : Nat → ℚ) (xs : List Nat),
      xs.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) (0, 0, 0) =
      (xs.foldl (fun a g => a + f1 g) 0, xs.foldl (fun a g => a + f2 g) 0, xs.foldl (fun a g => a + f3 g) 0) := by
    intro f1 f2 f3 xs
    have hA : ∀ (ys : List Nat) (u : ℚ × ℚ × ℚ),
        ys.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) u =
        (ys.foldl (fun a g => a + f1 g) u.1, ys.foldl (fun a g => a + f2 g) u.2.1, ys.foldl (fun a g => a + f3 g) u.2.2) := by
      intro ys; induction ys with
      | nil => intro u; rfl
      | cons y rest ih => intro u; exact ih _
    exact hA xs (0, 0, 0)
  have hCong : ∀ (f : Nat → ℚ) (h : D2GamEntry → ℚ),
      (∀ gi ∈ sb.bktGams.getD bi [], f gi = h (cert.gamEntries.getD gi defGam)) →
      (sb.bktGams.getD bi []).foldl (fun a gi => a + f gi) 0 =
      (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g => a + h g) 0 := by
    intro f h hEq
    rw [foldl_add_list_eq_sum, List.map_congr_left hEq, ← foldl_add_list_eq_sum]
    exact foldl_bktGams_eq_activeGamEntries hGam hbi h
  refine ⟨hG.1, hG.2.1, ?_, ?_⟩
  · rw [hG.2.2.1]; dsimp only [add3]; simp only [List.foldl_nil, zero_add]
    rw [hFold3Nat]; unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hFold3]
    congr 1
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
    · congr 1
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
  · rw [hG.2.2.2]; dsimp only [add3]; simp only [List.foldl_nil, zero_add]
    rw [hFold3Nat]; unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ
    simp only [↓reduceIte]
    rw [hFold3]
    congr 1
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
    · congr 1
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]

/-- Helper for additive `List (Nat × Rat)` shift foldl matching `activeGamEntries`. -/
private lemma foldl_ratPair_sum_eq_activeGam
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    (xs : List (Nat × Rat)) (fNat : Nat → ℚ) (fEnt : D2GamEntry → ℚ)
    (hXs : xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      (sb.bktGams.getD bi []).foldl (fun a gi => a + fNat gi) 0)
    (hCong : ∀ gi ∈ sb.bktGams.getD bi [], fNat gi = fEnt (cert.gamEntries.getD gi ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) :
    xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g => a + fEnt g) 0 := by
  rw [hXs, foldl_add_list_eq_sum, List.map_congr_left hCong, ← foldl_add_list_eq_sum]
  exact foldl_bktGams_eq_activeGamEntries hGam hbi fEnt

private lemma gam_sector_shifts_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let bg := sb.bktGams.getD bi []
    let sumP (xs : List (Nat × Rat)) : ℚ :=
      xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1)
    let m2 := M0Q * M0Q
    let gL0 := bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
    let gL1 := bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
    let gx0Gl := if bkt.gX == 0 then bg.map fun gi => (gi, ratDiv (mkRat 4 1) (sb.gamMeta.getD gi default).wa) else []
    let gy0Gl := if bkt.gY == 0 then bg.map fun gi => (gi, ratDiv (mkRat 4 1) (sb.gamMeta.getD gi default).wd) else []
    let radX := if bkt.gX == 0 && bkt.L0 ≥ 1 then
      bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * M0Q * gm.ck) else none else []
    let radY := if bkt.gY == 0 && bkt.L1 ≥ 1 then
      bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * M0Q * gm.ck) else none else []
    sumP gL0 = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi false ∧
    sumP gL1 = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi true ∧
    sumP gx0Gl = (if bkt.gX == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi false else 0) ∧
    sumP gy0Gl = (if bkt.gY == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi true else 0) ∧
    sumP radX = (if bkt.gX == 0 && decide (1 ≤ bkt.L0) then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0) ∧
    sumP radY = (if bkt.gY == 0 && decide (1 ≤ bkt.L1) then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0) := by
  intro bkt bg sumP m2 gL0 gL1 gx0Gl gy0Gl radX radY
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hM4 : mkRat (-4) 1 = (-4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hP4 : mkRat 4 1 = (4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hFM : ∀ (pred : Nat → Bool) (cf : Nat → Rat) (xs : List Nat),
      (∀ gi, pred gi = false → cf gi = 0 → True) →
      sumP (xs.filterMap fun gi => if pred gi then some (gi, cf gi) else none) =
      xs.foldl (fun a gi => a + if pred gi then cf gi * mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat else 0) 0 := by
    intro pred cf xs _
    dsimp only [sumP]; rw [hZero, foldl_add_list_eq_sum, foldl_add_list_eq_sum, zero_add, zero_add]
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases hp : pred x
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]
  have hMap : ∀ (cf : Nat → Rat) (xs : List Nat),
      sumP (xs.map fun gi => (gi, cf gi)) =
      xs.foldl (fun a gi => a + cf gi * mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat) 0 := by
    intro cf xs
    dsimp only [sumP]; rw [hZero, foldl_add_list_eq_sum, foldl_add_list_eq_sum, List.map_map]
    rfl
  have hFoldIte : ∀ (p : D2GamEntry → Bool) (f : D2GamEntry → ℚ) (xs : List D2GamEntry),
      xs.foldl (fun a g => if p g then a + f g else a) 0 =
      xs.foldl (fun a g => a + if p g then f g else 0) 0 := by
    intro p f xs
    have hGen : ∀ (ys : List D2GamEntry) (u : ℚ),
        ys.foldl (fun a g => if p g then a + f g else a) u =
        ys.foldl (fun a g => a + if p g then f g else 0) u := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons y rest ih =>
        intro u; simp only [List.foldl_cons]
        cases p y <;> simp [ih]
    exact hGen xs 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hFoldIte]
    refine foldl_ratPair_sum_eq_activeGam hGam hbi gL0 _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
    have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
    have hAk : (sb.gamMeta.getD gi default).Ak = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).1 := congrArg Prod.fst hm.2.2.2.2.2.1
    rw [hm.2.2.1, hM4, hm.2.2.2.2.2.2.2.2.2.2, hAk]
    cases hS : ((cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩).side == 0)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).1
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [Bool.true_and, bne, hNe, Bool.not_false, ↓reduceIte, m2]; ring
  · unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ
    simp only [↓reduceIte]
    rw [hFoldIte]
    refine foldl_ratPair_sum_eq_activeGam hGam hbi gL1 _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
    have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
    have hAk : (sb.gamMeta.getD gi default).Ak = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).1 := congrArg Prod.fst hm.2.2.2.2.2.1
    rw [hm.2.2.1, hM4, hm.2.2.2.2.2.2.2.2.2.2, hAk]
    cases hS : ((cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩).side == 1)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).1
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [Bool.true_and, bne, hNe, Bool.not_false, ↓reduceIte, m2]; ring
  · dsimp only [gx0Gl]
    cases hg0 : (bkt.gX == 0)
    · simp [sumP, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ; simp only [Bool.false_eq_true, ↓reduceIte]
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hMap _ bg) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi hgi
      rw [ratDiv_eq_div_q _ _ hW.1, hP4, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
  · dsimp only [gy0Gl]
    cases hg0 : (bkt.gY == 0)
    · simp [sumP, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ; simp only [↓reduceIte]
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hMap _ bg) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi hgi
      rw [ratDiv_eq_div_q _ _ hW.2.2.2, hP4, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
  · dsimp only [radX]
    cases hc : (bkt.gX == 0 && decide (1 ≤ bkt.L0))
    · simp only [Bool.false_eq_true, ↓reduceIte, sumP, List.foldl_nil, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hM4, hm.2.2.2.2.2.2.2.2.2.2, hCk]
      set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).2.2
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [bne, hNe, Bool.not_false, ↓reduceIte]
  · dsimp only [radY]
    cases hc : (bkt.gY == 0 && decide (1 ≤ bkt.L1))
    · simp only [Bool.false_eq_true, ↓reduceIte, sumP, List.foldl_nil, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hM4, hm.2.2.2.2.2.2.2.2.2.2, hCk]
      set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).2.2
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [bne, hNe, Bool.not_false, ↓reduceIte]

private lemma gam_port_soo_shifts_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) (isY : Bool) (g ai : Nat) (hgPos : 0 < g) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let bg := sb.bktGams.getD bi []
    let role : Nat := if isY then 1 else 0
    let m2 := M0Q * M0Q
    let glL : List (Nat × Nat × Rat) := bg.foldl (fun acc gi =>
      let gm := sb.gamMeta.getD gi default
      let uHere := if role == 0 then gm.uX else gm.uY
      let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
      if uHere < g && ai == uHere then (2, gi, cw) :: acc
      else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc
      else acc) []
    let bndP := bg.foldl (fun (glA, giA, gjA) gi =>
      let gm := sb.gamMeta.getD gi default
      let uHere := if role == 0 then gm.uX else gm.uY
      let inArc :=
        if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
        else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
      let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
      if gm.ck.num == 0 then (glA', giA, gjA)
      else
        let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA else giA
        let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4 1) * M0Q * gm.ck) :: gjA else gjA
        let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
        let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
        (glA', giA3, gjA1)) ([], [], [])
    let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
      let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
      if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
      else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
      else (acc.1, acc.2.1, acc.2.2 + d)
    let sumP (xs : List (Nat × Rat)) : ℚ :=
      xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1)
    (∀ x ∈ glL, x.1 < 3) ∧
    glL.foldl stepF (0, 0, 0) =
      (0, (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY g ai).1,
          (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY g ai).2) ∧
    sumP bndP.1 = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY ai ∧
    sumP bndP.2.1 = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY g ai).1 ∧
    sumP bndP.2.2 = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY g ai).2 := by
  intro bkt bg role m2 glL bndP stepF sumP
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hM4 : mkRat (-4) 1 = (-4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hP4 : mkRat 4 1 = (4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hAiEq : (ai == g - 1) = (ai + 1 == g) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs; induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u; simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]; dsimp only [stepF, add3]; split_ifs <;> ext <;> ring
  have hSumCons : ∀ (gi : Nat) (cf : Rat) (xs : List (Nat × Rat)),
      sumP ((gi, cf) :: xs) = cf * mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat + sumP xs := by
    intro gi cf xs; dsimp only [sumP]; rw [hZero, foldl_add_list_eq_sum, foldl_add_list_eq_sum]; simp
  have hGlRec : ∀ (xs : List Nat) (acc0 : List (Nat × Nat × Rat)),
      (∀ gi ∈ xs, gi ∈ bg) →
      (∀ x ∈ acc0, x.1 < 3) →
      let out := xs.foldl (fun acc gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
        if uHere < g && ai == uHere then (2, gi, cw) :: acc
        else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc
        else acc) acc0
      (∀ x ∈ out, x.1 < 3) ∧
      out.foldl stepF (0, 0, 0) = add3 (acc0.foldl stepF (0, 0, 0))
        (0,
         xs.foldl (fun a gi =>
           let gm := sb.gamMeta.getD gi default
           let uHere := if role == 0 then gm.uX else gm.uY
           let cw := (4 : ℚ) / (if role == 0 then gm.wa else gm.wd)
           let gq := mkRat gm.gInt cert.hd.den.toNat
           a + if !(uHere < g && ai == uHere) && (uHere == g && ai + 1 == g) then cw * gq else 0) 0,
         xs.foldl (fun a gi =>
           let gm := sb.gamMeta.getD gi default
           let uHere := if role == 0 then gm.uX else gm.uY
           let cw := (4 : ℚ) / (if role == 0 then gm.wa else gm.wd)
           let gq := mkRat gm.gInt cert.hd.den.toNat
           a + if uHere < g && ai == uHere then cw * gq else 0) 0) := by
    intro xs; induction xs with
    | nil => intro acc0 _ hA; exact ⟨hA, by simp [add3]⟩
    | cons gi rest ih =>
      intro acc0 hxs hA
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi (hxs gi List.mem_cons_self)
      have hWRole : (if role == 0 then (sb.gamMeta.getD gi default).wa else (sb.gamMeta.getD gi default).wd) ≠ 0 := by
        cases isY <;> dsimp [role] <;> [exact hW.1; exact hW.2.2.2]
      simp only [List.foldl_cons]
      have hAdd1 : ∀ (f : Nat → ℚ) (u : ℚ), rest.foldl (fun a j => a + f j) u = u + rest.foldl (fun a j => a + f j) 0 := by
        intro f u; rw [foldl_add_list_eq_sum, foldl_add_list_eq_sum]; simp only [zero_add]
      set gm := sb.gamMeta.getD gi default
      set uHere := if role == 0 then gm.uX else gm.uY
      cases h1 : (decide (uHere < g) && (ai == uHere))
      · cases h2 : ((uHere == g) && (ai == g - 1))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hR := ih acc0 (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hA
          refine ⟨hR.1, ?_⟩
          rw [hR.2, hAdd1 _ (0 + _), hAdd1 _ (0 + _)]
          have h2' : ((uHere == g) && (ai + 1 == g)) = false := by simpa [hAiEq] using h2
          dsimp only [add3]
          simp only [h2', Bool.false_eq_true, Bool.and_false, ↓reduceIte]
          ext <;> ring
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hA' : ∀ x ∈ (1, gi, ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)) :: acc0, x.1 < 3 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hr
            · dsimp only; omega
            · exact hA x hr
          have hR := ih _ (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hA'
          refine ⟨hR.1, ?_⟩
          rw [hR.2]; simp only [List.foldl_cons]
          rw [hStepAdd acc0 _, hAdd1 _ (0 + _), hAdd1 _ (0 + _)]
          dsimp only [stepF, add3]
          have h2' : ((uHere == g) && (ai + 1 == g)) = true := by simpa [hAiEq] using h2
          simp only [h2', Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            show (1 == 0) = false from rfl, beq_self_eq_true, ratDiv_eq_div_q _ _ hWRole, hP4]
          ext <;> ring
      · simp only [↓reduceIte]
        have hA' : ∀ x ∈ (2, gi, ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)) :: acc0, x.1 < 3 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hr
          · dsimp only; omega
          · exact hA x hr
        have hR := ih _ (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hA'
        refine ⟨hR.1, ?_⟩
        rw [hR.2]; simp only [List.foldl_cons]
        rw [hStepAdd acc0 _, hAdd1 _ (0 + _), hAdd1 _ (0 + _)]
        dsimp only [stepF, add3]
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          ratDiv_eq_div_q _ _ hWRole, hP4]
        ext <;> ring
  have hBndRec : ∀ (xs : List Nat) (aL aI aJ : List (Nat × Rat)),
      let out := xs.foldl (fun (glA, giA, gjA) gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let inArc :=
          if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
          else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
        let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
        if gm.ck.num == 0 then (glA', giA, gjA)
        else
          let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA else giA
          let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4 1) * M0Q * gm.ck) :: gjA else gjA
          let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
            (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
          let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
            (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
          (glA', giA3, gjA1)) (aL, aI, aJ)
      sumP out.1 = sumP aL + xs.foldl (fun a gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                     else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
        let gq := mkRat gm.gInt cert.hd.den.toNat
        a + if inArc then (-4 * M0Q ^ 2 * gm.Ak) * gq else 0) 0 ∧
      sumP out.2.1 = sumP aI + xs.foldl (fun a gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let t := 4 * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat
        a + ((if uHere < g && ai == uHere then -t else 0) +
             (if bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0 then -t else 0) +
             (if bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0 then -t else 0))) 0 ∧
      sumP out.2.2 = sumP aJ + xs.foldl (fun a gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let t := 4 * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat
        a + if !(uHere < g && ai == uHere) && (uHere == g && ai + 1 == g) then t else 0) 0 := by
    intro xs; induction xs with
    | nil => intro aL aI aJ; exact ⟨by simp, by simp, by simp⟩
    | cons gi rest ih =>
      intro aL aI aJ
      rw [List.foldl_cons]
      set gm := sb.gamMeta.getD gi default
      set uHere := if role == 0 then gm.uX else gm.uY
      set inArc := if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                   else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))
      have hHead :
          (match (aL, aI, aJ) with
          | (glA, giA, gjA) =>
            let gm := sb.gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let inArc :=
              if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
              else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
            let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
            if gm.ck.num == 0 then (glA', giA, gjA)
            else
              let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA else giA
              let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * M0Q * gm.ck) :: gjA else gjA
              let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
                (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
              let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
                (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
              (glA', giA3, gjA1)) =
          (let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL
           if gm.ck.num == 0 then (glA', aI, aJ)
           else
             let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: aI else aI
             let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * M0Q * gm.ck) :: aJ else aJ
             let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
               (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
             let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
               (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
             (glA', giA3, gjA1)) := by
        dsimp only
        have hDec : decide (if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                            else (if gm.side == 0 then ai < uHere else ai ≥ uHere)) = inArc := by
          change decide _ = if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                            else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))
          cases (role == 0) <;> cases (gm.side == 0) <;> simp
        simp only [show sb.gamMeta.getD gi default = gm from rfl,
          show (if (role == 0) = true then gm.uX else gm.uY) = uHere from rfl, hDec]
      rw [hHead]
      have hAdd1 : ∀ (f : Nat → ℚ) (u : ℚ), rest.foldl (fun a j => a + f j) u = u + rest.foldl (fun a j => a + f j) 0 := by
        intro f u; rw [foldl_add_list_eq_sum, foldl_add_list_eq_sum]; simp only [zero_add]
      have hRec := ih
      have hR1 : (role == 1) = isY := by cases isY <;> rfl
      have hR0 : (role == 0) = !isY := by cases isY <;> rfl
      have hSub : ∀ (uHere : Nat), (uHere < g && ai == uHere) = true → (uHere == g && ai + 1 == g) = false := by
        intro u h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        simp [Nat.ne_of_lt h.1]
      have hLStep : sumP (if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL) =
          sumP aL + (if inArc then (-4 * M0Q ^ 2 * gm.Ak) * mkRat gm.gInt cert.hd.den.toNat else 0) := by
        cases hIA : inArc
        · simp
        · by_cases hN : gm.Ak.num == 0
          · have h0 : gm.Ak = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp hN)
            simp only [h0, Rat.num_zero, beq_self_eq_true, bne, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]
          · have hne : (gm.Ak.num != 0) = true := by
              simp only [bne, Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr hN
            simp only [hne, Bool.and_self, ↓reduceIte, hSumCons, hM4, m2]; ring
      have hr0 := ih (if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL) aI aJ
      by_cases hCk0 : (gm.ck.num == 0) = true
      · have h0 : gm.ck = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp hCk0)
        rw [ite_eq_left hCk0]
        refine ⟨?_, ?_, ?_⟩
        · rw [hr0.1, hLStep]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          have hIAEq : (inArc = true) ↔
              (if (role == 0) = true then if (gm.side == 0) = true then ai ≥ uHere else ai < uHere
               else if (gm.side == 0) = true then ai < uHere else ai ≥ uHere) := by
            change (if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                    else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))) = true ↔ _
            cases (role == 0) <;> cases (gm.side == 0) <;> simp
          simp only [hIAEq]; ring
        · rw [hr0.2.1]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          rw [show (sb.gamMeta.getD gi default).ck = gm.ck from rfl, h0]; simp
        · rw [hr0.2.2]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          rw [show (sb.gamMeta.getD gi default).ck = gm.ck from rfl, h0]; simp
      · rw [ite_eq_right hCk0]
        set giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: aI else aI
        set gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * M0Q * gm.ck) :: aJ else aJ
        set giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
        set giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
        have hr := ih (if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL) giA3 gjA1
        refine ⟨?_, ?_, ?_⟩
        · rw [hr.1, hLStep]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          have hIAEq : (inArc = true) ↔
              (if (role == 0) = true then if (gm.side == 0) = true then ai ≥ uHere else ai < uHere
               else if (gm.side == 0) = true then ai < uHere else ai ≥ uHere) := by
            change (if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                    else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))) = true ↔ _
            cases (role == 0) <;> cases (gm.side == 0) <;> simp
          simp only [hIAEq]; ring
        · rw [hr.2.1]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          have hSumIte : ∀ (c : Bool) (cf : Rat) (l : List (Nat × Rat)),
              sumP (if c then (gi, cf) :: l else l) =
              sumP l + if c then cf * mkRat gm.gInt cert.hd.den.toNat else 0 := by
            intro c cf l; cases c
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            · simp only [↓reduceIte, hSumCons]
              rw [show sb.gamMeta.getD gi default = gm from rfl]; ring
          dsimp only [giA3, giA2, giA1]
          rw [hSumIte, hSumIte, hSumIte, hM4]
          have hR1' : (role == 1) = isY := hR1
          have hR0' : (role == 0) = !isY := hR0
          have hSwap : ∀ (c : Bool),
              (if c = true then (-4 : ℚ) * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat else 0) =
              (if c = true then -(4 * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat) else 0) := by
            intro c; cases c
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]; ring
          simp only [hSwap]
          have hG1 : ((bkt.gX == 0 && bkt.L0 == 0 && (role == 1) && ai == 0)) =
              (bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0) := by rw [hR1']
          have hG2 : ((bkt.gY == 0 && bkt.L1 == 0 && (role == 0) && ai == 0)) =
              (bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0) := by rw [hR0']
          rw [hG1, hG2]
          have hU : (if (role == 0) = true then (sb.gamMeta.getD gi default).uX
                     else (sb.gamMeta.getD gi default).uY) = uHere := rfl
          have hC : (sb.gamMeta.getD gi default).ck = gm.ck := rfl
          have hG : (sb.gamMeta.getD gi default).gInt = gm.gInt := rfl
          simp only [hU, hC, hG]
          by_cases c1 : (decide (uHere < g) && (ai == uHere)) = true <;>
          by_cases c2 : (bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0) = true <;>
          by_cases c3 : (bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0) = true <;>
          simp only [c1, c2, c3, ↓reduceIte] <;> ring
        · rw [hr.2.2]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          dsimp only [gjA1]
          have hLhsGm : (if (role == 0) = true then (sb.gamMeta.getD gi default).uX
                         else (sb.gamMeta.getD gi default).uY) = uHere := rfl
          by_cases h1 : (decide (uHere < g) && (ai == uHere)) = true
          · have h2F := hSub uHere h1
            have h2F' : ((uHere == g) && (ai == g - 1)) = false := by simpa [hAiEq] using h2F
            rw [ite_eq_right (by rw [h2F']; simp only [Bool.false_eq_true, not_false_eq_true])]
            rw [ite_eq_right (by rw [hLhsGm, h1]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, not_false_eq_true])]
            simp only [zero_add, add_zero]
          · have h1F : (decide (uHere < g) && (ai == uHere)) = false := Bool.eq_false_iff.mpr h1
            by_cases h2 : ((uHere == g) && (ai == g - 1)) = true
            · have h2' : ((uHere == g) && (ai + 1 == g)) = true := by simpa [hAiEq] using h2
              rw [ite_eq_left h2, ite_eq_left (by rw [hLhsGm, h1F, h2']; rfl)]
              rw [hSumCons, show sb.gamMeta.getD gi default = gm from rfl, hP4]; ring
            · have h2F : ((uHere == g) && (ai == g - 1)) = false := Bool.eq_false_iff.mpr h2
              have h2' : ((uHere == g) && (ai + 1 == g)) = false := by simpa [hAiEq] using h2F
              rw [ite_eq_right (by rw [h2F]; simp only [Bool.false_eq_true, not_false_eq_true])]
              rw [ite_eq_right (by rw [hLhsGm, h1F, h2']; simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, not_false_eq_true])]
              simp only [zero_add, add_zero]
  have hGl := hGlRec bg [] (fun _ h => h) (fun _ h => by cases h)
  have hBnd := hBndRec bg [] [] []
  have hCong : ∀ (f : Nat → ℚ) (h : D2GamEntry → ℚ),
      (∀ gi ∈ bg, f gi = h (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)) →
      bg.foldl (fun a gi => a + f gi) 0 =
      (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g => a + h g) 0 := by
    intro f h hEq
    rw [foldl_add_list_eq_sum, List.map_congr_left hEq, ← foldl_add_list_eq_sum]
    exact foldl_bktGams_eq_activeGamEntries hGam hbi h
  have hRole0 : (role == 0) = !isY := by cases isY <;> rfl
  have hFold2 : ∀ (f1 f2 : D2GamEntry → ℚ) (xs : List D2GamEntry),
      xs.foldl (fun (a : ℚ × ℚ) g => (a.1 + f1 g, a.2 + f2 g)) (0, 0) =
      (xs.foldl (fun a g => a + f1 g) 0, xs.foldl (fun a g => a + f2 g) 0) := by
    intro f1 f2 xs
    have hA : ∀ (ys : List D2GamEntry) (u : ℚ × ℚ),
        ys.foldl (fun (a : ℚ × ℚ) g => (a.1 + f1 g, a.2 + f2 g)) u =
        (ys.foldl (fun a g => a + f1 g) u.1, ys.foldl (fun a g => a + f2 g) u.2) := by
      intro ys; induction ys with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
    exact hA xs (0, 0)
  have hSoPortSplit : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY g ai =
      ((DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let uH := if isY then gr.uY else gr.uX
          let w : ℚ := if isY then (gr.wd100 : ℚ) / 100 else (gr.wa100 : ℚ) / 100
          a + if !(uH < g && ai == uH) && (uH == g && ai + 1 == g) then (4 / w) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr else 0) 0,
       (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let uH := if isY then gr.uY else gr.uX
          let w : ℚ := if isY then (gr.wd100 : ℚ) / 100 else (gr.wa100 : ℚ) / 100
          a + if uH < g && ai == uH then (4 / w) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr else 0) 0) := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ
    rw [← hFold2]
    congr 1; funext acc gr; dsimp only
    by_cases h1 : ((if isY then gr.uY else gr.uX) < g && (ai == if isY then gr.uY else gr.uX)) = true
    · simp [h1]
    · by_cases h2 : ((if isY then gr.uY else gr.uX) == g && (ai + 1 == g)) = true <;> simp [h1, h2]
  have hRadSplit : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY g ai =
      ((DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let t := 4 * M0Q * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc gr).2.2 * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr
          let uH := if isY then gr.uY else gr.uX
          a + ((if uH < g && ai == uH then -t else 0) +
               (if bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0 then -t else 0) +
               (if bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0 then -t else 0))) 0,
       (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let t := 4 * M0Q * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc gr).2.2 * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr
          let uH := if isY then gr.uY else gr.uX
          a + if !(uH < g && ai == uH) && (uH == g && ai + 1 == g) then t else 0) 0) := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ
    rw [← hFold2]
    congr 1; funext acc gr; dsimp only
    by_cases h1 : ((if isY then gr.uY else gr.uX) < g && (ai == if isY then gr.uY else gr.uX)) = true <;>
    by_cases h2 : ((if isY then gr.uY else gr.uX) == g && (ai + 1 == g)) = true <;>
    by_cases h3 : (bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0) = true <;>
    by_cases h4 : (bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0) = true <;>
    simp only [h1, h2, h3, h4, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte] <;> exact Prod.ext (by ring) (by ring)
  refine ⟨hGl.1, ?_, ?_, ?_, ?_⟩
  · rw [hGl.2, hSoPortSplit]; dsimp only [add3]; simp only [List.foldl_nil, zero_add]
    congr 1; congr 1
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.1, hm.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
        cases isY <;> simp [role]
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.1, hm.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
        cases isY <;> simp [role]
  · rw [hBnd.1]; simp only [sumP, List.foldl_nil, hZero, zero_add]
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ
    have hFI : ∀ (p : D2GamEntry → Bool) (f : D2GamEntry → ℚ) (xs : List D2GamEntry),
        xs.foldl (fun a g => if p g then a + f g else a) 0 =
        xs.foldl (fun a g => a + if p g then f g else 0) 0 := by
      intro p f xs
      have hG : ∀ (ys : List D2GamEntry) (u : ℚ),
          ys.foldl (fun a g => if p g then a + f g else a) u =
          ys.foldl (fun a g => a + if p g then f g else 0) u := by
        intro ys; induction ys with | nil => intro _; rfl | cons y _ ih => intro _; simp only [List.foldl_cons]; cases p y <;> simp [ih]
      exact hG xs 0
    rw [hFI]
    exact hCong _ _ fun gi hgi => by
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hAk : (sb.gamMeta.getD gi default).Ak = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).1 := congrArg Prod.fst hm.2.2.2.2.2.1
      rw [hm.1, hm.2.1, hm.2.2.1, hAk, hm.2.2.2.2.2.2.2.2.2.2]
      cases isY <;> simp [role, ge_iff_le]
  · rw [hBnd.2.1, hRadSplit]; simp only [sumP, List.foldl_nil, hZero, zero_add]
    exact hCong _ _ fun gi hgi => by
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hm.1, hm.2.1, hCk, hm.2.2.2.2.2.2.2.2.2.2]
      cases isY <;> simp [role]
  · rw [hBnd.2.2, hRadSplit]; simp only [sumP, List.foldl_nil, hZero, zero_add]
    exact hCong _ _ fun gi hgi => by
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hm.1, hm.2.1, hCk, hm.2.2.2.2.2.2.2.2.2.2]
      cases isY <;> simp [role]

private lemma gam_b0Sum_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) :
    (sb.bktGams.getD bi []).foldl (fun a gi =>
      let gm := sb.gamMeta.getD gi default
      a + (mkRat (-4) 1) * (M0Q * M0Q) * gm.B0k * mkRat gm.gInt cert.hd.den.toNat) (mkRat 0 1) =
    (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g =>
      a + (-4 * M0Q ^ 2 * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g).2.1) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc g) 0 := by
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hM4 : mkRat (-4) 1 = (-4 : ℚ) := by simp [Rat.mkRat_eq_div]
  rw [hZero, foldl_add_list_eq_sum]
  rw [List.map_congr_left (fun gi hgi => show
      (mkRat (-4) 1) * (M0Q * M0Q) * (sb.gamMeta.getD gi default).B0k *
        mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat =
      (-4 * M0Q ^ 2 * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).2.1) *
        DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩) by
    have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
    have hB0 : (sb.gamMeta.getD gi default).B0k = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.1 :=
      congrArg (fun t => t.2.1) hm.2.2.2.2.2.1
    rw [hM4, hB0, hm.2.2.2.2.2.2.2.2.2.2]; ring)]
  rw [← foldl_add_list_eq_sum]
  exact foldl_bktGams_eq_activeGamEntries (sb := sb) hGam hbi
    (fun g => (-4 * M0Q ^ 2 * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g).2.1) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc g)

/-! #### Exact Atom-Matching Predicates at `stFin` & Atomic Builder Soundness (`SOO`, `C2`, `C4`, `C6`) -/

private def FaceIdxMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (fi : Nat) (sf : D2SymFace) : Prop :=
  fi < stFin.fList.size ∧
  FaceSpecPermEquiv
    (evalFaceSpec302 maps rtb gamMeta den.toNat (stFin.fList.getD fi default))
    (sf.toFaceSpec den (dualTableOf302 maps rtb stFin hIlam))

private def BndIdxMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (bi' : Nat) (sb : D2SymBnd) : Prop :=
  bi' < stFin.bList.size ∧
  (stFin.bList.getD bi' default).isCut = sb.isCut ∧
  let res := evalBndSpecAndConstM302 maps rtb gamMeta 218039432 1000000000 den.toNat M0Q (stFin.bList.getD bi' default)
  BndSpecWeightsEq res.1 (sb.toBndSpec den (dualTableOf302 maps rtb stFin hIlam)) ∧
  res.2 = (sb.f1jShift - sb.f1iShift) * M0Q

private def CutOptMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (co : D2CutOption) (sc : D2SymFace × D2SymBnd × D2SymFace × D2SymBnd) : Prop :=
  FaceIdxMatches stFin maps rtb gamMeta den hIlam co.ordFaceIdx sc.1 ∧
  BndIdxMatches stFin maps rtb gamMeta den hIlam co.ordBndIdx sc.2.1 ∧
  FaceIdxMatches stFin maps rtb gamMeta den hIlam co.cutFaceIdx sc.2.2.1 ∧
  BndIdxMatches stFin maps rtb gamMeta den hIlam co.cutBndIdx sc.2.2.2

private def FanMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (fs bs : List Nat) (cs : List D2CutOption) (sp : D2SymFanSpec) : Prop :=
  List.Forall₂ (FaceIdxMatches stFin maps rtb gamMeta den hIlam) fs sp.faces ∧
  List.Forall₂ (BndIdxMatches stFin maps rtb gamMeta den hIlam) bs sp.bnds ∧
  List.Forall₂ (CutOptMatches stFin maps rtb gamMeta den hIlam) cs sp.cutOpts

private def TransMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (tr : D2RawTrans) (sp : D2SymStepSpec) : Prop :=
  tr.bk = sp.blockKind ∧
  List.Forall₂ (FaceIdxMatches stFin maps rtb gamMeta den hIlam) tr.fs.toList sp.faces ∧
  List.Forall₂ (BndIdxMatches stFin maps rtb gamMeta den hIlam) tr.bs.toList sp.bnds ∧
  List.Forall₂ (CutOptMatches stFin maps rtb gamMeta den hIlam) tr.cs.toList sp.cutOpts ∧
  tr.ies.foldl (fun a ei => a + rtb.ilamA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) 0 +
    tr.svsP.foldl (fun a sv => a - 2 * rtb.pA.getD ((maps.vIdxMap.find? sv).getD 0) 0) 0 =
    sp.piAngleNum (dualTableOf302 maps rtb stFin hIlam)

private lemma regFace_matches_symFace
    {st stFin : D2BuilderState} (hSt : D2BuilderStateFullWF st) (hFin : D2BuilderStateFullWF stFin)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (gamMeta : Array GamMeta302)
    {den : Int} (hDen : 0 < den) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (ft : Nat) (cn0 cn1 cn2 : Corner302) (gl0 : List (Nat × Nat × Rat))
    (hExt : D2BuilderStateExt (st.regFace ft cn0 cn1 cn2 gl0).2 stFin)
    (sf : D2SymFace)
    (hv0 : cn0.v = vertToV302 sf.c0.vert) (hek0 : cn0.ek = sf.c0.ek.map edgeToE302) (hsgn0 : cn0.sgn = sf.c0.ekSgn)
    (hie0 : match sf.c0.ie, cn0.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False)
    (hies0 : cn0.ies = sf.c0.ieSgn)
    (hv1 : cn1.v = vertToV302 sf.c1.vert) (hek1 : cn1.ek = sf.c1.ek.map edgeToE302) (hsgn1 : cn1.sgn = sf.c1.ekSgn)
    (hie1 : match sf.c1.ie, cn1.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False)
    (hies1 : cn1.ies = sf.c1.ieSgn)
    (hv2 : cn2.v = vertToV302 sf.c2.vert) (hek2 : cn2.ek = sf.c2.ek.map edgeToE302) (hsgn2 : cn2.sgn = sf.c2.ekSgn)
    (hie2 : match sf.c2.ie, cn2.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False)
    (hies2 : cn2.ies = sf.c2.ieSgn)
    (hGlLt : ∀ x ∈ gl0, x.1 < 3)
    (hGl0 : gl0.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) =
      (sf.c0.gamLx, sf.c1.gamLx, sf.c2.gamLx)) :
    FaceIdxMatches stFin maps rtb gamMeta den hIlam (st.regFace ft cn0 cn1 cn2 gl0).1 sf := by
  have hR := regFace_fullWF_and_eval hSt ft cn0 cn1 cn2 gl0
  have hMk : ∀ (c : D2SymCorner) (cn : Corner302),
      cn.v = vertToV302 c.vert → cn.ek = c.ek.map edgeToE302 → cn.sgn = c.ekSgn →
      (match c.ie, cn.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False) →
      cn.ies = c.ieSgn →
      evalCorner302 maps rtb den.toNat cn =
        ((c.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
         (c.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - c.gamLx,
         (c.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2) := by
    intro c cn h1 h2 h3 h4 h5
    have hE := evalCorner302_eq_symCorner maps rtb stFin hFin hDen hIlam c cn h1 h2 h3 h4 h5
    rcases hEC : evalCorner302 maps rtb den.toNat cn with ⟨p, lx, le⟩
    rw [hEC] at hE; dsimp only at hE
    exact Prod.ext hE.1 (Prod.ext (by linarith [hE.2.1]) hE.2.2)
  exact ⟨lt_of_lt_of_le hR.2.2.1 hExt.f_le,
    evalFaceSpec302_regFace_permEquiv hSt maps rtb stFin ft cn0 cn1 cn2 gl0 hExt gamMeta hDen hIlam sf
      (hMk sf.c0 cn0 hv0 hek0 hsgn0 hie0 hies0)
      (hMk sf.c1 cn1 hv1 hek1 hsgn1 hie1 hies1)
      (hMk sf.c2 cn2 hv2 hek2 hsgn2 hie2 hies2) hGlLt hGl0⟩

private lemma regBnd_matches_symBnd
    {st stFin : D2BuilderState} (hSt : D2BuilderStateFullWF st)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (gamMeta : Array GamMeta302)
    {den : Int} (hDen : 0 < den) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (ou ov : V302) (ekOO : E302) (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool)
    (hExt : D2BuilderStateExt (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2 stFin)
    (sb : D2SymBnd)
    (hou : ou = outerToV302 sb.ou) (hov : ov = outerToV302 sb.ov)
    (hek : ekOO = edgeToE302 sb.ek) (hcut : isCut = sb.isCut)
    (hGL : gL.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.lShift)
    (hGi : gf1i.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1iShift)
    (hGj : gf1j.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1jShift) :
    BndIdxMatches stFin maps rtb gamMeta den hIlam (st.regBnd ou ov ekOO gL gf1i gf1j isCut).1 sb := by
  have hR := regBnd_exact_key hSt ou ov ekOO gL gf1i gf1j isCut
  have hKey : stFin.bList.getD (st.regBnd ou ov ekOO gL gf1i gf1j isCut).1 default =
      ⟨outerToV302 sb.ou, outerToV302 sb.ov, edgeToE302 sb.ek,
       sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, sb.isCut⟩ := by
    rw [hExt.b_eq _ hR.2.2.1, hR.2.2.2, hou, hov, hek, hcut]
  refine ⟨lt_of_lt_of_le hR.2.2.1 hExt.b_le, by rw [hKey], ?_⟩
  rw [hKey]
  exact evalBndSpecAndConstM302_regBnd_eq maps rtb stFin gamMeta hDen hIlam sb gL gf1i gf1j hGL hGi hGj

private lemma regFace_wf {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ft : Nat} {c0 c1 c2 : Corner302} {gl0 : List (Nat × Nat × Rat)} :
    D2BuilderStateWF (s.regFace ft c0 c1 c2 gl0).2 :=
  (D2BuilderState.regFace_spec hWF ft c0 c1 c2 gl0).1

private lemma regFace_ext {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ft : Nat} {c0 c1 c2 : Corner302} {gl0 : List (Nat × Nat × Rat)} :
    D2BuilderStateExt s (s.regFace ft c0 c1 c2 gl0).2 :=
  (D2BuilderState.regFace_spec hWF ft c0 c1 c2 gl0).2.1

private lemma regBnd_wf {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ou ov : V302} {ek : E302} {gL gf1i gf1j : List (Nat × Rat)} {isCut : Bool} :
    D2BuilderStateWF (s.regBnd ou ov ek gL gf1i gf1j isCut).2 :=
  (D2BuilderState.regBnd_spec hWF ou ov ek gL gf1i gf1j isCut).1

private lemma regBnd_ext {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ou ov : V302} {ek : E302} {gL gf1i gf1j : List (Nat × Rat)} {isCut : Bool} :
    D2BuilderStateExt s (s.regBnd ou ov ek gL gf1i gf1j isCut).2 :=
  (D2BuilderState.regBnd_spec hWF ou ov ek gL gf1i gf1j isCut).2.1

private lemma regFace_e1Flag_eq {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ft : Nat} {c0 c1 c2 : Corner302} {gl0 : List (Nat × Nat × Rat)} :
    (s.regFace ft c0 c1 c2 gl0).2.e1Flag = s.e1Flag :=
  (D2BuilderState.regFace_spec hWF ft c0 c1 c2 gl0).2.1.e1Flag_eq

private lemma regBnd_e1Flag_eq {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ou ov : V302} {ek : E302} {gL gf1i gf1j : List (Nat × Rat)} {isCut : Bool} :
    (s.regBnd ou ov ek gL gf1i gf1j isCut).2.e1Flag = s.e1Flag :=
  (D2BuilderState.regBnd_spec hWF ou ov ek gL gf1i gf1j isCut).2.1.e1Flag_eq

private lemma ite_e1_false {α : Type _} {b : Bool} {x y : α} (hb : b = false) :
    (if !b then x else y) = x := by rw [hb]; rfl

private lemma ite_e1_true {α : Type _} {b : Bool} {x y : α} (hb : b = true) :
    (if !b then x else y) = y := by rw [hb]; rfl

private lemma buildSooCost302Step_eq_false
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (gLC : List (Nat × Rat))
    (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    (fAcc bAcc : List Nat) (cAcc : List D2CutOption) (s : D2BuilderState) (ai : Nat)
    (hWF : D2BuilderStateWF s) (hE1 : s.e1Flag = false) :
    let oa := oSeq.getD ai default
    let ob := oSeq.getD (ai + 1) default
    let ekOO : E302 := ⟨0, 0, oa, ob⟩
    let eka := soKey302 (if ai == 0 then 0 else 2) sv oa g
    let ekb := soKey302 (if ai == g - 1 then 1 else 2) sv ob g
    let glL : List (Nat × Nat × Rat) := match endRole with
      | none => []
      | some role => bktGams.foldl (fun acc gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
          if uHere < g && ai == uHere then (2, gi, cw) :: acc
          else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc else acc) []
    let pBnd : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) := match endRole with
      | none => (gLC, if ai == 0 then firstRadGf1i else [], [])
      | some role => bktGams.foldl (fun (glA, giA, gjA) gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                       else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
          let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
          if gm.ck.num == 0 then (glA', giA, gjA)
          else
            let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA else giA
            let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * mFrac * gm.ck) :: gjA else gjA
            let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA1 else giA1
            let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA2 else giA2
            (glA', giA3, gjA1)) ([], [], [])
    let r1 := s.regFace 2 ⟨sv, some ekOO, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
    let r2 := r1.2.regBnd oa ob ekOO pBnd.1 pBnd.2.1 pBnd.2.2 false
    buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i (fAcc, bAcc, cAcc, s) ai =
      (fAcc ++ [r1.1], bAcc ++ [r2.1], cAcc, r2.2) := by
  unfold buildSooCost302Step; dsimp only
  refine ite_e1_false ?_
  rw [regBnd_e1Flag_eq (regFace_wf hWF), regFace_e1Flag_eq hWF, hE1]

private lemma buildSooCost302Step_eq_true
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (gLC : List (Nat × Rat))
    (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    (fAcc bAcc : List Nat) (cAcc : List D2CutOption) (s : D2BuilderState) (ai : Nat)
    (hWF : D2BuilderStateWF s) (hE1 : s.e1Flag = true) :
    let oa := oSeq.getD ai default
    let ob := oSeq.getD (ai + 1) default
    let ekOO : E302 := ⟨0, 0, oa, ob⟩
    let ekCut : E302 := ⟨1, 0, oa, ob⟩
    let eka := soKey302 (if ai == 0 then 0 else 2) sv oa g
    let ekb := soKey302 (if ai == g - 1 then 1 else 2) sv ob g
    let glL : List (Nat × Nat × Rat) := match endRole with
      | none => []
      | some role => bktGams.foldl (fun acc gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
          if uHere < g && ai == uHere then (2, gi, cw) :: acc
          else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc else acc) []
    let pBnd : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) := match endRole with
      | none => (gLC, if ai == 0 then firstRadGf1i else [], [])
      | some role => bktGams.foldl (fun (glA, giA, gjA) gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                       else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
          let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
          if gm.ck.num == 0 then (glA', giA, gjA)
          else
            let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA else giA
            let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * mFrac * gm.ck) :: gjA else gjA
            let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA1 else giA1
            let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA2 else giA2
            (glA', giA3, gjA1)) ([], [], [])
    let r1 := s.regFace 2 ⟨sv, some ekOO, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
    let r2 := r1.2.regBnd oa ob ekOO pBnd.1 pBnd.2.1 pBnd.2.2 false
    let r3 := r2.2.regFace 2 ⟨sv, some ekCut, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
    let r4 := r3.2.regBnd oa ob ekCut pBnd.1 pBnd.2.1 pBnd.2.2 true
    buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i (fAcc, bAcc, cAcc, s) ai =
      (fAcc ++ [r1.1], bAcc ++ [r2.1], cAcc ++ [⟨r1.1, r2.1, r3.1, r4.1⟩], r4.2) := by
  unfold buildSooCost302Step; dsimp only
  refine ite_e1_true ?_
  rw [regBnd_e1Flag_eq (regFace_wf hWF), regFace_e1Flag_eq hWF, hE1]

private lemma cutOptMatches_mk
    {stFin : D2BuilderState} {maps : RoleIdxMaps302} {rtb : ResolvedTid302}
    {gamMeta : Array GamMeta302} {den : Int} {hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0}
    {fi bi' fiC biC : Nat} {f fC : D2SymFace} {b bC : D2SymBnd}
    (hf : FaceIdxMatches stFin maps rtb gamMeta den hIlam fi f)
    (hb : BndIdxMatches stFin maps rtb gamMeta den hIlam bi' b)
    (hfC : FaceIdxMatches stFin maps rtb gamMeta den hIlam fiC fC)
    (hbC : BndIdxMatches stFin maps rtb gamMeta den hIlam biC bC) :
    CutOptMatches stFin maps rtb gamMeta den hIlam ⟨fi, bi', fiC, biC⟩ (f, b, fC, bC) :=
  ⟨hf, hb, hfC, hbC⟩

private lemma forall₂_append_of {α β : Type _} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma buildSooCost302_exact_atoms
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hSt0 : D2BuilderStateFullWF st0) (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0)) (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sig : D2SiteSig) (hPt : sig.isTip = false → sig.pt = 0) (oL oR : D2OuterLabel) (gbp gbn : Nat)
    (gLC firstRad : List (Nat × Rat)) (gLcQ : ℚ)
    (endRole : Option Bool) (firstRadB : Bool)
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = gLcQ)
    (hRad : firstRad.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hExt : D2BuilderStateExt
      (buildSooCost302 st0 sb.gamMeta (sb.bktGams.getD bi []) (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
        (sigToSig302 sig) (outerToV302 oL) (outerToV302 oR) gbp gbn
        (d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
        gLC (endRole.map fun isY => if isY then 1 else 0) firstRad).2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let xyOn := d2XyOn cert.hd.flags bkt
    let res := buildSooCost302 st0 sb.gamMeta (sb.bktGams.getD bi []) bkt
      (sigToSig302 sig) (outerToV302 oL) (outerToV302 oR) gbp gbn xyOn
      gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
    res.1 = vertToV302 (svOf (hasSecTag cert.hd.flags) xyOn sig) ∧
    FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam res.2.1 res.2.2.1 res.2.2.2.1
      (buildD2SooFan gc bi bkt sig oL oR gbp gbn gLcQ endRole firstRadB) := by
  intro bkt xyOn res
  have hSv : svOf302 st0.secTag xyOn (sigToSig302 sig) = vertToV302 (svOf (hasSecTag cert.hd.flags) xyOn sig) := by
    rw [hSec]; exact svOf302_eq_vertToV302 _ xyOn sig hPt
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  dsimp only [res]; unfold buildSooCost302 buildD2SooFan
  unfold buildSooCost302 at hExt
  rw [hFlags, hE1]; dsimp only
  by_cases hg0 : sig.g = 0
  · rw [hSv]; simp [hg0, sigToSig302, FanMatches]
  · have hgPos : 0 < sig.g := Nat.pos_of_ne_zero hg0
    have hgB : (sig.g == 0) = false := beq_false_of_ne hg0
    have hgB' : ((sigToSig302 sig).g == 0) = false := hgB
    simp only [hgB', Bool.false_eq_true, ↓reduceIte] at hExt ⊢
    rw [hSv] at hExt ⊢
    unfold sigToSig302 at hExt ⊢; dsimp only at hExt ⊢
    refine ⟨rfl, ?_⟩
    let sv := svOf (hasSecTag cert.hd.flags) xyOn sig
    let oSeq := (outerToV302 oL :: (List.range (sig.g - 1)).map
      (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p (if sig.isTip then 1 else 0) gbp gbn sig.sjt sig.pt)) ++ [outerToV302 oR]
    have hOSeqAt : ∀ k ≤ sig.g,
        oSeq.getD k default = outerToV302
          (if k == 0 then oL else if k == sig.g then oR
           else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (k - 1) sig.isTip gbp gbn sig.sjt sig.pt) := by
      intro k hk
      dsimp only [oSeq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkg : k = sig.g
        · subst hkg
          have hLen1 : (outerToV302 oL :: (List.range (sig.g - 1)).map
              (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p (if sig.isTip then 1 else 0) gbp gbn sig.sjt sig.pt)).length = sig.g := by
            simp; omega
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, hLen1, List.length_singleton]; omega), List.getElem_append_right (by omega)]
          simp [hLen1, hg0]
        · have hkLt : k - 1 < sig.g - 1 := by omega
          have hLen1 : k < (outerToV302 oL :: (List.range (sig.g - 1)).map
              (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p (if sig.isTip then 1 else 0) gbp gbn sig.sjt sig.pt)).length := by
            simp; omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hLen1]
          cases k with
          | zero => exact absurd rfl hk0
          | succ m =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range,
              Nat.add_sub_cancel, beq_false_of_ne hk0, beq_false_of_ne hkg, Bool.false_eq_true, ↓reduceIte]
            rw [hSec, hK3]
            exact o3Label302_eq_outerToV302 _ _ sig.g m sig.isTip gbp gbn sig.sjt sig.pt
    let mkSym (ai : Nat) : D2SymFace × D2SymBnd × Option (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd) :=
      let oa := if ai == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (ai - 1) sig.isTip gbp gbn sig.sjt sig.pt
      let ob := if ai + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g ai sig.isTip gbp gbn sig.sjt sig.pt
      let eka := soKey sv oa (if ai == 0 then .soL else .soIn) sig.g
      let ekb := soKey sv ob (if ai + 1 == sig.g then .soR else .soIn) sig.g
      let (gl1, gl2) := match endRole with | none => (0, 0) | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g ai
      let ordF : D2SymFace := ⟨⟨sv, some (.oo oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩
      let (gLb, gf1i, gf1j) := match endRole with
        | none => (gLcQ, if ai == 0 && firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0, 0)
        | some isY => let (ri, rj) := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g ai; (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY ai, ri, rj)
      let ordB : D2SymBnd := ⟨oa, ob, .oo oa ob, gLb, gf1i, gf1j, false⟩
      let optCut := if cert.hd.e1f != 0 then
        some (ordF, ordB,
          ⟨⟨sv, some (.ooCut oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩,
          ⟨oa, ob, .ooCut oa ob, gLb, gf1i, gf1j, true⟩) else none
      (ordF, ordB, optCut)
    have hStep : ∀ (ai : Nat) (hai : ai < sig.g)
        (fA bA : List Nat) (cA : List D2CutOption) (s : D2BuilderState)
        (sfA : List D2SymFace) (sbA : List D2SymBnd) (scA : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)),
        D2BuilderStateFullWF s → D2BuilderStateExt st0 s →
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam fA bA cA ⟨sfA, sbA, scA⟩ →
        D2BuilderStateExt
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.2 stFin →
        D2BuilderStateFullWF
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.2 ∧
        D2BuilderStateExt st0
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.2 ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).1
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.1
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.1
          ⟨sfA ++ [(mkSym ai).1], sbA ++ [(mkSym ai).2.1],
           scA ++ match (mkSym ai).2.2 with | none => [] | some x => [x]⟩ := by
      intro ai hai fA bA cA s sfA sbA scA hSF hExt0 hFM hExtR
      set oa := if ai == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (ai - 1) sig.isTip gbp gbn sig.sjt sig.pt
      set ob := if ai + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g ai sig.isTip gbp gbn sig.sjt sig.pt
      have hoa : oSeq.getD ai default = outerToV302 oa := by
        rw [hOSeqAt ai (by omega)]
        simp only [show (ai == sig.g) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte]; rfl
      have hob : oSeq.getD (ai + 1) default = outerToV302 ob := by
        rw [hOSeqAt (ai + 1) (by omega)]
        simp only [show (ai + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rfl
      have heka : soKey302 (if ai == 0 then 0 else 2) (vertToV302 sv) (oSeq.getD ai default) sig.g =
          edgeToE302 (soKey sv oa (if ai == 0 then .soL else .soIn) sig.g) := by
        rw [hoa]; by_cases h0 : ai = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact soKey302_eq_edgeToE302 sv oa .soL sig.g
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; exact soKey302_eq_edgeToE302 sv oa .soIn sig.g
      have hekb : soKey302 (if ai == sig.g - 1 then 1 else 2) (vertToV302 sv) (oSeq.getD (ai + 1) default) sig.g =
          edgeToE302 (soKey sv ob (if ai + 1 == sig.g then .soR else .soIn) sig.g) := by
        rw [hob, show (ai == sig.g - 1) = (ai + 1 == sig.g) by apply Bool.eq_iff_iff.mpr; simp; omega]
        cases (ai + 1 == sig.g)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact soKey302_eq_edgeToE302 sv ob .soIn sig.g
        · simp only [↓reduceIte]; exact soKey302_eq_edgeToE302 sv ob .soR sig.g
      have hGlSpec :
          let glList := match endRole.map fun isY => if isY then 1 else 0 with
            | none => []
            | some role => (sb.bktGams.getD bi []).foldl (fun acc gi =>
                let gm := sb.gamMeta.getD gi default
                let uHere := if role == 0 then gm.uX else gm.uY
                let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
                if uHere < sig.g && ai == uHere then (2, gi, cw) :: acc
                else if uHere == sig.g && ai == sig.g - 1 then (1, gi, cw) :: acc else acc) []
          let qPair : ℚ × ℚ := match endRole with
            | none => (0, 0)
            | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g ai
          (∀ x ∈ glList, x.1 < 3) ∧
          glList.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
              let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
              if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
              else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
              else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) =
          (0, qPair.1, qPair.2) := by
        cases endRole with
        | none => exact ⟨fun _ h => (by cases h), rfl⟩
        | some isY =>
          have hp := gam_port_soo_shifts_eq (sb := sb) hDen hEqDen hEq8 hGam hbi isY sig.g ai hgPos
          exact ⟨hp.1, hp.2.1⟩
      have hBndSpec :
          let p : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) := match endRole.map fun isY => if isY then 1 else 0 with
            | none => (gLC, if ai == 0 then firstRad else [], [])
            | some role => (sb.bktGams.getD bi []).foldl (fun (glA, giA, gjA) gi =>
                let gm := sb.gamMeta.getD gi default
                let uHere := if role == 0 then gm.uX else gm.uY
                let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                             else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
                let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * (st0.mFrac * st0.mFrac) * gm.Ak) :: glA else glA
                if gm.ck.num == 0 then (glA', giA, gjA)
                else
                  let giA1 := if uHere < sig.g && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
                  let gjA1 := if uHere == sig.g && ai == sig.g - 1 then (gi, (mkRat 4 1) * st0.mFrac * gm.ck) :: gjA else gjA
                  let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
                  let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
                  (glA', giA3, gjA1)) ([], [], [])
          let q : ℚ × ℚ × ℚ := match endRole with
            | none => (gLcQ, if ai == 0 && firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0, 0)
            | some isY =>
              (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY ai,
               (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g ai).1,
               (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g ai).2)
          p.1.foldl (fun a (x : Nat × Rat) => a + x.2 * mkRat (sb.gamMeta.getD x.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q.1 ∧
          p.2.1.foldl (fun a (x : Nat × Rat) => a + x.2 * mkRat (sb.gamMeta.getD x.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q.2.1 ∧
          p.2.2.foldl (fun a (x : Nat × Rat) => a + x.2 * mkRat (sb.gamMeta.getD x.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q.2.2 := by
        cases endRole with
        | none =>
          refine ⟨hGLC, ?_, hZero⟩
          by_cases ha0 : (ai == 0) = true
          · simp only [ha0, Bool.true_and, ↓reduceIte]; exact hRad
          · simp [ha0, hZero]
        | some isY =>
          have hp := gam_port_soo_shifts_eq (sb := sb) hDen hEqDen hEq8 hGam hbi isY sig.g ai hgPos
          simpa only [hMF] using ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      let glL : List (Nat × Nat × Rat) := match endRole.map fun isY => if isY then 1 else 0 with
        | none => []
        | some role => (sb.bktGams.getD bi []).foldl (fun acc gi =>
            let gm := sb.gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
            if uHere < sig.g && ai == uHere then (2, gi, cw) :: acc
            else if uHere == sig.g && ai == sig.g - 1 then (1, gi, cw) :: acc else acc) []
      have hR1 := regFace_fullWF_and_eval hSF 2
        ⟨vertToV302 sv, some ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩, 1, none, 0⟩
        ⟨oSeq.getD ai default, some (soKey302 (if ai == sig.g - 1 then 1 else 2) (vertToV302 sv) (oSeq.getD (ai + 1) default) sig.g), -1, none, 0⟩
        ⟨oSeq.getD (ai + 1) default, some (soKey302 (if ai == 0 then 0 else 2) (vertToV302 sv) (oSeq.getD ai default) sig.g), 1, none, 0⟩
        glL
      let pBnd : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) :=
        match endRole.map fun isY => if isY then 1 else 0 with
        | none => (gLC, if ai == 0 then firstRad else [], [])
        | some role => (sb.bktGams.getD bi []).foldl (fun (glA, giA, gjA) gi =>
            let gm := sb.gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                         else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
            let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * (st0.mFrac * st0.mFrac) * gm.Ak) :: glA else glA
            if gm.ck.num == 0 then (glA', giA, gjA)
            else
              let giA1 := if uHere < sig.g && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
              let gjA1 := if uHere == sig.g && ai == sig.g - 1 then (gi, (mkRat 4) 1 * st0.mFrac * gm.ck) :: gjA else gjA
              let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
              let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
              (glA', giA3, gjA1)) ([], [], [])
      have hR2 := regBnd_exact_key hR1.1 (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
        ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false
      let cn0 : Corner302 := ⟨vertToV302 sv, some ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩, 1, none, 0⟩
      let cn1 : Corner302 := ⟨oSeq.getD ai default, some (soKey302 (if ai == sig.g - 1 then 1 else 2) (vertToV302 sv) (oSeq.getD (ai + 1) default) sig.g), -1, none, 0⟩
      let cn2 : Corner302 := ⟨oSeq.getD (ai + 1) default, some (soKey302 (if ai == 0 then 0 else 2) (vertToV302 sv) (oSeq.getD ai default) sig.g), 1, none, 0⟩
      let cn0C : Corner302 := ⟨vertToV302 sv, some ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩, 1, none, 0⟩
      cases hE1C : (cert.hd.e1f != 0) with
      | false =>
        have hEqS := buildSooCost302Step_eq_false sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
          st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
          fA bA cA s ai hSF.wf (hExt0.e1Flag_eq.trans (hE1S.trans hE1C))
        rw [hEqS] at hExtR ⊢
        dsimp only at hExtR ⊢
        have hR2Ext : D2BuilderStateExt (s.regFace 2 cn0 cn1 cn2 glL).2 stFin :=
          d2BuilderStateExt_trans hR2.2.1 hExtR
        have hF1 : FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam (s.regFace 2 cn0 cn1 cn2 glL).1 (mkSym ai).1 :=
          regFace_matches_symFace hSF hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 2 cn0 cn1 cn2 glL
            hR2Ext (mkSym ai).1
            rfl (by dsimp only [cn0, mkSym]; rw [hoa, hob]; rfl) rfl trivial rfl
            (by dsimp only [cn1, mkSym]; rw [hoa]; rfl) (by dsimp only [cn1, mkSym]; exact congrArg some hekb) rfl trivial rfl
            (by dsimp only [cn2, mkSym]; rw [hob]; rfl) (by dsimp only [cn2, mkSym]; exact congrArg some heka) rfl trivial rfl hGlSpec.1 hGlSpec.2
        have hB1 : BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            ((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).1 (mkSym ai).2.1 :=
          regBnd_matches_symBnd hR1.1 maps rtb sb.gamMeta sb.hd_den_pos hIlam
            (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
            ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false
            hExtR (mkSym ai).2.1 hoa hob (by dsimp only [mkSym]; rw [hoa, hob]; rfl) rfl
            hBndSpec.1 hBndSpec.2.1 hBndSpec.2.2
        refine ⟨hR2.1, d2BuilderStateExt_trans (d2BuilderStateExt_trans hExt0 hR1.2.1) hR2.2.1,
          forall₂_append_of hFM.1 (List.Forall₂.cons hF1 List.Forall₂.nil),
          forall₂_append_of hFM.2.1 (List.Forall₂.cons hB1 List.Forall₂.nil), ?_⟩
        simpa [mkSym, hE1C] using hFM.2.2
      | true =>
        have hEqS := buildSooCost302Step_eq_true sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
          st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
          fA bA cA s ai hSF.wf (hExt0.e1Flag_eq.trans (hE1S.trans hE1C))
        rw [hEqS] at hExtR ⊢
        dsimp only at hExtR ⊢
        have hR3 := regFace_fullWF_and_eval hR2.1 2 cn0C cn1 cn2 glL
        have hR4 := regBnd_exact_key hR3.1 (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
          ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 true
        have hE2Fin := d2BuilderStateExt_trans (d2BuilderStateExt_trans hR3.2.1 hR4.2.1) hExtR
        have hF1 : FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam (s.regFace 2 cn0 cn1 cn2 glL).1 (mkSym ai).1 :=
          regFace_matches_symFace hSF hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 2 cn0 cn1 cn2 glL
            (d2BuilderStateExt_trans hR2.2.1 hE2Fin) (mkSym ai).1
            rfl (by dsimp only [cn0, mkSym]; rw [hoa, hob]; rfl) rfl trivial rfl
            (by dsimp only [cn1, mkSym]; rw [hoa]; rfl) (by dsimp only [cn1, mkSym]; exact congrArg some hekb) rfl trivial rfl
            (by dsimp only [cn2, mkSym]; rw [hob]; rfl) (by dsimp only [cn2, mkSym]; exact congrArg some heka) rfl trivial rfl hGlSpec.1 hGlSpec.2
        have hB1 : BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            ((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).1 (mkSym ai).2.1 :=
          regBnd_matches_symBnd hR1.1 maps rtb sb.gamMeta sb.hd_den_pos hIlam
            (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
            ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false
            hE2Fin (mkSym ai).2.1 hoa hob (by dsimp only [mkSym]; rw [hoa, hob]; rfl) rfl
            hBndSpec.1 hBndSpec.2.1 hBndSpec.2.2
        let glQ : ℚ × ℚ := match endRole with | none => (0, 0) | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g ai
        let fcSym : D2SymFace :=
          ⟨⟨sv, some (.ooCut oa ob), 1, none, 0, 0⟩,
           ⟨.outer oa, some (soKey sv ob (if ai + 1 == sig.g then .soR else .soIn) sig.g), -1, none, 0, glQ.1⟩,
           ⟨.outer ob, some (soKey sv oa (if ai == 0 then .soL else .soIn) sig.g), 1, none, 0, glQ.2⟩⟩
        let bcSym : D2SymBnd :=
          ⟨oa, ob, .ooCut oa ob, (mkSym ai).2.1.lShift, (mkSym ai).2.1.f1iShift, (mkSym ai).2.1.f1jShift, true⟩
        have hFC : FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            (((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).2.regFace 2 cn0C cn1 cn2 glL).1
            fcSym :=
          regFace_matches_symFace hR2.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 2 cn0C cn1 cn2 glL
            (d2BuilderStateExt_trans hR4.2.1 hExtR) fcSym
            rfl (by dsimp only [cn0C]; rw [hoa, hob]; rfl) rfl trivial rfl
            (by dsimp only [cn1]; rw [hoa]; rfl) (by dsimp only [cn1]; exact congrArg some hekb) rfl trivial rfl
            (by dsimp only [cn2]; rw [hob]; rfl) (by dsimp only [cn2]; exact congrArg some heka) rfl trivial rfl hGlSpec.1 hGlSpec.2
        have hBC : BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            ((((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).2.regFace 2 cn0C cn1 cn2 glL).2.regBnd
              (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 true).1
            bcSym :=
          regBnd_matches_symBnd hR3.1 maps rtb sb.gamMeta sb.hd_den_pos hIlam
            (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
            ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 true
            hExtR bcSym hoa hob (by rw [hoa, hob]; rfl) rfl
            hBndSpec.1 hBndSpec.2.1 hBndSpec.2.2
        refine ⟨hR4.1, d2BuilderStateExt_trans (d2BuilderStateExt_trans (d2BuilderStateExt_trans (d2BuilderStateExt_trans hExt0 hR1.2.1) hR2.2.1) hR3.2.1) hR4.2.1,
          forall₂_append_of hFM.1 (List.Forall₂.cons hF1 List.Forall₂.nil),
          forall₂_append_of hFM.2.1 (List.Forall₂.cons hB1 List.Forall₂.nil), ?_⟩
        rw [show (match (mkSym ai).2.2 with | none => [] | some x => [x]) =
            [((mkSym ai).1, (mkSym ai).2.1, fcSym, bcSym)] by
          dsimp only [mkSym, fcSym, bcSym, glQ]; rw [ite_eq_left hE1C]]
        exact forall₂_append_of hFM.2.2 (List.Forall₂.cons (cutOptMatches_mk hF1 hB1 hFC hBC) List.Forall₂.nil)
    have hLoop : ∀ (k : Nat) (hk : k ≤ sig.g),
        D2BuilderStateExt ((List.range k).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)).2.2.2 stFin →
        D2BuilderStateFullWF ((List.range k).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)).2.2.2 ∧
        D2BuilderStateExt st0 ((List.range k).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)).2.2.2 ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          ((List.range k).foldl
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
            ([], [], [], st0)).1
          ((List.range k).foldl
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
            ([], [], [], st0)).2.1
          ((List.range k).foldl
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
            ([], [], [], st0)).2.2.1
          ⟨((List.range k).map mkSym).map (·.1), ((List.range k).map mkSym).map (·.2.1),
           ((List.range k).map mkSym).filterMap (·.2.2)⟩ := by
      intro k; induction k with
      | zero => intro _ _; exact ⟨hSt0, d2BuilderStateExt_refl st0, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil⟩
      | succ m ih =>
        intro hm hExtM
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hExtM ⊢
        set prev := (List.range m).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)
        have hPrevStepExt : D2BuilderStateExt prev.2.2.2
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad prev m).2.2.2 := by
          have hPWF : D2BuilderStateWF prev.2.2.2 := by
            have hF : ∀ (ys : List Nat) (a : List Nat × List Nat × List D2CutOption × D2BuilderState),
                D2BuilderStateFullWF a.2.2.2 → D2BuilderStateFullWF (ys.foldl (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad) a).2.2.2 := by
              intro ys; induction ys with
              | nil => intro a ha; exact ha
              | cons _ _ ih2 => intro a ha; rcases a with ⟨_, _, _, _⟩; exact ih2 _ (buildSooCost302Step_fullWF ha ..)
            exact (hF (List.range m) ([], [], [], st0) hSt0).wf
          cases hEP : prev.2.2.2.e1Flag with
          | false =>
            have hEq := buildSooCost302Step_eq_false sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
              prev.1 prev.2.1 prev.2.2.1 prev.2.2.2 m hPWF hEP
            rw [show prev = (prev.1, prev.2.1, prev.2.2.1, prev.2.2.2) from rfl, hEq]
            dsimp only
            exact d2BuilderStateExt_trans
              (D2BuilderState.regFace_spec hPWF 2 _ _ _ _).2.1
              (D2BuilderState.regBnd_spec (regFace_wf hPWF) _ _ _ _ _ _ false).2.1
          | true =>
            have hEq := buildSooCost302Step_eq_true sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
              prev.1 prev.2.1 prev.2.2.1 prev.2.2.2 m hPWF hEP
            rw [show prev = (prev.1, prev.2.1, prev.2.2.1, prev.2.2.2) from rfl, hEq]
            dsimp only
            exact d2BuilderStateExt_trans (d2BuilderStateExt_trans (d2BuilderStateExt_trans
              (regFace_ext hPWF) (regBnd_ext (regFace_wf hPWF)))
              (regFace_ext (regBnd_wf (regFace_wf hPWF))))
              (regBnd_ext (regFace_wf (regBnd_wf (regFace_wf hPWF))))
        have hP := ih (by omega) (d2BuilderStateExt_trans hPrevStepExt hExtM)
        rcases prev with ⟨fA, bA, cA, s⟩
        have hS := hStep m (by omega) fA bA cA s _ _ _ hP.1 hP.2.1 hP.2.2 hExtM
        refine ⟨hS.1, hS.2.1, ?_⟩
        have hFmOpt : List.filterMap (fun x => x.2.2) [mkSym m] =
            match (mkSym m).2.2 with | none => [] | some x => [x] := by
          cases hO : (mkSym m).2.2 <;> simp [hO]
        rw [List.map_append, List.map_append, List.map_append, List.filterMap_append,
          List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.map_cons, List.map_nil, hFmOpt]
        exact hS.2.2
    have hMkEq : ∀ a_i, mkSym a_i =
        (let oa := if a_i == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (a_i - 1) sig.isTip gbp gbn sig.sjt sig.pt
         let ob := if a_i + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g a_i sig.isTip gbp gbn sig.sjt sig.pt
         let eka := soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig) oa (if a_i == 0 then .soL else .soIn) sig.g
         let ekb := soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig) ob (if a_i + 1 == sig.g then .soR else .soIn) sig.g
         let gl : ℚ × ℚ := match endRole with | none => (0, 0) | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g a_i
         let bl : ℚ × ℚ × ℚ := match endRole with
           | none => (gLcQ, if a_i == 0 && firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0, 0)
           | some isY => (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY a_i, (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g a_i).1, (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g a_i).2)
         let ordF : D2SymFace := ⟨⟨svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig, some (.oo oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl.1⟩, ⟨.outer ob, some eka, 1, none, 0, gl.2⟩⟩
         let ordB : D2SymBnd := ⟨oa, ob, .oo oa ob, bl.1, bl.2.1, bl.2.2, false⟩
         let optCut := if (cert.hd.e1f != 0) = true then
           some (ordF, ordB,
             ⟨⟨svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig, some (.ooCut oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl.1⟩, ⟨.outer ob, some eka, 1, none, 0, gl.2⟩⟩,
             ⟨oa, ob, .ooCut oa ob, bl.1, bl.2.1, bl.2.2, true⟩) else none
         (ordF, ordB, optCut)) := fun a_i => by
      dsimp only [mkSym, sv, xyOn]
    have hL := (hLoop sig.g le_rfl hExt).2.2
    simp only [hgB, Bool.false_eq_true, ↓reduceIte]
    have hMapEq := List.map_congr_left (l := List.range sig.g) (fun a _ => hMkEq a)
    rw [hMapEq] at hL
    exact hL

end DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
