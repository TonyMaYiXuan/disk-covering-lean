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
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
public import DiskCovering.N30.Lower.Residual.TwoDeep.OracleAlignment
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Complete `d = 2` online-K2 oracle alignment and final dispatch-ready residual
lower-bound exclusion theorems, building directly on `TwoDeep.OracleAlignment`:

1. **Exact Automaton Atom Alignment (`getC2`, `getC4`, `getC6`, `emitCand`,
   `buildOneSector302Exact`, `joinInnerStep302`, `buildOneBucket302`)**:
   - Extends `buildSooCost302_exact_atoms` through the full two-sector DAG builder
     and endpoint-fan join, matching every emitted transition, face, ordinary/cut
     boundary, internal-edge key, paid vertex, and `π`-angle numerator directly to
     `buildD2StepSpec` and `buildD2PortFanSpec`.
2. **Strong-Bundle Oracle Materialization & Physical `D2OracleMatchesPhysical` Closure**:
   - Materializes `K302VerifiedBundle cert` directly from `K302StrongBundle cert`
     retaining exact `evalFaceSpec302` / `evalBndSpecAndConstM302` oracle equations.
   - Discharges `D2OracleMatchesPhysical` uniformly for BOTH `gam = 0` (also yielding
     `K302PhysicalOracleAlignment` directly via `d2_k2Oracle302_of_cover`) and `gam > 0`
     (exact `constM = (f1jShift - f1iShift) * M0` radial-floor cancellation plus
     `d2_physical_eq78_cut_nonneg` via `checkD2Eq8BandCovers_sound`).
3. **Final Dispatch-Ready `D2` Exclusion Theorems**:
   - `d2_bundle_final_closed` (single `k302` bundle),
   - `d2_mirror_pair_final_closed` (`d2Mirror12` mirror-only bundle via `reflectCover`),
   - `d2_split_pair_final_closed` (`d2Split33` single split pair),
   - `d2_split33_all_pairs_final_closed` (`d2Split33` all 13 pairs / 33 bundles),
   - `d2_full_dichotomy_final_closed` (`nonAdjacentTwoDeep_excluded_of_cover` +
     `d2OuterBoundaryRegime_of_quadCap_zero` + `checkD2Eq8BandCovers_sound`).
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment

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
  (outsideFace_directedEdges CoreBlockCover extractCentralPatchData supIdx owner_supIdx)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (blockEarDelta D2Bucket D2BucketDP D2BundleCert D2BlockKind D2Eq8Row D2GamEntry D2CutOption
   D2SectorTrans D2EndpointFan D2JoinSpec D2NodeFlux applySparseDelta
   checkD2Eq8Row checkD2GamEntry checkD2BucketDP checkD2Bundle checkD2BundlePartition
   validD2Flags hasSecTag hasXySplit hasTieC6Ie hasKeepO3Gb IsSubseq)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (TwoDeepBridge D2PhysicalOracleCert checkD2FamilyComplement)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (NonAdjacentTwoDeep TwoDeepDecomposition twoDeepDecomposition_of_cover
   TwoDeepSectorData enumerateD2Buckets D2CutRegion PhysicalD2SectorLayout
   evalD2StepReal evalD2EndpointFanReal D2CutPlacement attachCutAt)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (D2StepGeometry extractStepGeo0 extractStepGeo1 stepGeo_partition_and_centralFaces
   D2OuterBoundaryRegime SingleEarCutData extractSingleEarCutData
   physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data
   D2PhysicalSectorTrace D2GeneratedTransitionsContain D2OracleMatchesPhysical
   d2_adjacent_excluded_of_generated_complement_bundles
   d2_physical_eq78_cut_nonneg)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
  (D2OuterLabel D2VertLabel D2SoTag D2SdTag D2EdgeLabel D2IeLabel D2SiteSig
   D2SymCorner D2SymFace D2SymBnd FaceSpecPermEquiv BndSpecWeightsEq
   D2OutOpt mkOutOpt D2StepState D2EndState
   D2DagNode D2StepChoice D2SymFanSpec D2SymStepSpec D2DualTable
   D2BundleGeneratorComplete D2OracleMatchesGenerator
   d2XyOn M0Q M0Q_cast
   svOf oBetween o3Label soKey portFanOL portFanOR c2IeKey c4IeKey c6IeKey
   buildD2SooFan buildD2PortFanSpec buildD2BaseSddFaces buildD2BasePiAngleNum
   buildD2StepSpec d2StepAdmissible walkNode walkStepSpec walkPrefixL walkPrefixE
   stepHasH3 stepFirstOut stepLastOut stepRimCoreEntry stepRimEntries
   stepRimEntries_length stepRimEntries_get0 stepIeLabel
   physicalEffFan physGNxt0 physCh0 physGNxt1 physCh1
   extractStepRimData0 extractStepRimData1 physSingleEarCutPos physSingleEarCutPos_spec
   buildD2SooFan_spec buildD2SooFan_getElem buildD2SooFan_cutOpt_at buildD2PortFanSpec_cutOpt_at
   walkNode_invariants_and_admissible walkNode_prevO_eq
   d2_rim_cycle_partition d2_rim_outer_labels_exist d2_balanced_dual_weights_exist
   d2_physical_telescoping_partition_of_data
   normSq normSq_symm physicalTriangleWeight_sub_dualFaceWeight
   boundaryEdgeWeight_sub_dualBoundaryWeight boundaryEdgeWeight_eq_of_weightsEq
   evalD2StepReal_none_eq evalD2StepReal_some_eq evalD2EndpointFanReal_some_eq
   attachCutAt_map_sum_none attachCutAt_map_sum_some
   D2RimEntry activeGamEntries centralPatch_vertex_mem_shell cornerBaseLe cornerBaseLx cornerIlam
   directedEdges_of_ccw_triple directedEdges_of_pair exists_unique_rimIdx gamBaseConstQ gamEq8CoeffsQ
   gamFirstSectorRadShiftQ gamFracQ gamPortArcLShiftQ gamPortRadShiftsQ gamSddShiftsQ
   gamSectorLShiftQ gamSoPortShiftsQ gamSoZeroPortShiftQ lookupEq8Row ownerStep_inj_lt
   physStepChoice rimCum_sector_offsets rimOff0 rimOff0_succ rimOff0_zero rimOff1 rimOff1_succ rimOff1_zero
   rim_boundary_cycle_coords singleEar_outer_fan_structure stepBlkOL stepBlkOR)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert d2_gamEntry_midpoint_cut_nonneg
   FaceVertexAlignment BoundaryWeightAlignment D2CertifiedK2Oracle)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K2Map K2MapFullWF k2Map_empty_fullWF k2Map_find?_eq_some_iff k2Map_insert_fullWF
   array_getD_eq_getElem allArray allArray_iff allArray_eq_toList_all
   OnlineK2Oracle)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
  (K302FullHdr K302FullCert decodeK302FullCert K302FullTE
   D2SectorChoiceKind D2SectorStepInput D2SectorChoiceValid
   sectorStepsEars sectorStepsHasH3
   V302 E302 IE302 Sig302 Corner302 FSpecKey302 BSpecKey302
   RoleIdxMaps302 ResolvedTid302 GamMeta302
   D2BuilderState D2BuilderStateWF D2BuilderStateExt d2BuilderStateExt_refl d2BuilderStateExt_trans
   D2NdKey2 D2RawTrans D2RawFan D2BuiltBkt TidChecked302 K2Memo302 K2Memo302Sound
   k2Memo302_empty_sound
   svOf302 oBetween302 o3Label302 soKey302 sdKey302 sortCorners3 sortRatPairs ratDiv
   buildSooCost302 buildSooCost302Step getC2_302 getC4_302 getC6_302_ies getC6_302_diag getC6_302
   internV302 internN302 SectorBuildAcc emitCand302
   sectorStepC2_302 sectorStepC4Body_302 sectorStepC4_302
   sectorStepC6Dg_302 sectorStepC6B_302 sectorStepC6_302
   sectorStepSNxt_302 sectorStepSrc_302 sectorLayer302 cmpD2Nd2
   pruneSector302 buildOneSector302Exact JoinAcc302 joinInnerStep302 buildOneBucket302
   buildAllBucketsByBi302 buildAllBucketsByBi302_spec auditBucketCons302
   checkD2GamEntryArr checkD2BundleArr_eq checkD2BucketDPArr checkD2BucketDPArr_eq
   evalFaceSpec302 evalBndSpecAndConstM302 evalCorner302
   BndRatBoundSound ceilRatS64 ceilRatS64_ge
   mkDeadBucketDP checkD2BucketDP_mkDeadBucketDP
   mkCheckedBucketDP302 shiftBucketDP shiftSectorTrans shiftEndpointFan shiftCutOption
   checkD2BucketDP_shift
   BuiltBktWF RawTransWF RawAtomListsWF
   bucketKey302 bucketKey302_injective D2CertifiedK2Oracle302 D2PhysicalEarCut302
   d2_k2Oracle302_of_cover d2_k2Oracle302_of_cover_spec
   K302VerifiedBundle defaultBucketDP
   checkK302OnlineFromPayload checkK302FullFromArray checkK302FullWithMemo
   enumerateD2BucketsArr enumerateD2BucketsArr_eq
   checkK302TidLoop_spec buildOneBucket302_wf_eq)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (NoAdjZeroCoreEdge regimeD2_of_m30_d2 hgMaxCore_of_bound hMinMaxSite_of_core_or_tip
   optReflectCover optReflectCover_residualTarget optReflectCover_regimeD2
   optReflectCover_m optReflectCover_B optReflectCover_deepCount
   optReflectCover_attachedLeafCount optReflectCover_singlePocketCount
   optReflectCover_doublePocketCount optReflectCover_pureShellSites_card
   optReflectCover_pockets optReflectCover_d2OuterBoundaryRegime
   optReflectCover_maxCoreFanDegree optReflectCover_maxTipFanDegree
   reflectCover_fanDegree reflectCover_pureShellSites
   exists_reflected_canonical_gX_le_gY
   toCovBucket ofCovBucket ofCovBucket_toCovBucket
   mem_activePartition_enumerateD2Buckets_iff
   K302PhysicalOracleAlignment)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
  (nonAdjacentTwoDeep_excluded_of_cover twoDeepBridge_of_cover
   d2OuterBoundaryRegime_of_quadCap_zero
   noAdjZeroCoreEdge_of_fc200_budget noAdjZeroCoreEdge_of_noPockets_B_ne_16
   checkD2Eq8BandCovers checkD2Eq8BandCovers_sound
   checkK302AuxGuards checkK302PayloadFull
   GamMetaSpec302 buildGamMetaLoop302_spec
   StrongTidSpec302 K302StrongBundle checkK302OnlineFromPayload_strong
   outerToV302 vertToV302 edgeToE302 ieToIE302 sigToSig302
   svOf302_eq_vertToV302 oBetween302_eq_outerToV302 o3Label302_eq_outerToV302
   soKey302_eq_edgeToE302 sdKey302_eq_edgeToE302 dualTableOf302
   mkVirtualBundleGeneratorComplete D2BuilderStateFullWF)
open scoped BigOperators Classical

open DiskCovering.N30.Lower.Residual.TwoDeep.OracleAlignment

/-! ## Section 2: Tight `2^80`-Precision Eq. (8) Arc-Band Guard (`60/60` Shards) -/

lemma nonneg_of_deriv_nonneg_zero {h h' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt h (h' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ h' t) (h0 : 0 ≤ h 0)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ h x := by
  have hM : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t).deriv]; exact hnn t (le_of_lt (by simpa using ht)))
  exact h0.trans (hM (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx)

lemma sin_poly_lb_80 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
      x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 ≤ Real.sin x := by
  have hStepSinGe : ∀ (Q P : ℝ → ℝ), (∀ u, HasDerivAt Q (P u) u) → Q 0 = 0 →
      (∀ u, 0 ≤ u → 0 ≤ Real.cos u - P u) → ∀ t, 0 ≤ t → 0 ≤ Real.sin t - Q t :=
    fun Q P hdQ hQ0 hP t ht =>
      nonneg_of_deriv_nonneg_zero (h := fun u => Real.sin u - Q u) (h' := fun u => Real.cos u - P u)
        (fun u => (Real.hasDerivAt_sin u).sub (hdQ u)) hP (by simp [hQ0]) ht
  have hStepSinLe : ∀ (Q P : ℝ → ℝ), (∀ u, HasDerivAt Q (P u) u) → Q 0 = 0 →
      (∀ u, 0 ≤ u → 0 ≤ P u - Real.cos u) → ∀ t, 0 ≤ t → 0 ≤ Q t - Real.sin t :=
    fun Q P hdQ hQ0 hP t ht =>
      nonneg_of_deriv_nonneg_zero (h := fun u => Q u - Real.sin u) (h' := fun u => P u - Real.cos u)
        (fun u => (hdQ u).sub (Real.hasDerivAt_sin u)) hP (by simp [hQ0]) ht
  have hStepCosGe : ∀ (P Q : ℝ → ℝ), (∀ u, HasDerivAt P (-Q u) u) → P 0 = 1 →
      (∀ u, 0 ≤ u → 0 ≤ Q u - Real.sin u) → ∀ t, 0 ≤ t → 0 ≤ Real.cos t - P t :=
    fun P Q hdP hP0 hQ t ht =>
      nonneg_of_deriv_nonneg_zero (h := fun u => Real.cos u - P u) (h' := fun u => Q u - Real.sin u)
        (fun u => ((Real.hasDerivAt_cos u).sub (hdP u)).congr_deriv (by ring)) hQ (by simp [hP0]) ht
  have hStepCosLe : ∀ (P Q : ℝ → ℝ), (∀ u, HasDerivAt P (-Q u) u) → P 0 = 1 →
      (∀ u, 0 ≤ u → 0 ≤ Real.sin u - Q u) → ∀ t, 0 ≤ t → 0 ≤ P t - Real.cos t :=
    fun P Q hdP hP0 hQ t ht =>
      nonneg_of_deriv_nonneg_zero (h := fun u => P u - Real.cos u) (h' := fun u => Real.sin u - Q u)
        (fun u => ((hdP u).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)) hQ (by simp [hP0]) ht
  have hPoly : ∀ (k : ℕ) (t : ℝ),
      HasDerivAt (fun u : ℝ => ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * u ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))
        (∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * t ^ (2 * i) / ((2 * i).factorial : ℝ)) t := by
    intro k t
    have h1 : ∀ i : ℕ,
        HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ i * u ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))
          ((-1 : ℝ) ^ i * t ^ (2 * i) / ((2 * i).factorial : ℝ)) t := by
      intro i
      refine (((hasDerivAt_pow (2 * i + 1) t).const_mul ((-1 : ℝ) ^ i)).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ (2 * i)]; push_cast
      have hne1 : ((2 * i + 1 : ℝ)) ≠ 0 := by positivity
      have hne2 : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    exact HasDerivAt.fun_sum (u := Finset.range (k + 1)) (fun i _ => h1 i)
  have hPolyCos : ∀ (k : ℕ) (t : ℝ),
      HasDerivAt (fun u : ℝ => ∑ i ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ i * u ^ (2 * i) / ((2 * i).factorial : ℝ))
        (-(∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * t ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))) t := by
    intro k t
    rw [show (fun u : ℝ => ∑ i ∈ Finset.range (k + 2),
        (-1 : ℝ) ^ i * u ^ (2 * i) / ((2 * i).factorial : ℝ)) =
      fun u => 1 + ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (i + 1) * u ^ (2 * (i + 1)) / ((2 * (i + 1)).factorial : ℝ) by
      ext u; rw [Finset.sum_range_succ']; norm_num; ring]
    have h1 : ∀ i : ℕ,
        HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ (i + 1) * u ^ (2 * (i + 1)) / ((2 * (i + 1)).factorial : ℝ))
          (-((-1 : ℝ) ^ i * t ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))) t := by
      intro i
      refine (((hasDerivAt_pow (2 * (i + 1)) t).const_mul ((-1 : ℝ) ^ (i + 1))).div_const _).congr_deriv ?_
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Nat.factorial_succ (2 * i + 1), pow_succ (-1 : ℝ) i]
      push_cast
      have hne1 : ((2 * i + 1 + 1 : ℝ)) ≠ 0 := by positivity
      have hne2 : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hS := (hasDerivAt_const t (1 : ℝ)).fun_add (HasDerivAt.fun_sum (u := Finset.range (k + 1)) (fun i _ => h1 i))
    refine hS.congr_deriv ?_
    simp [Finset.sum_neg_distrib]
  let S_p (k : ℕ) (t : ℝ) := ∑ i ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ i * t ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)
  let C_p (k : ℕ) (t : ℝ) := ∑ i ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ i * t ^ (2 * i) / ((2 * i).factorial : ℝ)
  have hBase : ∀ t, 0 ≤ t → 0 ≤ C_p 0 t - Real.cos t := fun t _ => by
    simp only [C_p]; norm_num; linarith [Real.cos_le_one t]
  have hAll : ∀ k : ℕ,
      (∀ t, 0 ≤ t → 0 ≤ if k % 2 = 0 then C_p k t - Real.cos t else Real.cos t - C_p k t) ∧
      (∀ t, 0 ≤ t → 0 ≤ if k % 2 = 0 then S_p k t - Real.sin t else Real.sin t - S_p k t) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t ht => by simpa using hBase t ht, fun t ht => ?_⟩
      simpa using hStepSinLe (S_p 0) (C_p 0) (hPoly 0) (by simp [S_p]) hBase t ht
    | succ k ih =>
      by_cases he : k % 2 = 0
      · have ho : (k + 1) % 2 ≠ 0 := by omega
        have hC : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - C_p (k + 1) t :=
          hStepCosGe (C_p (k + 1)) (S_p k) (hPolyCos k)
            (by simp [C_p, Finset.sum_range_succ']) (fun t ht => by simpa [he] using ih.2 t ht)
        have hS : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - S_p (k + 1) t :=
          hStepSinGe (S_p (k + 1)) (C_p (k + 1)) (hPoly (k + 1)) (by simp [S_p]) hC
        exact ⟨fun t ht => by simpa [ho] using hC t ht, fun t ht => by simpa [ho] using hS t ht⟩
      · have he1 : (k + 1) % 2 = 0 := by omega
        have hC : ∀ t, 0 ≤ t → 0 ≤ C_p (k + 1) t - Real.cos t :=
          hStepCosLe (C_p (k + 1)) (S_p k) (hPolyCos k)
            (by simp [C_p, Finset.sum_range_succ']) (fun t ht => by simpa [he] using ih.2 t ht)
        have hS : ∀ t, 0 ≤ t → 0 ≤ S_p (k + 1) t - Real.sin t :=
          hStepSinLe (S_p (k + 1)) (C_p (k + 1)) (hPoly (k + 1)) (by simp [S_p]) hC
        exact ⟨fun t ht => by simpa [he1] using hC t ht, fun t ht => by simpa [he1] using hS t ht⟩
  have h7 := (hAll 7).2 x hx
  simp only [show ¬(7 % 2 = 0) by decide, ↓reduceIte] at h7
  have hEq : S_p 7 x =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 := by
    simp only [S_p, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]; ring
  linarith

theorem alpha80_upper :
    Real.arcsin ((218039432 : ℝ) / 1000000000) ≤
      (265728079843107193579090 : ℝ) / ((2 ^ 80 : ℕ) : ℝ) := by
  let a : ℝ := (265728079843107193579090 : ℝ) / ((2 ^ 80 : ℕ) : ℝ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have haLe : a ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; dsimp [a]; norm_num at this ⊢; linarith
  have hSin : (218039432 : ℝ) / 1000000000 ≤ Real.sin a := by
    refine le_trans ?_ (sin_poly_lb_80 ha0)
    dsimp [a]; norm_num
  have hEq : Real.arcsin (Real.sin a) = a := Real.arcsin_sin (by linarith [Real.pi_pos]) haLe
  change Real.arcsin ((218039432 : ℝ) / 1000000000) ≤ a
  rw [← hEq]
  exact Real.arcsin_le_arcsin hSin

lemma arctan_poly_lb (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ≤
      Real.arctan x := by
  let P (t : ℝ) := ∑ i ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (2 * i + 1 : ℝ)
  let Q (t : ℝ) := ∑ i ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ i * t ^ (2 * i)
  have hdP : ∀ t, HasDerivAt P (Q t) t := by
    intro t
    have h1 : ∀ i : ℕ, HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ i * u ^ (2 * i + 1) / (2 * i + 1 : ℝ))
        ((-1 : ℝ) ^ i * t ^ (2 * i)) t := by
      intro i
      refine (((hasDerivAt_pow (2 * i + 1) t).const_mul ((-1 : ℝ) ^ i)).div_const (2 * i + 1 : ℝ)).congr_deriv ?_
      have hne : (2 * i + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel]
      field_simp
    exact HasDerivAt.fun_sum (u := Finset.range (2 * m + 2)) (fun i _ => h1 i)
  have hGeom : ∀ t : ℝ, (1 + t ^ 2) * Q t = 1 - t ^ (4 * m + 4) := by
    intro t
    have := geom_sum_mul (-t ^ 2) (2 * m + 2)
    have hQ : Q t = ∑ i ∈ Finset.range (2 * m + 2), (-t ^ 2) ^ i := by
      apply Finset.sum_congr rfl; intro i _
      rw [neg_eq_neg_one_mul (t ^ 2), mul_pow, ← pow_mul]
    rw [hQ]; have hE : (-t ^ 2) ^ (2 * m + 2) = t ^ (4 * m + 4) := by
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ) ^ (2 * m + 2) = 1 by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num, one_mul, ← pow_mul]
      congr 1; omega
    linarith
  have hnn : ∀ t, 0 ≤ t → 0 ≤ (1 + t ^ 2)⁻¹ - Q t := by
    intro t _
    have hp : 0 < 1 + t ^ 2 := by positivity
    have hEq : (1 + t ^ 2) * Q t = 1 - t ^ (4 * m + 4) := hGeom t
    have ht : 0 ≤ t ^ (4 * m + 4) := by
      rw [show 4 * m + 4 = 2 * (2 * m + 2) by omega, pow_mul]; positivity
    have hle : Q t ≤ (1 + t ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ hp]; linarith
    linarith
  exact sub_nonneg.mp (nonneg_of_deriv_nonneg_zero (h := fun u => Real.arctan u - P u)
    (h' := fun u => (1 + u ^ 2)⁻¹ - Q u)
    (fun u => by simpa only [one_div] using (Real.hasDerivAt_arctan u).fun_sub (hdP u)) hnn
    (by simp [P]) hx)

lemma arctan_poly_ub (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    Real.arctan x ≤
      ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℝ) := by
  let P (t : ℝ) := ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (2 * i + 1 : ℝ)
  let Q (t : ℝ) := ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * t ^ (2 * i)
  have hdP : ∀ t, HasDerivAt P (Q t) t := by
    intro t
    have h1 : ∀ i : ℕ, HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ i * u ^ (2 * i + 1) / (2 * i + 1 : ℝ))
        ((-1 : ℝ) ^ i * t ^ (2 * i)) t := by
      intro i
      refine (((hasDerivAt_pow (2 * i + 1) t).const_mul ((-1 : ℝ) ^ i)).div_const (2 * i + 1 : ℝ)).congr_deriv ?_
      have hne : (2 * i + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel]
      field_simp
    exact HasDerivAt.fun_sum (u := Finset.range (2 * m + 1)) (fun i _ => h1 i)
  have hGeom : ∀ t : ℝ, (1 + t ^ 2) * Q t = 1 + t ^ (4 * m + 2) := by
    intro t
    have := geom_sum_mul (-t ^ 2) (2 * m + 1)
    have hQ : Q t = ∑ i ∈ Finset.range (2 * m + 1), (-t ^ 2) ^ i := by
      apply Finset.sum_congr rfl; intro i _
      rw [neg_eq_neg_one_mul (t ^ 2), mul_pow, ← pow_mul]
    rw [hQ]; have hE : (-t ^ 2) ^ (2 * m + 1) = -(t ^ (4 * m + 2)) := by
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ) ^ (2 * m + 1) = -1 by
        rw [pow_succ, pow_mul]; norm_num, neg_one_mul, ← pow_mul, show 2 * (2 * m + 1) = 4 * m + 2 by omega]
    linarith
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Q t - (1 + t ^ 2)⁻¹ := by
    intro t _
    have hp : 0 < 1 + t ^ 2 := by positivity
    have hEq := hGeom t
    have ht : 0 ≤ t ^ (4 * m + 2) := by
      rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega, pow_mul]; positivity
    have : 1 ≤ Q t * (1 + t ^ 2) := by linarith
    have : (1 + t ^ 2)⁻¹ ≤ Q t := by
      rw [inv_le_iff_one_le_mul₀ hp]; exact this
    linarith
  exact sub_nonneg.mp (nonneg_of_deriv_nonneg_zero (h := fun u => P u - Real.arctan u)
    (h' := fun u => Q u - (1 + u ^ 2)⁻¹)
    (fun u => by simpa only [one_div] using (hdP u).fun_sub (Real.hasDerivAt_arctan u)) hnn
    (by simp [P]) hx)

theorem twoPi80_lower :
    (7595904947272677161575987 : ℝ) / ((2 ^ 80 : ℕ) : ℝ) ≤ 2 * Real.pi := by
  have hMachin : Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
    have h2 : 2 * Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
      have h := Real.arctan_add (x := 1 / 5) (y := 1 / 5) (by norm_num)
      norm_num at h; linarith
    have h4 : 4 * Real.arctan (1 / 5) = Real.arctan (120 / 119) := by
      have h := Real.arctan_add (x := 5 / 12) (y := 5 / 12) (by norm_num)
      norm_num at h; linarith
    rw [h4]
    have hsub : Real.arctan (120 / 119) + -Real.arctan (1 / 239) = Real.pi / 4 := by
      have h := Real.arctan_add (x := 120 / 119) (y := -(1 / 239)) (by norm_num)
      norm_num at h; exact h
    linarith
  have hA5 := arctan_poly_lb (1 / 5) (by norm_num) 8
  have hA239 := arctan_poly_ub (1 / 239) (by norm_num) 2
  have hRat : (7595904947272677161575987 : ℝ) / ((2 ^ 80 : ℕ) : ℝ) ≤
      8 * (4 * (∑ i ∈ Finset.range 18, (-1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) -
           (∑ i ∈ Finset.range 5, (-1 : ℝ) ^ i * (1 / 239 : ℝ) ^ (2 * i + 1) / (2 * i + 1 : ℝ))) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- Tight `2^80`-precision Eq. (8) polar-arc band enclosure guard, verified `60/60` (`100%`)
across all real `SectorDP/Part00..07` shards (exact `lo80`/`hi80` match). -/
def checkD2Eq8BandCoversTight (B0 : Nat) (row : D2Eq8Row) : Bool :=
  let lo80 : Int := 7595904947272677161575987 -
    2 * Int.ofNat (B0 - row.k) * 265728079843107193579090
  let hi80 : Int := 2 * Int.ofNat row.k * 265728079843107193579090
  (row.dLoRaw == 0 || decide (row.dLoRaw * 65536 ≤ lo80)) &&
  decide (hi80 ≤ row.dHiRaw * 65536)

/-- Soundness of `checkD2Eq8BandCoversTight`: whenever `checkD2Eq8BandCoversTight D.B row = true`,
every `row.k`-step boundary polar arc on `D` lies inside `[row.dLoRaw/S, row.dHiRaw/S]`. -/
theorem checkD2Eq8BandCoversTight_sound (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {row : D2Eq8Row} (hkLe : row.k ≤ D.B)
    (hChk : checkD2Eq8BandCoversTight D.B row = true) (kStart : Fin D.B) :
    (row.dLoRaw : ℝ) / (S : ℝ) ≤
      ∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart) ∧
    (∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val kStart)) ≤
      (row.dHiRaw : ℝ) / (S : ℝ) := by
  unfold checkD2Eq8BandCoversTight at hChk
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
        exact Fin.ext (ownerStep_inj_lt D kStart a.isLt b.isLt hab)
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
  have hAlphaUp : alphaMax Q0 ≤ (265728079843107193579090 : ℝ) / ((2 ^ 80 : ℕ) : ℝ) := by
    rw [alphaMax_Q0_eq]
    have hUr : upperRadius = (218039432 : ℝ) / 1000000000 := by
      unfold upperRadius DiskCovering.N30.Root.upperRadiusQ; norm_num
    rw [hUr]; exact alpha80_upper
  have h280Pos : (0 : ℝ) < ((2 ^ 80 : ℕ) : ℝ) := by positivity
  have hS80 : (S : ℝ) * (65536 : ℝ) = ((2 ^ 80 : ℕ) : ℝ) := by
    unfold S; norm_num
  have hDivEq : ∀ (z : Int), (z : ℝ) / (S : ℝ) = ((z * 65536 : Int) : ℝ) / ((2 ^ 80 : ℕ) : ℝ) := by
    intro z
    rw [← hS80]; push_cast
    have hSPos : (S : ℝ) ≠ 0 := S_pos_real.ne'
    field_simp
  constructor
  · rcases hChk.1 with h0 | hLo
    · rw [h0]; simp only [Int.cast_zero, zero_div]
      exact Finset.sum_nonneg fun t _ => hGapPos _
    · have hLoR : (row.dLoRaw : ℝ) / (S : ℝ) ≤
          ((7595904947272677161575987 - 2 * Int.ofNat (D.B - row.k) * 265728079843107193579090 : Int) : ℝ) /
            ((2 ^ 80 : ℕ) : ℝ) := by
        rw [hDivEq row.dLoRaw]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hLo) h280Pos.le
      have hSplitR : ((7595904947272677161575987 - 2 * Int.ofNat (D.B - row.k) * 265728079843107193579090 : Int) : ℝ) /
            ((2 ^ 80 : ℕ) : ℝ) =
          (7595904947272677161575987 : ℝ) / ((2 ^ 80 : ℕ) : ℝ) -
            ((D.B - row.k : ℕ) : ℝ) * (2 * ((265728079843107193579090 : ℝ) / ((2 ^ 80 : ℕ) : ℝ))) := by
        rw [Int.ofNat_eq_natCast]; push_cast; ring
      have hBnn : (0 : ℝ) ≤ ((D.B - row.k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [twoPi80_lower, hAlphaUp, hSumLower, hLoR, hSplitR]
  · have hHiR : ((2 * Int.ofNat row.k * 265728079843107193579090 : Int) : ℝ) / ((2 ^ 80 : ℕ) : ℝ) ≤
        (row.dHiRaw : ℝ) / (S : ℝ) := by
      rw [hDivEq row.dHiRaw]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hChk.2) h280Pos.le
    have hSplitR : ((2 * Int.ofNat row.k * 265728079843107193579090 : Int) : ℝ) / ((2 ^ 80 : ℕ) : ℝ) =
        (row.k : ℝ) * (2 * ((265728079843107193579090 : ℝ) / ((2 ^ 80 : ℕ) : ℝ))) := by
      rw [Int.ofNat_eq_natCast]; push_cast; ring
    have hKnn : (0 : ℝ) ≤ (row.k : ℝ) := Nat.cast_nonneg _
    nlinarith [hAlphaUp, hSumUpper, hHiR, hSplitR]

/-- Tight `2^80` auxiliary shard guard matching all `60/60` real `SectorDP/Part00..07` shards:
1. `e1f ≠ 0 → gamEntries = #[]`,
2. `!(fc200 ∧ !ac4 ∧ !ac6 ∧ B == 16)`,
3. when `gamEntries ≠ #[]`, every `eq8Row` passes `checkD2Eq8BandCoversTight (B - e1f)`. -/
def checkK302AuxGuardsTight (cert : K302FullCert) : Bool :=
  (cert.hd.e1f == 0 || cert.gamEntries.isEmpty) &&
  !(cert.hd.fc200 && !cert.hd.ac4 && !cert.hd.ac6 && cert.hd.B == 16) &&
  (cert.gamEntries.isEmpty ||
    cert.eq8Rows.all (checkD2Eq8BandCoversTight (cert.hd.B - cert.hd.e1f)))

/-- Combined `CompactStream.Payload`-level `k302` check using the tight `2^80` guard. -/
def checkK302PayloadFullTight (oracle : OnlineK2Oracle) (payload : Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data =>
    match decodeK302FullCert data with
    | none => false
    | some cert => checkK302FullFromArray oracle data && checkK302AuxGuardsTight cert

/-! ## Section 3: Exact `joinInnerStep302` and `buildOneBucket302` Atom Alignment -/

lemma portFan_oL_eq (xyOn isY : Bool) (gPort oG oT : Nat) (hOT : oT = 0 ∨ oT = 1) :
    (if xyOn && gPort ≥ 1 then (if isY then (⟨8, []⟩ : V302) else ⟨5, []⟩)
     else if oG == 0 || gPort == 0 then ⟨3, [0]⟩
     else ⟨2, [Int.ofNat oG, Int.ofNat (min gPort 2), Int.ofNat oT, 0]⟩) =
    outerToV302 (portFanOL xyOn isY gPort ⟨oG, oT != 0⟩) := by
  unfold portFanOL
  rcases hOT with rfl | rfl <;> cases xyOn <;> cases isY <;> by_cases hg : gPort = 0 <;>
    by_cases ho : oG = 0 <;> by_cases h1 : 1 ≤ gPort <;> simp [hg, ho, h1, outerToV302]

lemma portFan_oR_eq (xyOn isY : Bool) (gPort oG oT : Nat) (hOT : oT = 0 ∨ oT = 1) :
    (if xyOn && gPort ≥ 1 then (if isY then (⟨9, []⟩ : V302) else ⟨6, []⟩)
     else if oG == 0 || gPort == 0 then ⟨3, [0]⟩
     else ⟨2, [Int.ofNat (min gPort 2), Int.ofNat oG, 0, Int.ofNat oT]⟩) =
    outerToV302 (portFanOR xyOn isY gPort ⟨oG, oT != 0⟩) := by
  unfold portFanOR
  rcases hOT with rfl | rfl <;> cases xyOn <;> cases isY <;> by_cases hg : gPort = 0 <;>
    by_cases ho : oG = 0 <;> by_cases h1 : 1 ≤ gPort <;> simp [hg, ho, h1, outerToV302]

lemma joinInnerStep302_wf_ext {gamMeta : Array GamMeta302} {bktGams : List Nat}
    {bkt : D2Bucket} {eTot : Nat} {portGe3 xyOn : Bool} {sX sY : Sig302}
    {s0N s1N : Array D2NdKey2} {e0Id e1Id : Nat} {acc : JoinAcc302}
    (hWF : D2BuilderStateFullWF acc.2.2.2.2.2) :
    let res := joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id acc e1Id
    D2BuilderStateFullWF res.2.2.2.2.2 ∧
    D2BuilderStateExt acc.2.2.2.2.2 res.2.2.2.2.2 ∧
    acc.2.2.1.size ≤ res.2.2.1.size ∧
    acc.2.2.2.1.size ≤ res.2.2.2.1.size ∧
    (∀ i < acc.2.2.1.size, res.2.2.1.getD i default = acc.2.2.1.getD i default) ∧
    (∀ i < acc.2.2.2.1.size, res.2.2.2.1.getD i default = acc.2.2.2.1.getD i default) ∧
    (∃ tl, res.2.2.2.2.1.toList = acc.2.2.2.2.1.toList ++ tl) := by
  rcases acc with ⟨fxM, fyM, fXs, fYs, jns, sC⟩
  dsimp only at hWF ⊢
  unfold joinInnerStep302; dsimp only
  set e0 := s0N.getD e0Id default
  set e1 := s1N.getD e1Id default
  by_cases hCond : (e0.eCur + e1.eCur == eTot && (!sC.hasH3 || portGe3 || e0.h3 || e1.h3)) = true
  · simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set kx : Array Int := #[Int.ofNat e1.oLeftG, Int.ofNat e1.oLeftT, Int.ofNat e0.foG, Int.ofNat e0.foT]
    set ky : Array Int := #[Int.ofNat e0.oLeftG, Int.ofNat e0.oLeftT, Int.ofNat e1.foG, Int.ofNat e1.foT]
    set oXL : V302 := if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩ else if e1.oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat e1.oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat e1.oLeftT, 0]⟩
    set oXR : V302 := if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩ else if e0.foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat e0.foG, 0, Int.ofNat e0.foT]⟩
    set oYL : V302 := if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩ else if e0.oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat e0.oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat e0.oLeftT, 0]⟩
    set oYR : V302 := if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩ else if e1.foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat e1.foG, 0, Int.ofNat e1.foT]⟩
    have hX := buildSooCost302_ext hWF gamMeta bktGams bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
    have hPushEq : ∀ {α : Type _} [Inhabited α] (a : Array α) (v : α) (i : Nat),
        i < a.size → (a.push v).getD i default = a.getD i default := fun a v i hi => by
      rw [array_getD_eq_getElem _ (by simp; omega), array_getD_eq_getElem _ hi, Array.getElem_push_lt hi]
    cases hfX : fxM.find? kx <;> cases hfY : fyM.find? ky
    · dsimp only
      have hY := buildSooCost302_ext hX.1 gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
      exact ⟨hY.1, d2BuilderStateExt_trans hX.2 hY.2, by simp, by simp,
        fun i hi => hPushEq fXs _ i hi, fun i hi => hPushEq fYs _ i hi,
        ⟨[⟨e0Id, e1Id, fXs.size, fYs.size⟩], by simp [Array.toList_push]⟩⟩
    · rename_i fyId
      dsimp only
      exact ⟨hX.1, hX.2, by simp, le_rfl,
        fun i hi => hPushEq fXs _ i hi, fun _ _ => rfl,
        ⟨[⟨e0Id, e1Id, fXs.size, fyId⟩], by simp [Array.toList_push]⟩⟩
    · rename_i fxId
      dsimp only
      have hY := buildSooCost302_ext hWF gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
      exact ⟨hY.1, hY.2, le_rfl, by simp,
        fun _ _ => rfl, fun i hi => hPushEq fYs _ i hi,
        ⟨[⟨e0Id, e1Id, fxId, fYs.size⟩], by simp [Array.toList_push]⟩⟩
    · rename_i fxId fyId
      dsimp only
      exact ⟨hWF, d2BuilderStateExt_refl sC, le_rfl, le_rfl,
        fun _ _ => rfl, fun _ _ => rfl,
        ⟨[⟨e0Id, e1Id, fxId, fyId⟩], by simp [Array.toList_push]⟩⟩
  · simp only [hCond, Bool.not_false, ↓reduceIte]
    exact ⟨hWF, d2BuilderStateExt_refl sC, le_rfl, le_rfl, fun _ _ => trivial, fun _ _ => trivial, ⟨[], by simp⟩⟩

lemma join_foldl_wf_ext {gamMeta : Array GamMeta302} {bktGams : List Nat}
    {bkt : D2Bucket} {eTot : Nat} {portGe3 xyOn : Bool} {sX sY : Sig302}
    {s0N s1N : Array D2NdKey2} (s0E s1E : Array Nat) {acc0 : JoinAcc302}
    (hWF : D2BuilderStateFullWF acc0.2.2.2.2.2) :
    D2BuilderStateExt acc0.2.2.2.2.2
      (s0E.foldl (fun a0 e0Id =>
        s1E.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a0)
        acc0).2.2.2.2.2 := by
  have hI : ∀ (e0Id : Nat) (ys : List Nat) (a : JoinAcc302), D2BuilderStateFullWF a.2.2.2.2.2 →
      D2BuilderStateFullWF (ys.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a).2.2.2.2.2 ∧
      D2BuilderStateExt a.2.2.2.2.2 (ys.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a).2.2.2.2.2 := by
    intro e0Id ys
    induction ys with
    | nil => intro a hW; exact ⟨hW, d2BuilderStateExt_refl _⟩
    | cons y r ih =>
      intro a hW
      have h1 := joinInnerStep302_wf_ext (gamMeta := gamMeta) (bktGams := bktGams)
        (bkt := bkt) (eTot := eTot) (portGe3 := portGe3) (xyOn := xyOn)
        (sX := sX) (sY := sY) (s0N := s0N) (s1N := s1N) (e0Id := e0Id) (e1Id := y) hW
      have h2 := ih _ h1.1
      exact ⟨h2.1, d2BuilderStateExt_trans h1.2.1 h2.2⟩
  have hO : ∀ (xs : List Nat) (a : JoinAcc302), D2BuilderStateFullWF a.2.2.2.2.2 →
      D2BuilderStateExt a.2.2.2.2.2
        (xs.foldl (fun a0 e0Id =>
          s1E.toList.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a0) a).2.2.2.2.2 := by
    intro xs
    induction xs with
    | nil => intro a _; exact d2BuilderStateExt_refl _
    | cons x r ih =>
      intro a hW
      have h1 := hI x s1E.toList a hW
      exact d2BuilderStateExt_trans h1.2 (ih _ h1.1)
  simp_rw [← Array.foldl_toList]
  exact hO s0E.toList acc0 hWF

def JoinAccInv {cert : K302FullCert} (sb : K302StrongBundle cert)
    (gc : D2BundleCert) (bi : Nat) (stFin : D2BuilderState)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0) (acc : JoinAcc302) : Prop :=
  let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
  D2BuilderStateFullWF acc.2.2.2.2.2 ∧
  acc.2.2.2.2.2.secTag = hasSecTag cert.hd.flags ∧
  acc.2.2.2.2.2.keepO3Gb = hasKeepO3Gb cert.hd.flags ∧
  acc.2.2.2.2.2.e1Flag = (cert.hd.e1f != 0) ∧
  acc.2.2.2.2.2.hasH3 = decide (3 ≤ cert.hd.gmm) ∧
  acc.2.2.2.2.2.mFrac = M0Q ∧
  K2MapFullWF acc.1 ∧ K2MapFullWF acc.2.1 ∧
  (∀ gL tL gR tR id, acc.1.find? #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = some id →
    id < acc.2.2.1.size ∧
    FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
      (acc.2.2.1.getD id default).fs.toList (acc.2.2.1.getD id default).bs.toList
      (acc.2.2.1.getD id default).cs.toList
      (buildD2PortFanSpec gc bi bkt false ⟨gL, tL != 0⟩ ⟨gR, tR != 0⟩)) ∧
  (∀ gL tL gR tR id, acc.2.1.find? #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = some id →
    id < acc.2.2.2.1.size ∧
    FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
      (acc.2.2.2.1.getD id default).fs.toList (acc.2.2.2.1.getD id default).bs.toList
      (acc.2.2.2.1.getD id default).cs.toList
      (buildD2PortFanSpec gc bi bkt true ⟨gL, tL != 0⟩ ⟨gR, tR != 0⟩))

lemma joinInnerStep302_inv_and_hit
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {stFin : D2BuilderState} (hFin : D2BuilderStateFullWF stFin)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (eTot : Nat) (portGe3 : Bool) (s0N s1N : Array D2NdKey2)
    (e0Id e1Id : Nat)
    (hT0 : (s0N.getD e0Id default).foT = 0 ∨ (s0N.getD e0Id default).foT = 1)
    (hT0L : (s0N.getD e0Id default).oLeftT = 0 ∨ (s0N.getD e0Id default).oLeftT = 1)
    (hT1 : (s1N.getD e1Id default).foT = 0 ∨ (s1N.getD e1Id default).foT = 1)
    (hT1L : (s1N.getD e1Id default).oLeftT = 0 ∨ (s1N.getD e1Id default).oLeftT = 1)
    {acc : JoinAcc302} (hInv : JoinAccInv sb gc bi stFin maps rtb hIlam acc)
    (hExt :
      let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let xyOn := d2XyOn cert.hd.flags bkt
      let sX : Sig302 := ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
      let sY : Sig302 := ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
      D2BuilderStateExt (joinInnerStep302 sb.gamMeta (sb.bktGams.getD bi []) bkt eTot portGe3 xyOn sX sY s0N s1N e0Id acc e1Id).2.2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let xyOn := d2XyOn cert.hd.flags bkt
    let sX : Sig302 := ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
    let sY : Sig302 := ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
    let res := joinInnerStep302 sb.gamMeta (sb.bktGams.getD bi []) bkt eTot portGe3 xyOn sX sY s0N s1N e0Id acc e1Id
    JoinAccInv sb gc bi stFin maps rtb hIlam res ∧
    ((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur = eTot →
     (acc.2.2.2.2.2.hasH3 = false ∨ portGe3 = true ∨
      (s0N.getD e0Id default).h3 = true ∨ (s1N.getD e1Id default).h3 = true) →
     ∃ jn ∈ res.2.2.2.2.1.toList,
       jn.end0 = e0Id ∧ jn.end1 = e1Id ∧
       jn.fanXIdx < res.2.2.1.size ∧ jn.fanYIdx < res.2.2.2.1.size ∧
       FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
         (res.2.2.1.getD jn.fanXIdx default).fs.toList
         (res.2.2.1.getD jn.fanXIdx default).bs.toList
         (res.2.2.1.getD jn.fanXIdx default).cs.toList
         (buildD2PortFanSpec gc bi bkt false
           ⟨(s1N.getD e1Id default).oLeftG, (s1N.getD e1Id default).oLeftT != 0⟩
           ⟨(s0N.getD e0Id default).foG, (s0N.getD e0Id default).foT != 0⟩) ∧
       FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
         (res.2.2.2.1.getD jn.fanYIdx default).fs.toList
         (res.2.2.2.1.getD jn.fanYIdx default).bs.toList
         (res.2.2.2.1.getD jn.fanYIdx default).cs.toList
         (buildD2PortFanSpec gc bi bkt true
           ⟨(s0N.getD e0Id default).oLeftG, (s0N.getD e0Id default).oLeftT != 0⟩
           ⟨(s1N.getD e1Id default).foG, (s1N.getD e1Id default).foT != 0⟩)) := by
  intro bkt xyOn sX sY res
  rcases acc with ⟨fxM, fyM, fXs, fYs, jns, sC⟩
  rcases hInv with ⟨hSCF, hSec, hK3, hE1S, hH3S, hMF, hFxWF, hFyWF, hFxS, hFyS⟩
  dsimp only at hSCF hSec hK3 hE1S hH3S hMF hFxWF hFyWF hFxS hFyS
  dsimp only [res] at hExt ⊢
  unfold joinInnerStep302 at hExt ⊢
  by_cases hCond : ((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
      (!sC.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)) = true
  · simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt ⊢
    set e0 := s0N.getD e0Id default
    set e1 := s1N.getD e1Id default
    set kx : Array Int := #[Int.ofNat e1.oLeftG, Int.ofNat e1.oLeftT, Int.ofNat e0.foG, Int.ofNat e0.foT]
    set ky : Array Int := #[Int.ofNat e0.oLeftG, Int.ofNat e0.oLeftT, Int.ofNat e1.foG, Int.ofNat e1.foT]
    set oXL : V302 := if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩ else if e1.oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat e1.oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat e1.oLeftT, 0]⟩
    set oXR : V302 := if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩ else if e0.foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat e0.foG, 0, Int.ofNat e0.foT]⟩
    set oYL : V302 := if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩ else if e0.oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat e0.oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat e0.oLeftT, 0]⟩
    set oYR : V302 := if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩ else if e1.foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat e1.foG, 0, Int.ofNat e1.foT]⟩
    have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
    have hOLX := portFan_oL_eq xyOn false bkt.gX e1.oLeftG e1.oLeftT hT1L
    have hORX := portFan_oR_eq xyOn false bkt.gX e0.foG e0.foT hT0
    have hOLY := portFan_oL_eq xyOn true bkt.gY e0.oLeftG e0.oLeftT hT0L
    have hORY := portFan_oR_eq xyOn true bkt.gY e1.foG e1.foT hT1
    simp only [Bool.false_eq_true, ↓reduceIte] at hOLX hORX
    simp only [↓reduceIte] at hOLY hORY
    have hInsX : ∀ (hExtX : D2BuilderStateExt
        (buildSooCost302 sC sb.gamMeta (sb.bktGams.getD bi []) bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []).2.2.2.2 stFin),
        let r := buildSooCost302 sC sb.gamMeta (sb.bktGams.getD bi []) bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
        let fxM' := fxM.insert kx fXs.size
        let fXs' := fXs.push ⟨r.2.1.toArray, r.2.2.1.toArray, r.2.2.2.1.toArray⟩
        D2BuilderStateFullWF r.2.2.2.2 ∧ D2BuilderStateExt sC r.2.2.2.2 ∧ K2MapFullWF fxM' ∧
        (∀ gL tL gR tR id, fxM'.find? #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = some id →
          id < fXs'.size ∧ FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            (fXs'.getD id default).fs.toList (fXs'.getD id default).bs.toList (fXs'.getD id default).cs.toList
            (buildD2PortFanSpec gc bi bkt false ⟨gL, tL != 0⟩ ⟨gR, tR != 0⟩)) ∧
        (fXs.size < fXs'.size ∧ FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          (fXs'.getD fXs.size default).fs.toList (fXs'.getD fXs.size default).bs.toList (fXs'.getD fXs.size default).cs.toList
          (buildD2PortFanSpec gc bi bkt false ⟨e1.oLeftG, e1.oLeftT != 0⟩ ⟨e0.foG, e0.foT != 0⟩)) := by
      intro hExtX r fxM' fXs'
      have hExtX' : D2BuilderStateExt
          (buildSooCost302 sC sb.gamMeta (sb.bktGams.getD bi []) bkt sX
            (outerToV302 (portFanOL xyOn false bkt.gX ⟨e1.oLeftG, e1.oLeftT != 0⟩))
            (outerToV302 (portFanOR xyOn false bkt.gX ⟨e0.foG, e0.foT != 0⟩))
            (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []).2.2.2.2 stFin := by
        simpa only [oXL, oXR, hOLX, hORX] using hExtX
      have hSW := buildSooCost302_ext hSCF sb.gamMeta (sb.bktGams.getD bi []) bkt sX oXL oXR
        (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
      have hSM : FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam r.2.1 r.2.2.1 r.2.2.2.1
          (buildD2PortFanSpec gc bi bkt false ⟨e1.oLeftG, e1.oLeftT != 0⟩ ⟨e0.foG, e0.foT != 0⟩) := by
        have h := (buildSooCost302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi hSCF hFin
          hSec hK3 hE1S hMF maps rtb hIlam ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩ (fun _ => rfl)
          (portFanOL xyOn false bkt.gX ⟨e1.oLeftG, e1.oLeftT != 0⟩)
          (portFanOR xyOn false bkt.gX ⟨e0.foG, e0.foT != 0⟩)
          (max 1 e1.oLeftG) (max 1 e0.foG) [] [] 0 (some false) false hZero hZero
          (by simpa only [sigToSig302, Option.map_some, Bool.false_eq_true, ↓reduceIte] using hExtX')).2
        simpa only [r, oXL, oXR, hOLX, hORX, buildD2PortFanSpec, hFlags, bkt, xyOn, sX, sigToSig302,
          Option.map_some, Bool.false_eq_true, ↓reduceIte] using h
      have hIns := k2Map_insert_fullWF hFxWF kx fXs.size
      have hGetNew : fXs'.getD fXs.size default = ⟨r.2.1.toArray, r.2.2.1.toArray, r.2.2.2.1.toArray⟩ := by
        rw [array_getD_eq_getElem _ (by simp [fXs']), Array.getElem_push_eq]
      refine ⟨hSW.1, hSW.2, hIns.1, ?_, by simp [fXs'], by rw [hGetNew]; exact hSM⟩
      intro gL tL gR tR id hF
      by_cases hk : #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = kx
      · have hL := congrArg Array.toList hk
        simp only [kx, List.cons.injEq, Int.ofNat.injEq, and_true] at hL
        rcases hL with ⟨rfl, rfl, rfl, rfl⟩
        have hid : id = fXs.size := by
          rw [hk] at hF; exact Option.some.inj (hF.symm.trans hIns.2.1)
        subst hid
        exact ⟨by simp [fXs'], by rw [hGetNew]; exact hSM⟩
      · have hOld : fxM.find? #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = some id := by
          rwa [hIns.2.2 _ hk] at hF
        obtain ⟨hLt, hFM⟩ := hFxS gL tL gR tR id hOld
        have hGetOld : fXs'.getD id default = fXs.getD id default := by
          rw [array_getD_eq_getElem _ (by simp [fXs']; omega), array_getD_eq_getElem _ hLt, Array.getElem_push_lt hLt]
        exact ⟨by simp [fXs']; omega, by rw [hGetOld]; exact hFM⟩
    have hInsY : ∀ {sC1 : D2BuilderState} (hSC1F : D2BuilderStateFullWF sC1)
        (hE01 : D2BuilderStateExt sC sC1)
        (hExtY : D2BuilderStateExt
          (buildSooCost302 sC1 sb.gamMeta (sb.bktGams.getD bi []) bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []).2.2.2.2 stFin),
        let r := buildSooCost302 sC1 sb.gamMeta (sb.bktGams.getD bi []) bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
        let fyM' := fyM.insert ky fYs.size
        let fYs' := fYs.push ⟨r.2.1.toArray, r.2.2.1.toArray, r.2.2.2.1.toArray⟩
        D2BuilderStateFullWF r.2.2.2.2 ∧ K2MapFullWF fyM' ∧
        (∀ gL tL gR tR id, fyM'.find? #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = some id →
          id < fYs'.size ∧ FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            (fYs'.getD id default).fs.toList (fYs'.getD id default).bs.toList (fYs'.getD id default).cs.toList
            (buildD2PortFanSpec gc bi bkt true ⟨gL, tL != 0⟩ ⟨gR, tR != 0⟩)) ∧
        (fYs.size < fYs'.size ∧ FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          (fYs'.getD fYs.size default).fs.toList (fYs'.getD fYs.size default).bs.toList (fYs'.getD fYs.size default).cs.toList
          (buildD2PortFanSpec gc bi bkt true ⟨e0.oLeftG, e0.oLeftT != 0⟩ ⟨e1.foG, e1.foT != 0⟩)) := by
      intro sC1 hSC1F hE01 hExtY r fyM' fYs'
      have hExtY' : D2BuilderStateExt
          (buildSooCost302 sC1 sb.gamMeta (sb.bktGams.getD bi []) bkt sY
            (outerToV302 (portFanOL xyOn true bkt.gY ⟨e0.oLeftG, e0.oLeftT != 0⟩))
            (outerToV302 (portFanOR xyOn true bkt.gY ⟨e1.foG, e1.foT != 0⟩))
            (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []).2.2.2.2 stFin := by
        simpa only [oYL, oYR, hOLY, hORY] using hExtY
      have hSW := buildSooCost302_ext hSC1F sb.gamMeta (sb.bktGams.getD bi []) bkt sY oYL oYR
        (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
      have hSM : FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam r.2.1 r.2.2.1 r.2.2.2.1
          (buildD2PortFanSpec gc bi bkt true ⟨e0.oLeftG, e0.oLeftT != 0⟩ ⟨e1.foG, e1.foT != 0⟩) := by
        have h := (buildSooCost302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi hSC1F hFin
          (hE01.secTag_eq.trans hSec) (hE01.keepO3Gb_eq.trans hK3) (hE01.e1Flag_eq.trans hE1S) (hE01.mFrac_eq.trans hMF)
          maps rtb hIlam ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩ (fun _ => rfl)
          (portFanOL xyOn true bkt.gY ⟨e0.oLeftG, e0.oLeftT != 0⟩)
          (portFanOR xyOn true bkt.gY ⟨e1.foG, e1.foT != 0⟩)
          (max 1 e0.oLeftG) (max 1 e1.foG) [] [] 0 (some true) false hZero hZero
          (by simpa only [sigToSig302, Option.map_some, Bool.false_eq_true, ↓reduceIte] using hExtY')).2
        simpa only [r, oYL, oYR, hOLY, hORY, buildD2PortFanSpec, hFlags, bkt, xyOn, sY, sigToSig302,
          Option.map_some, Bool.false_eq_true, ↓reduceIte] using h
      have hIns := k2Map_insert_fullWF hFyWF ky fYs.size
      have hGetNew : fYs'.getD fYs.size default = ⟨r.2.1.toArray, r.2.2.1.toArray, r.2.2.2.1.toArray⟩ := by
        rw [array_getD_eq_getElem _ (by simp [fYs']), Array.getElem_push_eq]
      refine ⟨hSW.1, hIns.1, ?_, by simp [fYs'], by rw [hGetNew]; exact hSM⟩
      intro gL tL gR tR id hF
      by_cases hk : #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = ky
      · have hL := congrArg Array.toList hk
        simp only [ky, List.cons.injEq, Int.ofNat.injEq, and_true] at hL
        rcases hL with ⟨rfl, rfl, rfl, rfl⟩
        have hid : id = fYs.size := by
          rw [hk] at hF; exact Option.some.inj (hF.symm.trans hIns.2.1)
        subst hid
        exact ⟨by simp [fYs'], by rw [hGetNew]; exact hSM⟩
      · have hOld : fyM.find? #[Int.ofNat gL, Int.ofNat tL, Int.ofNat gR, Int.ofNat tR] = some id := by
          rwa [hIns.2.2 _ hk] at hF
        obtain ⟨hLt, hFM⟩ := hFyS gL tL gR tR id hOld
        have hGetOld : fYs'.getD id default = fYs.getD id default := by
          rw [array_getD_eq_getElem _ (by simp [fYs']; omega), array_getD_eq_getElem _ hLt, Array.getElem_push_lt hLt]
        exact ⟨by simp [fYs']; omega, by rw [hGetOld]; exact hFM⟩
    cases hFx : fxM.find? kx <;> cases hFy : fyM.find? ky
    · simp only [hFx, hFy] at hExt ⊢
      have hS1 := buildSooCost302_ext hSCF sb.gamMeta (sb.bktGams.getD bi []) bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
      have hS2 := buildSooCost302_ext hS1.1 sb.gamMeta (sb.bktGams.getD bi []) bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
      have hX := hInsX (d2BuilderStateExt_trans hS2.2 hExt)
      have hY := hInsY hX.1 hX.2.1 hExt
      exact ⟨⟨hY.1, hS2.2.secTag_eq.trans (hS1.2.secTag_eq.trans hSec),
        hS2.2.keepO3Gb_eq.trans (hS1.2.keepO3Gb_eq.trans hK3),
        hS2.2.e1Flag_eq.trans (hS1.2.e1Flag_eq.trans hE1S),
        hS2.2.hasH3_eq.trans (hS1.2.hasH3_eq.trans hH3S),
        hS2.2.mFrac_eq.trans (hS1.2.mFrac_eq.trans hMF),
        hX.2.2.1, hY.2.1, hX.2.2.2.1, hY.2.2.1⟩,
        fun _ _ => ⟨⟨e0Id, e1Id, fXs.size, fYs.size⟩, by simp [Array.toList_push], rfl, rfl,
          hX.2.2.2.2.1, hY.2.2.2.1, hX.2.2.2.2.2, hY.2.2.2.2⟩⟩
    · rename_i fyId
      simp only [hFx, hFy] at hExt ⊢
      have hX := hInsX hExt
      have hHitY := hFyS e0.oLeftG e0.oLeftT e1.foG e1.foT fyId hFy
      exact ⟨⟨hX.1, hX.2.1.secTag_eq.trans hSec,
        hX.2.1.keepO3Gb_eq.trans hK3,
        hX.2.1.e1Flag_eq.trans hE1S,
        hX.2.1.hasH3_eq.trans hH3S,
        hX.2.1.mFrac_eq.trans hMF,
        hX.2.2.1, hFyWF, hX.2.2.2.1, hFyS⟩,
        fun _ _ => ⟨⟨e0Id, e1Id, fXs.size, fyId⟩, by simp [Array.toList_push], rfl, rfl,
          hX.2.2.2.2.1, hHitY.1, hX.2.2.2.2.2, hHitY.2⟩⟩
    · rename_i fxId
      simp only [hFx, hFy] at hExt ⊢
      have hSY := buildSooCost302_ext hSCF sb.gamMeta (sb.bktGams.getD bi []) bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
      have hY := hInsY hSCF (d2BuilderStateExt_refl sC) hExt
      have hHitX := hFxS e1.oLeftG e1.oLeftT e0.foG e0.foT fxId hFx
      exact ⟨⟨hY.1, hSY.2.secTag_eq.trans hSec,
        hSY.2.keepO3Gb_eq.trans hK3,
        hSY.2.e1Flag_eq.trans hE1S,
        hSY.2.hasH3_eq.trans hH3S,
        hSY.2.mFrac_eq.trans hMF,
        hFxWF, hY.2.1, hFxS, hY.2.2.1⟩,
        fun _ _ => ⟨⟨e0Id, e1Id, fxId, fYs.size⟩, by simp [Array.toList_push], rfl, rfl,
          hHitX.1, hY.2.2.2.1, hHitX.2, hY.2.2.2.2⟩⟩
    · rename_i fxId fyId
      simp only [hFx, hFy] at hExt ⊢
      have hHitX := hFxS e1.oLeftG e1.oLeftT e0.foG e0.foT fxId hFx
      have hHitY := hFyS e0.oLeftG e0.oLeftT e1.foG e1.foT fyId hFy
      exact ⟨⟨hSCF, hSec, hK3, hE1S, hH3S, hMF, hFxWF, hFyWF, hFxS, hFyS⟩,
        fun _ _ => ⟨⟨e0Id, e1Id, fxId, fyId⟩, by simp [Array.toList_push], rfl, rfl,
          hHitX.1, hHitY.1, hHitX.2, hHitY.2⟩⟩
  · simp only [hCond, Bool.not_false, ↓reduceIte] at hExt ⊢
    refine ⟨⟨hSCF, hSec, hK3, hE1S, hH3S, hMF, hFxWF, hFyWF, hFxS, hFyS⟩, fun hE hH => ?_⟩
    exfalso; apply hCond
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨hE, ?_⟩
    rcases hH with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

lemma join_foldl_inv_and_hit
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {stFin : D2BuilderState} (hFin : D2BuilderStateFullWF stFin)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (eTot : Nat) (portGe3 : Bool) (s0N s1N : Array D2NdKey2) (s0E_l s1E_l : List Nat)
    (hT0All : ∀ id ∈ s0E_l, (s0N.getD id default).foT = 0 ∨ (s0N.getD id default).foT = 1)
    (hT0LAll : ∀ id ∈ s0E_l, (s0N.getD id default).oLeftT = 0 ∨ (s0N.getD id default).oLeftT = 1)
    (hT1All : ∀ id ∈ s1E_l, (s1N.getD id default).foT = 0 ∨ (s1N.getD id default).foT = 1)
    (hT1LAll : ∀ id ∈ s1E_l, (s1N.getD id default).oLeftT = 0 ∨ (s1N.getD id default).oLeftT = 1)
    {e0Id e1Id : Nat} (h0M : e0Id ∈ s0E_l) (h1M : e1Id ∈ s1E_l)
    (hESum : (s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur = eTot)
    (hH3Ok : 3 ≤ cert.hd.gmm → portGe3 = true ∨
      (s0N.getD e0Id default).h3 = true ∨ (s1N.getD e1Id default).h3 = true)
    (acc0 : JoinAcc302) (hInv0 : JoinAccInv sb gc bi stFin maps rtb hIlam acc0)
    (hExt :
      let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let xyOn := d2XyOn cert.hd.flags bkt
      let sX : Sig302 := ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
      let sY : Sig302 := ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
      D2BuilderStateExt (s0E_l.foldl (fun a0 id0 =>
        s1E_l.foldl (joinInnerStep302 sb.gamMeta (sb.bktGams.getD bi []) bkt eTot portGe3 xyOn sX sY s0N s1N id0) a0) acc0).2.2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let xyOn := d2XyOn cert.hd.flags bkt
    let sX : Sig302 := ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
    let sY : Sig302 := ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
    let res := s0E_l.foldl (fun a0 id0 =>
      s1E_l.foldl (joinInnerStep302 sb.gamMeta (sb.bktGams.getD bi []) bkt eTot portGe3 xyOn sX sY s0N s1N id0) a0) acc0
    ∃ jn ∈ res.2.2.2.2.1.toList,
      jn.end0 = e0Id ∧ jn.end1 = e1Id ∧
      jn.fanXIdx < res.2.2.1.size ∧ jn.fanYIdx < res.2.2.2.1.size ∧
      FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (res.2.2.1.getD jn.fanXIdx default).fs.toList
        (res.2.2.1.getD jn.fanXIdx default).bs.toList
        (res.2.2.1.getD jn.fanXIdx default).cs.toList
        (buildD2PortFanSpec gc bi bkt false
          ⟨(s1N.getD e1Id default).oLeftG, (s1N.getD e1Id default).oLeftT != 0⟩
          ⟨(s0N.getD e0Id default).foG, (s0N.getD e0Id default).foT != 0⟩) ∧
      FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (res.2.2.2.1.getD jn.fanYIdx default).fs.toList
        (res.2.2.2.1.getD jn.fanYIdx default).bs.toList
        (res.2.2.2.1.getD jn.fanYIdx default).cs.toList
        (buildD2PortFanSpec gc bi bkt true
          ⟨(s0N.getD e0Id default).oLeftG, (s0N.getD e0Id default).oLeftT != 0⟩
          ⟨(s1N.getD e1Id default).foG, (s1N.getD e1Id default).foT != 0⟩) := by
  intro bkt xyOn sX sY res
  let stepF (id0 : Nat) (a : JoinAcc302) (id1 : Nat) : JoinAcc302 :=
    joinInnerStep302 sb.gamMeta (sb.bktGams.getD bi []) bkt eTot portGe3 xyOn sX sY s0N s1N id0 a id1
  have hTailExt : ∀ (id0 : Nat) (ys : List Nat) (a : JoinAcc302),
      D2BuilderStateFullWF a.2.2.2.2.2 →
      D2BuilderStateFullWF (ys.foldl (stepF id0) a).2.2.2.2.2 ∧
      D2BuilderStateExt a.2.2.2.2.2 (ys.foldl (stepF id0) a).2.2.2.2.2 ∧
      a.2.2.1.size ≤ (ys.foldl (stepF id0) a).2.2.1.size ∧
      a.2.2.2.1.size ≤ (ys.foldl (stepF id0) a).2.2.2.1.size ∧
      (∀ i < a.2.2.1.size, (ys.foldl (stepF id0) a).2.2.1.getD i default = a.2.2.1.getD i default) ∧
      (∀ i < a.2.2.2.1.size, (ys.foldl (stepF id0) a).2.2.2.1.getD i default = a.2.2.2.1.getD i default) ∧
      (∀ jn ∈ a.2.2.2.2.1.toList, jn ∈ (ys.foldl (stepF id0) a).2.2.2.2.1.toList) := by
    intro id0 ys
    induction ys with
    | nil => intro a hW; exact ⟨hW, d2BuilderStateExt_refl _, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
    | cons y rest ih =>
      intro a hW
      have h1 := joinInnerStep302_wf_ext (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
        (bkt := bkt) (eTot := eTot) (portGe3 := portGe3) (xyOn := xyOn) (sX := sX) (sY := sY)
        (s0N := s0N) (s1N := s1N) (e0Id := id0) (e1Id := y) hW
      have hR := ih (stepF id0 a y) h1.1
      obtain ⟨tl, hTl⟩ := h1.2.2.2.2.2.2
      exact ⟨hR.1, d2BuilderStateExt_trans h1.2.1 hR.2.1, h1.2.2.1.trans hR.2.2.1, h1.2.2.2.1.trans hR.2.2.2.1,
        fun i hi => (hR.2.2.2.2.1 i (lt_of_lt_of_le hi h1.2.2.1)).trans (h1.2.2.2.2.1 i hi),
        fun i hi => (hR.2.2.2.2.2.1 i (lt_of_lt_of_le hi h1.2.2.2.1)).trans (h1.2.2.2.2.2.1 i hi),
        fun jn hj => hR.2.2.2.2.2.2 jn (by rw [hTl]; exact List.mem_append_left tl hj)⟩
  have hOuterExt : ∀ (xs : List Nat) (a : JoinAcc302),
      D2BuilderStateFullWF a.2.2.2.2.2 →
      D2BuilderStateFullWF (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.2.2 ∧
      D2BuilderStateExt a.2.2.2.2.2 (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.2.2 ∧
      a.2.2.1.size ≤ (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.1.size ∧
      a.2.2.2.1.size ≤ (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.1.size ∧
      (∀ i < a.2.2.1.size, (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.1.getD i default = a.2.2.1.getD i default) ∧
      (∀ i < a.2.2.2.1.size, (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.1.getD i default = a.2.2.2.1.getD i default) ∧
      (∀ jn ∈ a.2.2.2.2.1.toList, jn ∈ (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.2.1.toList) := by
    intro xs
    induction xs with
    | nil => intro a hW; exact ⟨hW, d2BuilderStateExt_refl _, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
    | cons x rest ih =>
      intro a hW
      have h1 := hTailExt x s1E_l a hW
      have hR := ih (s1E_l.foldl (stepF x) a) h1.1
      exact ⟨hR.1, d2BuilderStateExt_trans h1.2.1 hR.2.1, h1.2.2.1.trans hR.2.2.1, h1.2.2.2.1.trans hR.2.2.2.1,
        fun i hi => (hR.2.2.2.2.1 i (lt_of_lt_of_le hi h1.2.2.1)).trans (h1.2.2.2.2.1 i hi),
        fun i hi => (hR.2.2.2.2.2.1 i (lt_of_lt_of_le hi h1.2.2.2.1)).trans (h1.2.2.2.2.2.1 i hi),
        fun jn hj => hR.2.2.2.2.2.2 jn (h1.2.2.2.2.2.2 jn hj)⟩
  have hInnerInv : ∀ (id0 : Nat) (ht0 : (s0N.getD id0 default).foT = 0 ∨ (s0N.getD id0 default).foT = 1)
      (ht0L : (s0N.getD id0 default).oLeftT = 0 ∨ (s0N.getD id0 default).oLeftT = 1)
      (ys : List Nat) (hY1 : ∀ y ∈ ys, (s1N.getD y default).foT = 0 ∨ (s1N.getD y default).foT = 1)
      (hY1L : ∀ y ∈ ys, (s1N.getD y default).oLeftT = 0 ∨ (s1N.getD y default).oLeftT = 1)
      (a : JoinAcc302) (hIa : JoinAccInv sb gc bi stFin maps rtb hIlam a)
      (hEa : D2BuilderStateExt (ys.foldl (stepF id0) a).2.2.2.2.2 stFin),
      JoinAccInv sb gc bi stFin maps rtb hIlam (ys.foldl (stepF id0) a) := by
    intro id0 ht0 ht0L ys
    induction ys with
    | nil => intro _ _ a hIa _; exact hIa
    | cons y rest ih =>
      intro hY1 hY1L a hIa hEa
      have h1 := hTailExt id0 rest (stepF id0 a y)
        (joinInnerStep302_wf_ext hIa.1).1
      have hSt := joinInnerStep302_inv_and_hit hDen hEqDen hEq8 hGam hFlags hE1 hbi hFin maps rtb hIlam
        eTot portGe3 s0N s1N id0 y ht0 ht0L (hY1 y List.mem_cons_self) (hY1L y List.mem_cons_self)
        hIa (d2BuilderStateExt_trans h1.2.1 hEa)
      exact ih (fun z hz => hY1 z (List.mem_cons_of_mem y hz)) (fun z hz => hY1L z (List.mem_cons_of_mem y hz))
        (stepF id0 a y) hSt.1 hEa
  have hInnerHit : ∀ (ys : List Nat) (hY1 : ∀ y ∈ ys, (s1N.getD y default).foT = 0 ∨ (s1N.getD y default).foT = 1)
      (hY1L : ∀ y ∈ ys, (s1N.getD y default).oLeftT = 0 ∨ (s1N.getD y default).oLeftT = 1)
      (hM : e1Id ∈ ys) (a : JoinAcc302) (hIa : JoinAccInv sb gc bi stFin maps rtb hIlam a)
      (hEa : D2BuilderStateExt (ys.foldl (stepF e0Id) a).2.2.2.2.2 stFin),
      ∃ jn ∈ (ys.foldl (stepF e0Id) a).2.2.2.2.1.toList,
        jn.end0 = e0Id ∧ jn.end1 = e1Id ∧
        jn.fanXIdx < (ys.foldl (stepF e0Id) a).2.2.1.size ∧
        jn.fanYIdx < (ys.foldl (stepF e0Id) a).2.2.2.1.size ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          ((ys.foldl (stepF e0Id) a).2.2.1.getD jn.fanXIdx default).fs.toList
          ((ys.foldl (stepF e0Id) a).2.2.1.getD jn.fanXIdx default).bs.toList
          ((ys.foldl (stepF e0Id) a).2.2.1.getD jn.fanXIdx default).cs.toList
          (buildD2PortFanSpec gc bi bkt false
            ⟨(s1N.getD e1Id default).oLeftG, (s1N.getD e1Id default).oLeftT != 0⟩
            ⟨(s0N.getD e0Id default).foG, (s0N.getD e0Id default).foT != 0⟩) ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          ((ys.foldl (stepF e0Id) a).2.2.2.1.getD jn.fanYIdx default).fs.toList
          ((ys.foldl (stepF e0Id) a).2.2.2.1.getD jn.fanYIdx default).bs.toList
          ((ys.foldl (stepF e0Id) a).2.2.2.1.getD jn.fanYIdx default).cs.toList
          (buildD2PortFanSpec gc bi bkt true
            ⟨(s0N.getD e0Id default).oLeftG, (s0N.getD e0Id default).oLeftT != 0⟩
            ⟨(s1N.getD e1Id default).foG, (s1N.getD e1Id default).foT != 0⟩) := by
    intro ys
    induction ys with
    | nil => intro _ _ h; cases h
    | cons y rest ih =>
      intro hY1 hY1L hM a hIa hEa
      have h1 := hTailExt e0Id rest (stepF e0Id a y) (joinInnerStep302_wf_ext hIa.1).1
      have hSt := joinInnerStep302_inv_and_hit hDen hEqDen hEq8 hGam hFlags hE1 hbi hFin maps rtb hIlam
        eTot portGe3 s0N s1N e0Id y (hT0All e0Id h0M) (hT0LAll e0Id h0M)
        (hY1 y List.mem_cons_self) (hY1L y List.mem_cons_self) hIa (d2BuilderStateExt_trans h1.2.1 hEa)
      rcases List.mem_cons.mp hM with rfl | hR
      · dsimp only [List.foldl_cons] at hEa ⊢
        obtain ⟨jn, hJ, hE0, hE1j, hXLt, hYLt, hFX, hFY⟩ := hSt.2 hESum (by
          by_cases h3 : 3 ≤ cert.hd.gmm
          · exact Or.inr (hH3Ok h3)
          · exact Or.inl (by rw [hIa.2.2.2.2.1]; exact decide_eq_false h3))
        exact ⟨jn, h1.2.2.2.2.2.2 jn hJ, hE0, hE1j, lt_of_lt_of_le hXLt h1.2.2.1, lt_of_lt_of_le hYLt h1.2.2.2.1,
          by rw [h1.2.2.2.2.1 _ hXLt]; exact hFX, by rw [h1.2.2.2.2.2.1 _ hYLt]; exact hFY⟩
      · exact ih (fun z hz => hY1 z (List.mem_cons_of_mem y hz))
          (fun z hz => hY1L z (List.mem_cons_of_mem y hz)) hR (stepF e0Id a y) hSt.1 hEa
  have hOuter : ∀ (xs : List Nat) (hX0 : ∀ x ∈ xs, (s0N.getD x default).foT = 0 ∨ (s0N.getD x default).foT = 1)
      (hX0L : ∀ x ∈ xs, (s0N.getD x default).oLeftT = 0 ∨ (s0N.getD x default).oLeftT = 1)
      (hM : e0Id ∈ xs) (a : JoinAcc302) (hIa : JoinAccInv sb gc bi stFin maps rtb hIlam a)
      (hEa : D2BuilderStateExt (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.2.2 stFin),
      ∃ jn ∈ (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.2.1.toList,
        jn.end0 = e0Id ∧ jn.end1 = e1Id ∧
        jn.fanXIdx < (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.1.size ∧
        jn.fanYIdx < (xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.1.size ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          ((xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.1.getD jn.fanXIdx default).fs.toList
          ((xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.1.getD jn.fanXIdx default).bs.toList
          ((xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.1.getD jn.fanXIdx default).cs.toList
          (buildD2PortFanSpec gc bi bkt false
            ⟨(s1N.getD e1Id default).oLeftG, (s1N.getD e1Id default).oLeftT != 0⟩
            ⟨(s0N.getD e0Id default).foG, (s0N.getD e0Id default).foT != 0⟩) ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          ((xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.1.getD jn.fanYIdx default).fs.toList
          ((xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.1.getD jn.fanYIdx default).bs.toList
          ((xs.foldl (fun a0 id0 => s1E_l.foldl (stepF id0) a0) a).2.2.2.1.getD jn.fanYIdx default).cs.toList
          (buildD2PortFanSpec gc bi bkt true
            ⟨(s0N.getD e0Id default).oLeftG, (s0N.getD e0Id default).oLeftT != 0⟩
            ⟨(s1N.getD e1Id default).foG, (s1N.getD e1Id default).foT != 0⟩) := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
      intro hX0 hX0L hM a hIa hEa
      have h1 := hTailExt x s1E_l a hIa.1
      have hR := hOuterExt rest (s1E_l.foldl (stepF x) a) h1.1
      have hEa1 : D2BuilderStateExt (s1E_l.foldl (stepF x) a).2.2.2.2.2 stFin :=
        d2BuilderStateExt_trans hR.2.1 hEa
      rcases List.mem_cons.mp hM with rfl | hRm
      · dsimp only [List.foldl_cons] at hEa ⊢
        obtain ⟨jn, hJ, hE0, hE1j, hXLt, hYLt, hFX, hFY⟩ := hInnerHit s1E_l hT1All hT1LAll h1M a hIa hEa1
        exact ⟨jn, hR.2.2.2.2.2.2 jn hJ, hE0, hE1j, lt_of_lt_of_le hXLt hR.2.2.1, lt_of_lt_of_le hYLt hR.2.2.2.1,
          by rw [hR.2.2.2.2.1 _ hXLt]; exact hFX, by rw [hR.2.2.2.2.2.1 _ hYLt]; exact hFY⟩
      · have hIa1 := hInnerInv x (hX0 x List.mem_cons_self) (hX0L x List.mem_cons_self)
          s1E_l hT1All hT1LAll a hIa hEa1
        exact ih (fun z hz => hX0 z (List.mem_cons_of_mem x hz))
          (fun z hz => hX0L z (List.mem_cons_of_mem x hz)) hRm _ hIa1 hEa
  exact hOuter s0E_l hT0All hT0LAll h0M acc0 hInv0 hExt

lemma emitCand302_foT_oLeftT_le_one (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (aj t srcId lCur eCur : Nat) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302)
    (xyOn : Bool) (gLC radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (acc : SectorBuildAcc) (bk : D2BlockKind) (de dl : Nat) (oBlkL oBlkR : V302)
    (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List D2CutOption)
    (ieb : List Nat) (svb : List V302) (h3B : Bool)
    (hAcc : ∀ i < acc.1.size, (acc.1.getD i default).sig.tp = 0 ∧ (acc.1.getD i default).foT ≤ 1 ∧ (acc.1.getD i default).oLeftT ≤ 1)
    (hNd : nd.foT ≤ 1) (hTp : sNxt.tp = 0) (hRT : oRT ≤ 1) (hLT : oLT ≤ 1) :
    let res := emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn gLC radScur gAddV h3V
      acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B
    ∀ i < res.1.size, (res.1.getD i default).sig.tp = 0 ∧ (res.1.getD i default).foT ≤ 1 ∧ (res.1.getD i default).oLeftT ≤ 1 := by
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  dsimp only at hAcc
  have hIntern : ∀ (m : K2Map D2NdKey2 Nat) (k : D2NdKey2),
      k.sig.tp = 0 → k.foT ≤ 1 → k.oLeftT ≤ 1 →
      ∀ i < (internN302 m nX k).2.2.2.size,
        ((internN302 m nX k).2.2.2.getD i default).sig.tp = 0 ∧
        ((internN302 m nX k).2.2.2.getD i default).foT ≤ 1 ∧
        ((internN302 m nX k).2.2.2.getD i default).oLeftT ≤ 1 := by
    intro m k hk1 hk2 hk3 i hi
    unfold internN302 at hi ⊢
    cases hf : m.find? k with
    | some _ => simp only [hf] at hi ⊢; exact hAcc i hi
    | none =>
      simp only [hf] at hi ⊢
      by_cases hLt : i < nX.size
      · rw [array_getD_eq_getElem _ (by simp; omega), Array.getElem_push_lt hLt,
            ← array_getD_eq_getElem _ hLt (d := default)]
        exact hAcc i hLt
      · have hEq : i = nX.size := by simp at hi; omega
        subst hEq
        rw [array_getD_eq_getElem _ (by simp), Array.getElem_push_eq]
        exact ⟨hk1, hk2, hk3⟩
  have hFoT : (if (t == 0) = true then oRT else nd.foT) ≤ 1 := by split_ifs <;> assumption
  unfold emitCand302; dsimp only
  by_cases hL : (t == aj - 1) = true
  · rw [ite_eq_left hL]; dsimp only
    by_cases h0 : (t == 0) = true
    · simp only [h0, ↓reduceIte]; exact hIntern _ _ rfl hRT hLT
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hIntern _ _ rfl hNd hLT
  · rw [ite_eq_right hL]; dsimp only
    by_cases h0 : (t == 0) = true
    · simp only [h0, ↓reduceIte]; exact hIntern _ _ hTp hRT (Nat.zero_le 1)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hIntern _ _ hTp hNd (Nat.zero_le 1)

lemma buildOneSector302Exact_foT_oLeftT_le_one
    (st0 : D2BuilderState) (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj : Nat) (tau : V302) (sStart sEnd : Sig302) (xyOn : Bool)
    (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat))
    (hStTp : sStart.tp = 0) (hEnTp : sEnd.tp = 0) :
    let res := buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY
    ∀ i : Nat,
      ((res.1.getD i default).foT = 0 ∨ (res.1.getD i default).foT = 1) ∧
      ((res.1.getD i default).oLeftT = 0 ∨ (res.1.getD i default).oLeftT = 1) := by
  let Inv (a : SectorBuildAcc) : Prop :=
    ∀ i < a.1.size, (a.1.getD i default).sig.tp = 0 ∧ (a.1.getD i default).foT ≤ 1 ∧ (a.1.getD i default).oLeftT ≤ 1
  have hFold : ∀ {α : Type _} (f : SectorBuildAcc → α → SectorBuildAcc) (xs : List α) (a : SectorBuildAcc),
      (∀ x ∈ xs, ∀ b, Inv b → Inv (f b x)) → Inv a → Inv (xs.foldl f a) := by
    intro α f xs; induction xs with
    | nil => intro a _ h; exact h
    | cons x r ih => intro a hf h; exact ih _ (fun y hy => hf y (List.mem_cons_of_mem x hy)) (hf x List.mem_cons_self a h)
  have hIte : ∀ (c : Prop) [Decidable c] {a b : SectorBuildAcc}, Inv a → Inv b → Inv (if c then a else b) := by
    intro c _ _ _ ha hb; split_ifs <;> assumption
  have hAll := hFold (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj (if st0.secTag then sj else 0)
      (if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0) tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY)
    (List.range aj) (#[⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩], #[],
      (K2Map.empty 64).insert ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩ 0, K2Map.empty 32, #[], #[0], st0)
    (fun t _ a hIa => by
      unfold sectorLayer302; dsimp only; rw [← Array.foldl_toList]
      refine hFold _ _ _ (fun srcId _ b hIb => ?_) hIa
      unfold sectorStepSrc_302; dsimp only
      have hNd : (b.1.getD srcId default).foT ≤ 1 := by
        by_cases hLt : srcId < b.1.size
        · exact (hIb srcId hLt).2.1
        · unfold Array.getD; simp [hLt]; exact Nat.zero_le 1
      have hScTp : (if (t == 0) = true then sStart else (b.1.getD srcId default).sig).tp = 0 := by
        by_cases ht0 : (t == 0) = true
        · rw [ite_eq_left ht0]; exact hStTp
        · rw [ite_eq_right ht0]
          by_cases hLt : srcId < b.1.size
          · exact (hIb srcId hLt).1
          · have hD : b.1.getD srcId default = default := by unfold Array.getD; simp [hLt]
            rw [hD]; rfl
      refine hFold _ _ _ (fun sNxt hSN c hIc => ?_) hIb
      have hSnTp : sNxt.tp = 0 := by
        by_cases hL : (t == aj - 1) = true
        · rw [ite_eq_left hL, List.mem_singleton] at hSN; subst hSN; exact hEnTp
        · rw [ite_eq_right hL, List.mem_map] at hSN; obtain ⟨_, _, rfl⟩ := hSN; rfl
      unfold sectorStepSNxt_302; dsimp only
      have hC2 : ∀ (sMaxEff remVerts remEdges lCur eCur : Nat) (sCur : Sig302) (prevOV : V302)
          (glSo1 glSo2 radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool) (d : SectorBuildAcc),
          sCur.tp = 0 → Inv d →
          Inv (sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur
            tau (b.1.getD srcId default) sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V d) := by
        intro sMaxEff remVerts remEdges lCur eCur sCur prevOV glSo1 glSo2 radScur gAddV h3V d hSc hId
        unfold sectorStepC2_302; dsimp only
        apply hIte; exact hId; apply hIte; exact hId
        apply emitCand302_foT_oLeftT_le_one
        · exact hId
        · exact hNd
        · exact hSnTp
        · rw [hSnTp]; exact Nat.zero_le 1
        · rw [hSc]; exact Nat.zero_le 1
      have hC4 : ∀ (sjt sMaxEff remVerts remEdges lCur eCur : Nat) (sCur : Sig302) (prevOV : V302)
          (glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool) (d : SectorBuildAcc),
          Inv d →
          Inv (sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur
            tau (b.1.getD srcId default) sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V d) := by
        intro sjt sMaxEff remVerts remEdges lCur eCur sCur prevOV glSo1 glSo2 radScur radBlk gAddV h3V d hId
        unfold sectorStepC4_302
        apply hIte; exact hId
        refine hFold _ _ _ (fun _ _ e hIe => ?_) hId
        unfold sectorStepC4Body_302; dsimp only
        apply hIte; exact hIe
        apply emitCand302_foT_oLeftT_le_one
        · exact hIe
        · exact hNd
        · exact hSnTp
        · exact le_rfl
        · exact le_rfl
      have hC6 : ∀ (sjt sMaxEff remVerts remEdges lCur eCur : Nat) (sCur : Sig302) (prevOV : V302)
          (glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool) (d : SectorBuildAcc),
          Inv d →
          Inv (sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur
            tau (b.1.getD srcId default) sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V d) := by
        intro sjt sMaxEff remVerts remEdges lCur eCur sCur prevOV glSo1 glSo2 radScur radBlk gAddV h3V d hId
        unfold sectorStepC6_302
        apply hIte; exact hId
        refine hFold _ _ _ (fun gA _ e hIe => hFold _ _ _ (fun gB _ f hIf => ?_) hIe) hId
        unfold sectorStepC6B_302; dsimp only
        apply hIte; exact hIf
        refine hFold _ _ _ (fun dg _ g hIg => ?_) hIf
        unfold sectorStepC6Dg_302; dsimp only
        apply emitCand302_foT_oLeftT_le_one
        · exact hIg
        · exact hNd
        · exact hSnTp
        · split_ifs <;> omega
        · split_ifs <;> omega
      exact hC6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hC4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hC2 _ _ _ _ _ _ _ _ _ _ _ _ _ hScTp hIc)))
    (fun i hi => by
      have h0 : i = 0 := by simp at hi; omega
      subst h0; exact ⟨rfl, Nat.zero_le 1, Nat.zero_le 1⟩)
  unfold buildOneSector302Exact pruneSector302; dsimp only
  set accRaw := (List.range aj).foldl
    (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj (if st0.secTag then sj else 0)
      (if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0) tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY)
    (#[⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩], #[],
      (K2Map.empty 64).insert ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩ 0, K2Map.empty 32, #[], #[0], st0)
  have hRawAll : ∀ j : Nat, (accRaw.1.getD j default).foT ≤ 1 ∧ (accRaw.1.getD j default).oLeftT ≤ 1 := by
    intro j
    by_cases hLt : j < accRaw.1.size
    · exact (hAll j hLt).2
    · unfold Array.getD; simp [hLt]; exact ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  have hKeep : ∀ (p0 : Nat → Bool) (xs : List Nat) (o2n : Array Nat) (kn : Array D2NdKey2),
      (∀ i < kn.size, (kn.getD i default).foT ≤ 1 ∧ (kn.getD i default).oLeftT ≤ 1) →
      ∀ i < (xs.foldl (fun (p : Array Nat × Array D2NdKey2) j =>
        if p0 j then (p.1.set! j p.2.size, p.2.push (accRaw.1.getD j default)) else p) (o2n, kn)).2.size,
        (((xs.foldl (fun (p : Array Nat × Array D2NdKey2) j =>
          if p0 j then (p.1.set! j p.2.size, p.2.push (accRaw.1.getD j default)) else p) (o2n, kn)).2).getD i default).foT ≤ 1 ∧
        (((xs.foldl (fun (p : Array Nat × Array D2NdKey2) j =>
          if p0 j then (p.1.set! j p.2.size, p.2.push (accRaw.1.getD j default)) else p) (o2n, kn)).2).getD i default).oLeftT ≤ 1 := by
    intro p0 xs; induction xs with
    | nil => intro o2n kn hK; exact hK
    | cons x r ih =>
      intro o2n kn hK
      dsimp only [List.foldl_cons]
      split_ifs
      · refine ih _ _ (fun i hi => ?_)
        by_cases hLt : i < kn.size
        · rw [array_getD_eq_getElem _ (by simp; omega), Array.getElem_push_lt hLt,
              ← array_getD_eq_getElem _ hLt (d := default)]
          exact hK i hLt
        · have hEq : i = kn.size := by simp at hi; omega
          subst hEq
          rw [array_getD_eq_getElem _ (by simp), Array.getElem_push_eq]
          exact hRawAll x
      · exact ih _ _ hK
  intro i
  let canEnd := accRaw.2.1.toList.reverse.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce)
    (accRaw.2.2.2.2.2.1.foldl (fun ce eid => ce.set! eid true) (Array.replicate accRaw.1.size false))
  let pKeep (j : Nat) : Bool := canEnd.getD j false
  let kept := ((List.range accRaw.1.size).foldl (fun (p : Array Nat × Array D2NdKey2) j =>
    if pKeep j then (p.1.set! j p.2.size, p.2.push (accRaw.1.getD j default)) else p)
    (Array.replicate accRaw.1.size 0, #[])).2
  change ((kept.getD i default).foT = 0 ∨ (kept.getD i default).foT = 1) ∧
    ((kept.getD i default).oLeftT = 0 ∨ (kept.getD i default).oLeftT = 1)
  by_cases hLt : i < kept.size
  · have h := hKeep pKeep (List.range accRaw.1.size) (Array.replicate accRaw.1.size 0) #[] (fun _ h => by simp at h) i hLt
    exact ⟨Nat.le_one_iff_eq_zero_or_eq_one.mp h.1, Nat.le_one_iff_eq_zero_or_eq_one.mp h.2⟩
  · have h0 : kept.getD i default = default := by unfold Array.getD; simp [hLt]
    rw [h0]; exact ⟨Or.inl rfl, Or.inl rfl⟩

lemma buildOneSector302Exact_fullWF_ext
    {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj : Nat) (tau : V302) (sStart sEnd : Sig302) (xyOn : Bool)
    (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    let res := buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY
    D2BuilderStateFullWF res.2.2.2 ∧ D2BuilderStateExt st0 res.2.2.2 := by
  unfold buildOneSector302Exact; dsimp only
  let rootKey : D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
  have hEmpN : ∀ (k : D2NdKey2) (v : Nat), (K2Map.empty 64).find? k = some v → False := by
    intro k v hf
    rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF (α := D2NdKey2) (β := Nat) 64) k v).mp hf with ⟨_, _, hg⟩
    simp [K2Map.empty] at hg
  have hEmpV : ∀ (k : V302) (v : Nat), (K2Map.empty 32).find? k = some v → False := by
    intro k v hf
    rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF (α := V302) (β := Nat) 32) k v).mp hf with ⟨_, _, hg⟩
    simp [K2Map.empty] at hg
  have hIns := k2Map_insert_fullWF (k2Map_empty_fullWF (α := D2NdKey2) (β := Nat) 64) rootKey 0
  have hInit : SectorAccWF 0 (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0) := by
    refine ⟨by simp, ?_, ?_, hIns.1, ?_, k2Map_empty_fullWF 32, (fun k v hf => (hEmpV k v hf).elim),
      (fun _ hf => by cases hf), (fun i hi => by simp at hi; simp [hi]), h⟩
    · intro i hi
      have h0 : i = 0 := by simpa using hi
      subst h0
      simp [Array.getD, rootKey]
    · intro i hi _
      have h0 : i = 0 := by simpa using hi
      subst h0
      simp
    intro k id hf
    by_cases hk : k = rootKey
    · subst hk; rw [hIns.2.1] at hf; have := Option.some.inj hf.symm; subst this; exact ⟨by simp, by simp⟩
    · rw [hIns.2.2 k hk] at hf; exact (hEmpN k id hf).elim
  have hR := sectorRange_wf_ext (cert := cert) (gamMeta := gamMeta) (bktGams := bktGams)
    (bkt := bkt) (eTot := eTot) (sj := sj) (aj := aj) (Lj := Lj) (sjt := if st0.secTag then sj else 0)
    (sMaxEff := if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0)
    (tau := tau) (sStart := sStart) (sEnd := sEnd) (xyOn := xyOn)
    (gLC := gLC) (gx0Gl := gx0Gl) (gy0Gl := gy0Gl) (radX := radX) (radY := radY) le_rfl hInit
  exact ⟨hR.1.st_wf, hR.2.2.2.2.2.2⟩

lemma buildOneBucket302_exact_atoms
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    (hGmc : gc.gMaxCore = cert.hd.gmc) (hGmt : gc.gMaxTip = cert.hd.gmt)
    (hGmm : gc.gMinMax = cert.hd.gmm) (hAc4 : gc.allowC4 = cert.hd.ac4) (hAc6 : gc.allowC6 = cert.hd.ac6)
    (hK : gc.K = cert.hd.nTarget - cert.hd.B - 2)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {stPre stFin : D2BuilderState} (hPreWF : D2BuilderStateFullWF stPre) (hFin : D2BuilderStateFullWF stFin)
    (hSec : stPre.secTag = hasSecTag cert.hd.flags)
    (hXyS : stPre.xySplitReq = hasXySplit cert.hd.flags)
    (hTie : stPre.tieC6Ie = hasTieC6Ie cert.hd.flags)
    (hK3 : stPre.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hH3S : stPre.hasH3 = decide (3 ≤ cert.hd.gmm))
    (hE1S : stPre.e1Flag = (cert.hd.e1f != 0))
    (hFcEq : stPre.forbidC200 = cert.hd.fc200)
    (hMF : stPre.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (bkt : D2Bucket) (hbktEq : bkt = cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
    (gNxt0 : Fin bkt.a0 → Nat) (ch0 : Fin bkt.a0 → D2StepChoice)
    (gNxt1 : Fin bkt.a1 → Nat) (ch1 : Fin bkt.a1 → D2StepChoice)
    (hA0Ge2 : 2 ≤ bkt.a0) (hA1Ge2 : 2 ≤ bkt.a1)
    (hAdm0 : ∀ (k : Nat) (hk : k < bkt.a0),
      d2StepAdmissible gc bkt false (walkNode gc bi bkt false bkt.a0 gNxt0 ch0 k (Nat.le_of_lt hk))
        (gNxt0 ⟨k, hk⟩) (ch0 ⟨k, hk⟩))
    (hAdm1 : ∀ (k : Nat) (hk : k < bkt.a1),
      d2StepAdmissible gc bkt true (walkNode gc bi bkt true bkt.a1 gNxt1 ch1 k (Nat.le_of_lt hk))
        (gNxt1 ⟨k, hk⟩) (ch1 ⟨k, hk⟩))
    (hNo0 : ∀ (k : Nat) (hk : k < bkt.a0), ch0 ⟨k, hk⟩ = .c2 →
      let xyOn := d2XyOn cert.hd.flags bkt
      let sCur : Sig302 := match walkNode gc bi bkt false bkt.a0 gNxt0 ch0 k (Nat.le_of_lt hk) with
        | .root => ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
        | .mid st => ⟨0, st.gCur, 0, if hasSecTag cert.hd.flags then 0 else 0, 0⟩
        | .endNode _ => ⟨0, 0, 0, 0, 0⟩
      let sNxt : Sig302 := if k == bkt.a0 - 1 then ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
        else ⟨0, gNxt0 ⟨k, hk⟩, 0, if hasSecTag cert.hd.flags then 0 else 0, 0⟩
      ¬(cert.hd.fc200 = true ∧ sCur.xb = 0 ∧ sNxt.xb = 0 ∧ sCur.g = 0 ∧ sNxt.g = 0))
    (hNo1 : ∀ (k : Nat) (hk : k < bkt.a1), ch1 ⟨k, hk⟩ = .c2 →
      let xyOn := d2XyOn cert.hd.flags bkt
      let sCur : Sig302 := match walkNode gc bi bkt true bkt.a1 gNxt1 ch1 k (Nat.le_of_lt hk) with
        | .root => ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
        | .mid st => ⟨0, st.gCur, 0, if hasSecTag cert.hd.flags then 1 else 0, 0⟩
        | .endNode _ => ⟨0, 0, 0, 0, 0⟩
      let sNxt : Sig302 := if k == bkt.a1 - 1 then ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
        else ⟨0, gNxt1 ⟨k, hk⟩, 0, if hasSecTag cert.hd.flags then 1 else 0, 0⟩
      ¬(cert.hd.fc200 = true ∧ sCur.xb = 0 ∧ sNxt.xb = 0 ∧ sCur.g = 0 ∧ sNxt.g = 0))
    (hJoinOk : ∀ (e0 e1 : D2EndState),
      walkNode gc bi bkt false bkt.a0 gNxt0 ch0 bkt.a0 le_rfl = .endNode e0 →
      walkNode gc bi bkt true bkt.a1 gNxt1 ch1 bkt.a1 le_rfl = .endNode e1 →
      e0.eCur + e1.eCur = cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1 ∧
      (3 ≤ cert.hd.gmm → cert.hd.gmm ≤ bkt.gX ∨ cert.hd.gmm ≤ bkt.gY ∨ e0.h3Cur = true ∨ e1.h3Cur = true))
    (hExtFin : D2BuilderStateExt (buildOneBucket302 stPre cert sb.gamMeta (sb.bktGams.getD bi []) bi bkt).2 stFin) :
    let bb := (buildOneBucket302 stPre cert sb.gamMeta (sb.bktGams.getD bi []) bi bkt).1
    List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam)
      [bb.fSddX, bb.fSddY] (buildD2BaseSddFaces gc bi bkt) ∧
    ∃ (p0 p1 : List D2RawTrans) (end0 end1 : Nat) (e0 e1 : D2EndState) (jn : D2JoinSpec),
      walkNode gc bi bkt false bkt.a0 gNxt0 ch0 bkt.a0 le_rfl = .endNode e0 ∧
      walkNode gc bi bkt true bkt.a1 gNxt1 ch1 bkt.a1 le_rfl = .endNode e1 ∧
      IsSubseq p0 bb.sec0Trans.toList ∧ p0.length = bkt.a0 ∧
      p0.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some end0 ∧
      (∀ r : Fin bkt.a0, TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (p0.getD r.val default) (walkStepSpec gc bi bkt false bkt.a0 gNxt0 ch0 r)) ∧
      IsSubseq p1 bb.sec1Trans.toList ∧ p1.length = bkt.a1 ∧
      p1.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some end1 ∧
      (∀ r : Fin bkt.a1, TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (p1.getD r.val default) (walkStepSpec gc bi bkt true bkt.a1 gNxt1 ch1 r)) ∧
      jn ∈ bb.joins.toList ∧ jn.end0 = end0 ∧ jn.end1 = end1 ∧
      jn.fanXIdx < bb.fansX.size ∧ jn.fanYIdx < bb.fansY.size ∧
      FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (bb.fansX.getD jn.fanXIdx default).fs.toList
        (bb.fansX.getD jn.fanXIdx default).bs.toList
        (bb.fansX.getD jn.fanXIdx default).cs.toList
        (buildD2PortFanSpec gc bi bkt false e1.lastOut e0.firstOut) ∧
      FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (bb.fansY.getD jn.fanYIdx default).fs.toList
        (bb.fansY.getD jn.fanYIdx default).bs.toList
        (bb.fansY.getD jn.fanYIdx default).cs.toList
        (buildD2PortFanSpec gc bi bkt true e0.lastOut e1.firstOut) := by
  have hGSh := gam_sector_shifts_eq (sb := sb) hDen hEqDen hEq8 hGam hbi
  have hGSdd := gamSdd_fold_eq (sb := sb) hDen hEqDen hEq8 hGam hbi
  rw [← hbktEq] at hGSh
  dsimp only at hGSh
  unfold buildOneBucket302 at hExtFin ⊢
  have hXyEq : (stPre.xySplitReq && decide (bkt.L0 ≥ 1) && decide (bkt.L1 ≥ 1)) = d2XyOn cert.hd.flags bkt := by
    rw [hXyS]; unfold d2XyOn; simp [ge_iff_le, Bool.and_assoc]
  dsimp only at hExtFin ⊢
  rw [hXyEq] at hExtFin ⊢
  generalize hxyG : d2XyOn cert.hd.flags bkt = xyOn at hExtFin ⊢
  generalize hd0G : (⟨0, [Int.ofNat (bkt.a0 + 2)]⟩ : V302) = d0 at hExtFin ⊢
  generalize hd1G : (⟨0, [Int.ofNat (bkt.a1 + 2)]⟩ : V302) = d1 at hExtFin ⊢
  generalize heTotG : cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1 = eTot at hExtFin ⊢
  generalize hsXG : (⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩ : Sig302) = sX at hExtFin ⊢
  generalize hsYG : (⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩ : Sig302) = sY at hExtFin ⊢
  generalize hglG : (sb.bktGams.getD bi []).foldl (fun (gx, gy) gi =>
    let gm := sb.gamMeta.getD gi default
    let m1wb := ratDiv (mkRat (-1) 1) gm.wb
    let p2wb := ratDiv (mkRat 2 1) gm.wb
    let m1wc := ratDiv (mkRat (-1) 1) gm.wc
    let p2wc := ratDiv (mkRat 2 1) gm.wc
    ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
     (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], []) = glPair at hGSdd hExtFin ⊢
  have hR1 := regFace_fullWF_and_eval hPreWF 1
    ⟨svOf302 stPre.secTag xyOn sX, none, 0, none, 0⟩
    ⟨d0, some (sdKey302 1 d1), -1, none, 0⟩
    ⟨d1, some (sdKey302 2 d0), 1, none, 0⟩ glPair.1
  generalize hrF1G : stPre.regFace 1
    ⟨svOf302 stPre.secTag xyOn sX, none, 0, none, 0⟩
    ⟨d0, some (sdKey302 1 d1), -1, none, 0⟩
    ⟨d1, some (sdKey302 2 d0), 1, none, 0⟩ glPair.1 = rF1 at hR1 hExtFin ⊢
  have hR2 := regFace_fullWF_and_eval hR1.1 1
    ⟨svOf302 stPre.secTag xyOn sY, none, 0, none, 0⟩
    ⟨d1, some (sdKey302 1 d0), -1, none, 0⟩
    ⟨d0, some (sdKey302 2 d1), 1, none, 0⟩ glPair.2
  generalize hrF2G : rF1.2.regFace 1
    ⟨svOf302 stPre.secTag xyOn sY, none, 0, none, 0⟩
    ⟨d1, some (sdKey302 1 d0), -1, none, 0⟩
    ⟨d0, some (sdKey302 2 d1), 1, none, 0⟩ glPair.2 = rF2 at hR2 hExtFin ⊢
  have hExt02 : D2BuilderStateExt stPre rF2.2 := d2BuilderStateExt_trans hR1.2.1 hR2.2.1
  have hSec2 : rF2.2.secTag = hasSecTag cert.hd.flags := hExt02.secTag_eq.trans hSec
  have hK32 : rF2.2.keepO3Gb = hasKeepO3Gb cert.hd.flags := hExt02.keepO3Gb_eq.trans hK3
  have hTie2 : rF2.2.tieC6Ie = hasTieC6Ie cert.hd.flags := hExt02.tieC6Ie_eq.trans hTie
  have hE12 : rF2.2.e1Flag = (cert.hd.e1f != 0) := hExt02.e1Flag_eq.trans hE1S
  have hH32 : rF2.2.hasH3 = decide (3 ≤ cert.hd.gmm) := hExt02.hasH3_eq.trans hH3S
  have hFc2 : rF2.2.forbidC200 = cert.hd.fc200 := hExt02.forbidC200_eq.trans hFcEq
  have hMF2 : rF2.2.mFrac = M0Q := hExt02.mFrac_eq.trans hMF
  simp only [hMF2] at hExtFin ⊢
  generalize hglC0G : ((sb.bktGams.getD bi []).filterMap fun gi =>
    let gm := sb.gamMeta.getD gi default; if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (M0Q * M0Q) * gm.Ak) else none) = glC0 at hGSh hExtFin ⊢
  generalize hgx0G : (if bkt.gX == 0 then (sb.bktGams.getD bi []).map fun gi => (gi, ratDiv (mkRat 4 1) (sb.gamMeta.getD gi default).wa) else []) = gx0G at hGSh hExtFin ⊢
  generalize hgy0G : (if bkt.gY == 0 then (sb.bktGams.getD bi []).map fun gi => (gi, ratDiv (mkRat 4 1) (sb.gamMeta.getD gi default).wd) else []) = gy0G at hGSh hExtFin ⊢
  generalize hradX0G : (if bkt.gX == 0 && bkt.L0 ≥ 1 then (sb.bktGams.getD bi []).filterMap fun gi =>
    let gm := sb.gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * M0Q * gm.ck) else none else []) = radX0 at hGSh hExtFin ⊢
  generalize hradY0G : (if bkt.gY == 0 && bkt.L1 ≥ 1 then (sb.bktGams.getD bi []).filterMap fun gi =>
    let gm := sb.gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * M0Q * gm.ck) else none else []) = radY0 at hGSh hExtFin ⊢
  generalize hglC1G : ((sb.bktGams.getD bi []).filterMap fun gi =>
    let gm := sb.gamMeta.getD gi default; if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (M0Q * M0Q) * gm.Ak) else none) = glC1 at hGSh hExtFin ⊢
  have hS0 := buildOneSector302Exact_fullWF_ext hR2.1 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot 0 bkt.a0 bkt.L0 d0 sX sY xyOn glC0 gx0G gy0G radX0 radY0
  generalize hs0G : buildOneSector302Exact rF2.2 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot 0 bkt.a0 bkt.L0 d0 sX sY xyOn glC0 gx0G gy0G radX0 radY0 = s0Res at hS0 hExtFin ⊢
  have hS1 := buildOneSector302Exact_fullWF_ext hS0.1 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot 1 bkt.a1 bkt.L1 d1 sY sX xyOn glC1 [] [] radX0 radY0
  generalize hs1G : buildOneSector302Exact s0Res.2.2.2 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot 1 bkt.a1 bkt.L1 d1 sY sX xyOn glC1 [] [] radX0 radY0 = s1Res at hS1 hExtFin ⊢
  have hT0 := buildOneSector302Exact_foT_oLeftT_le_one rF2.2 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot 0 bkt.a0 bkt.L0 d0 sX sY xyOn glC0 gx0G gy0G radX0 radY0
    (by rw [← hsXG]) (by rw [← hsYG])
  rw [hs0G] at hT0
  have hT1 := buildOneSector302Exact_foT_oLeftT_le_one s0Res.2.2.2 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot 1 bkt.a1 bkt.L1 d1 sY sX xyOn glC1 [] [] radX0 radY0
    (by rw [← hsYG]) (by rw [← hsXG])
  rw [hs1G] at hT1
  have hJoinExt := join_foldl_wf_ext (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
    (bkt := bkt) (eTot := eTot)
    (portGe3 := decide (bkt.gX ≥ cert.hd.gmm) || decide (bkt.gY ≥ cert.hd.gmm))
    (xyOn := xyOn) (sX := sX) (sY := sY) (s0N := s0Res.1) (s1N := s1Res.1)
    s0Res.2.2.1 s1Res.2.2.1
    (acc0 := (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], s1Res.2.2.2)) hS1.1
  have hExtS1 : D2BuilderStateExt s1Res.2.2.2 stFin := d2BuilderStateExt_trans hJoinExt hExtFin
  have hExtS0 : D2BuilderStateExt s0Res.2.2.2 stFin := d2BuilderStateExt_trans hS1.2 hExtS1
  have hExtR2 : D2BuilderStateExt rF2.2 stFin := d2BuilderStateExt_trans hS0.2 hExtS0
  have hExtR1 : D2BuilderStateExt rF1.2 stFin := d2BuilderStateExt_trans hR2.2.1 hExtR2
  -- 1. Base SDD faces match
  have hSddM : List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam)
      [rF1.1, rF2.1] (buildD2BaseSddFaces gc bi bkt) := by
    unfold buildD2BaseSddFaces
    rw [hFlags, hxyG]
    have hSvX : svOf302 stPre.secTag xyOn sX = vertToV302 (svOf (hasSecTag cert.hd.flags) xyOn ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩) := by
      rw [hSec, ← hsXG]; exact svOf302_eq_vertToV302 _ xyOn ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩ (fun _ => rfl)
    have hSvY : svOf302 stPre.secTag xyOn sY = vertToV302 (svOf (hasSecTag cert.hd.flags) xyOn ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩) := by
      rw [hSec, ← hsYG]; exact svOf302_eq_vertToV302 _ xyOn ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩ (fun _ => rfl)
    have hF1 := regFace_matches_symFace hPreWF hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam
      1 ⟨svOf302 stPre.secTag xyOn sX, none, 0, none, 0⟩
      ⟨d0, some (sdKey302 1 d1), -1, none, 0⟩
      ⟨d1, some (sdKey302 2 d0), 1, none, 0⟩ glPair.1 (by rw [hrF1G]; exact hExtR1)
      ⟨⟨svOf (hasSecTag cert.hd.flags) xyOn ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩, none, 0, none, 0, (gamSddShiftsQ gc bi false).1⟩,
       ⟨.deep (bkt.a0 + 2), some (.sd .sdL (bkt.a1 + 2)), -1, none, 0, (gamSddShiftsQ gc bi false).2.1⟩,
       ⟨.deep (bkt.a1 + 2), some (.sd .sdR (bkt.a0 + 2)), 1, none, 0, (gamSddShiftsQ gc bi false).2.2⟩⟩
      hSvX rfl rfl trivial rfl
      (by rw [← hd0G]; rfl) (congrArg some (by rw [← hd1G]; rfl)) rfl trivial rfl
      (by rw [← hd1G]; rfl) (congrArg some (by rw [← hd0G]; rfl)) rfl trivial rfl
      hGSdd.1 hGSdd.2.2.1
    rw [hrF1G] at hF1
    have hF2 := regFace_matches_symFace hR1.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam
      1 ⟨svOf302 stPre.secTag xyOn sY, none, 0, none, 0⟩
      ⟨d1, some (sdKey302 1 d0), -1, none, 0⟩
      ⟨d0, some (sdKey302 2 d1), 1, none, 0⟩ glPair.2 (by rw [hrF2G]; exact hExtR2)
      ⟨⟨svOf (hasSecTag cert.hd.flags) xyOn ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩, none, 0, none, 0, (gamSddShiftsQ gc bi true).1⟩,
       ⟨.deep (bkt.a1 + 2), some (.sd .sdL (bkt.a0 + 2)), -1, none, 0, (gamSddShiftsQ gc bi true).2.1⟩,
       ⟨.deep (bkt.a0 + 2), some (.sd .sdR (bkt.a1 + 2)), 1, none, 0, (gamSddShiftsQ gc bi true).2.2⟩⟩
      hSvY rfl rfl trivial rfl
      (by rw [← hd1G]; rfl) (congrArg some (by rw [← hd0G]; rfl)) rfl trivial rfl
      (by rw [← hd0G]; rfl) (congrArg some (by rw [← hd1G]; rfl)) rfl trivial rfl
      hGSdd.2.1 hGSdd.2.2.2
    rw [hrF2G] at hF2
    exact List.Forall₂.cons hF1 (List.Forall₂.cons hF2 List.Forall₂.nil)
  -- 2. Sector 0 and Sector 1 exact atoms
  have hS0M := buildOneSector302Exact_complete_exact_atoms (sb := sb)
    hDen hEqDen hEq8 hGam hFlags hE1 hGmc hGmt hGmm hAc4 hAc6 hK hbi
    hR2.1 hFin hSec2 hK32 hTie2 hE12 hH32 hFc2 hMF2 maps rtb hIlam
    false glC0 gx0G gy0G radX0 radY0
    (hglC0G ▸ hGSh.1)
    (fun h => by
      have hb : bkt.gX = 0 := by rw [← hbktEq] at h; simpa only [Bool.not_false, Bool.true_and, beq_iff_eq] using h
      rw [← hgx0G, ite_eq_left (by simp only [beq_iff_eq]; exact hb)]
      have hg := hGSh.2.2.1; rw [ite_eq_left (by simp only [beq_iff_eq]; exact hb)] at hg
      have he := hgx0G; rw [ite_eq_left (by simp only [beq_iff_eq]; exact hb)] at he
      exact he ▸ hg)
    (fun h => by
      have hb : bkt.gX ≠ 0 := by rw [← hbktEq] at h; simpa only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne, ne_eq] using h
      rw [← hgx0G, ite_eq_right (by simp only [beq_iff_eq]; exact hb)])
    (fun h => by
      have hb : bkt.gY = 0 := by rw [← hbktEq] at h; simpa only [Bool.not_false, Bool.true_and, beq_iff_eq] using h
      rw [← hgy0G, ite_eq_left (by simp only [beq_iff_eq]; exact hb)]
      have hg := hGSh.2.2.2.1; rw [ite_eq_left (by simp only [beq_iff_eq]; exact hb)] at hg
      have he := hgy0G; rw [ite_eq_left (by simp only [beq_iff_eq]; exact hb)] at he
      exact he ▸ hg)
    (fun h => by
      have hb : bkt.gY ≠ 0 := by rw [← hbktEq] at h; simpa only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne, ne_eq] using h
      rw [← hgy0G, ite_eq_right (by simp only [beq_iff_eq]; exact hb)])
    (fun h => by
      rw [← hbktEq] at h
      have h' : (bkt.gX == 0 && decide (1 ≤ bkt.L0)) = true := by simpa only [ge_iff_le] using h
      have hR' : (bkt.gX == 0 && decide (bkt.L0 ≥ 1)) = true := by simpa only [ge_iff_le] using h'
      have hg := hGSh.2.2.2.2.1; rw [ite_eq_left h'] at hg
      have he := hradX0G; rw [ite_eq_left hR'] at he
      exact he ▸ hg)
    (fun h => by
      rw [← hbktEq] at h; rw [← hradX0G]
      have h' : (bkt.gX == 0 && decide (bkt.L0 ≥ 1)) = false := by simpa only [ge_iff_le, Bool.not_eq_true'] using h
      rw [ite_eq_right (by simp [h'])])
    (fun h => by
      rw [← hbktEq] at h
      have h' : (bkt.gY == 0 && decide (1 ≤ bkt.L1)) = true := by simpa only [ge_iff_le] using h
      have hR' : (bkt.gY == 0 && decide (bkt.L1 ≥ 1)) = true := by simpa only [ge_iff_le] using h'
      have hg := hGSh.2.2.2.2.2; rw [ite_eq_left h'] at hg
      have he := hradY0G; rw [ite_eq_left hR'] at he
      exact he ▸ hg)
    (fun h => by
      rw [← hbktEq] at h; rw [← hradY0G]
      have h' : (bkt.gY == 0 && decide (bkt.L1 ≥ 1)) = false := by simpa only [ge_iff_le, Bool.not_eq_true'] using h
      rw [ite_eq_right (by simp [h'])])
    (hbktEq ▸ gNxt0) (hbktEq ▸ ch0)
    (by rw [← hbktEq]; exact hA0Ge2)
    (by subst hbktEq; exact hAdm0) (by subst hbktEq; exact hNo0)
    (by subst hbktEq; simp only [Bool.false_eq_true, ↓reduceIte, hxyG, heTotG, hd0G, hsXG, hsYG, hs0G]; exact hExtS0)
  have hS1M := buildOneSector302Exact_complete_exact_atoms (sb := sb)
    hDen hEqDen hEq8 hGam hFlags hE1 hGmc hGmt hGmm hAc4 hAc6 hK hbi
    hS0.1 hFin (hS0.2.secTag_eq.trans hSec2) (hS0.2.keepO3Gb_eq.trans hK32)
    (hS0.2.tieC6Ie_eq.trans hTie2) (hS0.2.e1Flag_eq.trans hE12)
    (hS0.2.hasH3_eq.trans hH32) (hS0.2.forbidC200_eq.trans hFc2) (hS0.2.mFrac_eq.trans hMF2)
    maps rtb hIlam
    true glC1 [] [] radX0 radY0
    (hglC1G ▸ hGSh.2.1)
    (fun h => by simp at h) (fun _ => rfl)
    (fun h => by simp at h) (fun _ => rfl)
    (fun h => by
      rw [← hbktEq] at h
      have h' : (bkt.gX == 0 && decide (1 ≤ bkt.L0)) = true := by simpa only [ge_iff_le] using h
      have hR' : (bkt.gX == 0 && decide (bkt.L0 ≥ 1)) = true := by simpa only [ge_iff_le] using h'
      have hg := hGSh.2.2.2.2.1; rw [ite_eq_left h'] at hg
      have he := hradX0G; rw [ite_eq_left hR'] at he
      exact he ▸ hg)
    (fun h => by
      rw [← hbktEq] at h; rw [← hradX0G]
      have h' : (bkt.gX == 0 && decide (bkt.L0 ≥ 1)) = false := by simpa only [ge_iff_le, Bool.not_eq_true'] using h
      rw [ite_eq_right (by simp [h'])])
    (fun h => by
      rw [← hbktEq] at h
      have h' : (bkt.gY == 0 && decide (1 ≤ bkt.L1)) = true := by simpa only [ge_iff_le] using h
      have hR' : (bkt.gY == 0 && decide (bkt.L1 ≥ 1)) = true := by simpa only [ge_iff_le] using h'
      have hg := hGSh.2.2.2.2.2; rw [ite_eq_left h'] at hg
      have he := hradY0G; rw [ite_eq_left hR'] at he
      exact he ▸ hg)
    (fun h => by
      rw [← hbktEq] at h; rw [← hradY0G]
      have h' : (bkt.gY == 0 && decide (bkt.L1 ≥ 1)) = false := by simpa only [ge_iff_le, Bool.not_eq_true'] using h
      rw [ite_eq_right (by simp [h'])])
    (hbktEq ▸ gNxt1) (hbktEq ▸ ch1)
    (by rw [← hbktEq]; exact hA1Ge2)
    (by subst hbktEq; exact hAdm1) (by subst hbktEq; exact hNo1)
    (by subst hbktEq; simp only [↓reduceIte, hxyG, heTotG, hd1G, hsXG, hsYG, hs1G]; exact hExtS1)
  subst hbktEq
  simp only [Bool.false_eq_true, ↓reduceIte, hxyG, heTotG, hd0G, hsXG, hsYG, hs0G] at hS0M
  simp only [↓reduceIte, hxyG, heTotG, hd1G, hsXG, hsYG, hs1G] at hS1M
  obtain ⟨_, _, p0, end0, e0, hEnd0, hSub0, hLen0, hMem0, _, hWalk0, hE0, hH0, hFoG0, hFoT0, hOLG0, hOLT0, _, _, hTrs0⟩ := hS0M
  obtain ⟨_, _, p1, end1, e1, hEnd1, hSub1, hLen1, hMem1, _, hWalk1, hE1e, hH1, hFoG1, hFoT1, hOLG1, hOLT1, _, _, hTrs1⟩ := hS1M
  -- 3. Join step exact port fans
  have hInv0 : JoinAccInv sb gc bi stFin maps rtb hIlam
      (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], s1Res.2.2.2) :=
    ⟨hS1.1, hS1.2.secTag_eq.trans (hS0.2.secTag_eq.trans hSec2),
     hS1.2.keepO3Gb_eq.trans (hS0.2.keepO3Gb_eq.trans hK32),
     hS1.2.e1Flag_eq.trans (hS0.2.e1Flag_eq.trans hE12),
     hS1.2.hasH3_eq.trans (hS0.2.hasH3_eq.trans hH32),
     hS1.2.mFrac_eq.trans (hS0.2.mFrac_eq.trans hMF2),
     k2Map_empty_fullWF 32, k2Map_empty_fullWF 32,
     (fun _ _ _ _ _ h => by
       rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF 32) _ _).mp h with ⟨_, _, hg⟩
       simp [K2Map.empty] at hg),
     (fun _ _ _ _ _ h => by
       rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF 32) _ _).mp h with ⟨_, _, hg⟩
       simp [K2Map.empty] at hg)⟩
  have hJOk := hJoinOk e0 e1 hEnd0 hEnd1
  have hExtFinL :
      let b0 := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let xy0 := d2XyOn cert.hd.flags b0
      let sX0 : Sig302 := ⟨if xy0 then 11 else 1, b0.gX, 0, 0, 0⟩
      let sY0 : Sig302 := ⟨if xy0 then 12 else 1, b0.gY, 0, 0, 0⟩
      D2BuilderStateExt
        (s0Res.2.2.1.toList.foldl (fun acc0 e0Id =>
          s1Res.2.2.1.toList.foldl (joinInnerStep302 sb.gamMeta (sb.bktGams.getD bi [])
            b0 eTot (b0.gX ≥ cert.hd.gmm || b0.gY ≥ cert.hd.gmm) xy0 sX0 sY0 s0Res.1 s1Res.1 e0Id) acc0)
          (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], s1Res.2.2.2)).2.2.2.2.2 stFin := by
    dsimp only; rw [hxyG, hsXG, hsYG]
    simpa only [← Array.foldl_toList] using hExtFin
  have hJoin := join_foldl_inv_and_hit hDen hEqDen hEq8 hGam hFlags hE1 hbi hFin maps rtb hIlam
    eTot ((cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX ≥ cert.hd.gmm ||
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY ≥ cert.hd.gmm)
    s0Res.1 s1Res.1 s0Res.2.2.1.toList s1Res.2.2.1.toList
    (fun id _ => (hT0 id).1) (fun id _ => (hT0 id).2) (fun id _ => (hT1 id).1) (fun id _ => (hT1 id).2)
    hMem0 hMem1 (by rw [hE0, hE1e, ← heTotG]; exact hJOk.1)
    (fun h3 => by
      rcases hJOk.2 h3 with h | h | h | h
      · exact Or.inl ((Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true h)))
      · exact Or.inl ((Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true h)))
      · exact Or.inr (Or.inl (by rw [hH0]; exact h))
      · exact Or.inr (Or.inr (by rw [hH1]; exact h)))
    (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], s1Res.2.2.2) hInv0 hExtFinL
  obtain ⟨jn, hJnMem, hJnE0, hJnE1, hFXLt, hFYLt, hFXM, hFYM⟩ := hJoin
  have hBoolNe0 : ∀ x : Bool, ((if x then (1 : Nat) else 0) != 0) = x := by intro x; cases x <;> rfl
  rw [hOLG1, hOLT1, hFoG0, hFoT0, hBoolNe0, hBoolNe0] at hFXM
  rw [hOLG0, hOLT0, hFoG1, hFoT1, hBoolNe0, hBoolNe0] at hFYM
  rw [hxyG] at hFXM hFYM
  refine ⟨hSddM, p0, p1, end0, end1, e0, e1, jn, hEnd0, hEnd1, hSub0, hLen0, hWalk0, hTrs0,
    hSub1, hLen1, hWalk1, hTrs1, ?_, hJnE0, hJnE1, ?_, ?_, ?_, ?_⟩
  · simpa only [← hxyG, ← hsXG, ← hsYG, Array.foldl_toList] using hJnMem
  · simpa only [← hxyG, ← hsXG, ← hsYG, Array.foldl_toList] using hFXLt
  · simpa only [← hxyG, ← hsXG, ← hsYG, Array.foldl_toList] using hFYLt
  · simpa only [← hxyG, ← hsXG, ← hsYG, Array.foldl_toList] using hFXM
  · simpa only [← hxyG, ← hsXG, ← hsYG, Array.foldl_toList] using hFYM

/-! ## Section 4A: Strong-Bundle Oracle Materialization & `M0`-Shifted Eq. (7)-(8) Closure -/

theorem array_getD_append_left_loc {α : Type _} [Inhabited α] (a b : Array α) {i : Nat}
    (hi : i < a.size) (d : α) :
    (a ++ b).getD i d = a.getD i d := by
  have hi' : i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [array_getD_eq_getElem _ hi', array_getD_eq_getElem _ hi, Array.getElem_append_left hi]

theorem array_getD_append_right_loc {α : Type _} [Inhabited α] (a b : Array α) {i : Nat}
    (hi : i < b.size) (d : α) :
    (a ++ b).getD (a.size + i) d = b.getD i d := by
  have hi' : a.size + i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [array_getD_eq_getElem _ hi', array_getD_eq_getElem _ hi,
      Array.getElem_append_right (Nat.le_add_right _ _)]
  congr 1; omega

lemma allArray_iff_loc {α : Type} (a : Array α) (p : α → Bool) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray a p = true ↔ ∀ i (hi : i < a.size), p (a[i]'hi) = true :=
  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_iff a p

/-- Concatenated bounds accumulator matching `Bridges.SectorDPOnline.concatTidBounds302`. -/
structure UnifiedBoundsAccLoc where
  fArr : Array Int
  boArr : Array Int
  bcArr : Array Int
  fOffs : Array Nat
  boOffs : Array Nat
  bcOffs : Array Nat

def concatTidBounds302Loc (tidArr : Array (Option TidChecked302)) : UnifiedBoundsAccLoc :=
  tidArr.foldl (fun acc optTc =>
    let accOff := { acc with
      fOffs := acc.fOffs.push acc.fArr.size
      boOffs := acc.boOffs.push acc.boArr.size
      bcOffs := acc.bcOffs.push acc.bcArr.size }
    match optTc with
    | none => accOff
    | some tc =>
      { accOff with
        fArr := accOff.fArr ++ tc.faceBounds
        boArr := accOff.boArr ++ tc.bndOrdBounds
        bcArr := accOff.bcArr ++ tc.bndCutBounds })
    ⟨#[], #[], #[], #[], #[], #[]⟩

/-- Exact offset-preserving oracle specification for `concatTidBounds302Loc`. -/
def StrongConcatOracleSpec {cert : K302FullCert}
    {st : D2BuilderState} {maps : RoleIdxMaps302} {gamMeta : Array GamMeta302}
    {mFrac : Rat}
    (tidArr : Array (Option TidChecked302)) (u : UnifiedBoundsAccLoc)
    (fSp : Nat → FaceSpec) (oSp : Nat → BoundarySpec) (oCM : Nat → Rat)
    (cSp : Nat → BoundarySpec) (cCM : Nat → Rat) : Prop :=
  u.fOffs.size = tidArr.size ∧ u.boOffs.size = tidArr.size ∧ u.bcOffs.size = tidArr.size ∧
  (∀ idx < u.fArr.size, DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert (fSp idx) (u.fArr.getD idx 0)) ∧
  (∀ idx < u.boArr.size, BndRatBoundSound (oSp idx) (oCM idx) (u.boArr.getD idx 0)) ∧
  (∀ idx < u.bcArr.size, (cSp idx).enforceLo = false ∧ 2 ≤ (cSp idx).cutMult ∧
    BndRatBoundSound (cSp idx) (cCM idx) (u.bcArr.getD idx 0)) ∧
  (∀ tid < tidArr.size, ∀ tc, tidArr.getD tid none = some tc →
    let fO := u.fOffs.getD tid 0
    let boO := u.boOffs.getD tid 0
    let bcO := u.bcOffs.getD tid 0
    fO + tc.faceBounds.size ≤ u.fArr.size ∧
    (∀ i < tc.faceBounds.size, u.fArr.getD (fO + i) 0 = tc.faceBounds.getD i 0) ∧
    boO + tc.bndOrdBounds.size ≤ u.boArr.size ∧
    (∀ i < tc.bndOrdBounds.size, u.boArr.getD (boO + i) 0 = tc.bndOrdBounds.getD i 0) ∧
    bcO + tc.bndCutBounds.size ≤ u.bcArr.size ∧
    (∀ i < tc.bndCutBounds.size, u.bcArr.getD (bcO + i) 0 = tc.bndCutBounds.getD i 0) ∧
    (∀ fi, tc.usedF.find? fi = some () →
      ∃ idx < tc.faceBounds.size, tc.fRemap.find? fi = some idx ∧
        fSp (fO + idx) = evalFaceSpec302 maps tc.rtb gamMeta cert.hd.den.toNat (st.fList.getD fi default)) ∧
    (∀ bId, tc.usedB.find? bId = some () →
      let bsp := st.bList.getD bId default
      let ev := evalBndSpecAndConstM302 maps tc.rtb gamMeta cert.hd.uNum cert.hd.uDen cert.hd.den.toNat mFrac bsp
      if bsp.isCut then
        ∃ idx < tc.bndCutBounds.size, tc.bCutRemap.find? bId = some idx ∧
          cSp (bcO + idx) = ev.1 ∧ cCM (bcO + idx) = ev.2
      else
        ∃ idx < tc.bndOrdBounds.size, tc.bOrdRemap.find? bId = some idx ∧
          oSp (boO + idx) = ev.1 ∧ oCM (boO + idx) = ev.2))

def defaultFaceSpecLoc : FaceSpec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩

def defaultBndSpecLoc : BoundarySpec :=
  ⟨1000000000, 218039432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, true, 0, 4⟩

theorem concatTidBounds302Loc_strong_spec
    {cert : K302FullCert} {builtAll : Array D2BuiltBkt}
    {st : D2BuilderState} {maps : RoleIdxMaps302} {gamMeta : Array GamMeta302}
    {bktGams : Array (List Nat)} {mFrac : Rat} {bktRangeByTid : Array (List Nat)}
    (tidArr : Array (Option TidChecked302))
    (hStrong : ∀ tid < tidArr.size, ∀ tc, tidArr.getD tid none = some tc →
      StrongTidSpec302 cert builtAll st maps gamMeta bktGams mFrac (bktRangeByTid.getD tid []) tc) :
    ∃ (fSp : Nat → FaceSpec) (oSp : Nat → BoundarySpec) (oCM : Nat → Rat)
      (cSp : Nat → BoundarySpec) (cCM : Nat → Rat),
      StrongConcatOracleSpec (cert := cert) (st := st) (maps := maps)
        (gamMeta := gamMeta) (mFrac := mFrac)
        tidArr (concatTidBounds302Loc tidArr) fSp oSp oCM cSp cCM := by
  let stepFn (acc : UnifiedBoundsAccLoc) (optTc : Option TidChecked302) : UnifiedBoundsAccLoc :=
    let accOff := { acc with
      fOffs := acc.fOffs.push acc.fArr.size
      boOffs := acc.boOffs.push acc.boArr.size
      bcOffs := acc.bcOffs.push acc.bcArr.size }
    match optTc with
    | none => accOff
    | some tc =>
      { accOff with
        fArr := accOff.fArr ++ tc.faceBounds
        boArr := accOff.boArr ++ tc.bndOrdBounds
        bcArr := accOff.bcArr ++ tc.bndCutBounds }
  have hFold : ∀ (xs : List (Option TidChecked302)) (acc : UnifiedBoundsAccLoc)
      (fSp0 : Nat → FaceSpec) (oSp0 : Nat → BoundarySpec) (oCM0 : Nat → Rat)
      (cSp0 : Nat → BoundarySpec) (cCM0 : Nat → Rat),
      acc.fOffs.size = acc.boOffs.size → acc.boOffs.size = acc.bcOffs.size →
      (∀ idx < acc.fArr.size, DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert (fSp0 idx) (acc.fArr.getD idx 0)) →
      (∀ idx < acc.boArr.size, BndRatBoundSound (oSp0 idx) (oCM0 idx) (acc.boArr.getD idx 0)) →
      (∀ idx < acc.bcArr.size, (cSp0 idx).enforceLo = false ∧ 2 ≤ (cSp0 idx).cutMult ∧
        BndRatBoundSound (cSp0 idx) (cCM0 idx) (acc.bcArr.getD idx 0)) →
      (∀ k < xs.length, ∀ tc, xs.getD k none = some tc →
        StrongTidSpec302 cert builtAll st maps gamMeta bktGams mFrac
          (bktRangeByTid.getD (acc.fOffs.size + k) []) tc) →
      let out := xs.foldl stepFn acc
      out.fOffs.size = acc.fOffs.size + xs.length ∧
      out.boOffs.size = acc.boOffs.size + xs.length ∧
      out.bcOffs.size = acc.bcOffs.size + xs.length ∧
      acc.fArr.size ≤ out.fArr.size ∧ (∀ i < acc.fArr.size, out.fArr.getD i 0 = acc.fArr.getD i 0) ∧
      acc.boArr.size ≤ out.boArr.size ∧ (∀ i < acc.boArr.size, out.boArr.getD i 0 = acc.boArr.getD i 0) ∧
      acc.bcArr.size ≤ out.bcArr.size ∧ (∀ i < acc.bcArr.size, out.bcArr.getD i 0 = acc.bcArr.getD i 0) ∧
      (∀ i < acc.fOffs.size, out.fOffs.getD i 0 = acc.fOffs.getD i 0) ∧
      (∀ i < acc.boOffs.size, out.boOffs.getD i 0 = acc.boOffs.getD i 0) ∧
      (∀ i < acc.bcOffs.size, out.bcOffs.getD i 0 = acc.bcOffs.getD i 0) ∧
      ∃ (fSp : Nat → FaceSpec) (oSp : Nat → BoundarySpec) (oCM : Nat → Rat)
        (cSp : Nat → BoundarySpec) (cCM : Nat → Rat),
        (∀ i < acc.fArr.size, fSp i = fSp0 i) ∧
        (∀ i < acc.boArr.size, oSp i = oSp0 i ∧ oCM i = oCM0 i) ∧
        (∀ i < acc.bcArr.size, cSp i = cSp0 i ∧ cCM i = cCM0 i) ∧
        (∀ idx < out.fArr.size, DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert (fSp idx) (out.fArr.getD idx 0)) ∧
        (∀ idx < out.boArr.size, BndRatBoundSound (oSp idx) (oCM idx) (out.boArr.getD idx 0)) ∧
        (∀ idx < out.bcArr.size, (cSp idx).enforceLo = false ∧ 2 ≤ (cSp idx).cutMult ∧
          BndRatBoundSound (cSp idx) (cCM idx) (out.bcArr.getD idx 0)) ∧
        (∀ k < xs.length, ∀ tc, xs.getD k none = some tc →
          let fO := out.fOffs.getD (acc.fOffs.size + k) 0
          let boO := out.boOffs.getD (acc.boOffs.size + k) 0
          let bcO := out.bcOffs.getD (acc.bcOffs.size + k) 0
          fO + tc.faceBounds.size ≤ out.fArr.size ∧
          (∀ i < tc.faceBounds.size, out.fArr.getD (fO + i) 0 = tc.faceBounds.getD i 0) ∧
          boO + tc.bndOrdBounds.size ≤ out.boArr.size ∧
          (∀ i < tc.bndOrdBounds.size, out.boArr.getD (boO + i) 0 = tc.bndOrdBounds.getD i 0) ∧
          bcO + tc.bndCutBounds.size ≤ out.bcArr.size ∧
          (∀ i < tc.bndCutBounds.size, out.bcArr.getD (bcO + i) 0 = tc.bndCutBounds.getD i 0) ∧
          (∀ fi, tc.usedF.find? fi = some () →
            ∃ idx < tc.faceBounds.size, tc.fRemap.find? fi = some idx ∧
              fSp (fO + idx) = evalFaceSpec302 maps tc.rtb gamMeta cert.hd.den.toNat (st.fList.getD fi default)) ∧
          (∀ bId, tc.usedB.find? bId = some () →
            let bsp := st.bList.getD bId default
            let ev := evalBndSpecAndConstM302 maps tc.rtb gamMeta cert.hd.uNum cert.hd.uDen cert.hd.den.toNat mFrac bsp
            if bsp.isCut then
              ∃ idx < tc.bndCutBounds.size, tc.bCutRemap.find? bId = some idx ∧
                cSp (bcO + idx) = ev.1 ∧ cCM (bcO + idx) = ev.2
            else
              ∃ idx < tc.bndOrdBounds.size, tc.bOrdRemap.find? bId = some idx ∧
                oSp (boO + idx) = ev.1 ∧ oCM (boO + idx) = ev.2)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc fSp0 oSp0 oCM0 cSp0 cCM0 _ _ hF hBO hBC _
      exact ⟨by simp, by simp, by simp, le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
        le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fSp0, oSp0, oCM0, cSp0, cCM0, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
        hF, hBO, hBC, fun _ h => by simp at h⟩
    | cons optTc rest ih =>
      intro acc fSp0 oSp0 oCM0 cSp0 cCM0 hSz1 hSz2 hF hBO hBC hXs
      dsimp only [List.foldl_cons]
      have hRestXs : ∀ k < rest.length, ∀ tc, rest.getD k none = some tc →
          StrongTidSpec302 cert builtAll st maps gamMeta bktGams mFrac
            (bktRangeByTid.getD ((stepFn acc optTc).fOffs.size + k) []) tc := fun k hk tc hget => by
        have h1 := hXs (k + 1) (by simp; omega) tc (by simpa [List.getD] using hget)
        have hS : (stepFn acc optTc).fOffs.size + k = acc.fOffs.size + (k + 1) := by
          cases optTc <;> simp [stepFn] <;> omega
        rwa [hS]
      cases optTc with
      | none =>
        set acc1 := stepFn acc none
        have hRec := ih acc1 fSp0 oSp0 oCM0 cSp0 cCM0
          (by simp [acc1, stepFn, hSz1]) (by simp [acc1, stepFn, hSz2]) hF hBO hBC hRestXs
        dsimp only at hRec
        obtain ⟨fSp, oSp, oCM, cSp, cCM, hfE, hoE, hcE, hFR, hOR, hCR, hSlR⟩ := hRec.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨by rw [List.length_cons]; have := hRec.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1, hRec.2.2.2.2.2.2.1,
          hRec.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.1,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_push_lt _ _ _ hi,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_push_lt _ _ _ hi,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_push_lt _ _ _ hi,
          fSp, oSp, oCM, cSp, cCM, hfE, hoE, hcE, hFR, hOR, hCR, fun k hk tc hget => ?_⟩
        cases k with
        | zero => simp [List.getD] at hget
        | succ k' =>
          have h1 := hSlR k' (by simp at hk; omega) tc (by simpa [List.getD] using hget)
          have hS1 : acc1.fOffs.size + k' = acc.fOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS2 : acc1.boOffs.size + k' = acc.boOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS3 : acc1.bcOffs.size + k' = acc.bcOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          simpa only [hS1, hS2, hS3] using h1
      | some tc0 =>
        have hTc0 := hXs 0 (by simp) tc0 (by simp [List.getD])
        rw [Nat.add_zero] at hTc0
        obtain ⟨f0, hf0C, hf0A⟩ := hTc0.face_oracle
        obtain ⟨o0, oCM0', c0, cCM0', ho0C, hc0C, hb0A⟩ := hTc0.bnd_oracle
        set acc1 := stepFn acc (some tc0)
        let fSp1 (idx : Nat) : FaceSpec := if idx < acc.fArr.size then fSp0 idx else f0 (idx - acc.fArr.size)
        let oSp1 (idx : Nat) : BoundarySpec := if idx < acc.boArr.size then oSp0 idx else o0 (idx - acc.boArr.size)
        let oCM1 (idx : Nat) : Rat := if idx < acc.boArr.size then oCM0 idx else oCM0' (idx - acc.boArr.size)
        let cSp1 (idx : Nat) : BoundarySpec := if idx < acc.bcArr.size then cSp0 idx else c0 (idx - acc.bcArr.size)
        let cCM1 (idx : Nat) : Rat := if idx < acc.bcArr.size then cCM0 idx else cCM0' (idx - acc.bcArr.size)
        have hF1 : ∀ idx < acc1.fArr.size, DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert (fSp1 idx) (acc1.fArr.getD idx 0) := by
          intro idx hidx; dsimp only [acc1, stepFn] at hidx ⊢
          by_cases hlt : idx < acc.fArr.size
          · rw [array_getD_append_left_loc _ _ hlt]; simpa [fSp1, hlt] using hF idx hlt
          · have hsub : idx - acc.fArr.size < tc0.faceBounds.size := by rw [Array.size_append] at hidx; omega
            have hget : (acc.fArr ++ tc0.faceBounds).getD idx 0 = tc0.faceBounds.getD (idx - acc.fArr.size) 0 := by
              conv_lhs => rw [show idx = acc.fArr.size + (idx - acc.fArr.size) by omega]
              exact array_getD_append_right_loc acc.fArr tc0.faceBounds hsub 0
            rw [hget]; simp only [fSp1, hlt, ↓reduceIte]; exact hf0C _ hsub
        have hBO1 : ∀ idx < acc1.boArr.size, BndRatBoundSound (oSp1 idx) (oCM1 idx) (acc1.boArr.getD idx 0) := by
          intro idx hidx; dsimp only [acc1, stepFn] at hidx ⊢
          by_cases hlt : idx < acc.boArr.size
          · rw [array_getD_append_left_loc _ _ hlt]; simpa [oSp1, oCM1, hlt] using hBO idx hlt
          · have hsub : idx - acc.boArr.size < tc0.bndOrdBounds.size := by rw [Array.size_append] at hidx; omega
            have hget : (acc.boArr ++ tc0.bndOrdBounds).getD idx 0 = tc0.bndOrdBounds.getD (idx - acc.boArr.size) 0 := by
              conv_lhs => rw [show idx = acc.boArr.size + (idx - acc.boArr.size) by omega]
              exact array_getD_append_right_loc acc.boArr tc0.bndOrdBounds hsub 0
            rw [hget]; simp only [oSp1, oCM1, hlt, ↓reduceIte]; exact ho0C _ hsub
        have hBC1 : ∀ idx < acc1.bcArr.size, (cSp1 idx).enforceLo = false ∧ 2 ≤ (cSp1 idx).cutMult ∧
            BndRatBoundSound (cSp1 idx) (cCM1 idx) (acc1.bcArr.getD idx 0) := by
          intro idx hidx; dsimp only [acc1, stepFn] at hidx ⊢
          by_cases hlt : idx < acc.bcArr.size
          · rw [array_getD_append_left_loc _ _ hlt]; simpa [cSp1, cCM1, hlt] using hBC idx hlt
          · have hsub : idx - acc.bcArr.size < tc0.bndCutBounds.size := by rw [Array.size_append] at hidx; omega
            have hget : (acc.bcArr ++ tc0.bndCutBounds).getD idx 0 = tc0.bndCutBounds.getD (idx - acc.bcArr.size) 0 := by
              conv_lhs => rw [show idx = acc.bcArr.size + (idx - acc.bcArr.size) by omega]
              exact array_getD_append_right_loc acc.bcArr tc0.bndCutBounds hsub 0
            rw [hget]; simp only [cSp1, cCM1, hlt, ↓reduceIte]; exact hc0C _ hsub
        have hRec := ih acc1 fSp1 oSp1 oCM1 cSp1 cCM1
          (by simp [acc1, stepFn, hSz1]) (by simp [acc1, stepFn, hSz2]) hF1 hBO1 hBC1 hRestXs
        dsimp only at hRec
        obtain ⟨fSp, oSp, oCM, cSp, cCM, hfE, hoE, hcE, hFR, hOR, hCR, hSlR⟩ := hRec.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨by rw [List.length_cons]; have := hRec.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          le_trans (by simp [acc1, stepFn]) hRec.2.2.2.1,
          fun i hi => by
            have h1 := hRec.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_append_left_loc acc.fArr tc0.faceBounds hi 0,
          le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.1,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_append_left_loc acc.boArr tc0.bndOrdBounds hi 0,
          le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.2.2.1,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_append_left_loc acc.bcArr tc0.bndCutBounds hi 0,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_push_lt _ _ _ hi,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_push_lt _ _ _ hi,
          fun i hi => by
            have h1 := hRec.2.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)
            rw [h1]; exact array_getD_push_lt _ _ _ hi,
          fSp, oSp, oCM, cSp, cCM,
          fun i hi => by rw [hfE i (by simp [acc1, stepFn]; omega)]; simp [fSp1, hi],
          fun i hi => by rw [(hoE i (by simp [acc1, stepFn]; omega)).1, (hoE i (by simp [acc1, stepFn]; omega)).2]; simp [oSp1, oCM1, hi],
          fun i hi => by rw [(hcE i (by simp [acc1, stepFn]; omega)).1, (hcE i (by simp [acc1, stepFn]; omega)).2]; simp [cSp1, cCM1, hi],
          hFR, hOR, hCR, fun k hk tc hget => ?_⟩
        cases k with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hget
          subst hget
          have hfO : (rest.foldl stepFn acc1).fOffs.getD (acc.fOffs.size + 0) 0 = acc.fArr.size := by
            rw [Nat.add_zero, hRec.2.2.2.2.2.2.2.2.2.1 acc.fOffs.size (by simp [acc1, stepFn])]
            exact array_getD_push_eq acc.fOffs acc.fArr.size 0
          have hboO : (rest.foldl stepFn acc1).boOffs.getD (acc.boOffs.size + 0) 0 = acc.boArr.size := by
            rw [Nat.add_zero, hRec.2.2.2.2.2.2.2.2.2.2.1 acc.boOffs.size (by simp [acc1, stepFn])]
            exact array_getD_push_eq acc.boOffs acc.boArr.size 0
          have hbcO : (rest.foldl stepFn acc1).bcOffs.getD (acc.bcOffs.size + 0) 0 = acc.bcArr.size := by
            rw [Nat.add_zero, hRec.2.2.2.2.2.2.2.2.2.2.2.1 acc.bcOffs.size (by simp [acc1, stepFn])]
            exact array_getD_push_eq acc.bcOffs acc.bcArr.size 0
          rw [hfO, hboO, hbcO]
          refine ⟨le_trans (by simp [acc1, stepFn]) hRec.2.2.2.1,
            fun i hi => by
              have h1 := hRec.2.2.2.2.1 (acc.fArr.size + i) (by simp [acc1, stepFn]; omega)
              rw [h1]; exact array_getD_append_right_loc acc.fArr tc0.faceBounds hi 0,
            le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.1,
            fun i hi => by
              have h1 := hRec.2.2.2.2.2.2.1 (acc.boArr.size + i) (by simp [acc1, stepFn]; omega)
              rw [h1]; exact array_getD_append_right_loc acc.boArr tc0.bndOrdBounds hi 0,
            le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.2.2.1,
            fun i hi => by
              have h1 := hRec.2.2.2.2.2.2.2.2.1 (acc.bcArr.size + i) (by simp [acc1, stepFn]; omega)
              rw [h1]; exact array_getD_append_right_loc acc.bcArr tc0.bndCutBounds hi 0,
            fun fi hfi => by
              obtain ⟨idx, hlt, hrm, hev⟩ := hf0A fi hfi
              refine ⟨idx, hlt, hrm, ?_⟩
              rw [hfE (acc.fArr.size + idx) (by simp [acc1, stepFn]; omega)]
              simp only [fSp1, show ¬(acc.fArr.size + idx < acc.fArr.size) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
              exact hev,
            fun bId hbId => by
              have h1 := hb0A bId hbId; dsimp only at h1 ⊢
              by_cases hC : (st.bList.getD bId default).isCut = true
              · simp only [hC, ↓reduceIte] at h1 ⊢
                obtain ⟨idx, hlt, hrm, h1e, h2e⟩ := h1
                refine ⟨idx, hlt, hrm, ?_, ?_⟩
                · rw [(hcE (acc.bcArr.size + idx) (by simp [acc1, stepFn]; omega)).1]
                  simp only [cSp1, show ¬(acc.bcArr.size + idx < acc.bcArr.size) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
                  exact h1e
                · rw [(hcE (acc.bcArr.size + idx) (by simp [acc1, stepFn]; omega)).2]
                  simp only [cCM1, show ¬(acc.bcArr.size + idx < acc.bcArr.size) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
                  exact h2e
              · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                obtain ⟨idx, hlt, hrm, h1e, h2e⟩ := h1
                refine ⟨idx, hlt, hrm, ?_, ?_⟩
                · rw [(hoE (acc.boArr.size + idx) (by simp [acc1, stepFn]; omega)).1]
                  simp only [oSp1, show ¬(acc.boArr.size + idx < acc.boArr.size) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
                  exact h1e
                · rw [(hoE (acc.boArr.size + idx) (by simp [acc1, stepFn]; omega)).2]
                  simp only [oCM1, show ¬(acc.boArr.size + idx < acc.boArr.size) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
                  exact h2e⟩
        | succ k' =>
          have h1 := hSlR k' (by simp at hk; omega) tc (by simpa [List.getD] using hget)
          have hS1 : acc1.fOffs.size + k' = acc.fOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS2 : acc1.boOffs.size + k' = acc.boOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS3 : acc1.bcOffs.size + k' = acc.bcOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          simpa only [hS1, hS2, hS3] using h1
  have hRes := hFold tidArr.toList ⟨#[], #[], #[], #[], #[], #[]⟩
    (fun _ => defaultFaceSpecLoc) (fun _ => defaultBndSpecLoc) (fun _ => mkRat 0 1)
    (fun _ => defaultBndSpecLoc) (fun _ => mkRat 0 1)
    rfl rfl (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun k hk tc hget => by
      have hk' : k < tidArr.size := by simpa using hk
      have hg' : tidArr.getD k none = some tc := by
        rw [List.getD_eq_getElem _ _ hk] at hget
        simpa [array_getD_eq_getElem _ hk'] using hget
      simpa using hStrong k hk' tc hg')
  unfold concatTidBounds302Loc
  rw [Array.foldl_toList] at hRes
  obtain ⟨fSp, oSp, oCM, cSp, cCM, _, _, _, hFR, hOR, hCR, hSlR⟩ := hRes.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fSp, oSp, oCM, cSp, cCM, by simpa using hRes.1, by simpa using hRes.2.1, by simpa using hRes.2.2.1,
    hFR, hOR, hCR, fun tid htid tc hget => ?_⟩
  have hgetL : tidArr.toList.getD tid none = some tc := by
    rw [List.getD_eq_getElem _ _ (by simpa using htid)]
    simpa [array_getD_eq_getElem _ htid] using hget
  have h1 := hSlR tid (by simpa using htid) tc hgetL
  simp only [Array.size_empty, Nat.zero_add] at h1
  exact h1

/-- Strong alignment linking a `K302StrongBundle cert` and `K302VerifiedBundle cert` sharing
exact internal state, `gamMeta`, `bktGams`, `maps`, `tidArr`, and `evalFaceSpec302` /
`evalBndSpecAndConstM302` oracle equations at every shifted slot. -/
structure StrongVerifiedSpec {cert : K302FullCert} (sb : K302StrongBundle cert)
    (vb : K302VerifiedBundle cert) : Prop where
  gamMeta_eq : vb.gamMeta = sb.gamMeta
  bktGams_eq : vb.bktGams = sb.bktGams
  builtAll_eq : vb.builtAll = sb.builtAll
  stFin_eq : vb.stFin = sb.stFin
  maps_eq : vb.maps = sb.maps
  tidArr_eq : vb.tidArr = sb.tidArr
  stFin_fullWF : D2BuilderStateFullWF sb.stFin
  unified_den_eq : vb.unifiedCert.den = cert.hd.den
  unified_eqDen_eq : vb.unifiedCert.eqDen = cert.hd.eqDen
  unified_B_eq : vb.unifiedCert.B = cert.hd.B
  unified_K_eq : vb.unifiedCert.K = cert.hd.K
  unified_gmc_eq : vb.unifiedCert.gMaxCore = cert.hd.gmc
  unified_gmt_eq : vb.unifiedCert.gMaxTip = cert.hd.gmt
  unified_gmm_eq : vb.unifiedCert.gMinMax = cert.hd.gmm
  unified_ac4_eq : vb.unifiedCert.allowC4 = cert.hd.ac4
  unified_ac6_eq : vb.unifiedCert.allowC6 = cert.hd.ac6
  unified_e1_eq : vb.unifiedCert.e1Flag = (cert.hd.e1f != 0)
  unified_flags_eq : vb.unifiedCert.flags = cert.hd.flags
  unified_eq8_eq : vb.unifiedCert.eq8Rows = cert.eq8Rows
  unified_gam_eq : vb.unifiedCert.gamEntries = cert.gamEntries
  unified_excl_eq : vb.unifiedCert.exclBkts = cert.exclBkts
  bkt_fullWF : ∀ bi < cert.activeBkts.size,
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
      D2BuilderStateExt (buildOneBucket302 stPre cert sb.gamMeta (sb.bktGams.getD bi []) bi
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).2 sb.stFin ∧
      (buildOneBucket302 stPre cert sb.gamMeta (sb.bktGams.getD bi []) bi
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).1 = sb.builtAll.getD bi default
  tid_strong : ∀ tid < sb.tidArr.size, ∀ tc, sb.tidArr.getD tid none = some tc →
    let fO := vb.fOffs.getD tid 0
    let boO := vb.boOffs.getD tid 0
    let bcO := vb.bcOffs.getD tid 0
    StrongTidSpec302 cert sb.builtAll sb.stFin sb.maps sb.gamMeta sb.bktGams M0Q
      (sb.bktRangeByTid.getD tid []) tc ∧
    fO + tc.faceBounds.size ≤ vb.unifiedCert.faceBounds.size ∧
    boO + tc.bndOrdBounds.size ≤ vb.unifiedCert.bndOrdBounds.size ∧
    bcO + tc.bndCutBounds.size ≤ vb.unifiedCert.bndCutBounds.size ∧
    (∀ fi, tc.usedF.find? fi = some () →
      ∃ idx < tc.faceBounds.size, tc.fRemap.find? fi = some idx ∧
        vb.oracle.faceSpec (fO + idx) =
          evalFaceSpec302 sb.maps tc.rtb sb.gamMeta cert.hd.den.toNat (sb.stFin.fList.getD fi default)) ∧
    (∀ bId, tc.usedB.find? bId = some () →
      let bsp := sb.stFin.bList.getD bId default
      let ev := evalBndSpecAndConstM302 sb.maps tc.rtb sb.gamMeta cert.hd.uNum cert.hd.uDen cert.hd.den.toNat M0Q bsp
      if bsp.isCut then
        ∃ idx < tc.bndCutBounds.size, tc.bCutRemap.find? bId = some idx ∧
          vb.oracle.bndCutSpec (bcO + idx) = ev.1 ∧ vb.oracle.bndCutConstM (bcO + idx) = ev.2
      else
        ∃ idx < tc.bndOrdBounds.size, tc.bOrdRemap.find? bId = some idx ∧
          vb.oracle.bndOrdSpec (boO + idx) = ev.1 ∧ vb.oracle.bndOrdConstM (boO + idx) = ev.2)
  bkt_dp_eq : ∀ bi < cert.activeBkts.size,
    let bb := sb.builtAll.getD bi default
    let tid := cert.bktTid.getD bi 0
    bb.joins.isEmpty = false →
    ∃ tc, tid < sb.tidArr.size ∧ sb.tidArr.getD tid none = some tc ∧
      vb.unifiedCert.bucketDPs.getD bi defaultBucketDP =
        shiftBucketDP (vb.fOffs.getD tid 0) (vb.boOffs.getD tid 0) (vb.bcOffs.getD tid 0)
          (mkCheckedBucketDP302 sb.maps tc.rtb sb.gamMeta sb.bktGams cert.hd.den.toNat (M0Q * M0Q)
            tc.fRemap tc.bOrdRemap tc.bCutRemap bb)

theorem k2Map_foldl_bucketKey_sound_loc (bkts : List D2Bucket) (m0 : K2Map (Array Int) Unit)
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
      intro m S0 hm hS; dsimp only [List.foldl_cons]
      have hIns := k2Map_insert_fullWF hm (bucketKey302 x) ()
      have hRec := ih (m.insert (bucketKey302 x) ()) (x :: S0) hIns.1 (fun b hb => by
        by_cases hk : bucketKey302 b = bucketKey302 x
        · exact List.mem_cons.mpr (Or.inl (bucketKey302_injective hk))
        · rw [hIns.2.2 _ hk] at hb; exact List.mem_cons_of_mem x (hS b hb))
      refine ⟨hRec.1, fun b hb => ?_⟩
      rcases hRec.2 b hb with hIn | hRest
      · rcases List.mem_cons.mp hIn with rfl | hOld
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hOld
      · exact Or.inr (List.mem_cons_of_mem x hRest)
  have hRes := hGen bkts m0 [] hwf h0
  exact ⟨hRes.1, fun b hb => (hRes.2 b hb).elim (fun h => by cases h) id⟩

/-- Materialize BOTH `K302StrongBundle cert` and `K302VerifiedBundle cert` (with full
`StrongVerifiedSpec sb vb`) directly from `checkK302OnlineFromPayload oracle payload = true`. -/
theorem k302_verifiedBundle_of_payload {oracle : OnlineK2Oracle} {payload : Payload}
  (hRun : checkK302OnlineFromPayload oracle payload = true)
  {data : Array Int} (hDec : payload.decode = some data)
  {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert) :
  ∃ (sb : K302StrongBundle cert) (vb : K302VerifiedBundle cert), StrongVerifiedSpec sb vb := by
 unfold checkK302OnlineFromPayload at hRun
 rw [hDec] at hRun; dsimp only at hRun
 unfold checkK302FullFromArray at hRun
 cases hFull : checkK302FullWithMemo oracle data (K2Memo302.empty 8192 4096) with
 | none => rw [hFull] at hRun; cases hRun
 | some _ =>
  unfold checkK302FullWithMemo at hFull
  simp only [hCert, bind, Option.bind] at hFull
  cases hg1 : (cert.hd.tag != 302 || cert.hd.d != 2 || cert.hd.B + cert.hd.K + cert.hd.d != cert.hd.nTarget || cert.hd.zm != 1) with
  | true => rw [hg1] at hFull; simp at hFull
  | false =>
   rw [hg1] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
   cases hg2 : (cert.hd.uNum != 218039432 || cert.hd.uDen != 1000000000 || cert.hd.den ≤ 0 || cert.hd.eqDen ≤ 0) with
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
       cases hg6 : (cert.hd.fc200 && (cert.hd.e1f != 0 || !((!cert.hd.ac4 && !cert.hd.ac6) ||
         (2 * cert.hd.K ≤ cert.hd.B + 2 && cert.hd.gmc ≤ 2 && cert.hd.gmt ≤ 2)))) with
       | true => rw [hg6] at hFull; simp at hFull
       | false =>
        rw [hg6] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
        cases hg7 : (cert.bktTid.size != cert.activeBkts.size || cert.tEnts.isEmpty || cert.mothers.isEmpty) with
        | true => rw [hg7] at hFull; simp at hFull
        | false =>
         rw [hg7] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
         cases hEnumArr : enumerateD2BucketsArr cert.aPairs cert.hd.nTarget cert.hd.B
           cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 cert.hd.e1f cert.hd.zm with
         | none => rw [hEnumArr] at hFull; cases hFull
         | some enumB =>
          rw [hEnumArr] at hFull; dsimp only at hFull
          cases hgU : (!DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets cert.activeBkts.toList ||
            !DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets cert.exclBkts) with
          | true => rw [hgU] at hFull; simp at hFull
          | false =>
           rw [hgU] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
           cases hgL : (cert.activeBkts.toList.length + cert.exclBkts.length != enumB.size) with
           | true => rw [hgL] at hFull; simp at hFull
           | false =>
            rw [hgL] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
            set actSet := cert.activeBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
             (K2Map.empty (max 64 (cert.activeBkts.size * 2)))
            set excSet := cert.exclBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
             (K2Map.empty (max 64 (cert.exclBkts.length * 2)))
            cases hgBij : (!DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray enumB (fun b =>
              (actSet.find? (bucketKey302 b)).isSome != (excSet.find? (bucketKey302 b)).isSome)) with
            | true => rw [hgBij] at hFull; simp at hFull
            | false =>
             rw [hgBij] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
             cases hgEq8 : (!DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray cert.eq8Rows
               (checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen)) with
             | true => rw [hgEq8] at hFull; simp at hFull
             | false =>
              rw [hgEq8] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
              cases hgGam : (!DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray cert.gamEntries
                (checkD2GamEntryArr cert.activeBkts cert.eq8Rows)) with
              | true => rw [hgGam] at hFull; simp at hFull
              | false =>
               rw [hgGam] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
               cases hgBT : (!DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray cert.bktTid (fun tid => tid < cert.tEnts.size)) with
               | true => rw [hgBT] at hFull; simp at hFull
               | false =>
                rw [hgBT] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                cases hgTE : (!DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray cert.tEnts (fun te => te.mid < cert.mothers.size)) with
                | true => rw [hgTE] at hFull; simp at hFull
                | false =>
                 rw [hgTE] at hFull; simp only [Bool.false_eq_true, ↓reduceIte] at hFull
                 cases hGM : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildGamMetaLoop302 cert 0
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
                   cases hMaps : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildRoleIdxMaps302 cert builtAll stFin with
                   | none => rw [hMaps] at hFull; cases hFull
                   | some maps =>
                    rw [hMaps] at hFull; dsimp only at hFull
                    cases hLoop : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302TidLoop oracle cert builtAll stFin maps
                      gamMeta bktGams bktRangeByTid mFrac (S / 50000) (S / 1000) 0
                      (Array.emptyWithCapacity cert.tEnts.size) (K2Memo302.empty 8192 4096) with
                    | none => rw [hLoop] at hFull; cases hFull
                    | some prL =>
                     rcases prL with ⟨tidArr, mFin'⟩
                     simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                      bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                      decide_eq_false_iff_not, Bool.not_eq_false',
                      not_le, not_lt] at hg1 hg2 hg3 hg4 hg5 hg7 hgBij hgEq8 hgGam hgBT hgTE
                     have hd2 : cert.hd.d = 2 := hg1.1.1.2
                     have hSumN : cert.hd.B + cert.hd.K + 2 = cert.hd.nTarget := by rw [← hd2]; exact hg1.1.2
                     have hZm : cert.hd.zm = 1 := hg1.2
                     have hUNum : cert.hd.uNum = 218039432 := hg2.1.1.1
                     have hUDen : cert.hd.uDen = 1000000000 := hg2.1.1.2
                     have hMF : mFrac = M0Q := by
                      dsimp only [mFrac]; rw [hUNum, hUDen]; exact M0Q_eq_mFrac.symm
                     have hEnum : enumerateD2Buckets cert.aPairs cert.hd.nTarget cert.hd.B
                       cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6
                       cert.hd.e1f cert.hd.zm = some enumB := by
                      rw [← enumerateD2BucketsArr_eq]; exact hEnumArr
                     have hE1Le : cert.hd.e1f ≤ 1 := by
                      unfold enumerateD2Buckets at hEnum; by_contra hgt
                      have h1 : (cert.hd.zm != 1 || cert.hd.e1f > 1 ||
                        cert.hd.B < cert.hd.e1f || cert.hd.nTarget < cert.hd.B + 2) = true := by
                       simp [show cert.hd.e1f > 1 by omega]
                      rw [h1] at hEnum; simp at hEnum
                     have hFC200 : cert.hd.fc200 = true → cert.hd.e1f = 0 ∧
                       ((cert.hd.ac4 = false ∧ cert.hd.ac6 = false) ∨
                        (2 * cert.hd.K ≤ cert.hd.B + 2 ∧ cert.hd.gmc ≤ 2 ∧ cert.hd.gmt ≤ 2)) := by
                      intro hfc; rw [hfc, Bool.true_and] at hg6
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
                       Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg6
                      refine ⟨hg6.1, ?_⟩
                      rcases hg6.2 with ⟨h4, h6⟩ | ⟨⟨h2K, hmc⟩, hmt⟩
                      · exact Or.inl ⟨h4, h6⟩
                      · exact Or.inr ⟨h2K, hmc, hmt⟩
                     have hGamBktLt : ∀ gi (hgi : gi < cert.gamEntries.size),
                       (cert.gamEntries[gi]'hgi).bktIdx < cert.activeBkts.size := by
                      intro gi hgi
                      have h1 := (allArray_iff_loc cert.gamEntries _).mp hgGam gi hgi
                      unfold checkD2GamEntryArr at h1
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                      exact h1.1.1.1.1.1.1.1
                     have hGMSpec := buildGamMetaLoop302_spec hGamBktLt hGM
                     have hInitFWF : D2BuilderStateFullWF initSt :=
                      initBuilderState_fullWF _ _ _ _ _ _ _ _
                     have hBTidLt : ∀ i < cert.bktTid.size, cert.bktTid.getD i 0 < cert.tEnts.size := by
                      intro i hi
                      have ha := (allArray_iff_loc cert.bktTid (fun tid => tid < cert.tEnts.size)).mp hgBT i hi
                      simpa [array_getD_eq_getElem _ hi] using ha
                     have hAB := buildAllBucketsByBi302_spec hInitFWF.wf hg7.1.1 hBTidLt hAllB
                     have hABFull := buildAllBucketsByBi302_fullWF hInitFWF (by simp) hAllB
                     have hMemo0' : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.K2Memo302Sound cert.hd.uNum cert.hd.uDen (K2Memo302.empty 8192 4096) := by
                      rw [hUNum, hUDen]; exact DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.k2Memo302_empty_sound 218039432 1000000000 8192 4096
                     have hTL := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring.checkK302TidLoop_strong_spec hUNum hUDen hMemo0' hLoop
                     have hEmptyNone : ∀ {α β : Type} [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.LawfulK2Key α] (cap : Nat) (k : α) (v : β),
                       (K2Map.empty cap : K2Map α β).find? k = some v → False := by
                      intro α β _ _ cap k v hf
                      rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF cap) k v).mp hf with ⟨i, hi, hg⟩
                      have : (K2Map.empty cap : K2Map α β).buckets[i]'hi = none := by simp [K2Map.empty]
                      rw [this] at hg; cases hg
                     have hActSet := k2Map_foldl_bucketKey_sound_loc cert.activeBkts.toList
                      (K2Map.empty (max 64 (cert.activeBkts.size * 2))) (k2Map_empty_fullWF _) (fun b hb => (hEmptyNone _ _ _ hb).elim)
                     have hExcSet := k2Map_foldl_bucketKey_sound_loc cert.exclBkts
                      (K2Map.empty (max 64 (cert.exclBkts.length * 2))) (k2Map_empty_fullWF _) (fun b hb => (hEmptyNone _ _ _ hb).elim)
                     have hCovDisj : ∀ b ∈ enumB.toList, b ∈ cert.activeBkts.toList ∨ b ∈ cert.exclBkts := by
                      intro b hb
                      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
                      have h2 := (allArray_iff_loc enumB _).mp hgBij i hi
                      cases ha : actSet.find? (bucketKey302 (enumB[i]'hi)) with
                      | some u0 =>
       cases u0
       dsimp only [actSet] at ha
       rw [← Array.foldl_toList] at ha
       exact Or.inl (hActSet.2 _ ha)
                      | none =>
                       cases he : excSet.find? (bucketKey302 (enumB[i]'hi)) with
                       | some u0 => cases u0; exact Or.inr (hExcSet.2 _ he)
                       | none => rw [ha, he] at h2; simp at h2
                     have hTidNonEmp : ∀ bi < cert.activeBkts.size,
                       let tid := cert.bktTid.getD bi 0
                       tid < cert.tEnts.size ∧ bi ∈ bktRangeByTid.getD tid [] ∧
                       (bktRangeByTid.getD tid []).isEmpty = false := by
                      intro bi hbi
                      set tid := cert.bktTid.getD bi 0
                      have htidLt : tid < cert.tEnts.size := hBTidLt bi (by omega)
                      have hmemRev : bi ∈ bktRangeByTidRev.getD tid [] := (hAB.2.2.2.2.1 bi hbi).2.2.2.1
                      have hmem : bi ∈ bktRangeByTid.getD tid [] := by
                       have hsz : tid < bktRangeByTidRev.size := by rw [hAB.2.1]; exact htidLt
                       have hsz2 : tid < bktRangeByTid.size := by simp [bktRangeByTid, hsz]
                       rw [array_getD_eq_getElem _ hsz2]
                       simp only [bktRangeByTid, Array.getElem_map, List.mem_reverse]
                       rwa [array_getD_eq_getElem _ hsz] at hmemRev
                      refine ⟨htidLt, hmem, ?_⟩
                      cases heq : bktRangeByTid.getD tid [] with
                      | nil => rw [heq] at hmem; cases hmem
                      | cons _ _ => rfl
                     have hTidSomeNE : ∀ tid < tidArr.size, ∀ tc, tidArr.getD tid none = some tc →
                       (bktRangeByTid.getD tid []).isEmpty = false := by
                      intro tid htid tc hget
                      by_contra hEmp
                      have hEmpT : (bktRangeByTid.getD tid []).isEmpty = true := by
                       cases h : (bktRangeByTid.getD tid []).isEmpty <;> simp_all
                      -- Wait: derive directly from `checkK302TidLoop` returning `some none` on empty `locIds`
                      have hLoopNone : ∀ (t0 : Nat) (acc : Array (Option TidChecked302)) (m : K2Memo302),
                        t0 ≤ cert.tEnts.size → acc.size = t0 →
                        (∀ t < t0, (bktRangeByTid.getD t []).isEmpty = true → acc.getD t none = none) →
                        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302TidLoop oracle cert builtAll stFin maps
                         gamMeta bktGams bktRangeByTid mFrac (S / 50000) (S / 1000) t0 acc m =
                         some (tidArr, mFin') →
                        ∀ t < cert.tEnts.size, (bktRangeByTid.getD t []).isEmpty = true →
                         tidArr.getD t none = none := by
                       intro t0
                       induction hrem : cert.tEnts.size - t0 generalizing t0 with
                       | zero =>
                        intro acc m hle hsz hInv hC
                        have hEq : t0 = cert.tEnts.size := by omega
                        subst hEq; unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302TidLoop at hC
                        simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hC
                        rcases hC with ⟨rfl, rfl⟩; exact hInv
                       | succ rem ih =>
                        intro acc m hle hsz hInv hC
                        have hlt : t0 < cert.tEnts.size := by omega
                        unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302TidLoop at hC
                        simp only [hlt, ↓reduceDIte, bind, Option.bind] at hC
                        cases hP : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid oracle cert builtAll stFin maps
                          gamMeta bktGams mFrac (S / 50000) (S / 1000) (bktRangeByTid.getD t0 [])
                          cert.tEnts[t0] m with
                        | none => rw [hP] at hC; cases hC
                        | some pr =>
                         rcases pr with ⟨rO, m1⟩; rw [hP] at hC
                         refine ih (t0 + 1) (by omega) (acc.push rO) m1 (by omega) (by simp [hsz]) ?_ hC
                         intro t ht hEt
                         by_cases hte : t = t0
                         · subst hte
                           unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid at hP
                           simp only [hEt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hP
                           rw [← hsz, array_getD_push_eq acc rO none, hP.1]
                         · rw [array_getD_push_lt acc rO none (by omega)]
                           exact hInv t (by omega) hEt
                      have hN := hLoopNone 0 _ _ (Nat.zero_le _) (by simp) (fun _ h => by cases h) hLoop tid (by rw [← hTL.2.1]; exact htid) hEmpT
                      rw [hN] at hget; cases hget
                     have hStrongAll : ∀ tid < tidArr.size, ∀ tc, tidArr.getD tid none = some tc →
                       StrongTidSpec302 cert builtAll stFin maps gamMeta bktGams M0Q
                        (bktRangeByTid.getD tid []) tc := by
                      intro tid htid tc hget
                      obtain ⟨tc', hget', hsp⟩ := hTL.2.2 tid (by rw [← hTL.2.1]; exact htid) (hTidSomeNE tid htid tc hget)
                      rw [hget] at hget'; cases hget'; simpa only [hMF] using hsp
                     obtain ⟨fSp, oSp, oCM, cSp, cCM, hSC⟩ := concatTidBounds302Loc_strong_spec tidArr hStrongAll
                     set u := concatTidBounds302Loc tidArr
                     let mkOneDP (bi : Nat) : D2BucketDP :=
                      let bb := builtAll.getD bi default
                      let tid := cert.bktTid.getD bi 0
                      if bb.joins.isEmpty then mkDeadBucketDP bb.bkt bb.eTot bb.portGe3
                      else match tidArr.getD tid none with
                       | none => mkDeadBucketDP bb.bkt bb.eTot bb.portGe3
                       | some tc =>
                        shiftBucketDP (u.fOffs.getD tid 0) (u.boOffs.getD tid 0) (u.bcOffs.getD tid 0)
                         (mkCheckedBucketDP302 maps tc.rtb gamMeta bktGams cert.hd.den.toNat (M0Q * M0Q)
                          tc.fRemap tc.bOrdRemap tc.bCutRemap bb)
                     let allBucketDPs : Array D2BucketDP := (List.range cert.activeBkts.size).toArray.map mkOneDP
                     let unifiedCert : D2BundleCert := {
                      nTarget := cert.hd.nTarget, B := cert.hd.B, K := cert.hd.K
                      den := cert.hd.den, eqDen := cert.hd.eqDen
                      gMaxCore := cert.hd.gmc, gMaxTip := cert.hd.gmt, gMinMax := cert.hd.gmm
                      allowC4 := cert.hd.ac4, allowC6 := cert.hd.ac6
                      e1Flag := cert.hd.e1f != 0, flags := cert.hd.flags
                      exclBkts := cert.exclBkts, eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
                      motherTables := cert.mothers.map (·.p), tableEntries := #[⟨0, []⟩]
                      faceBounds := u.fArr, bndOrdBounds := u.boArr, bndCutBounds := u.bcArr
                      bucketDPs := allBucketDPs }
                     have hDPSize : allBucketDPs.size = cert.activeBkts.size := by simp [allBucketDPs]
                     have hDPGet : ∀ bi < cert.activeBkts.size, allBucketDPs.getD bi defaultBucketDP = mkOneDP bi := by
                      intro bi hbi; rw [array_getD_eq_getElem _ (by rw [hDPSize]; exact hbi)]; simp [allBucketDPs]
                     have hDPBkt : ∀ bi < cert.activeBkts.size,
                       (allBucketDPs.getD bi defaultBucketDP).bucket = cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩ := by
                      intro bi hbi; rw [hDPGet bi hbi]
                      have hbEq := (hAB.2.2.2.2.1 bi hbi).2.1
                      dsimp only [mkOneDP]; split_ifs
                      · simpa [mkDeadBucketDP, Array.getD, hbi] using hbEq
                      · cases tidArr.getD (cert.bktTid.getD bi 0) none <;>
                        simpa [mkDeadBucketDP, shiftBucketDP, mkCheckedBucketDP302, Array.getD, hbi] using hbEq
                     have hMapAct : allBucketDPs.map (fun b => b.bucket) = cert.activeBkts := by
                      apply Array.ext (by simp [hDPSize]); intro bi h1 h2
                      have h := hDPBkt bi h2
                      rw [array_getD_eq_getElem _ (by rw [hDPSize]; exact h2), array_getD_eq_getElem _ h2] at h
                      simpa using h
                     have hB0Eq : cert.hd.B - (if (cert.hd.e1f != 0) then 1 else 0) = cert.hd.B - cert.hd.e1f := by
                      cases h0 : cert.hd.e1f with
                      | zero => simp
                      | succ k =>
                       have hk0 : k = 0 := by omega
                       subst hk0; rfl
                     have hAllDPCheck : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray allBucketDPs (checkD2BucketDP unifiedCert) = true := by
                      rw [allArray_iff_loc]; intro bi hbi
                      have hbiA : bi < cert.activeBkts.size := by rw [← hDPSize]; exact hbi
                      rw [← array_getD_eq_getElem _ hbi (d := defaultBucketDP), hDPGet bi hbiA]
                      dsimp only [mkOneDP]
                      set bb := builtAll.getD bi default; set tid := cert.bktTid.getD bi 0
                      cases hemp : bb.joins.isEmpty with
                      | true =>
                       simp only [↓reduceIte]
                       exact checkD2BucketDP_mkDeadBucketDP unifiedCert (by simp [unifiedCert]) bb.bkt bb.eTot bb.portGe3
                      | false =>
                       simp only [Bool.false_eq_true, ↓reduceIte]
                       obtain ⟨htidLt, hbiMem, hne⟩ := hTidNonEmp bi hbiA
                       obtain ⟨tc, htcEq, htcSp⟩ := hTL.2.2 tid htidLt hne
                       rw [htcEq]
                       have hSl := hSC.2.2.2.2.2.2 tid (by rw [hTL.2.1]; exact htidLt) tc htcEq
                       have hChkSmall : checkD2BucketDP tc.d2Cert
                         (mkCheckedBucketDP302 maps tc.rtb gamMeta bktGams cert.hd.den.toNat (M0Q * M0Q)
                          tc.fRemap tc.bOrdRemap tc.bCutRemap bb) = true := by
                        simpa only [hMF] using htcSp.bkt_checked bi hbiMem hemp
                       exact checkD2BucketDP_shift
                        htcSp.d2Cert_den.symm htcSp.d2Cert_gmm.symm
                        htcSp.d2Cert_ac4.symm htcSp.d2Cert_ac6.symm htcSp.d2Cert_e1.symm
                        (by simp [unifiedCert, mkCheckedBucketDP302])
                        (by rw [htcSp.d2Cert_fb]; exact hSl.1)
                        (by rw [htcSp.d2Cert_fb]; exact hSl.2.1)
                        (by rw [htcSp.d2Cert_bo]; exact hSl.2.2.1)
                        (by rw [htcSp.d2Cert_bo]; exact hSl.2.2.2.1)
                        (by rw [htcSp.d2Cert_bc]; exact hSl.2.2.2.2.1)
                        (by rw [htcSp.d2Cert_bc]; exact hSl.2.2.2.2.2.1)
                        hChkSmall
                     have hMNe : cert.mothers ≠ #[] := fun h => by
                      rw [h] at hg7; simp [Array.isEmpty] at hg7
                     have hCheckBundle : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Bundle unifiedCert = true := by
                      rw [← checkD2BundleArr_eq]
                      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BundleArr
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                      refine ⟨⟨⟨⟨hg2.1.2, hg2.2⟩, hSumN⟩, hg5⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
                      · dsimp only [unifiedCert]; rw [hB0Eq]; exact hgEq8
                      · dsimp only [unifiedCert]; rw [hMapAct]; exact hgGam
                      · rw [allArray_iff_loc]; intro i hi
                        have hi0 : i = 0 := by simp [unifiedCert] at hi; omega
                        subst hi0
                        have hMPos : 0 < cert.mothers.size := Array.size_pos_iff.mpr hMNe
                        simp [unifiedCert, DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.materializeD2Table, hMPos,
                          applySparseDelta, DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDeltaAux, hMNe]
                      · have hEqArr : checkD2BucketDPArr unifiedCert = checkD2BucketDP unifiedCert :=
                          funext (checkD2BucketDPArr_eq unifiedCert)
                        dsimp only [unifiedCert]; rw [hEqArr]; exact hAllDPCheck
                     have hMapList : (unifiedCert.bucketDPs.toList.map fun x => x.bucket) = cert.activeBkts.toList := by
                      rw [← Array.toList_map]; exact congrArg Array.toList hMapAct
                     have hFamCov : checkD2FamilyComplement enumB.toList [unifiedCert] cert.exclBkts = true := by
                      unfold checkD2FamilyComplement; rw [List.all_eq_true]; intro b hb
                      simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false,
                       List.contains_eq_mem, decide_eq_true_eq]
                      rcases hCovDisj b hb with hA | hE
                      · exact Or.inl (by rwa [hMapList])
                      · exact Or.inr hE
                     have hBktCov : cert.exclBkts = [] → DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2BucketComplement enumB.toList unifiedCert = true := by
                      intro hNil; unfold DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2BucketComplement; rw [List.all_eq_true]; intro b hb
                      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, hMapList]
                      rcases hCovDisj b hb with hA | hE
                      · exact Or.inl hA
                      · rw [hNil] at hE; cases hE
                     let sb : K302StrongBundle cert := {
                      enumBkts := enumB, enum_eq := hEnum
                      hd_d := hd2, hd_sum := hSumN, hd_zm := hZm
                      hd_uNum := hUNum, hd_uDen := hUDen
                      hd_den_pos := hg2.1.2, hd_eqDen_pos := hg2.2
                      hd_gmc_bounds := ⟨by omega, by omega⟩
                      hd_gmt_bounds := ⟨by omega, by omega⟩
                      hd_gmm_cases := by
                       by_cases h0 : cert.hd.gmm = 0
                       · exact Or.inl h0
                       · exact Or.inr (hg4.resolve_left h0)
                      hd_flags_valid := hg5, hd_e1_le := hE1Le, hd_fc200_guard := hFC200
                      eq8_valid := hgEq8, gam_valid := hgGam, cov_disj := hCovDisj
                      gamMeta := gamMeta, bktGams := bktGams, gamMeta_spec := hGMSpec
                      builtAll := builtAll, stFin := stFin, maps := maps
                      bktRangeByTid := bktRangeByTid, tidArr := tidArr
                      stFin_wf := hAB.2.2.1, builtAll_size := hAB.1
                      buildAll_eq := ⟨bktRangeByTidRev, hAllB⟩
                      bkt_spec := fun bi hbi => by
                       have hs := hAB.2.2.2.2.1 bi hbi
                       obtain ⟨htidLt, hbiMem, hne⟩ := hTidNonEmp bi hbi
                       obtain ⟨tc, htcEq, htcSp⟩ := hTL.2.2 _ htidLt hne
                       obtain ⟨stP, hPWF, hPExt0, hPExt, hPEq⟩ := hs.2.2.2.2
                       refine ⟨hs.1, hs.2.1, hs.2.2.1,
                        ⟨stP, hPWF, hPExt0.secTag_eq, hPExt0.xySplitReq_eq,
                         hPExt0.tieC6Ie_eq, hPExt0.keepO3Gb_eq,
                         hPExt0.hasH3_eq, hPExt0.e1Flag_eq,
                         hPExt0.forbidC200_eq, hPExt0.mFrac_eq, hPExt, hPEq⟩,
                        ⟨tc, htidLt, hbiMem, htcEq, htcSp⟩⟩ }
                     let O302 : D2CertifiedK2Oracle302 unifiedCert := {
                      faceSpec := fSp, bndOrdSpec := oSp, bndOrdConstM := oCM
                      bndCutSpec := cSp, bndCutConstM := cCM
                      faceCert := hSC.2.2.2.1, bndOrdCert := hSC.2.2.2.2.1
                      bndCutEnf := fun i hi => (hSC.2.2.2.2.2.1 i hi).1
                      bndCutCm := fun i hi => (hSC.2.2.2.2.2.1 i hi).2.1
                      bndCutCert := fun i hi => (hSC.2.2.2.2.2.1 i hi).2.2 }
                     let vb : K302VerifiedBundle cert := {
                      enumBkts := enumB, enum_eq := hEnum, unifiedCert := unifiedCert
                      header_nTarget := rfl, header_B := rfl, header_K := rfl, header_den := rfl
                      header_gmc := rfl, header_gmt := rfl, header_gmm := rfl
                      header_ac4 := rfl, header_ac6 := rfl, header_e1 := rfl
                      header_e1_le := hE1Le, header_zm := hZm
                      check_bundle := hCheckBundle, family_complement := hFamCov
                      bucket_complement := hBktCov, oracle := O302
                      gamMeta := gamMeta, bktGams := bktGams, builtAll := builtAll
                      stFin := stFin, maps := maps, tidArr := tidArr
                      fOffs := u.fOffs, boOffs := u.boOffs, bcOffs := u.bcOffs
                      stFin_wf := hAB.2.2.1, builtAll_size := hAB.1
                      bucketDPs_size := hDPSize, bucketDPs_bucket := hDPBkt
                      bucket_spec := fun bi hbi => by
                       have hs := hAB.2.2.2.2.1 bi hbi
                       obtain ⟨htidLt, hbiMem, hne⟩ := hTidNonEmp bi hbi
                       obtain ⟨tc, htcEq, _⟩ := hTL.2.2 _ htidLt hne
                       obtain ⟨stP, hPWF, hPExt0, hPExt, hPEq⟩ := hs.2.2.2.2
                       refine ⟨hs.1, hs.2.1, hs.2.2.1,
                        ⟨stP, hPWF, hPExt0.forbidC200_eq, hPExt0.hasH3_eq,
                         hPExt0.e1Flag_eq, hPExt0.xySplitReq_eq, hPExt, hPEq⟩,
                        fun hJNE => ⟨tc, htcEq, by
                         rw [show unifiedCert.bucketDPs.getD bi defaultBucketDP = mkOneDP bi from hDPGet bi hbi]
                         have hMFr : mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat = M0Q := hMF
                         simp only [mkOneDP, hJNE, Bool.false_eq_true, ↓reduceIte, htcEq, hMFr]⟩⟩ }
                     refine ⟨sb, vb, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hABFull.1,
                      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
                     · intro bi hbi
                       obtain ⟨stP, hPWF, hPExt0, hPExt, hPAft, hPEq⟩ := hABFull.2 bi (Nat.zero_le bi) hbi
                       exact ⟨stP, hPWF, hPExt0.secTag_eq, hPExt0.xySplitReq_eq,
                         hPExt0.tieC6Ie_eq, hPExt0.keepO3Gb_eq,
                         hPExt0.hasH3_eq, hPExt0.e1Flag_eq,
                         hPExt0.forbidC200_eq, hPExt0.mFrac_eq.trans hMF,
                         hPExt, hPAft, hPEq⟩
                     · intro tid htid tc htcEq
                       have hSp := hStrongAll tid htid tc htcEq
                       have hSl := hSC.2.2.2.2.2.2 tid htid tc htcEq
                       exact ⟨hSp, hSl.1, hSl.2.2.1, hSl.2.2.2.2.1,
                         hSl.2.2.2.2.2.2.1, hSl.2.2.2.2.2.2.2⟩
                     · intro bi hbi
                       dsimp only; intro hJNE
                       obtain ⟨htidLt, _, hne⟩ := hTidNonEmp bi hbi
                       obtain ⟨tc, htcEq, _⟩ := hTL.2.2 _ htidLt hne
                       refine ⟨tc, by rw [hTL.2.1]; exact htidLt, htcEq, ?_⟩
                       have hJNE' : (builtAll.getD bi default).joins.isEmpty = false := hJNE
                       have hEqDP : unifiedCert.bucketDPs.getD bi defaultBucketDP = mkOneDP bi := hDPGet bi hbi
                       rw [hEqDP]; dsimp only [mkOneDP]
                       rw [hJNE']; simp only [Bool.false_eq_true, ↓reduceIte, htcEq]
                       rfl

/-- Unpack `checkK302PayloadFullTight` into `checkK302OnlineFromPayload = true` and
`checkK302AuxGuardsTight cert = true`. -/
theorem checkK302PayloadFullTight_sound {oracle : OnlineK2Oracle} {payload : Payload}
    (hRun : checkK302PayloadFullTight oracle payload = true) :
    ∃ (data : Array Int) (cert : K302FullCert),
      payload.decode = some data ∧ decodeK302FullCert data = some cert ∧
      checkK302OnlineFromPayload oracle payload = true ∧
      checkK302AuxGuardsTight cert = true := by
  unfold checkK302PayloadFullTight at hRun
  cases hDec : payload.decode with
  | none => rw [hDec] at hRun; cases hRun
  | some data =>
    rw [hDec] at hRun; dsimp only at hRun
    cases hCert : decodeK302FullCert data with
    | none => rw [hCert] at hRun; cases hRun
    | some cert =>
      rw [hCert] at hRun; simp only [Bool.and_eq_true] at hRun
      refine ⟨data, cert, rfl, hCert, ?_, hRun.2⟩
      unfold checkK302OnlineFromPayload; rw [hDec]; exact hRun.1

/-! #### `constM`-Exact Symbolic K2 Bound Helpers -/

lemma sqDist_pos_of_cross_pos_loc {p q : Point}
    (hcr : 0 < cross p q) : 0 < DiskCovering.Geometry.Radial.RadialCapCore.sqDist p q := by
  have hnn : 0 ≤ DiskCovering.Geometry.Radial.RadialCapCore.sqDist p q := by
    dsimp [DiskCovering.Geometry.Radial.RadialCapCore.sqDist]; positivity
  refine lt_of_le_of_ne hnn fun hzero => ?_
  have heq : p = q := by
    apply Prod.ext <;> dsimp [DiskCovering.Geometry.Radial.RadialCapCore.sqDist] at hzero <;> nlinarith
  have hcr0 : cross p q = 0 := by rw [heq]; dsimp [cross]; ring
  linarith

lemma bndRat_ordinary_add_constM_le {sp : BoundarySpec} {constM : Rat} {boundRaw : Int}
    (h : BndRatBoundSound sp constM boundRaw)
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius) (k : Fin D.B) :
    DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.boundaryEdgeWeight sp D k (D.boundary.next k) +
      (constM : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ordinary_boundary_domain D hU h.hQ h.hlmax k).1
  have hcr := (lemma_B4_ccw_order D hU).2.1 k
  have heq := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.physicalBoundaryWeight_eq_boundaryObj h.hQ
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k)
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU (D.boundary.next k))
    hcr.le (sqDist_pos_of_cross_pos_loc hcr)
  unfold DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.boundaryEdgeWeight; rw [heq]; exact h.hsound hdom

lemma bndRat_dcut_add_constM_le {sp : BoundarySpec} {constM : Rat} {boundRaw : Int}
    (h : BndRatBoundSound sp constM boundRaw)
    (hEnf : sp.enforceLo = false) (hCm : 2 ≤ sp.cutMult)
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D kEar) :
    DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.boundaryEdgeWeight sp D
      (ownerPrev D kEar) (ownerStep D 2 (ownerPrev D kEar)) + (constM : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hadj : VoronoiAdjacent D.center (D.boundary.owner (ownerPrev D kEar))
      (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := by
    rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar]
    exact (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ear_face_structure D hEar).2.2
  have hdist : DiskCovering.Geometry.Radial.RadialCapCore.sqDist
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerPrev D kEar)))
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
      (mul_le_mul_of_nonneg_right h.hlmax (sq_nonneg _))
  have hdom := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.cut_chord_boundary_domain D hU h.hQ hEnf
    (r := 2) (by omega) (by omega) (by omega) (ownerPrev D kEar) hdist).1
  have hcr := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.chain_polar_span_eq D hU (ownerPrev D kEar)
    (r := 2) (by omega) (by omega)).1
  have heq := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.physicalBoundaryWeight_eq_boundaryObj h.hQ
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU _)
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU _)
    hcr.le (sqDist_pos_of_cross_pos_loc hcr)
  unfold DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.boundaryEdgeWeight; rw [heq]; exact h.hsound hdom

lemma symFace_dual_le_of_match
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D)
    {cert : K302FullCert} {sb : K302StrongBundle cert} {vb : K302VerifiedBundle cert}
    (hSV : StrongVerifiedSpec sb vb)
    {tid : Nat} (htid : tid < sb.tidArr.size) {tc : TidChecked302} (htc : sb.tidArr.getD tid none = some tc)
    (hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0)
    (W : GlobalDualWeights D) (f : D.Face) {v0 v1 v2 : Fin D.m}
    (hval : f.val = {v0, v1, v2}) (hdir : (v0, v1) ∈ directedEdges (positiveTriangle f))
    (fi : Nat) (sf : D2SymFace)
    (hMatch : FaceIdxMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam fi sf)
    (hUsed : tc.usedF.find? fi = some ())
    (hp0 : W.p v0 = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).pInt sf.c0.vert : ℝ) / (cert.hd.den : ℝ))
    (hp1 : W.p v1 = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).pInt sf.c1.vert : ℝ) / (cert.hd.den : ℝ))
    (hp2 : W.p v2 = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).pInt sf.c2.vert : ℝ) / (cert.hd.den : ℝ))
    (hl0 : W.lx (v1, v2) = cornerBaseLx cert.hd.den (dualTableOf302 sb.maps tc.rtb sb.stFin hIlam) sf.c0)
    (hl1 : W.lx (v2, v0) = cornerBaseLx cert.hd.den (dualTableOf302 sb.maps tc.rtb sb.stFin hIlam) sf.c1)
    (hl2 : W.lx (v0, v1) = cornerBaseLx cert.hd.den (dualTableOf302 sb.maps tc.rtb sb.stFin hIlam) sf.c2)
    (hm0 : W.le (v1, v2) = cornerBaseLe cert.hd.den (dualTableOf302 sb.maps tc.rtb sb.stFin hIlam) sf.c0)
    (hm1 : W.le (v2, v0) = cornerBaseLe cert.hd.den (dualTableOf302 sb.maps tc.rtb sb.stFin hIlam) sf.c1)
    (hm2 : W.le (v0, v1) = cornerBaseLe cert.hd.den (dualTableOf302 sb.maps tc.rtb sb.stFin hIlam) sf.c2) :
    let T := dualTableOf302 sb.maps tc.rtb sb.stFin hIlam
    let idx := vb.fOffs.getD tid 0 + (tc.fRemap.find? fi).getD 0
    dualFaceWeight W f - cornerIlam cert.hd.den T sf.c0 * DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.faceVertexAngle f v0
      - cornerIlam cert.hd.den T sf.c1 * DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.faceVertexAngle f v1
      - cornerIlam cert.hd.den T sf.c2 * DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.faceVertexAngle f v2
      + (sf.c0.gamLx : ℝ) * normSq D v1 v2
      + (sf.c1.gamLx : ℝ) * normSq D v2 v0
      + (sf.c2.gamLx : ℝ) * normSq D v0 v1 ≤
      (vb.unifiedCert.faceBounds.getD idx 0 : ℝ) / (S : ℝ) := by
  intro T idx
  obtain ⟨h01, h12, h02, _⟩ := directedEdges_of_ccw_triple D f hval hdir
  have hTS := hSV.tid_strong tid htid tc htc
  obtain ⟨iLoc, hiLt, hrm, hEv⟩ := hTS.2.2.2.2.1 fi hUsed
  have hidxEq : idx = vb.fOffs.getD tid 0 + iLoc := by dsimp only [idx]; rw [hrm]; rfl
  have hidxLt : idx < vb.unifiedCert.faceBounds.size := by rw [hidxEq]; have := hTS.2.1; omega
  have hcert := vb.oracle.faceCert idx hidxLt
  rw [hidxEq, hEv] at hcert
  have hle := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.K2FaceCert.physicalTriangleWeight_le_of_permEquiv D hT.1 hcert hMatch.2 f h01 h12 h02
    (by rw [hval]; simp) (by rw [hval]; simp) (by rw [hval]; simp)
  have hsub := physicalTriangleWeight_sub_dualFaceWeight D hT.1 W f (sf.toFaceSpec cert.hd.den T) hval hdir
  have hEvC : ∀ (c : D2SymCorner),
      ((c.evalCoeffs cert.hd.den T).1 : ℝ) = (T.pInt c.vert : ℝ) / (cert.hd.den : ℝ) - cornerIlam cert.hd.den T c ∧
      ((c.evalCoeffs cert.hd.den T).2.1 : ℝ) = cornerBaseLx cert.hd.den T c + (c.gamLx : ℝ) ∧
      ((c.evalCoeffs cert.hd.den T).2.2 : ℝ) = cornerBaseLe cert.hd.den T c := by
    intro c; unfold D2SymCorner.evalCoeffs cornerIlam cornerBaseLx cornerBaseLe
    cases c.ek <;> cases c.ie <;> (refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring)
  have hc0 := hEvC sf.c0; have hc1 := hEvC sf.c1; have hc2 := hEvC sf.c2
  rw [show (sf.toFaceSpec cert.hd.den T).p0 = (sf.c0.evalCoeffs cert.hd.den T).1 from rfl,
      show (sf.toFaceSpec cert.hd.den T).p1 = (sf.c1.evalCoeffs cert.hd.den T).1 from rfl,
      show (sf.toFaceSpec cert.hd.den T).p2 = (sf.c2.evalCoeffs cert.hd.den T).1 from rfl,
      show (sf.toFaceSpec cert.hd.den T).l0 = (sf.c0.evalCoeffs cert.hd.den T).2.1 from rfl,
      show (sf.toFaceSpec cert.hd.den T).l1 = (sf.c1.evalCoeffs cert.hd.den T).2.1 from rfl,
      show (sf.toFaceSpec cert.hd.den T).l2 = (sf.c2.evalCoeffs cert.hd.den T).2.1 from rfl,
      show (sf.toFaceSpec cert.hd.den T).m0 = (sf.c0.evalCoeffs cert.hd.den T).2.2 from rfl,
      show (sf.toFaceSpec cert.hd.den T).m1 = (sf.c1.evalCoeffs cert.hd.den T).2.2 from rfl,
      show (sf.toFaceSpec cert.hd.den T).m2 = (sf.c2.evalCoeffs cert.hd.den T).2.2 from rfl,
      hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2, hc2.1, hc2.2.1, hc2.2.2,
      hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2] at hsub
  rw [hidxEq]; linarith

lemma symBndOrd_dual_le_of_match
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D)
    {cert : K302FullCert} {sb : K302StrongBundle cert} {vb : K302VerifiedBundle cert}
    (hSV : StrongVerifiedSpec sb vb)
    {tid : Nat} (htid : tid < sb.tidArr.size) {tc : TidChecked302} (htc : sb.tidArr.getD tid none = some tc)
    (hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0)
    (W : GlobalDualWeights D) (k : Fin D.B) (hwL : W.wL k = 0) (hwR : W.wR k = 0)
    (bId : Nat) (sbnd : D2SymBnd) (hNotCut : sbnd.isCut = false)
    (hMatch : BndIdxMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam bId sbnd)
    (hUsed : tc.usedB.find? bId = some ())
    (hL : W.L = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).LInt : ℝ) / (cert.hd.den : ℝ))
    (hpi : W.p (D.boundary.owner k) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).pInt (.outer sbnd.ou) : ℝ) / (cert.hd.den : ℝ))
    (hpj : W.p (D.boundary.owner (D.boundary.next k)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).pInt (.outer sbnd.ov) : ℝ) / (cert.hd.den : ℝ))
    (hlx : W.lx (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).lxInt sbnd.ek : ℝ) / (cert.hd.den : ℝ))
    (hle : W.le (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).leInt sbnd.ek : ℝ) / (cert.hd.den : ℝ))
    (hp1i : W.phi1 (D.boundary.owner k) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f1Int sbnd.ou : ℝ) / (cert.hd.den : ℝ))
    (hp1j : W.phi1 (D.boundary.owner (D.boundary.next k)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f1Int sbnd.ov : ℝ) / (cert.hd.den : ℝ))
    (hp2i : W.phi2 (D.boundary.owner k) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f2Int sbnd.ou : ℝ) / (cert.hd.den : ℝ))
    (hp2j : W.phi2 (D.boundary.owner (D.boundary.next k)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f2Int sbnd.ov : ℝ) / (cert.hd.den : ℝ)) :
    let idx := vb.boOffs.getD tid 0 + (tc.bOrdRemap.find? bId).getD 0
    dualBoundaryWeight W k + (sbnd.lShift : ℝ) * scaledPolarGap D k +
      (sbnd.f1iShift : ℝ) * (scaledNormRadius D (D.boundary.owner k) - M0) -
      (sbnd.f1jShift : ℝ) * (scaledNormRadius D (D.boundary.owner (D.boundary.next k)) - M0) ≤
      (vb.unifiedCert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ) := by
  intro idx
  let T := dualTableOf302 sb.maps tc.rtb sb.stFin hIlam
  have hTS := hSV.tid_strong tid htid tc htc
  have hB1 := hTS.2.2.2.2.2 bId hUsed
  have hIsF : (sb.stFin.bList.getD bId default).isCut = false := hMatch.2.1.trans hNotCut
  simp only [hIsF, Bool.false_eq_true, ↓reduceIte] at hB1
  obtain ⟨iLoc, hiLt, hrm, hEv1, hEv2⟩ := hB1
  have hidxEq : idx = vb.boOffs.getD tid 0 + iLoc := by dsimp only [idx]; rw [hrm]; rfl
  have hidxLt : idx < vb.unifiedCert.bndOrdBounds.size := by rw [hidxEq]; have := hTS.2.2.1; omega
  have hcert := vb.oracle.bndOrdCert idx hidxLt
  rw [hidxEq, hEv1, hEv2] at hcert
  have hleB := bndRat_ordinary_add_constM_le hcert D hT.1 k
  have hW := hMatch.2.2.1
  have hCM : evalBndSpecAndConstM302 sb.maps tc.rtb sb.gamMeta cert.hd.uNum cert.hd.uDen cert.hd.den.toNat M0Q (sb.stFin.bList.getD bId default) =
      evalBndSpecAndConstM302 sb.maps tc.rtb sb.gamMeta 218039432 1000000000 cert.hd.den.toNat M0Q (sb.stFin.bList.getD bId default) := by
    rw [sb.hd_uNum, sb.hd_uDen]
  rw [hCM] at hleB
  rw [← boundaryEdgeWeight_eq_of_weightsEq D hW k (D.boundary.next k)] at hleB
  have hsub := boundaryEdgeWeight_sub_dualBoundaryWeight D W k (sbnd.toBndSpec cert.hd.den T) hwL hwR rfl rfl
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpi.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpj.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hlx.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hle.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2i.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2j.symm)
  have hCMVal : ((evalBndSpecAndConstM302 sb.maps tc.rtb sb.gamMeta 218039432 1000000000 cert.hd.den.toNat M0Q
      (sb.stFin.bList.getD bId default)).2 : ℝ) = ((sbnd.f1jShift : ℝ) - (sbnd.f1iShift : ℝ)) * M0 := by
    rw [hMatch.2.2.2]; push_cast; rw [M0Q_cast]
  have hLsp : ((sbnd.toBndSpec cert.hd.den T).L : ℝ) - W.L = (sbnd.lShift : ℝ) := by
    dsimp only [D2SymBnd.toBndSpec]; push_cast; rw [hL]; ring
  have hp1isp : ((sbnd.toBndSpec cert.hd.den T).p1i : ℝ) - W.phi1 (D.boundary.owner k) = (sbnd.f1iShift : ℝ) := by
    dsimp only [D2SymBnd.toBndSpec]; push_cast; rw [hp1i]; ring
  have hp1jsp : ((sbnd.toBndSpec cert.hd.den T).p1j : ℝ) - W.phi1 (D.boundary.owner (D.boundary.next k)) = (sbnd.f1jShift : ℝ) := by
    dsimp only [D2SymBnd.toBndSpec]; push_cast; rw [hp1j]; ring
  rw [hLsp, hp1isp, hp1jsp] at hsub
  rw [hCMVal] at hleB
  rw [hidxEq]; linarith

lemma symBndCut_dual_le_of_match
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D)
    {P : Data D.center D.interiorSites} (cd : DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.SingleEarCutData D P)
    {cert : K302FullCert} {sb : K302StrongBundle cert} {vb : K302VerifiedBundle cert}
    (hSV : StrongVerifiedSpec sb vb)
    {tid : Nat} (htid : tid < sb.tidArr.size) {tc : TidChecked302} (htc : sb.tidArr.getD tid none = some tc)
    (hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0)
    (W : GlobalDualWeights D)
    (bId : Nat) (sbnd : D2SymBnd) (hIsCut : sbnd.isCut = true)
    (hl0 : sbnd.lShift = 0) (hf1i0 : sbnd.f1iShift = 0) (hf1j0 : sbnd.f1jShift = 0)
    (hMatch : BndIdxMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam bId sbnd)
    (hUsed : tc.usedB.find? bId = some ())
    (hL : W.L = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).LInt : ℝ) / (cert.hd.den : ℝ))
    (hpi : W.p (D.boundary.owner cd.kPrev) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).pInt (.outer sbnd.ou) : ℝ) / (cert.hd.den : ℝ))
    (hpj : W.p (D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).pInt (.outer sbnd.ov) : ℝ) / (cert.hd.den : ℝ))
    (hlx : W.lx (D.boundary.owner cd.kPrev, D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).lxInt sbnd.ek : ℝ) / (cert.hd.den : ℝ))
    (hle : W.le (D.boundary.owner cd.kPrev, D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).leInt sbnd.ek : ℝ) / (cert.hd.den : ℝ))
    (hp1i : W.phi1 (D.boundary.owner cd.kPrev) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f1Int sbnd.ou : ℝ) / (cert.hd.den : ℝ))
    (hp1j : W.phi1 (D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f1Int sbnd.ov : ℝ) / (cert.hd.den : ℝ))
    (hp2i : W.phi2 (D.boundary.owner cd.kPrev) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f2Int sbnd.ou : ℝ) / (cert.hd.den : ℝ))
    (hp2j : W.phi2 (D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).f2Int sbnd.ov : ℝ) / (cert.hd.den : ℝ)) :
    let idx := vb.bcOffs.getD tid 0 + (tc.bCutRemap.find? bId).getD 0
    DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.dualCutBoundaryWeight W cd.kPrev 0 0 ≤
      (vb.unifiedCert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ) := by
  intro idx
  let T := dualTableOf302 sb.maps tc.rtb sb.stFin hIlam
  have hTS := hSV.tid_strong tid htid tc htc
  have hB1 := hTS.2.2.2.2.2 bId hUsed
  have hIsT : (sb.stFin.bList.getD bId default).isCut = true := hMatch.2.1.trans hIsCut
  simp only [hIsT, ↓reduceIte] at hB1
  obtain ⟨iLoc, hiLt, hrm, hEv1, hEv2⟩ := hB1
  have hidxEq : idx = vb.bcOffs.getD tid 0 + iLoc := by dsimp only [idx]; rw [hrm]; rfl
  have hidxLt : idx < vb.unifiedCert.bndCutBounds.size := by rw [hidxEq]; have := hTS.2.2.2.1; omega
  have hcert := vb.oracle.bndCutCert idx hidxLt
  have hEnf := vb.oracle.bndCutEnf idx hidxLt
  have hCm := vb.oracle.bndCutCm idx hidxLt
  rw [hidxEq, hEv1, hEv2] at hcert
  rw [hidxEq, hEv1] at hEnf hCm
  have hCM : evalBndSpecAndConstM302 sb.maps tc.rtb sb.gamMeta cert.hd.uNum cert.hd.uDen cert.hd.den.toNat M0Q (sb.stFin.bList.getD bId default) =
      evalBndSpecAndConstM302 sb.maps tc.rtb sb.gamMeta 218039432 1000000000 cert.hd.den.toNat M0Q (sb.stFin.bList.getD bId default) := by
    rw [sb.hd_uNum, sb.hd_uDen]
  rw [hCM] at hcert hEnf hCm
  have hleC := bndRat_dcut_add_constM_le hcert hEnf hCm D hT.1 cd.isSingle.1
  rw [← cd.kPrev_eq, ← boundaryEdgeWeight_eq_of_weightsEq D hMatch.2.2.1 cd.kPrev (ownerStep D 2 cd.kPrev)] at hleC
  have heq := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.dualCutBoundaryWeight_eq_boundaryEdgeWeight W cd.kPrev 0 0 (sbnd.toBndSpec cert.hd.den T)
    (by dsimp only [D2SymBnd.toBndSpec]; rw [hl0, add_zero]; push_cast; exact hL.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpi.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpj.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hlx.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hle.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; rw [hf1i0, add_zero]; push_cast; exact hp1i.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; rw [hf1j0, add_zero]; push_cast; exact hp1j.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2i.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2j.symm)
    (by simp [D2SymBnd.toBndSpec]) (by simp [D2SymBnd.toBndSpec])
  have hCMZ : ((evalBndSpecAndConstM302 sb.maps tc.rtb sb.gamMeta 218039432 1000000000 cert.hd.den.toNat M0Q
      (sb.stFin.bList.getD bId default)).2 : ℝ) = 0 := by
    rw [hMatch.2.2.2, hf1i0, hf1j0]; simp
  rw [hCMZ, add_zero] at hleC
  rw [heq, hidxEq]; exact hleC

/-! #### Exact `M0`-Shifted Eq. (7)-(8) Midpoint-Cut Nonnegativity (`checkD2Eq8BandCoversTight`) -/

lemma foldl_rat_add_loc {α : Type _} (f : α → ℚ) (xs : List α) (a : ℚ) :
    xs.foldl (fun acc x => acc + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x r ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

lemma foldl_rat2_add_loc {α : Type _} (f1 f2 : α → ℚ) (xs : List α) (a1 a2 : ℚ) :
    xs.foldl (fun acc x => (acc.1 + f1 x, acc.2 + f2 x)) (a1, a2) =
      (a1 + (xs.map f1).sum, a2 + (xs.map f2).sum) := by
  induction xs generalizing a1 a2 with
  | nil => simp
  | cons x r ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; exact Prod.ext (by ring) (by ring)

lemma foldl_rat3_add_loc {α : Type _} (f1 f2 f3 : α → ℚ) (xs : List α) (a1 a2 a3 : ℚ) :
    xs.foldl (fun acc x => (acc.1 + f1 x, acc.2.1 + f2 x, acc.2.2 + f3 x)) (a1, a2, a3) =
      (a1 + (xs.map f1).sum, a2 + (xs.map f2).sum, a3 + (xs.map f3).sum) := by
  induction xs generalizing a1 a2 a3 with
  | nil => simp
  | cons x r ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

lemma gam_foldl_eqs_loc (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) :
    let xs := activeGamEntries cert bi
    (∀ isY, gamSddShiftsQ cert bi isY =
      ((xs.map fun g => (-1 / (if isY then (g.wc100 : ℚ) / 100 else (g.wb100 : ℚ) / 100)) * gamFracQ cert g).sum,
       (xs.map fun g => (2 / (if isY then (g.wc100 : ℚ) / 100 else (g.wb100 : ℚ) / 100)) * gamFracQ cert g).sum,
       (xs.map fun g => (2 / (if isY then (g.wc100 : ℚ) / 100 else (g.wb100 : ℚ) / 100)) * gamFracQ cert g).sum)) ∧
    (∀ isY gP a_i, gamSoPortShiftsQ cert bi isY gP a_i =
      ((xs.map fun g =>
          let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then (4 / w) * gamFracQ cert g else 0).sum,
       (xs.map fun g =>
          let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if uH < gP && a_i == uH then (4 / w) * gamFracQ cert g else 0).sum)) ∧
    (∀ isY, gamSoZeroPortShiftQ cert bi isY =
      (xs.map fun g => (4 / (if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100)) * gamFracQ cert g).sum) ∧
    (∀ sj, gamSectorLShiftQ cert bi sj =
      (xs.map fun g => if (if sj then g.side == 1 else g.side == 0) then (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else 0).sum) ∧
    (∀ isY a_i, gamPortArcLShiftQ cert bi isY a_i =
      (xs.map fun g =>
        let inArc : Bool := if !isY then (if g.side == 0 then decide (g.uX ≤ a_i) else decide (a_i < g.uX))
          else (if g.side == 0 then decide (a_i < g.uY) else decide (g.uY ≤ a_i))
        if inArc then (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else 0).sum) ∧
    (gamFirstSectorRadShiftQ cert bi =
      (xs.map fun g => (-4 * M0Q * (gamEq8CoeffsQ cert g).2.2) * gamFracQ cert g).sum) ∧
    (∀ isY gP a_i, gamPortRadShiftsQ cert bi b isY gP a_i =
      ((xs.map fun g =>
          let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
          let uH := if isY then g.uY else g.uX
          (if uH < gP && a_i == uH then -t else 0) +
          (if b.gX == 0 && b.L0 == 0 && isY && a_i == 0 then -t else 0) +
          (if b.gY == 0 && b.L1 == 0 && !isY && a_i == 0 then -t else 0)).sum,
       (xs.map fun g =>
          let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
          let uH := if isY then g.uY else g.uX
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then t else 0).sum)) := by
  refine ⟨fun isY => by unfold gamSddShiftsQ; simpa using foldl_rat3_add_loc _ _ _ _ 0 0 0,
    fun isY gP a_i => ?_,
    fun isY => by unfold gamSoZeroPortShiftQ; simpa using foldl_rat_add_loc _ _ 0,
    fun sj => by
      unfold gamSectorLShiftQ
      have h : ∀ (acc : ℚ) (g : D2GamEntry), (if (if sj then g.side == 1 else g.side == 0) then acc + (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else acc) =
          acc + (if (if sj then g.side == 1 else g.side == 0) then (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else 0) :=
        fun _ _ => by split_ifs <;> ring
      simpa only [h, zero_add] using foldl_rat_add_loc _ _ 0,
    fun isY a_i => by
      unfold gamPortArcLShiftQ
      have h : ∀ (acc : ℚ) (g : D2GamEntry),
          (if (if !isY then (if g.side == 0 then decide (g.uX ≤ a_i) else decide (a_i < g.uX)) else (if g.side == 0 then decide (a_i < g.uY) else decide (g.uY ≤ a_i))) = true then
            acc + (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else acc) =
          acc + (if (if !isY then (if g.side == 0 then decide (g.uX ≤ a_i) else decide (a_i < g.uX)) else (if g.side == 0 then decide (a_i < g.uY) else decide (g.uY ≤ a_i))) = true then
            (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else 0) :=
        fun _ _ => by split_ifs <;> ring
      simpa only [h, zero_add] using foldl_rat_add_loc _ _ 0,
    by unfold gamFirstSectorRadShiftQ; simpa using foldl_rat_add_loc _ _ 0,
    fun isY gP a_i => ?_⟩
  · unfold gamSoPortShiftsQ
    have hstep : ∀ (acc : ℚ × ℚ) (g : D2GamEntry),
        (let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
         let d := (4 / w) * gamFracQ cert g
         if uH < gP && a_i == uH then (acc.1, acc.2 + d)
         else if uH == gP && a_i + 1 == gP then (acc.1 + d, acc.2) else acc) =
        (acc.1 + (let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then (4 / w) * gamFracQ cert g else 0),
         acc.2 + (let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if uH < gP && a_i == uH then (4 / w) * gamFracQ cert g else 0)) := fun acc g => by
      dsimp only
      by_cases h1 : ((if isY then g.uY else g.uX) < gP && (a_i == if isY then g.uY else g.uX)) = true
      · simp [h1]
      · by_cases h2 : ((if isY then g.uY else g.uX) == gP && (a_i + 1 == gP)) = true <;> simp [h1, h2]
    simpa only [hstep, zero_add] using foldl_rat2_add_loc _ _ _ 0 0
  · unfold gamPortRadShiftsQ
    have hstep : ∀ (acc : ℚ × ℚ) (g : D2GamEntry),
        (let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
         let uH := if isY then g.uY else g.uX
         let acc1 := if uH < gP && a_i == uH then (acc.1 - t, acc.2)
           else if uH == gP && a_i + 1 == gP then (acc.1, acc.2 + t) else acc
         let acc2 := if b.gX == 0 && b.L0 == 0 && isY && a_i == 0 then (acc1.1 - t, acc1.2) else acc1
         if b.gY == 0 && b.L1 == 0 && !isY && a_i == 0 then (acc2.1 - t, acc2.2) else acc2) =
        (acc.1 + (let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
          let uH := if isY then g.uY else g.uX
          (if uH < gP && a_i == uH then -t else 0) +
          (if b.gX == 0 && b.L0 == 0 && isY && a_i == 0 then -t else 0) +
          (if b.gY == 0 && b.L1 == 0 && !isY && a_i == 0 then -t else 0)),
         acc.2 + (let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
          let uH := if isY then g.uY else g.uX
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then t else 0)) := fun acc g => by
      dsimp only
      by_cases h1 : ((if isY then g.uY else g.uX) < gP && (a_i == if isY then g.uY else g.uX)) = true <;>
      by_cases h2 : ((if isY then g.uY else g.uX) == gP && (a_i + 1 == gP)) = true <;>
      by_cases h3 : (b.gX == 0 && b.L0 == 0 && isY && a_i == 0) = true <;>
      by_cases h4 : (b.gY == 0 && b.L1 == 0 && !isY && a_i == 0) = true <;>
      simp only [h1, h2, h3, h4, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;>
      exact Prod.ext (by ring) (by ring)
    simpa only [hstep, zero_add] using foldl_rat2_add_loc _ _ _ 0 0

lemma port_so_sum_single_loc (gP u : Nat) (hu : u ≤ gP) (c : ℝ) (f : Nat → ℝ) :
    (∑ a ∈ Finset.range gP, ((if !(u < gP && a == u) && (u == gP && a + 1 == gP) then c else 0) * f (a + 1) +
      (if u < gP && a == u then c else 0) * f a)) + (if gP = 0 then c * f 0 else 0) = c * f u := by
  by_cases hg0 : gP = 0
  · have hu0 : u = 0 := by omega
    simp [hg0, hu0]
  · simp only [hg0, ↓reduceIte, add_zero]
    by_cases hlt : u < gP
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlt),
          Finset.sum_eq_zero (fun a ha => by
            have hne : a ≠ u := (Finset.mem_erase.mp ha).1; simp [hlt, hne, Nat.ne_of_lt hlt])]
      simp [hlt]
    · have heq : u = gP := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show gP - 1 < gP by omega)),
          Finset.sum_eq_zero (fun a ha => by
            have hne : a ≠ gP - 1 := (Finset.mem_erase.mp ha).1
            have haLt : a < gP := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
            simp [heq, show a + 1 ≠ gP by omega])]
      simp [heq, show gP - 1 + 1 = gP by omega]

lemma port_rad_sum_single_loc (gP L gOther u : Nat) (hu : u ≤ gP)
    (hPos : gP = 0 → L = 0 → 0 < gOther) (c : ℝ) (f fO : Nat → ℝ)
    (hEnd : gP = 0 → L = 0 → fO 0 = f 0) :
    (∑ a ∈ Finset.range gP, ((if u < gP && a == u then -c else 0) * f a -
      (if !(u < gP && a == u) && (u == gP && a + 1 == gP) then c else 0) * f (a + 1))) +
    (∑ a ∈ Finset.range gOther, (if gP == 0 && L == 0 && a == 0 then -c else 0) * fO a) +
    (∑ a ∈ Finset.range L, if a = 0 ∧ gP = 0 then -c * f 0 else 0) = -c * f u := by
  by_cases hg0 : gP = 0
  · have hu0 : u = 0 := by omega
    simp only [hg0, hu0, Finset.range_zero, Finset.sum_empty, zero_add]
    by_cases hL0 : L = 0
    · simp only [hL0, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (hPos hg0 hL0)),
          Finset.sum_eq_zero (fun a ha => by simp [(Finset.mem_erase.mp ha).1])]
      simp [hEnd hg0 hL0]
    · have hO : (∑ a ∈ Finset.range gOther, (if (0 == 0) && (L == 0) && (a == 0) then -c else 0) * fO a) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [beq_false_of_ne hL0]
      rw [hO, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.pos_of_ne_zero hL0)),
          Finset.sum_eq_zero (fun a ha => by simp [(Finset.mem_erase.mp ha).1])]
      simp
  · have h2 : (∑ a ∈ Finset.range gOther, (if gP == 0 && L == 0 && a == 0 then -c else 0) * fO a) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [beq_false_of_ne hg0]
    have h3 : (∑ a ∈ Finset.range L, if a = 0 ∧ gP = 0 then -c * f 0 else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [hg0]
    rw [h2, h3, add_zero, add_zero]
    by_cases hlt : u < gP
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlt),
          Finset.sum_eq_zero (fun a ha => by
            have hne : a ≠ u := (Finset.mem_erase.mp ha).1; simp [hlt, hne, Nat.ne_of_lt hlt])]
      simp [hlt]
    · have heq : u = gP := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show gP - 1 < gP by omega)),
          Finset.sum_eq_zero (fun a ha => by
            have hne : a ≠ gP - 1 := (Finset.mem_erase.mp ha).1
            have haLt : a < gP := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
            simp [heq, show a + 1 ≠ gP by omega])]
      simp [heq, show gP - 1 + 1 = gP by omega]

lemma list_sum_map_mul_right_loc {α : Type _} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map f).sum * c = (xs.map fun x => f x * c).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [List.map_cons, List.sum_cons, add_mul, ih]

lemma list_sum_map_add_loc {α : Type _} (xs : List α) (f g : α → ℝ) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun x => f x + g x).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [List.map_cons, List.sum_cons]; linarith

lemma list_sum_map_sub_loc {α : Type _} (xs : List α) (f g : α → ℝ) :
    (xs.map f).sum - (xs.map g).sum = (xs.map fun x => f x - g x).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [List.map_cons, List.sum_cons]; linarith

lemma finset_sum_list_map_loc {α β : Type _} (s : Finset β) (xs : List α) (f : β → α → ℝ) :
    (∑ b ∈ s, (xs.map (f b)).sum) = (xs.map fun x => ∑ b ∈ s, f b x).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma rat_list_map_sum_cast_loc {α : Type _} (xs : List α) (f : α → ℚ) :
    (((xs.map f).sum : ℚ) : ℝ) = (xs.map fun x => ((f x : ℚ) : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]

/-- Exact `M0`-shifted `gam` Eq. (7)-(8) midpoint-cut nonnegativity using
`checkD2Eq8BandCoversTight_sound` and `TwoDeep.ForwardRealization.d2_bridge_midpoint_eq78_nonneg`.
Handles `row.dLoRaw = 0` cleanly and matches `mkCheckedBucketDP302.baseB0Raw` (NO `+ 8 M0^2 ck` term!). -/
theorem d2_total_gam_slack_nonneg_M0
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (bridge : TwoDeepBridge D) (bndNode : Nat → Fin D.B)
    {cert : K302FullCert} {sb : K302StrongBundle cert} {vb : K302VerifiedBundle cert}
    (hSV : StrongVerifiedSpec sb vb)
    (hAux : checkK302AuxGuardsTight cert = true)
    (bi : Nat) (hbi : bi < cert.activeBkts.size)
    (hB : cert.hd.B = D.B) (he1 : cert.hd.e1f = 0)
    (hBTot : let b := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩; b.gX + b.L0 + b.gY + b.L1 = D.B)
    (hBndAdd : ∀ u t : Nat, ownerStep D t (bndNode u) = bndNode (u + t))
    (hBndPer : ∀ u : Nat, bndNode (u + D.B) = bndNode u) :
    let gc := vb.unifiedCert
    let b := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let sddG : ℝ :=
      ((gamSddShiftsQ gc bi false).1 : ℝ) * normSq D bridge.d0 bridge.d1 +
      ((gamSddShiftsQ gc bi false).2.1 : ℝ) * normSq D bridge.d1 bridge.pX +
      ((gamSddShiftsQ gc bi false).2.2 : ℝ) * normSq D bridge.pX bridge.d0 +
      ((gamSddShiftsQ gc bi true).1 : ℝ) * normSq D bridge.d1 bridge.d0 +
      ((gamSddShiftsQ gc bi true).2.1 : ℝ) * normSq D bridge.d0 bridge.pY +
      ((gamSddShiftsQ gc bi true).2.2 : ℝ) * normSq D bridge.pY bridge.d1
    let fanG (s : Fin D.m) (cum0 gP : Nat) (isY : Bool) : ℝ :=
      ∑ a ∈ Finset.range gP,
        (((gamSoPortShiftsQ gc bi isY gP a).1 : ℝ) * normSq D (D.boundary.owner (bndNode (cum0 + a + 1))) s +
         ((gamSoPortShiftsQ gc bi isY gP a).2 : ℝ) * normSq D s (D.boundary.owner (bndNode (cum0 + a))) +
         ((gamPortArcLShiftQ gc bi isY a : ℝ) * scaledPolarGap D (bndNode (cum0 + a))) +
         ((gamPortRadShiftsQ gc bi b isY gP a).1 : ℝ) * (scaledNormRadius D (D.boundary.owner (bndNode (cum0 + a))) - M0) -
         ((gamPortRadShiftsQ gc bi b isY gP a).2 : ℝ) * (scaledNormRadius D (D.boundary.owner (bndNode (cum0 + a + 1))) - M0))
    let arcG (sj : Bool) (u : Nat) : ℝ :=
      let secBase := if sj then b.gX + b.L0 + b.gY else b.gX
      let gPort := if sj then b.gY else b.gX
      (gamSectorLShiftQ gc bi sj : ℝ) * scaledPolarGap D (bndNode (secBase + u)) +
      (if u = 0 ∧ gPort = 0 then (gamFirstSectorRadShiftQ gc bi : ℝ) * (scaledNormRadius D (D.boundary.owner (bndNode secBase)) - M0) else 0)
    let b0Q : ℚ := (activeGamEntries gc bi).foldl
      (fun a g => a + (-4) * M0Q ^ 2 * (gamEq8CoeffsQ gc g).2.1 * gamFracQ gc g) 0
    0 ≤ sddG + fanG bridge.pX 0 b.gX false + fanG bridge.pY (b.gX + b.L0) b.gY true +
      (if b.gX = 0 then (gamSoZeroPortShiftQ gc bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (bndNode 0)) else 0) +
      (if b.gY = 0 then (gamSoZeroPortShiftQ gc bi true : ℝ) * normSq D (D.boundary.owner (bndNode (b.gX + b.L0))) bridge.pY else 0) +
      (∑ u ∈ Finset.range b.L0, arcG false u) + (∑ u ∈ Finset.range b.L1, arcG true u) + (b0Q : ℝ) := by
  intro gc b sddG fanG arcG b0Q
  let xs := activeGamEntries gc bi
  have hChk := vb.check_bundle
  unfold DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Bundle at hChk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
  have hAllEq8 := List.all_eq_true.mp hChk.2.1.1.1
  have hAllGam := List.all_eq_true.mp hChk.2.1.1.2
  have hAuxS := hAux
  unfold checkK302AuxGuardsTight at hAuxS
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hAuxS
  let perEntry (g : D2GamEntry) : ℝ :=
    let gam : ℝ := ((gamFracQ gc g : ℚ) : ℝ)
    let wa : ℝ := (g.wa100 : ℝ) / 100; let wb : ℝ := (g.wb100 : ℝ) / 100
    let wc : ℝ := (g.wc100 : ℝ) / 100; let wd : ℝ := (g.wd100 : ℝ) / 100
    let Ak : ℝ := ((gamEq8CoeffsQ gc g).1 : ℝ)
    let B0k : ℝ := ((gamEq8CoeffsQ gc g).2.1 : ℝ)
    let ck : ℝ := ((gamEq8CoeffsQ gc g).2.2 : ℝ)
    let qX := D.boundary.owner (bndNode g.uX); let qY := D.boundary.owner (bndNode (b.gX + b.L0 + g.uY))
    (-1 / wb * gam) * normSq D bridge.d0 bridge.d1 +
    (2 / wb * gam) * normSq D bridge.d1 bridge.pX +
    (2 / wb * gam) * normSq D bridge.pX bridge.d0 +
    (-1 / wc * gam) * normSq D bridge.d1 bridge.d0 +
    (2 / wc * gam) * normSq D bridge.d0 bridge.pY +
    (2 / wc * gam) * normSq D bridge.pY bridge.d1 +
    (4 / wa * gam) * normSq D bridge.pX qX +
    (4 / wd * gam) * normSq D qY bridge.pY +
    (-4 * M0 ^ 2 * Ak * gam) * (if g.side == 0 then
      (∑ a ∈ Finset.Ico g.uX b.gX, scaledPolarGap D (bndNode a)) +
      (∑ u ∈ Finset.range b.L0, scaledPolarGap D (bndNode (b.gX + u))) +
      (∑ a ∈ Finset.range g.uY, scaledPolarGap D (bndNode (b.gX + b.L0 + a)))
    else
      (∑ a ∈ Finset.Ico g.uY b.gY, scaledPolarGap D (bndNode (b.gX + b.L0 + a))) +
      (∑ u ∈ Finset.range b.L1, scaledPolarGap D (bndNode (b.gX + b.L0 + b.gY + u))) +
      (∑ a ∈ Finset.range g.uX, scaledPolarGap D (bndNode a))) +
    (-4 * M0 * ck * gam) * ((scaledNormRadius D qX - M0) + (scaledNormRadius D qY - M0)) +
    (-4 * M0 ^ 2 * B0k) * gam
  have hGamInfo : ∀ g ∈ xs, (0 : Int) ≤ g.gInt ∧ 0 < g.wa100 ∧ 0 < g.wb100 ∧ 0 < g.wc100 ∧ 0 < g.wd100 ∧
      g.wa100 + g.wb100 + g.wc100 + g.wd100 = 100 ∧ g.uX ≤ b.gX ∧ g.uY ≤ b.gY ∧
      ((g.side = 0 ∧ g.k = b.gX - g.uX + b.L0 + g.uY ∧ b.gX - g.uX + b.L0 + g.uY ≤ g.uX + b.L1 + (b.gY - g.uY)) ∨
       (g.side = 1 ∧ g.k = g.uX + b.L1 + (b.gY - g.uY) ∧ g.uX + b.L1 + (b.gY - g.uY) ≤ b.gX - g.uX + b.L0 + g.uY)) ∧
      ∃ row ∈ gc.eq8Rows.toList, lookupEq8Row gc g.k = some row ∧ row.k = g.k := by
    intro g hg; have hfg := List.mem_filter.mp hg; have hbiEq : g.bktIdx = bi := beq_iff_eq.mp hfg.2
    have hgChk := hAllGam g hfg.1; unfold checkD2GamEntry at hgChk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hgChk
    have hBktGet : (gc.bucketDPs.map (fun x => x.bucket)).getD g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩ = b := by
      rw [hbiEq, array_getD_eq_getElem _ (by rw [Array.size_map, vb.bucketDPs_size]; exact hbi), Array.getElem_map]
      rw [← array_getD_eq_getElem _ (by rw [vb.bucketDPs_size]; exact hbi) (d := defaultBucketDP)]
      exact vb.bucketDPs_bucket bi hbi
    rw [hBktGet] at hgChk
    rcases hgChk with ⟨⟨⟨⟨⟨⟨⟨_, hgInt⟩, hwa⟩, hwb⟩, hwc⟩, hwd⟩, hsum100⟩, ⟨⟨⟨huXLe, huYLe⟩, hSide⟩, row0, hrow0M, hrow0K⟩⟩
    have hFS : (lookupEq8Row gc g.k).isSome = true := by
      unfold lookupEq8Row; rw [List.find?_isSome]; exact ⟨row0, hrow0M, by simp [hrow0K]⟩
    obtain ⟨row, hRowEq⟩ := Option.isSome_iff_exists.mp hFS
    exact ⟨hgInt, hwa, hwb, hwc, hwd, hsum100, huXLe, huYLe, hSide.imp (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩),
      row, List.mem_of_find?_eq_some hRowEq, hRowEq,
      beq_iff_eq.mp (List.find?_some (p := fun r : D2Eq8Row => r.k == g.k) (by unfold lookupEq8Row at hRowEq; exact hRowEq))⟩
  have hPerNN : ∀ g ∈ xs, 0 ≤ perEntry g := by
    intro g hg
    obtain ⟨hgInt, hwa, hwb, hwc, hwd, hsum100, huXLe, huYLe, hSide, row, hRowMem, hRowEq, hRowK⟩ := hGamInfo g hg
    have hNE : cert.gamEntries.isEmpty = false := by
      cases h : cert.gamEntries.isEmpty with
      | false => rfl
      | true =>
        have h1 : gc.gamEntries.toList = [] := by
          have : cert.gamEntries = #[] := Array.isEmpty_iff.mp h
          rw [show gc.gamEntries = cert.gamEntries from hSV.unified_gam_eq, this]
        have := (List.mem_filter.mp hg).1; rw [h1] at this; cases this
    have hBandAll := hAuxS.2.resolve_left (by rw [hNE]; exact Bool.false_ne_true)
    have hBandRow : checkD2Eq8BandCoversTight D.B row = true := by
      rw [show gc.eq8Rows = cert.eq8Rows from hSV.unified_eq8_eq] at hRowMem
      have h2 := List.all_eq_true.mp (by rwa [← Array.all_toList] at hBandAll) row hRowMem
      simpa [he1, hB] using h2
    have hRowChk : checkD2Eq8Row D.B gc.eqDen row = true := by
      have h := hAllEq8 row hRowMem
      have hB0 : gc.B - (if gc.e1Flag then 1 else 0) = D.B := by
        rw [show gc.B = cert.hd.B from hSV.unified_B_eq, show gc.e1Flag = (cert.hd.e1f != 0) from hSV.unified_e1_eq]
        simp [hB, he1]
      rwa [hB0] at h
    have hBTot' : b.gX + b.L0 + b.gY + b.L1 = D.B := hBTot
    have hkLe : row.k ≤ D.B := by rw [hRowK]; rcases hSide with ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;> omega
    have hgamNN : (0 : ℝ) ≤ ((gamFracQ gc g : ℚ) : ℝ) := by
      unfold gamFracQ; push_cast
      rw [show gc.den = cert.hd.den from hSV.unified_den_eq]
      exact div_nonneg (by exact_mod_cast hgInt) (by exact_mod_cast sb.hd_den_pos.le)
    have hCoeff : gamEq8CoeffsQ gc g =
        ((row.aNum : ℚ) / (gc.eqDen : ℚ), (row.b0Num : ℚ) / (gc.eqDen : ℚ), (row.cNum : ℚ) / (gc.eqDen : ℚ)) := by
      unfold gamEq8CoeffsQ; rw [hRowEq]
    have hIcoImg : ∀ (u n : Nat) (F : Nat → ℝ), u ≤ n →
        (∑ t ∈ Finset.range (n - u), F (u + t)) = ∑ a ∈ Finset.Ico u n, F a := fun u n F hun => by
      rw [show Finset.Ico u n = (Finset.range (n - u)).image (fun t => u + t) by
        ext z; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨z - u, by omega, by omega⟩, fun ⟨t, ht, hEq⟩ => by omega⟩,
        Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hNS := (⟨normSq_symm .., normSq_symm .., normSq_symm ..,
      normSq_symm .., normSq_symm ..⟩ :
      normSq D bridge.d1 bridge.pX = normSq D bridge.pX bridge.d1 ∧
      normSq D bridge.d1 bridge.d0 = normSq D bridge.d0 bridge.d1 ∧
      normSq D bridge.d0 bridge.pY = normSq D bridge.pY bridge.d0 ∧
      normSq D bridge.pX (D.boundary.owner (bndNode g.uX)) = normSq D (D.boundary.owner (bndNode g.uX)) bridge.pX ∧
      normSq D (D.boundary.owner (bndNode (b.gX + b.L0 + g.uY))) bridge.pY = normSq D bridge.pY (D.boundary.owner (bndNode (b.gX + b.L0 + g.uY))))
    rcases hSide with ⟨hs0, hk0, _⟩ | ⟨hs1, hk1, _⟩
    · have hBnd := checkD2Eq8BandCoversTight_sound D hT hkLe hBandRow (bndNode g.uX)
      have hCut := DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.d2_bridge_midpoint_eq78_nonneg D hT.1 bridge hRowChk
        (bndNode g.uX) row.k false hwa hwb hwc hwd hsum100 hgamNN hBnd.1 hBnd.2
      have hkEnd : ownerStep D row.k (bndNode g.uX) = bndNode (b.gX + b.L0 + g.uY) := by
        rw [hBndAdd, show g.uX + row.k = b.gX + b.L0 + g.uY by omega]
      have hArcEq : (∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val (bndNode g.uX))) =
          (∑ a ∈ Finset.Ico g.uX b.gX, scaledPolarGap D (bndNode a)) +
          (∑ u ∈ Finset.range b.L0, scaledPolarGap D (bndNode (b.gX + u))) +
          (∑ a ∈ Finset.range g.uY, scaledPolarGap D (bndNode (b.gX + b.L0 + a))) := by
        rw [Fin.sum_univ_eq_sum_range (fun t => scaledPolarGap D (ownerStep D t (bndNode g.uX)))]
        simp_rw [hBndAdd]; rw [hRowK, hk0, Finset.sum_range_add, Finset.sum_range_add, hIcoImg g.uX b.gX (fun a => scaledPolarGap D (bndNode a)) huXLe]
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun u _ => by congr 2; omega
        · exact Finset.sum_congr rfl fun u _ => by congr 2; omega
      dsimp only [perEntry] at hCut ⊢; rw [hkEnd, hArcEq] at hCut
      simp only [Bool.false_eq_true, ↓reduceIte] at hCut
      simp only [hs0, beq_self_eq_true, ↓reduceIte, hCoeff, Rat.cast_div, Rat.cast_intCast]
      rw [hNS.1, hNS.2.1, hNS.2.2.1, hNS.2.2.2.1, hNS.2.2.2.2]; unfold normSq
      exact le_of_le_of_eq hCut (by ring)
    · have hBnd := checkD2Eq8BandCoversTight_sound D hT hkLe hBandRow (bndNode (b.gX + b.L0 + g.uY))
      have hCut := DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.d2_bridge_midpoint_eq78_nonneg D hT.1 bridge hRowChk
        (bndNode (b.gX + b.L0 + g.uY)) row.k true hwa hwb hwc hwd hsum100 hgamNN hBnd.1 hBnd.2
      have hkEnd : ownerStep D row.k (bndNode (b.gX + b.L0 + g.uY)) = bndNode g.uX := by
        rw [hBndAdd, show b.gX + b.L0 + g.uY + row.k = g.uX + D.B by omega, hBndPer]
      have hArcEq : (∑ t : Fin row.k, scaledPolarGap D (ownerStep D t.val (bndNode (b.gX + b.L0 + g.uY)))) =
          (∑ a ∈ Finset.Ico g.uY b.gY, scaledPolarGap D (bndNode (b.gX + b.L0 + a))) +
          (∑ u ∈ Finset.range b.L1, scaledPolarGap D (bndNode (b.gX + b.L0 + b.gY + u))) +
          (∑ a ∈ Finset.range g.uX, scaledPolarGap D (bndNode a)) := by
        have hBTot' : b.gX + b.L0 + b.gY + b.L1 = D.B := hBTot
        rw [Fin.sum_univ_eq_sum_range (fun t => scaledPolarGap D (ownerStep D t (bndNode (b.gX + b.L0 + g.uY))))]
        simp_rw [hBndAdd]; rw [show row.k = (b.gY - g.uY) + b.L1 + g.uX by omega, Finset.sum_range_add, Finset.sum_range_add,
          ← hIcoImg g.uY b.gY (fun a => scaledPolarGap D (bndNode (b.gX + b.L0 + a))) huYLe]
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun t _ => by congr 2; omega
        · exact Finset.sum_congr rfl fun u _ => by congr 2; omega
        · exact Finset.sum_congr rfl fun u _ => by rw [show b.gX + b.L0 + g.uY + (b.gY - g.uY + b.L1 + u) = u + D.B by omega, hBndPer]
      dsimp only [perEntry] at hCut ⊢; rw [hkEnd, hArcEq] at hCut
      simp only [↓reduceIte] at hCut
      simp only [hs1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hCoeff, Rat.cast_div, Rat.cast_intCast]
      rw [hNS.1, hNS.2.1, hNS.2.2.1, hNS.2.2.2.1, hNS.2.2.2.2]; unfold normSq
      exact le_of_le_of_eq hCut (by ring)
  have hEqSum : sddG + fanG bridge.pX 0 b.gX false + fanG bridge.pY (b.gX + b.L0) b.gY true +
      (if b.gX = 0 then (gamSoZeroPortShiftQ gc bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (bndNode 0)) else 0) +
      (if b.gY = 0 then (gamSoZeroPortShiftQ gc bi true : ℝ) * normSq D (D.boundary.owner (bndNode (b.gX + b.L0))) bridge.pY else 0) +
      (∑ u ∈ Finset.range b.L0, arcG false u) + (∑ u ∈ Finset.range b.L1, arcG true u) + (b0Q : ℝ) =
      (xs.map perEntry).sum := by
    have hf := gam_foldl_eqs_loc gc bi b
    have hb0Eq : b0Q = (xs.map fun g => (-4 * M0Q ^ 2 * (gamEq8CoeffsQ gc g).2.1) * gamFracQ gc g).sum := by
      dsimp only [b0Q]; simpa using foldl_rat_add_loc _ xs 0
    dsimp only [sddG, fanG, arcG]
    rw [hb0Eq]
    simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2,
      rat_list_map_sum_cast_loc, list_sum_map_mul_right_loc]
    have hIte : ∀ (L : List D2GamEntry) (P : Prop) [Decidable P] (f : D2GamEntry → ℝ),
        (if P then (L.map f).sum else 0) = (L.map fun g => if P then f g else 0).sum := fun _ _ _ _ => by split_ifs <;> simp
    simp only [Bool.false_eq_true, ↓reduceIte, hIte, list_sum_map_add_loc, list_sum_map_sub_loc, finset_sum_list_map_loc]
    change (xs.map _).sum + (xs.map _).sum = (xs.map perEntry).sum
    rw [list_sum_map_add_loc]
    apply congrArg List.sum; refine List.map_congr_left fun g hg => ?_
    obtain ⟨_, _, _, _, _, _, huXLe, huYLe, hSide, row, hRowM, _, hRowK⟩ := hGamInfo g hg
    have hR0 := hAllEq8 row hRowM; unfold checkD2Eq8Row at hR0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hR0
    have hk1P : 1 ≤ g.k := by have := hR0.1.1.1.1.1.2; omega
    have hk0P : 1 ≤ b.gX - g.uX + b.L0 + g.uY := by rcases hSide with ⟨_, h1, _⟩ | ⟨_, h1, h2⟩ <;> omega
    have hk1P' : 1 ≤ g.uX + b.L1 + (b.gY - g.uY) := by rcases hSide with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ <;> omega
    let cX : ℝ := 4 / ((g.wa100 : ℝ) / 100) * ((gamFracQ gc g : ℚ) : ℝ)
    let cY : ℝ := 4 / ((g.wd100 : ℝ) / 100) * ((gamFracQ gc g : ℚ) : ℝ)
    let cR : ℝ := 4 * M0 * ((gamEq8CoeffsQ gc g).2.2 : ℝ) * ((gamFracQ gc g : ℚ) : ℝ)
    let cA : ℝ := -4 * M0 ^ 2 * ((gamEq8CoeffsQ gc g).1 : ℝ) * ((gamFracQ gc g : ℚ) : ℝ)
    have hcX : (((4 / ((g.wa100 : ℚ) / 100)) * gamFracQ gc g : ℚ) : ℝ) = cX := by dsimp [cX]; push_cast; rfl
    have hcY : (((4 / ((g.wd100 : ℚ) / 100)) * gamFracQ gc g : ℚ) : ℝ) = cY := by dsimp [cY]; push_cast; rfl
    have hcR : ((4 * M0Q * (gamEq8CoeffsQ gc g).2.2 * gamFracQ gc g : ℚ) : ℝ) = cR := by
      dsimp [cR]; push_cast; rw [M0Q_cast]
    have hcRN : (((-4 * M0Q * (gamEq8CoeffsQ gc g).2.2) * gamFracQ gc g : ℚ) : ℝ) = -cR := by
      dsimp [cR]; push_cast; rw [M0Q_cast]; ring
    have hcA : (((-4 * M0Q ^ 2 * (gamEq8CoeffsQ gc g).1) * gamFracQ gc g : ℚ) : ℝ) = cA := by
      dsimp [cA]; push_cast; rw [M0Q_cast]
    have hSoX := port_so_sum_single_loc b.gX g.uX huXLe cX (fun u => normSq D bridge.pX (D.boundary.owner (bndNode u)))
    have hSoY := port_so_sum_single_loc b.gY g.uY huYLe cY (fun u => normSq D (D.boundary.owner (bndNode (b.gX + b.L0 + u))) bridge.pY)
    have hRX := port_rad_sum_single_loc b.gX b.L0 b.gY g.uX huXLe (fun h1 h2 => by omega) cR
      (fun u => scaledNormRadius D (D.boundary.owner (bndNode u)) - M0)
      (fun u => scaledNormRadius D (D.boundary.owner (bndNode (b.gX + b.L0 + u))) - M0) (fun h1 h2 => by simp [h1, h2])
    have hRY := port_rad_sum_single_loc b.gY b.L1 b.gX g.uY huYLe (fun h1 h2 => by have := hBTot; dsimp only at this; omega) cR
      (fun u => scaledNormRadius D (D.boundary.owner (bndNode (b.gX + b.L0 + u))) - M0)
      (fun u => scaledNormRadius D (D.boundary.owner (bndNode u)) - M0)
      (fun h1 h2 => by have hBT' : b.gX + b.L0 + b.gY + b.L1 = D.B := hBTot; rw [show b.gX + b.L0 + 0 = 0 + D.B by omega, hBndPer])
    have hFiltIco : ∀ (u n : Nat) (F : Nat → ℝ), u ≤ n →
        (∑ a ∈ Finset.range n, (if u ≤ a then cA else 0) * F a) = cA * ∑ a ∈ Finset.Ico u n, F a := fun u n F hun => by
      rw [Finset.mul_sum, show Finset.Ico u n = (Finset.range n).filter (fun a => u ≤ a) by
        ext a; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have hFiltLt : ∀ (u n : Nat) (F : Nat → ℝ), u ≤ n →
        (∑ a ∈ Finset.range n, (if a < u then cA else 0) * F a) = cA * ∑ a ∈ Finset.range u, F a := fun u n F hun => by
      rw [Finset.mul_sum, show Finset.range u = (Finset.range n).filter (fun a => a < u) by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have hArc : (∑ a ∈ Finset.range b.gX, (if (if g.side == 0 then decide (g.uX ≤ a) else decide (a < g.uX)) then cA else 0) * scaledPolarGap D (bndNode a)) +
        (∑ a ∈ Finset.range b.gY, (if (if g.side == 0 then decide (a < g.uY) else decide (g.uY ≤ a)) then cA else 0) * scaledPolarGap D (bndNode (b.gX + b.L0 + a))) +
        (∑ u ∈ Finset.range b.L0, (if g.side == 0 then cA else 0) * scaledPolarGap D (bndNode (b.gX + u))) +
        (∑ u ∈ Finset.range b.L1, (if g.side == 1 then cA else 0) * scaledPolarGap D (bndNode (b.gX + b.L0 + b.gY + u))) =
        cA * (if g.side == 0 then
          (∑ a ∈ Finset.Ico g.uX b.gX, scaledPolarGap D (bndNode a)) +
          (∑ u ∈ Finset.range b.L0, scaledPolarGap D (bndNode (b.gX + u))) +
          (∑ a ∈ Finset.range g.uY, scaledPolarGap D (bndNode (b.gX + b.L0 + a)))
        else
          (∑ a ∈ Finset.Ico g.uY b.gY, scaledPolarGap D (bndNode (b.gX + b.L0 + a))) +
          (∑ u ∈ Finset.range b.L1, scaledPolarGap D (bndNode (b.gX + b.L0 + b.gY + u))) +
          (∑ a ∈ Finset.range g.uX, scaledPolarGap D (bndNode a))) := by
      rcases hSide with ⟨hs0, _, _⟩ | ⟨hs1, _, _⟩
      · simp only [hs0, beq_self_eq_true, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, zero_mul, Finset.sum_const_zero, add_zero]
        rw [hFiltIco g.uX b.gX _ huXLe, hFiltLt g.uY b.gY _ huYLe, ← Finset.mul_sum]; ring
      · simp only [hs1, beq_self_eq_true, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, zero_mul, Finset.sum_const_zero, add_zero]
        rw [hFiltLt g.uX b.gX _ huXLe, hFiltIco g.uY b.gY _ huYLe, ← Finset.mul_sum]; ring
    have hBC : (((-4 * M0Q ^ 2 * (gamEq8CoeffsQ gc g).2.1) * gamFracQ gc g : ℚ) : ℝ) =
        (-4 * M0 ^ 2 * ((gamEq8CoeffsQ gc g).2.1 : ℝ)) * ((gamFracQ gc g : ℚ) : ℝ) := by
      push_cast; rw [M0Q_cast]
    have hSC : (((-1 / ((g.wb100 : ℚ) / 100)) * gamFracQ gc g : ℚ) : ℝ) = -1 / ((g.wb100 : ℝ) / 100) * ((gamFracQ gc g : ℚ) : ℝ) ∧
        (((2 / ((g.wb100 : ℚ) / 100)) * gamFracQ gc g : ℚ) : ℝ) = 2 / ((g.wb100 : ℝ) / 100) * ((gamFracQ gc g : ℚ) : ℝ) ∧
        (((-1 / ((g.wc100 : ℚ) / 100)) * gamFracQ gc g : ℚ) : ℝ) = -1 / ((g.wc100 : ℝ) / 100) * ((gamFracQ gc g : ℚ) : ℝ) ∧
        (((2 / ((g.wc100 : ℚ) / 100)) * gamFracQ gc g : ℚ) : ℝ) = 2 / ((g.wc100 : ℝ) / 100) * ((gamFracQ gc g : ℚ) : ℝ) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
    have hXNS : ∀ a, normSq D (D.boundary.owner (bndNode (a + 1))) bridge.pX = normSq D bridge.pX (D.boundary.owner (bndNode (a + 1))) := fun _ => normSq_symm ..
    have hYNS : ∀ a, normSq D bridge.pY (D.boundary.owner (bndNode (b.gX + (b.L0 + a)))) = normSq D (D.boundary.owner (bndNode (b.gX + (b.L0 + a)))) bridge.pY := fun _ => normSq_symm ..
    have hRY0 : ∀ u, (if u = 0 ∧ b.gY = 0 then -cR * (scaledNormRadius D (D.boundary.owner (bndNode (b.gX + (b.L0 + b.gY)))) - M0) else 0) =
        (if u = 0 ∧ b.gY = 0 then -cR * (scaledNormRadius D (D.boundary.owner (bndNode (b.gX + b.L0))) - M0) else 0) := fun u => by
      split_ifs with h <;> [rw [h.2, Nat.add_zero]; rfl]
    have hRX0 : ∀ u, (if u = 0 ∧ b.gX = 0 then -cR * (scaledNormRadius D (D.boundary.owner (bndNode b.gX)) - M0) else 0) =
        (if u = 0 ∧ b.gX = 0 then -cR * (scaledNormRadius D (D.boundary.owner (bndNode 0)) - M0) else 0) := fun u => by
      split_ifs with h <;> [rw [h.2]; rfl]
    have hCastIte : ∀ (P : Prop) [Decidable P] (q1 q2 : ℚ), (((if P then q1 else q2 : ℚ) : ℝ)) = if P then (q1 : ℝ) else (q2 : ℝ) := fun _ _ _ _ => by split_ifs <;> rfl
    dsimp only [perEntry, cX, cY, cR, cA] at hSoX hSoY hRX hRY hArc hRX0 hRY0 ⊢
    simp only [Nat.zero_add, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      add_zero, Rat.cast_add, hCastIte, Rat.cast_neg, Rat.cast_zero, hcX, hcY, hcR, hcRN, hcA, hBC, hSC.1, hSC.2.1, hSC.2.2.1, hSC.2.2.2,
      add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.add_assoc] at hSoX hSoY hRX hRY hArc ⊢
    dsimp only [cX, cY, cR, cA] at hSoX hSoY hRX hRY hArc hRX0 hRY0 ⊢
    simp only [hXNS, hYNS, hRX0, hRY0]; linarith
  rw [hEqSum]; exact List.sum_nonneg fun x hx => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact hPerNN g hg

/-! ## Section 4B: Direct `K302PhysicalOracleAlignment` Closure (`gam = 0` & `gam > 0`, `e1 = 0` & `e1 = 1`) -/

def bkFaceOff : D2BlockKind → Nat
  | .c2 => 2
  | .c4 => 4
  | .c6 _ => 6

/-- Exact `e1 = 1` cut-option alignment: `cs[k].ordFaceIdx = fs[off + k]` and
`cs[k].ordBndIdx = bs[k]` for every cut option `k`. -/
def CutIdxAligned (off : Nat) (fs bs : List Nat) (cs : List D2CutOption) : Prop :=
  ∃ (h1 : cs.length = bs.length) (h2 : fs.length = off + bs.length),
    ∀ k (hk : k < cs.length),
      (cs[k]'hk).ordFaceIdx = fs[off + k]'(by omega) ∧
      (cs[k]'hk).ordBndIdx = bs[k]'(by omega)

lemma regFace_e1Flag_keep (st : D2BuilderState) (ft : Nat) (c0 c1 c2 : Corner302) (gl : List (Nat × Nat × Rat)) :
    (st.regFace ft c0 c1 c2 gl).2.e1Flag = st.e1Flag := by
  unfold D2BuilderState.regFace; dsimp only
  split_ifs <;> (cases st.fMap.find? _ <;> rfl)

lemma regBnd_e1Flag_keep (st : D2BuilderState) (ou ov : V302) (ek : E302) (gL g1 g2 : List (Nat × Rat)) (ic : Bool) :
    (st.regBnd ou ov ek gL g1 g2 ic).2.e1Flag = st.e1Flag := by
  unfold D2BuilderState.regBnd; dsimp only
  cases st.bMap.find? _ <;> rfl

lemma getIE_e1Flag_keep (st : D2BuilderState) (k : IE302) :
    (st.getIE k).2.e1Flag = st.e1Flag := by
  unfold D2BuilderState.getIE; dsimp only
  cases st.ieMap.find? _ <;> rfl

lemma getC6_ies_e1Flag_keep (st : D2BuilderState) (sjt diag : Nat) (xyOn : Bool) (v1 v2 vA vB : V302) :
    (getC6_302_ies st sjt diag xyOn v1 v2 vA vB).2.2.2.2.2.e1Flag = st.e1Flag := by
  unfold getC6_302_ies; dsimp only; split_ifs <;> simp only [getIE_e1Flag_keep]

lemma getC6_diag_e1Flag_keep (st : D2BuilderState) (diag : Nat) (v1 v2 vA vB : V302) (a b c d e : Nat) :
    (getC6_302_diag st diag v1 v2 vA vB a b c d e).2.2.e1Flag = st.e1Flag := by
  unfold getC6_302_diag; dsimp only; split_ifs <;> simp only [regFace_e1Flag_keep]

lemma buildSooCost302_cutAligned
    {st0 : D2BuilderState} (hE1 : st0.e1Flag = true)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sig : Sig302) (oL oR : V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRad : List (Nat × Rat)) :
    let res := buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRad
    res.2.2.2.2.e1Flag = true ∧
    CutIdxAligned 0 res.2.1 res.2.2.1 res.2.2.2.1 := by
  have hApp : ∀ (fA bA : List Nat) (cA : List D2CutOption) (fi biO fiC biC : Nat),
      CutIdxAligned 0 fA bA cA →
      CutIdxAligned 0 (fA ++ [fi]) (bA ++ [biO]) (cA ++ [⟨fi, biO, fiC, biC⟩]) := by
    intro fA bA cA fi biO fiC biC ⟨h1, h2, hAl⟩
    refine ⟨by simp [h1], by simp [h2], fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < cA.length
    · have ha := hAl k hlt
      simp only [Nat.zero_add] at ha ⊢
      rw [List.getElem_append_left hlt, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact ha
    · have hkE : k = cA.length := by omega
      subst hkE
      simp only [Nat.zero_add]
      rw [List.getElem_append_right le_rfl,
          List.getElem_append_right (show fA.length ≤ cA.length by omega),
          List.getElem_append_right (show bA.length ≤ cA.length by omega)]
      simp [show cA.length - fA.length = 0 by omega, show cA.length - bA.length = 0 by omega]
  have hStep : ∀ (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (ai : Nat)
      (acc : List Nat × List Nat × List D2CutOption × D2BuilderState),
      acc.2.2.2.e1Flag = true → CutIdxAligned 0 acc.1 acc.2.1 acc.2.2.1 →
      let r := buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRad acc ai
      r.2.2.2.e1Flag = true ∧ CutIdxAligned 0 r.1 r.2.1 r.2.2.1 := by
    intro sv g oSeq mFrac m2 ai ⟨fA, bA, cA, s⟩ hEs hAl
    dsimp only at hEs hAl ⊢
    unfold buildSooCost302Step; dsimp only
    simp only [regBnd_e1Flag_keep, regFace_e1Flag_keep, hEs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hApp fA bA cA _ _ _ _ hAl⟩
  have hFold : ∀ (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (xs : List Nat)
      (acc : List Nat × List Nat × List D2CutOption × D2BuilderState),
      acc.2.2.2.e1Flag = true → CutIdxAligned 0 acc.1 acc.2.1 acc.2.2.1 →
      let r := xs.foldl (buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRad) acc
      r.2.2.2.e1Flag = true ∧ CutIdxAligned 0 r.1 r.2.1 r.2.2.1 := by
    intro sv g oSeq mFrac m2 xs; induction xs with
    | nil => intro acc ha hb; exact ⟨ha, hb⟩
    | cons x rest ih =>
      intro acc ha hb
      have h' := hStep sv g oSeq mFrac m2 x acc ha hb
      exact ih _ h'.1 h'.2
  unfold buildSooCost302; dsimp only
  split_ifs
  · exact ⟨hE1, rfl, rfl, fun _ h => by simp at h⟩
  · exact hFold _ _ _ _ _ _ _ hE1 ⟨rfl, rfl, fun _ h => by simp at h⟩

lemma cutIdxAligned_append {off : Nat} {f1 b1 f2 b2 : List Nat} {c1 c2 : List D2CutOption}
    (h1 : CutIdxAligned off f1 b1 c1) (h2 : CutIdxAligned 0 f2 b2 c2) :
    CutIdxAligned off (f1 ++ f2) (b1 ++ b2) (c1 ++ c2) := by
  obtain ⟨hc1, hf1, hA1⟩ := h1
  obtain ⟨hc2, hf2, hA2⟩ := h2
  refine ⟨by simp [hc1, hc2], by simp [hf1, hf2]; omega, fun k hk => ?_⟩
  simp only [List.length_append] at hk
  by_cases hlt : k < c1.length
  · have ha := hA1 k hlt
    rw [List.getElem_append_left hlt, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact ha
  · have hb := hA2 (k - c1.length) (by omega)
    simp only [Nat.zero_add] at hb
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have hidx : off + k - f1.length = k - c1.length := by omega
    have hidxB : k - b1.length = k - c1.length := by omega
    simpa only [hidx, hidxB] using hb

lemma cutIdxAligned_prefix {p : List Nat} {f b : List Nat} {c : List D2CutOption}
    (h : CutIdxAligned 0 f b c) :
    CutIdxAligned p.length (p ++ f) b c := by
  obtain ⟨hc, hf, hA⟩ := h
  refine ⟨hc, by simp [hf], fun k hk => ?_⟩
  have ha := hA k hk; simp only [Nat.zero_add] at ha
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simpa only [Nat.add_sub_cancel_left] using ha

lemma getC4_302_cutAligned {st0 : D2BuilderState} (hE1 : st0.e1Flag = true)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gT : Nat) (oL oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    let r := getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad
    r.2.2.2.2.2.e1Flag = true ∧ CutIdxAligned 4 r.1 r.2.1 r.2.2.1 := by
  have hStep : ∀ (p0 p1 p2 p3 : Nat) (st : D2BuilderState)
      (sg : Sig302) (gb1 gb2 : Nat), st.e1Flag = true →
      let r := buildSooCost302 st gamMeta bktGams bkt sg oL oR gb1 gb2 xyOn gLC none firstRad
      r.2.2.2.2.e1Flag = true ∧ CutIdxAligned 4 ([p0, p1, p2, p3] ++ r.2.1) r.2.2.1 r.2.2.2.1 := by
    intro p0 p1 p2 p3 st sg gb1 gb2 hst
    have h := buildSooCost302_cutAligned hst gamMeta bktGams bkt sg oL oR gb1 gb2 xyOn gLC none firstRad
    exact ⟨h.1, cutIdxAligned_prefix (p := [p0, p1, p2, p3]) h.2⟩
  unfold getC4_302; dsimp only
  apply hStep
  simp only [regFace_e1Flag_keep, getIE_e1Flag_keep, hE1]

lemma getC6_302_cutAligned {st0 : D2BuilderState} (hE1 : st0.e1Flag = true)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gA gB diag : Nat) (oL oM oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    let r := getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad
    r.2.2.2.2.2.e1Flag = true ∧ CutIdxAligned 6 r.1 r.2.1 r.2.2.1 := by
  have hStep : ∀ (p0 p1 p2 p3 p4 p5 : Nat) (st : D2BuilderState)
      (sgA sgB : Sig302) (g1 g2 g3 g4 : Nat) (rA rB : List (Nat × Rat)), st.e1Flag = true →
      let r1 := buildSooCost302 st gamMeta bktGams bkt sgA oL oM g1 g2 xyOn gLC none rA
      let r2 := buildSooCost302 r1.2.2.2.2 gamMeta bktGams bkt sgB oM oR g3 g4 xyOn gLC none rB
      r2.2.2.2.2.e1Flag = true ∧
        CutIdxAligned 6 ([p0, p1, p2, p3, p4, p5] ++ r1.2.1 ++ r2.2.1) (r1.2.2.1 ++ r2.2.2.1) (r1.2.2.2.1 ++ r2.2.2.2.1) := by
    intro p0 p1 p2 p3 p4 p5 st sgA sgB g1 g2 g3 g4 rA rB hst
    have hA := buildSooCost302_cutAligned hst gamMeta bktGams bkt sgA oL oM g1 g2 xyOn gLC none rA
    have hB := buildSooCost302_cutAligned hA.1 gamMeta bktGams bkt sgB oM oR g3 g4 xyOn gLC none rB
    have hP := cutIdxAligned_prefix (p := [p0, p1, p2, p3, p4, p5]) (cutIdxAligned_append hA.2 hB.2)
    refine ⟨hB.1, ?_⟩
    rw [List.append_assoc]
    exact hP
  unfold getC6_302; dsimp only
  apply hStep
  simp only [regFace_e1Flag_keep, getC6_diag_e1Flag_keep, getC6_ies_e1Flag_keep, hE1]

lemma emitCand302_cutAligned {gamMeta : Array GamMeta302} {bktGams : List Nat} {bkt : D2Bucket}
    {aj t srcId lCur eCur : Nat} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302}
    {xyOn : Bool} {gLC radScur : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc} {bk : D2BlockKind} {de dl : Nat} {oBlkL oBlkR : V302}
    {oRG oRT oLG oLT : Nat} {fb bb : List Nat} {cb : List D2CutOption}
    {ieb : List Nat} {svb : List V302} {h3B : Bool}
    (hE1 : acc.2.2.2.2.2.2.e1Flag = true)
    (hTrs : ∀ tr ∈ acc.2.1.toList, CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList)
    (hBlk : CutIdxAligned (bkFaceOff bk) fb bb cb) :
    let res := emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn gLC radScur gAddV h3V
      acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B
    res.2.2.2.2.2.2.e1Flag = true ∧
    ∀ tr ∈ res.2.1.toList, CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList := by
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  dsimp only at hE1 hTrs ⊢
  unfold emitCand302; dsimp only
  by_cases ht : t > 0
  · simp only [ht, ↓reduceIte]
    have hS := buildSooCost302_cutAligned hE1 gamMeta bktGams bkt sCur prevOV oBlkL
      (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
    have hA := cutIdxAligned_append hBlk hS.2
    by_cases hL : (t == aj - 1) = true
    · simp only [hL, ↓reduceIte]
      exact ⟨hS.1, fun tr htr => by
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at htr
        exact htr.elim (hTrs tr) (fun h => h ▸ hA)⟩
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hS.1, fun tr htr => by
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at htr
        exact htr.elim (hTrs tr) (fun h => h ▸ hA)⟩
  · simp only [ht, ↓reduceIte]
    by_cases hL : (t == aj - 1) = true
    · simp only [hL, ↓reduceIte]
      exact ⟨hE1, fun tr htr => by
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at htr
        exact htr.elim (hTrs tr) (fun h => h ▸ hBlk)⟩
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hE1, fun tr htr => by
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at htr
        exact htr.elim (hTrs tr) (fun h => h ▸ hBlk)⟩

lemma pruneSector302_cutAligned (ndsRaw : Array D2NdKey2) (trsRaw : Array D2RawTrans)
    (endIdsRaw : Array Nat)
    (hAll : ∀ tr ∈ trsRaw.toList, CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList) :
    ∀ tr ∈ (pruneSector302 ndsRaw trsRaw endIdsRaw).2.1.toList,
      CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList := by
  unfold pruneSector302; dsimp only
  have hFold : ∀ (ce : Array Bool) (o2n : Array Nat) (xs : List D2RawTrans) (acc : Array D2RawTrans),
      (∀ t ∈ xs, CutIdxAligned (bkFaceOff t.bk) t.fs.toList t.bs.toList t.cs.toList) →
      (∀ t ∈ acc.toList, CutIdxAligned (bkFaceOff t.bk) t.fs.toList t.bs.toList t.cs.toList) →
      ∀ t ∈ (xs.foldl (fun a tr =>
        if ce.getD tr.src false && ce.getD tr.dst false then
          a.push { tr with src := o2n.getD tr.src 0, dst := o2n.getD tr.dst 0 }
        else a) acc).toList,
        CutIdxAligned (bkFaceOff t.bk) t.fs.toList t.bs.toList t.cs.toList := by
    intro ce o2n xs; induction xs with
    | nil => intro acc _ hA; exact hA
    | cons x r ih =>
      intro acc hX hA; dsimp only [List.foldl_cons]
      have hX0 := hX x List.mem_cons_self
      have hXr := fun t ht => hX t (List.mem_cons_of_mem x ht)
      split_ifs
      · refine ih _ hXr (fun t ht => ?_)
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        exact ht.elim (hA t) (fun h => h ▸ hX0)
      · exact ih _ hXr hA
  rw [← Array.foldl_toList]
  exact hFold _ _ trsRaw.toList #[] hAll (fun _ h => by cases h)

lemma buildOneSector302Exact_cutAligned
    {st0 : D2BuilderState} (hE1 : st0.e1Flag = true)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj : Nat) (tau : V302) (sStart sEnd : Sig302) (xyOn : Bool)
    (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    let res := buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY
    res.2.2.2.e1Flag = true ∧
    ∀ tr ∈ res.2.1.toList, CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList := by
  let Inv (a : SectorBuildAcc) : Prop :=
    a.2.2.2.2.2.2.e1Flag = true ∧
    ∀ tr ∈ a.2.1.toList, CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList
  have hFold : ∀ {α : Type _} (f : SectorBuildAcc → α → SectorBuildAcc) (xs : List α) (a : SectorBuildAcc),
      (∀ x ∈ xs, ∀ b, Inv b → Inv (f b x)) → Inv a → Inv (xs.foldl f a) := by
    intro α f xs; induction xs with
    | nil => intro a _ h; exact h
    | cons x r ih => intro a hf h; exact ih _ (fun y hy => hf y (List.mem_cons_of_mem x hy)) (hf x List.mem_cons_self a h)
  have hIte : ∀ (c : Prop) [Decidable c] {a b : SectorBuildAcc}, Inv a → Inv b → Inv (if c then a else b) := by
    intro c _ _ _ ha hb; split_ifs <;> assumption
  have hAll := hFold (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj (if st0.secTag then sj else 0)
      (if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0) tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY)
    (List.range aj) (#[⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩], #[],
      (K2Map.empty 64).insert ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩ 0, K2Map.empty 32, #[], #[0], st0)
    (fun t _ a hIa => by
      unfold sectorLayer302; dsimp only; rw [← Array.foldl_toList]
      refine hFold _ _ _ (fun srcId _ b hIb => ?_) hIa
      unfold sectorStepSrc_302; dsimp only
      refine hFold _ _ _ (fun sNxt _ c hIc => ?_) hIb
      unfold sectorStepSNxt_302; dsimp only
      have hC2 : ∀ (sMaxEff remVerts remEdges lCur eCur : Nat) (sCur : Sig302) (prevOV : V302)
          (glSo1 glSo2 radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool) (d : SectorBuildAcc), Inv d →
          Inv (sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur
            tau (b.1.getD srcId default) sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V d) := by
        intro sMaxEff remVerts remEdges lCur eCur sCur prevOV glSo1 glSo2 radScur gAddV h3V d hId
        unfold sectorStepC2_302; dsimp only
        apply hIte; exact hId; apply hIte; exact hId
        have hC2K : ∀ (s : D2BuilderState) (a1 b1 : Sig302) (oR t0 : V302) (sj0 : Nat) (xy0 : Bool)
            (g1 g2 : List (Nat × Rat)), s.e1Flag = true → (getC2_302 s a1 b1 oR t0 sj0 xy0 g1 g2).2.2.e1Flag = true := by
          intro s a1 b1 oR t0 sj0 xy0 g1 g2 hs
          unfold getC2_302; dsimp only; rw [regFace_e1Flag_keep, regFace_e1Flag_keep, getIE_e1Flag_keep, hs]
        exact emitCand302_cutAligned (by simp only [hC2K, hId.1]) hId.2 ⟨rfl, rfl, fun _ h => by simp at h⟩
      have hC4 : ∀ (sjt sMaxEff remVerts remEdges lCur eCur : Nat) (sCur : Sig302) (prevOV : V302)
          (glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool) (d : SectorBuildAcc), Inv d →
          Inv (sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur
            tau (b.1.getD srcId default) sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V d) := by
        intro sjt sMaxEff remVerts remEdges lCur eCur sCur prevOV glSo1 glSo2 radScur radBlk gAddV h3V d hId
        unfold sectorStepC4_302; apply hIte; exact hId
        refine hFold _ _ _ (fun gT0 _ e hIe => ?_) hId
        unfold sectorStepC4Body_302; dsimp only; apply hIte; exact hIe
        set oL4 := oBetween302 e.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY
        set oR4 := oBetween302 e.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY
        have hG4 := getC4_302_cutAligned hIe.1 gamMeta bktGams bkt sCur sNxt (gT0 + 1) oL4 oR4 tau sj xyOn gLC glSo1 glSo2 radBlk
        generalize hr4 : getC4_302 e.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt (gT0 + 1) oL4 oR4 tau sj xyOn gLC glSo1 glSo2 radBlk = r4 at hG4 ⊢
        rcases r4 with ⟨f4, b4, c4, ie4, sv4, sx'⟩
        dsimp only at hG4 ⊢
        exact emitCand302_cutAligned hG4.1 hIe.2 hG4.2
      have hC6 : ∀ (sjt sMaxEff remVerts remEdges lCur eCur : Nat) (sCur : Sig302) (prevOV : V302)
          (glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool) (d : SectorBuildAcc), Inv d →
          Inv (sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur
            tau (b.1.getD srcId default) sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V d) := by
        intro sjt sMaxEff remVerts remEdges lCur eCur sCur prevOV glSo1 glSo2 radScur radBlk gAddV h3V d hId
        unfold sectorStepC6_302; apply hIte; exact hId
        refine hFold _ _ _ (fun gA _ e hIe => hFold _ _ _ (fun gB _ f hIf => ?_) hIe) hId
        unfold sectorStepC6B_302; dsimp only; apply hIte; exact hIf
        refine hFold _ _ _ (fun dg _ g hIg => ?_) hIf
        unfold sectorStepC6Dg_302; dsimp only
        have hG6 := getC6_302_cutAligned hIg.1 gamMeta bktGams bkt sCur sNxt gA gB dg
          (oBetween302 f.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gA, 1, sjt, if f.2.2.2.2.2.2.secTag then 1 else 0⟩ sj lCur Lj bkt.gX bkt.gY)
          (oBetween302 f.2.2.2.2.2.2.secTag xyOn ⟨0, gA, 1, sjt, if f.2.2.2.2.2.2.secTag then 1 else 0⟩
            ⟨0, gB, 1, sjt, if f.2.2.2.2.2.2.secTag then 2 else 0⟩ sj (lCur + gA) Lj bkt.gX bkt.gY)
          (oBetween302 f.2.2.2.2.2.2.secTag xyOn ⟨0, gB, 1, sjt, if f.2.2.2.2.2.2.secTag then 2 else 0⟩ sNxt sj (lCur + gA + gB) Lj bkt.gX bkt.gY)
          tau sj xyOn gLC glSo1 glSo2 radBlk
        exact emitCand302_cutAligned hG6.1 hIg.2 hG6.2
      exact hC6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hC4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hC2 _ _ _ _ _ _ _ _ _ _ _ _ _ hIc)))
    ⟨hE1, fun _ h => by cases h⟩
  unfold buildOneSector302Exact; dsimp only
  exact ⟨hAll.1, pruneSector302_cutAligned _ _ _ hAll.2⟩

lemma buildOneBucket302_cutAligned
    {stPre : D2BuilderState} (hE1 : stPre.e1Flag = true)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bi : Nat) (bkt : D2Bucket) :
    let bb := (buildOneBucket302 stPre cert gamMeta bktGams bi bkt).1
    (∀ tr ∈ bb.sec0Trans.toList, CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList) ∧
    (∀ tr ∈ bb.sec1Trans.toList, CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList) ∧
    (∀ fx ∈ bb.fansX.toList, CutIdxAligned 0 fx.fs.toList fx.bs.toList fx.cs.toList) ∧
    (∀ fy ∈ bb.fansY.toList, CutIdxAligned 0 fy.fs.toList fy.bs.toList fy.cs.toList) := by
  unfold buildOneBucket302; dsimp only
  generalize hxyG : (stPre.xySplitReq && decide (bkt.L0 ≥ 1) && decide (bkt.L1 ≥ 1)) = xyOn
  generalize heTotG : cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1 = eTot
  generalize hd0G : (⟨0, [Int.ofNat (bkt.a0 + 2)]⟩ : V302) = d0
  generalize hd1G : (⟨0, [Int.ofNat (bkt.a1 + 2)]⟩ : V302) = d1
  generalize hsXG : (⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩ : Sig302) = sX
  generalize hsYG : (⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩ : Sig302) = sY
  generalize hglG : (bktGams.foldl (fun (gx, gy) gi =>
    let gm := gamMeta.getD gi default
    let m1wb := ratDiv (mkRat (-1) 1) gm.wb; let p2wb := ratDiv (mkRat 2 1) gm.wb
    let m1wc := ratDiv (mkRat (-1) 1) gm.wc; let p2wc := ratDiv (mkRat 2 1) gm.wc
    ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
     (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], [])) = glPair
  generalize hrF1G : stPre.regFace 1
    ⟨svOf302 stPre.secTag xyOn sX, none, 0, none, 0⟩
    ⟨d0, some (sdKey302 1 d1), -1, none, 0⟩
    ⟨d1, some (sdKey302 2 d0), 1, none, 0⟩ glPair.1 = rF1
  generalize hrF2G : rF1.2.regFace 1
    ⟨svOf302 stPre.secTag xyOn sY, none, 0, none, 0⟩
    ⟨d1, some (sdKey302 1 d0), -1, none, 0⟩
    ⟨d0, some (sdKey302 2 d1), 1, none, 0⟩ glPair.2 = rF2
  have hE12 : rF2.2.e1Flag = true := by rw [← hrF2G, regFace_e1Flag_keep, ← hrF1G, regFace_e1Flag_keep, hE1]
  generalize hglC0G : (bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default; if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (rF2.2.mFrac * rF2.2.mFrac) * gm.Ak) else none) = glC0
  generalize hgx0G : (if bkt.gX == 0 then bktGams.map fun gi => (gi, ratDiv (mkRat 4 1) (gamMeta.getD gi default).wa) else []) = gx0G
  generalize hgy0G : (if bkt.gY == 0 then bktGams.map fun gi => (gi, ratDiv (mkRat 4 1) (gamMeta.getD gi default).wd) else []) = gy0G
  generalize hradX0G : (if bkt.gX == 0 && bkt.L0 ≥ 1 then bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * rF2.2.mFrac * gm.ck) else none else []) = radX0
  generalize hradY0G : (if bkt.gY == 0 && bkt.L1 ≥ 1 then bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * rF2.2.mFrac * gm.ck) else none else []) = radY0
  generalize hglC1G : (bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default; if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (rF2.2.mFrac * rF2.2.mFrac) * gm.Ak) else none) = glC1
  have h0Res := buildOneSector302Exact_cutAligned hE12 cert gamMeta bktGams bkt eTot 0 bkt.a0 bkt.L0 d0 sX sY xyOn glC0 gx0G gy0G radX0 radY0
  generalize hs0G : buildOneSector302Exact rF2.2 cert gamMeta bktGams bkt eTot 0 bkt.a0 bkt.L0 d0 sX sY xyOn glC0 gx0G gy0G radX0 radY0 = s0Res at h0Res ⊢
  have h1Res := buildOneSector302Exact_cutAligned h0Res.1 cert gamMeta bktGams bkt eTot 1 bkt.a1 bkt.L1 d1 sY sX xyOn glC1 [] [] radX0 radY0
  generalize hs1G : buildOneSector302Exact s0Res.2.2.2 cert gamMeta bktGams bkt eTot 1 bkt.a1 bkt.L1 d1 sY sX xyOn glC1 [] [] radX0 radY0 = s1Res at h1Res ⊢
  let portGe3 := decide (bkt.gX ≥ cert.hd.gmm) || decide (bkt.gY ≥ cert.hd.gmm)
  have hJ : ∀ (sX' sY' : Sig302) (s0N s1N : Array D2NdKey2) (e0Id e1Id : Nat) (a : JoinAcc302),
      a.2.2.2.2.2.e1Flag = true →
      (∀ fx ∈ a.2.2.1.toList, CutIdxAligned 0 fx.fs.toList fx.bs.toList fx.cs.toList) →
      (∀ fy ∈ a.2.2.2.1.toList, CutIdxAligned 0 fy.fs.toList fy.bs.toList fy.cs.toList) →
      let r := joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX' sY' s0N s1N e0Id a e1Id
      r.2.2.2.2.2.e1Flag = true ∧
      (∀ fx ∈ r.2.2.1.toList, CutIdxAligned 0 fx.fs.toList fx.bs.toList fx.cs.toList) ∧
      (∀ fy ∈ r.2.2.2.1.toList, CutIdxAligned 0 fy.fs.toList fy.bs.toList fy.cs.toList) := by
    intro sX' sY' s0N s1N e0Id e1Id ⟨fxM, fyM, fXs, fYs, jns, sC⟩ hEs hFX hFY
    dsimp only at hEs hFX hFY ⊢; unfold joinInnerStep302; dsimp only
    by_cases hC : ((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
        (!sC.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)) = true
    · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases fxM.find? _ <;> cases fyM.find? _
      · dsimp only
        have hX := buildSooCost302_cutAligned hEs gamMeta bktGams bkt sX'
          (if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩ else if (s1N.getD e1Id default).oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (s1N.getD e1Id default).oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat (s1N.getD e1Id default).oLeftT, 0]⟩)
          (if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩ else if (s0N.getD e0Id default).foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat (s0N.getD e0Id default).foG, 0, Int.ofNat (s0N.getD e0Id default).foT]⟩)
          (max 1 (s1N.getD e1Id default).oLeftG) (max 1 (s0N.getD e0Id default).foG) xyOn [] (some 0) []
        have hY := buildSooCost302_cutAligned hX.1 gamMeta bktGams bkt sY'
          (if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩ else if (s0N.getD e0Id default).oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (s0N.getD e0Id default).oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat (s0N.getD e0Id default).oLeftT, 0]⟩)
          (if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩ else if (s1N.getD e1Id default).foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat (s1N.getD e1Id default).foG, 0, Int.ofNat (s1N.getD e1Id default).foT]⟩)
          (max 1 (s0N.getD e0Id default).oLeftG) (max 1 (s1N.getD e1Id default).foG) xyOn [] (some 1) []
        refine ⟨hY.1, fun fx hf => ?_, fun fy hf => ?_⟩
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf; exact hf.elim (hFX fx) (fun h => h ▸ hX.2)
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf; exact hf.elim (hFY fy) (fun h => h ▸ hY.2)
      · dsimp only
        have hX := buildSooCost302_cutAligned hEs gamMeta bktGams bkt sX'
          (if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩ else if (s1N.getD e1Id default).oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (s1N.getD e1Id default).oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat (s1N.getD e1Id default).oLeftT, 0]⟩)
          (if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩ else if (s0N.getD e0Id default).foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat (s0N.getD e0Id default).foG, 0, Int.ofNat (s0N.getD e0Id default).foT]⟩)
          (max 1 (s1N.getD e1Id default).oLeftG) (max 1 (s0N.getD e0Id default).foG) xyOn [] (some 0) []
        refine ⟨hX.1, fun fx hf => ?_, hFY⟩
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf; exact hf.elim (hFX fx) (fun h => h ▸ hX.2)
      · dsimp only
        have hY := buildSooCost302_cutAligned hEs gamMeta bktGams bkt sY'
          (if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩ else if (s0N.getD e0Id default).oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (s0N.getD e0Id default).oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat (s0N.getD e0Id default).oLeftT, 0]⟩)
          (if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩ else if (s1N.getD e1Id default).foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩ else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat (s1N.getD e1Id default).foG, 0, Int.ofNat (s1N.getD e1Id default).foT]⟩)
          (max 1 (s0N.getD e0Id default).oLeftG) (max 1 (s1N.getD e1Id default).foG) xyOn [] (some 1) []
        refine ⟨hY.1, hFX, fun fy hf => ?_⟩
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf; exact hf.elim (hFY fy) (fun h => h ▸ hY.2)
      · exact ⟨hEs, hFX, hFY⟩
    · simp only [hC, Bool.not_false, ↓reduceIte]; exact ⟨hEs, hFX, hFY⟩
  have hJF : ∀ (xs ys : List Nat) (sX' sY' : Sig302) (s0N s1N : Array D2NdKey2) (a : JoinAcc302),
      a.2.2.2.2.2.e1Flag = true →
      (∀ fx ∈ a.2.2.1.toList, CutIdxAligned 0 fx.fs.toList fx.bs.toList fx.cs.toList) →
      (∀ fy ∈ a.2.2.2.1.toList, CutIdxAligned 0 fy.fs.toList fy.bs.toList fy.cs.toList) →
      let r := xs.foldl (fun a0 e0Id => ys.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX' sY' s0N s1N e0Id) a0) a
      (∀ fx ∈ r.2.2.1.toList, CutIdxAligned 0 fx.fs.toList fx.bs.toList fx.cs.toList) ∧
      (∀ fy ∈ r.2.2.2.1.toList, CutIdxAligned 0 fy.fs.toList fy.bs.toList fy.cs.toList) := by
    intro xs ys sX' sY' s0N s1N
    have hIn : ∀ e0Id (zs : List Nat) a,
        a.2.2.2.2.2.e1Flag = true →
        (∀ fx ∈ a.2.2.1.toList, CutIdxAligned 0 fx.fs.toList fx.bs.toList fx.cs.toList) →
        (∀ fy ∈ a.2.2.2.1.toList, CutIdxAligned 0 fy.fs.toList fy.bs.toList fy.cs.toList) →
        let r := zs.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX' sY' s0N s1N e0Id) a
        r.2.2.2.2.2.e1Flag = true ∧
        (∀ fx ∈ r.2.2.1.toList, CutIdxAligned 0 fx.fs.toList fx.bs.toList fx.cs.toList) ∧
        (∀ fy ∈ r.2.2.2.1.toList, CutIdxAligned 0 fy.fs.toList fy.bs.toList fy.cs.toList) := by
      intro e0Id zs; induction zs with
      | nil => intro a h1 h2 h3; exact ⟨h1, h2, h3⟩
      | cons z r ih => intro a h1 h2 h3; have h' := hJ sX' sY' s0N s1N e0Id z a h1 h2 h3; exact ih _ h'.1 h'.2.1 h'.2.2
    induction xs with
    | nil => intro a _ h2 h3; exact ⟨h2, h3⟩
    | cons x r ih => intro a h1 h2 h3; have h' := hIn x ys a h1 h2 h3; exact ih _ h'.1 h'.2.1 h'.2.2
  have hRes := hJF s0Res.2.2.1.toList s1Res.2.2.1.toList sX sY s0Res.1 s1Res.1
    (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], s1Res.2.2.2) h1Res.1 (fun _ h => by cases h) (fun _ h => by cases h)
  exact ⟨h0Res.2, h1Res.2, by simpa only [Array.foldl_toList] using hRes.1, by simpa only [Array.foldl_toList] using hRes.2⟩

lemma buildOneBucket302_header_fields {flags : Nat}
    {stPre : D2BuilderState} (hSec : stPre.secTag = hasSecTag flags)
    (hXy : stPre.xySplitReq = hasXySplit flags)
    (cert : K302FullCert) (_hFl : cert.hd.flags = flags)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bi : Nat) (bkt : D2Bucket) :
    let bb := (buildOneBucket302 stPre cert gamMeta bktGams bi bkt).1
    let xyOn := d2XyOn flags bkt
    bb.bi = bi ∧ bb.bkt = bkt ∧
    bb.eTot = cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1 ∧
    bb.portGe3 = (decide (cert.hd.gmm ≤ bkt.gX) || decide (cert.hd.gmm ≤ bkt.gY)) ∧
    bb.svX = vertToV302 (svOf (hasSecTag flags) xyOn ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩) ∧
    bb.svY = vertToV302 (svOf (hasSecTag flags) xyOn ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩) ∧
    bb.d0 = vertToV302 (.deep (bkt.a0 + 2)) ∧
    bb.d1 = vertToV302 (.deep (bkt.a1 + 2)) := by
  unfold buildOneBucket302; dsimp only
  have hxy : (stPre.xySplitReq && decide (bkt.L0 ≥ 1) && decide (bkt.L1 ≥ 1)) = d2XyOn flags bkt := by
    rw [hXy]; unfold d2XyOn; simp [ge_iff_le, Bool.and_assoc]
  rw [hxy, hSec]
  refine ⟨rfl, rfl, rfl, by simp [ge_iff_le], ?_, ?_, rfl, rfl⟩
  · exact svOf302_eq_vertToV302 (hasSecTag flags) (d2XyOn flags bkt)
      ⟨if d2XyOn flags bkt then 11 else 1, bkt.gX, false, 0, 0⟩ (fun _ => rfl)
  · exact svOf302_eq_vertToV302 (hasSecTag flags) (d2XyOn flags bkt)
      ⟨if d2XyOn flags bkt then 12 else 1, bkt.gY, false, 0, 0⟩ (fun _ => rfl)

lemma gam_base_b0_eq
    {cert : K302FullCert} {sb : K302StrongBundle cert} {vb : K302VerifiedBundle cert}
    (hSV : StrongVerifiedSpec sb vb) {bi : Nat} (hbi : bi < cert.activeBkts.size) :
    (sb.bktGams.getD bi []).foldl (fun a gi =>
      let gm := sb.gamMeta.getD gi default
      a + (mkRat (-4) 1) * (M0Q * M0Q) * gm.B0k * mkRat gm.gInt cert.hd.den.toNat) (mkRat 0 1) =
    (activeGamEntries vb.unifiedCert bi).foldl
      (fun a g => a + (-4) * M0Q ^ 2 * (gamEq8CoeffsQ vb.unifiedCert g).2.1 *
        gamFracQ vb.unifiedCert g) 0 := by
  let fIdx (gi : Nat) : ℚ :=
    let gm := sb.gamMeta.getD gi default
    (mkRat (-4) 1) * (M0Q * M0Q) * gm.B0k * mkRat gm.gInt cert.hd.den.toNat
  let fEnt (g : D2GamEntry) : ℚ :=
    (-4) * M0Q ^ 2 * (gamEq8CoeffsQ vb.unifiedCert g).2.1 *
      gamFracQ vb.unifiedCert g
  have hLhs : (sb.bktGams.getD bi []).foldl (fun a gi => a + fIdx gi) (mkRat 0 1) =
      ∑ gi ∈ (sb.bktGams.getD bi []).toFinset, fIdx gi := by
    rw [foldl_rat_add_loc, show mkRat 0 1 = (0 : ℚ) from by simp [Rat.mkRat_eq_div], zero_add,
      List.sum_toFinset _ (sb.gamMeta_spec.bktGams_nodup bi hbi)]
  have hRhs : (activeGamEntries vb.unifiedCert bi).foldl (fun a g => a + fEnt g) 0 =
      ∑ i ∈ (Finset.univ : Finset (Fin cert.gamEntries.size)).filter (fun i => (cert.gamEntries[i]).bktIdx == bi),
        fEnt (cert.gamEntries[i]) := by
    rw [foldl_rat_add_loc, zero_add]
    unfold activeGamEntries
    rw [show vb.unifiedCert.gamEntries = cert.gamEntries from hSV.unified_gam_eq]
    rw [← Array.toList_map, show cert.gamEntries.toList = (List.finRange cert.gamEntries.size).map (fun i => cert.gamEntries[i]) by
      apply List.ext_getElem (by simp) (fun i _ _ => by simp)]
    simp only [List.filter_map, List.map_map, Function.comp_def, Array.toList_map]
    rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
    congr 1; ext i; simp
  rw [show (sb.bktGams.getD bi []).foldl (fun a gi =>
      let gm := sb.gamMeta.getD gi default
      a + (mkRat (-4) 1) * (M0Q * M0Q) * gm.B0k * mkRat gm.gInt cert.hd.den.toNat) (mkRat 0 1) =
      (sb.bktGams.getD bi []).foldl (fun a gi => a + fIdx gi) (mkRat 0 1) from rfl,
    show (activeGamEntries vb.unifiedCert bi).foldl
      (fun a g => a + (-4) * M0Q ^ 2 * (gamEq8CoeffsQ vb.unifiedCert g).2.1 *
        gamFracQ vb.unifiedCert g) 0 =
      (activeGamEntries vb.unifiedCert bi).foldl (fun a g => a + fEnt g) 0 from rfl,
    hLhs, hRhs]
  refine Finset.sum_bij (fun gi hgi => ⟨gi, ((sb.gamMeta_spec.bktGams_mem_iff bi hbi gi).mp (List.mem_toFinset.mp hgi)).1⟩)
    (fun gi hgi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      exact ((sb.gamMeta_spec.bktGams_mem_iff bi hbi gi).mp (List.mem_toFinset.mp hgi)).2)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi
      exact ⟨i.val, List.mem_toFinset.mpr ((sb.gamMeta_spec.bktGams_mem_iff bi hbi i.val).mpr ⟨i.isLt, hi⟩), Fin.ext rfl⟩)
    (fun gi hgi => by
      have hMem := (sb.gamMeta_spec.bktGams_mem_iff bi hbi gi).mp (List.mem_toFinset.mp hgi)
      obtain ⟨row, _, _, hFindA, hMeta⟩ := sb.gamMeta_spec.gamMeta_at gi hMem.1
      dsimp only [fIdx, fEnt]; rw [hMeta]; dsimp only
      have hFindL : cert.eq8Rows.toList.find? (fun r => r.k == (cert.gamEntries[gi]'hMem.1).k) = some row := by
        rw [Array.find?_toList]
        exact hFindA
      have hB0 : mkRat row.b0Num cert.hd.eqDen.toNat =
          (gamEq8CoeffsQ vb.unifiedCert (cert.gamEntries[gi]'hMem.1)).2.1 := by
        unfold gamEq8CoeffsQ lookupEq8Row
        rw [show vb.unifiedCert.eq8Rows = cert.eq8Rows from hSV.unified_eq8_eq,
            show vb.unifiedCert.eqDen = cert.hd.eqDen from hSV.unified_eqDen_eq, hFindL]
        exact mkRat_eq_div_int _ sb.hd_eqDen_pos
      have hG : mkRat (cert.gamEntries[gi]'hMem.1).gInt cert.hd.den.toNat =
          gamFracQ vb.unifiedCert (cert.gamEntries[gi]'hMem.1) := by
        unfold gamFracQ
        rw [show vb.unifiedCert.den = cert.hd.den from hSV.unified_den_eq]
        exact mkRat_eq_div_int _ sb.hd_den_pos
      have hm4 : mkRat (-4) 1 = (-4 : ℚ) := by simp [Rat.mkRat_eq_div]
      rw [hm4, hB0, hG, ← pow_two]; rfl)

theorem noAdjZeroCoreEdge_of_fc200_guard
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    (hAux : checkK302AuxGuardsTight cert = true)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B)
    (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0) :
    cert.hd.fc200 = true → NoAdjZeroCoreEdge D hT S hCore hBnd := by
  intro hfc
  obtain ⟨he10, hOr⟩ := sb.hd_fc200_guard hfc
  have hFalse : e1Flag = false := by rw [← hE1, he10]; rfl
  subst hFalse
  rcases hOr with ⟨hac4, hac6⟩ | ⟨h2K, hgmc2, hgmt2⟩
  · have hBne16 : D.B ≠ 16 := by
      intro h16
      have hAuxS := hAux; unfold checkK302AuxGuardsTight at hAuxS
      simp only [Bool.and_eq_true, Bool.not_eq_true', hfc, hac4, hac6, hB, h16, beq_self_eq_true] at hAuxS
      simp at hAuxS
    exact noAdjZeroCoreEdge_of_noPockets_B_ne_16 D hT hReg S hCore hPockets hBnd (hC4 hac4) (hC6 hac6) hBne16
  · have hBgt : 2 * shellCount D ≤ D.B + 2 := by
      have hSum := sb.hd_sum; have hRegS := hReg.2.2.2; omega
    have hgMax2 : ∀ s ∈ ShellSites D, fanDegree D s ≤ 2 := fun s hs => by
      rw [S.shellSites_eq_union.1, ← S.deepShellSites_eq_union] at hs
      rcases Finset.mem_union.mp hs with hD | hP
      · exact (hgMaxCore s hD).trans hgmc2
      · exact (hgMaxTip s hP).trans hgmt2
    exact noAdjZeroCoreEdge_of_fc200_budget D hT hReg S hCore hBnd hBgt hgMax2

lemma gam_shifts_zero_of_empty_loc (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (hempty : cert.gamEntries.isEmpty = true) :
    activeGamEntries cert bi = [] ∧
    (∀ isY, gamSddShiftsQ cert bi isY = (0, 0, 0)) ∧
    (∀ isY g a_i, gamSoPortShiftsQ cert bi isY g a_i = (0, 0)) ∧
    (∀ isY, gamSoZeroPortShiftQ cert bi isY = 0) ∧
    (∀ sj, gamSectorLShiftQ cert bi sj = 0) ∧
    (∀ isY a_i, gamPortArcLShiftQ cert bi isY a_i = 0) ∧
    gamFirstSectorRadShiftQ cert bi = 0 ∧
    (∀ isY g a_i, gamPortRadShiftsQ cert bi b isY g a_i = (0, 0)) ∧
    gamBaseConstQ cert bi = 0 := by
  have hL : cert.gamEntries.toList = [] := by
    have := Array.isEmpty_iff.mp hempty; simp [this]
  have hAct : activeGamEntries cert bi = [] := by
    unfold activeGamEntries; simp [hL]
  exact ⟨hAct,
    fun _ => by unfold gamSddShiftsQ; simp [hAct],
    fun _ _ _ => by unfold gamSoPortShiftsQ; simp [hAct],
    fun _ => by unfold gamSoZeroPortShiftQ; simp [hAct],
    fun _ => by unfold gamSectorLShiftQ; simp [hAct],
    fun _ _ => by unfold gamPortArcLShiftQ; simp [hAct],
    by unfold gamFirstSectorRadShiftQ; simp [hAct],
    fun _ _ _ => by unfold gamPortRadShiftsQ; simp [hAct],
    by unfold gamBaseConstQ; simp [hAct]⟩

lemma d2_dual_weights_congr_gam
    (cert1 cert2 : D2BundleCert) (_hB : cert1.B = cert2.B) (hK : cert1.K = cert2.K)
    (hGmc : cert1.gMaxCore = cert2.gMaxCore) (hGmt : cert1.gMaxTip = cert2.gMaxTip)
    (hGmm : cert1.gMinMax = cert2.gMinMax) (hAc4 : cert1.allowC4 = cert2.allowC4)
    (hAc6 : cert1.allowC6 = cert2.allowC6) (_hE1 : cert1.e1Flag = cert2.e1Flag)
    (hFl : cert1.flags = cert2.flags) :
    (∀ (b : D2Bucket) (sj : Bool) (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice),
      d2StepAdmissible cert1 b sj src gNxt ch ↔ d2StepAdmissible cert2 b sj src gNxt ch) ∧
    (∀ (bi1 bi2 : Nat) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (k : Nat) (hk : k ≤ a),
      walkNode cert1 bi1 b sj a gNxt ch k hk = walkNode cert2 bi2 b sj a gNxt ch k hk) ∧
    (∀ (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (eP eN : D2EndState) (r : Fin a),
      stepRimEntries cert1 b sj a gNxt ch eP eN r = stepRimEntries cert2 b sj a gNxt ch eP eN r) ∧
    (∀ (b : D2Bucket) (T : D2DualTable), buildD2BasePiAngleNum cert1 b T = buildD2BasePiAngleNum cert2 b T) := by
  have hAdm : ∀ b sj src gNxt ch, d2StepAdmissible cert1 b sj src gNxt ch ↔ d2StepAdmissible cert2 b sj src gNxt ch := by
    intro b sj src gNxt ch
    cases src <;> unfold d2StepAdmissible <;> simp only [hK, hGmc, hGmt, hAc4, hAc6]
  have hDstEq : ∀ bi1 bi2 b sj src gNxt ch,
      (buildD2StepSpec cert1 bi1 b sj src gNxt ch).dst = (buildD2StepSpec cert2 bi2 b sj src gNxt ch).dst := by
    intro bi1 bi2 b sj src gNxt ch
    unfold buildD2StepSpec
    cases src <;> cases ch <;> simp only [hFl, hGmm]
  have hWalk : ∀ bi1 bi2 b sj a gNxt ch k hk, walkNode cert1 bi1 b sj a gNxt ch k hk = walkNode cert2 bi2 b sj a gNxt ch k hk := by
    intro bi1 bi2 b sj a gNxt ch k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; unfold walkNode; dsimp only; rw [ih (by omega), hDstEq]
  refine ⟨hAdm, hWalk,
    fun b sj a gNxt ch eP eN r => by
      unfold stepRimEntries stepRimCoreEntry stepBlkOL stepBlkOR
      simp only [hFl],
    fun b T => by unfold buildD2BasePiAngleNum; simp only [hFl]⟩


end DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment
