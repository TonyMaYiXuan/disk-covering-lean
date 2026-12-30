module

public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapEdgeGroups
public import DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapEdgeGroups

@[expose] public section

/-!
Geometric and cutoff edge closures for `FlowDuality.OneCapDispatch` (`a = 1`, `N = 30`):

1. **Section 1 — Generalized `short_sep` (`kF` faces) & `hNoCm4B16_of_long_deg5`**:
   - `checkCm4B16Row` / `cm4B16Row_ok` (`decide +kernel`): certifies `n = 13, fRem = 37, τ = 88/100`
     (`13 * h(dl) + ellM(τ) > 37 * A0`, margin `+0.431`).
   - `short_sep_cap_excluded_of_telescope_kF`: abstracts
     `FlowDuality.ZeroCapEdgeGroups.short_sep_cap_excluded_of_telescope` to any `kF`-face telescoping cap
     (`fanF.card = kF`, `D.faces.card - kF ≤ fRem`).
   - `hNoCm4B16_of_long_deg5`: proves `fanDegree D x = 2` on `m = 30, B = 16, a = 1`,
     unconditionally excluding `cm4LeftEar` / `cm4RightEar` (via
     `b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover`) and `cm4Deg5` with `dCap ≤ 88/100`
     (via `cm4B16Row_ok` + `threeEdgeH_convexOn` + `ellMFn_tangent_le`), honestly isolating
     `cm4Deg5` with `88/100 < chainPolarSpan D 3 lf.k0` (where even tightly coupled
     16-edge footprint bounds reach `-0.1346 < 0`, and no `BFull = 16, kind = 103` slice exists
     in `k4BunPayloads`).

2. **Section 2 — Unified `a = 1, e2 = 0` excised-arc telescope & fan bounds**:
   - `excised_arc_sector_face_telescope_a1`: handles ALL four block kinds
     (`.ordinary`, `.singleEar`, `.leaf4`, `.leaf4Cm4`) in one telescoping identity.
   - `a1_excised_fan_bounds`: **unconditional** on `m = 30, B ∈ {17, 18}, e2 = 0`:
     - non-leaf fan: `fan.fanBnds.length ≤ max 3 (fanDegree D s)` (covers `gMax = 4` and
       `s1gMax ∈ {3, 4}` on `kind ∈ {101, 103}` and `e1 ∈ {0, 1, 2}`);
     - `.leaf4` fan: `fan.fanBnds.length ≤ 3` (so `gL + gR ≤ 2 ≤ 4 = gLpMax`);
     - `.leaf4Cm4` fan: `fan.fanBnds.length ≤ 1` (so `gL + gR = 0 = gLpMax`, closing all `21/21`
       `kind = 103` slices via `short_sep` rows `(13, 35)` at `B = 17` and `(14, 34)` at `B = 18`!).
   - `a1_canon_fan_g3_bounds`: bridges `a1_excised_fan_bounds` directly into the three
     `core_g_le` / `core_gLp_le` / `singlePocket_g_le` fields of `K4A1ResidualSliceCutoffs`
     and `K4SliceParamBoundsA1`.

3. **Section 3 — `hLeafKind101` (`kind = 103` reroute on `EmbeddedLeafInDoublePocketCase`)**:
   - `hLeafKind101_of_parity_c2`: proves `fanDegree D x = 2` on `EmbeddedLeafInDoublePocketCase D`
     with `2 ≤ deepCount D` from `(hParity, hMatchesC2Patch, hCm4B16Long)` by excluding
     `fanDegree D x ≠ 2` via `fd[196, 197, 199, 200]` (`kind = 103, maxC2 = 0`) at `B ∈ {17, 18}`
     and `hNoCm4B16_of_long_deg5` at `B = 16`.

4. **Section 4 — End-to-end closures of `#3 k4A1SliceClosed` and `#5 a1ExcisedClose`**:
   - `k4A1SliceClosed_edge_final`: closes `k4A1SliceClosed` depending ONLY on
     `(hParity, hB17D1OpenChain, hCm4B16Long)` (eliminates `hE1OrCm4Cutoffs` completely,
     including rerouting `e1 > 0, s1gMax = 3, maxTipFanDegree D = 4` into `fd[215,216,218,219]`).
   - `a1ExcisedClose_edge_final`: closes `a1ExcisedClose` depending ONLY on
     `(hParity, hMatchesC2Patch, hCm4B16Long)` (eliminates `hLeafKind101` on `B ∈ {17, 18}`
     and `hE1ExcisedG` completely, closing all `8/17` `e1 > 0` excised entries).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapEdgeBounds

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices directedEdges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath (following_edges)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (boundary_face_directed)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget Q0_gt_four upperRadius_pos upperRadius_lt_one)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount face_count_euler adjacent_of_face interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (residual_graph_conservation a0Iv a0Iv_contains)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea
   scaledSectorArea_eq_half_cross lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order
   lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq chordSq_eq_cos)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real S_ne_zero_real)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv threeEdgeH hasDerivAt_threeEdgeH)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerPrev ownerStep ownerNext_ownerPrev chainPolarSpan alphaMax_Q0_eq
   scaledFootprintHalfAngle_mem sqDist_div_U_sq_eq_chordSq
   scaled_consecutive_owner_sqDist_lt scaled_two_step_sqDist_lt
   scaled_voronoiAdjacent_sqDist_lt)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (boundaryPrev_eq_ownerPrev)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites singlePocketSites
   singlePocketCount doublePocketEdges doublePocketCount DeepSites_subset_interior
   boundaryShift boundaryPrev boundaryShift_zero boundaryShift_one boundaryShift_add
   boundaryShift_eq_iff boundaryEdgeFace boundaryEdgeFace_val boundaryEdgeFace_unique
   boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeApex boundaryEdgeApex_spec shellBoundaryEdges
   seven_le_boundary disjoint_boundary_shell disjoint_shell_deep
   isRawOOOEars rawOOOEars_face_val singleEarIndices)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (PhysicalLeaf3Step attachedLeafActiveB0 attachedLeaf_classify
   directedBoundaryOf outsideFaces_scaled_area_eq)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainBox extractDomainPoint gReqByB
   maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family PadParams dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4CorridorStep isLeafBlock isQuadBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (PhysicalLeaf4 K4ExcisedComplex K4ExcisionBlock checkK4Slice_full_guards)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketSites
   survivingSinglePocketCount survivingDoublePocketEdges survivingDoublePocketCount
   survivingDoublePocketSites excisedInteriorSites excisedInteriorSites_inter_shell
   blockLeafParent blockBackingFace blockBackingApex blockBackingFace_spec
   excised_outer_fan_structure extractExcisedPatchData extractExcisedCoreStep
   K4No00Guard K4ExcisedWellFormed ExcisedCoreBlockCover K4CorridorFaceLengths
   Leaf4Cm4WellFormed)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2VerifiedCache K2CacheVerified SliceEnv K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineShardPayloads checkK4OnlineSliceEnv_checkK4Slice
   checkK4OnlineSliceEnv_complete materializeK4SliceCert onlineAutomatonSchema)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised k4Online_slice_excluded_of_excised
   checkK4OnlineShardPayloads_bundle_ok excisedComplexWithPad)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard checkRawSliceWitnessGuards_of_bundlePayload
   K4LeafKindMatchesCert K4LeafExcisionStable K4ExcisedClosureData
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   corridorDecompWithPad witnessPadParamsOf
   onlineWitnessDualPriceData excisedComplexWithPad_zeroFootprintBalance_of_cm4
   k4Witness_balance_and_compat_of_keyLabelingDM sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hdPos_of_cover hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   canonicalizeCorridorDecomp_sameCert_counts_gThr checkK4Slice_no00_false)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (checkK4BundlePayloadAllGuards_of_shard initSliceEnv_no00_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator FlowShardVerified)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (q30Iv m30Iv alpha30Iv asin2MIv m30Iv_contains alpha30Iv_contains
   ownerFnIv checkShortSepSingleCaps checkShortSepSingleCaps_ok)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (ownerFnIv_sound ellMValDerIv_sound ellMFn ellMDeriv ellMFn_tangent_le
   radial_descent_ellM heron_two_edge_cap_bound threeEdgeH_convexOn
   threeEdgeH_le_scaledSectorArea convex_tangent_le
   scaledFaceArea_div_U_sq_lt_A0 asin2MIv_contains chainPolarSpan_angle_identity
   angle_dlen4_two_edge_cap_excluded unconditional_maxFanDegree_le_gReqByB
   dddFaceCount_le_fMaxPlanarNonOuterplanar)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover noP3_pureShell_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch (EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting (excisedPureShell)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc decodeFdBundlePair
   actualK4AllShardGuards)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
  (actualK4_hK2 all_20_a1ParamGuards_ok sMinOneA1Pairs)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
  (tauIntCovers_of_loc k4ShardOnlineOk_of_parity)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (FdSliceRouteEntry embeddedLeafTargetTable excisedDomainPoint)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
  (K4SliceParamBoundsA1 K4CorridorGeomDataA1
   k4LeafKindMatchesCert_of_a1_classify leaf4Cm4WellFormed_of_excisedClosureData
   noP3_a1_of_m30 no00_a1_of_false k4AutoParamsDomain_a1 k4OnlineKeyLabeling_a1)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
  (deepBranchCount_zero_tauAll_and_idx_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
  (checkA1SliceFullProfile a1FullProfile_of_loc a1_ddZero_of_fHi_pos
   a1_degMax_7_of_b17_e1_2 a1_degMin_5_of_b17_e1_2_dge2
   a1_maxTipFanDegree_le_three_of_c1_eq_one_cover
   canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr
   canonicalizeCorridorDecomp_geomDataA1
   k4_slice_payload_final_closed_a1)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
  (a1_shellCount_eq_nine_singlePocket_le_one
   a1_d1_kind103_fd196_5_deg_bounds a1_d1_b17_deg_ge_six_of_c2_zero
   embeddedLeafLive10Table embeddedLeafG4Table
   embeddedLeafLive10Table_ok embeddedLeafG4Table_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
  (a1_d1_all_14_degD1_bounds a1_core_not_singlePocket
   a1_e0_core_and_tip_sig_le_fanDegree
   a1_survivingSinglePocket_subset_singlePocket
   a1_d2_intCore_domain_and_dddOpt_closed
   attachedLeaf_fanDeg_one_implies_singleEar_pos
   excisedDomainPointWithTip)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
  (a1FullProfile_common_pub a1_m_eq_30_of_box a1_shellCount_ge_nine_of_m30
   a1_maxTipFanDegree_le_three_of_K_eq_nine a1_match_counts_of_box
   a1_sMin0_g4_reroute_pairs_ok a1_kind101_dge2_s0_partition_ok isLive101Dge2S0
   a1KindRerouteTable a1D1SlotList a1FHiOf a1DegMinOf checkA1KindSlot
   a1_kind_reroute_table_ok a1_d1_slots_ok a1_kind_reroute_fhi_ok
   a1DefaultMatchBox a1MatchBoxFor mem_a1MatchBoxFor mem_a1DefaultMatchBox
   a1_dge2_kind_matched_slice a1_e0_sig_le_fanDegree_auto
   embeddedLeaf_of_excised_hyp excised17_meta_ok)

open scoped BigOperators Classical

/-! ## Section 1: Generalized `short_sep` (`kF` faces) & Unconditional `hNoCm4B16` -/

private theorem scaleNat_contains_a1e (n : ℕ) {a : FixedIv} {x : ℝ} (ha : a.Contains x) :
    (FixedIv.scaleInt (n : Int) a).Contains ((n : ℝ) * x) := by
  simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (n : Int) ha

private theorem fixedIv_lt_of_hi_lt_lo_a1e {a b : FixedIv} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hlt : a.hi < b.lo) : x < y :=
  lt_of_le_of_lt ha.2 <| lt_of_lt_of_le
    (div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real) hb.1

private theorem threeEdgeH_tangent_at_gap_a1e {dlV cVal : ℝ}
    (hdl_pos : 0 < dlV) (hdl_lt : dlV < 2 * Real.arcsin upperRadius)
    (hc_le : cVal ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
      (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)))
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius) (j : Fin D.B) :
    threeEdgeH upperRadius dlV -
      ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
        (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV +
      cVal * scaledPolarGap D j ≤ scaledSectorArea D j / upperRadius ^ 2 := by
  have hd_pos := (lemma_B4_ccw_order D hU).2.2.1 j
  have hd_le : scaledPolarGap D j ≤ 2 * Real.arcsin upperRadius := by
    have hb3 := (lemma_B3_scaled D hU j).2
    have h1 := (scaledFootprintHalfAngle_mem D hU j).2
    have h2 := (scaledFootprintHalfAngle_mem D hU (D.boundary.next j)).2
    rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
  have hsin : Real.sin (dlV / 2) < upperRadius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith only [hdl_pos, Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) (by linarith only [hdl_lt] : dlV / 2 < Real.arcsin upperRadius)
    rwa [Real.sin_arcsin (by linarith only [upperRadius_lt_one, upperRadius_pos]) upperRadius_lt_one.le] at h
  have hnn : 0 ≤ Real.sin (dlV / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hdl_pos])
    (by linarith only [hdl_lt, Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos])
  have htan := convex_tangent_le threeEdgeH_convexOn ⟨hdl_pos, hdl_lt⟩
    (hasDerivAt_threeEdgeH upperRadius_pos.ne' (by nlinarith only [hsin, hnn]))
    ⟨hd_pos.le, hd_le⟩
  have hsec := threeEdgeH_le_scaledSectorArea D hU j
  have hmc := mul_le_mul_of_nonneg_right hc_le hd_pos.le
  linarith only [htan, hsec, hmc]

private theorem ownerStep_eq_boundaryShift_a1e (D : RadialStrictVoronoiCover 30 radius)
    (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
  induction t with
  | zero => simp [ownerStep, boundaryShift_zero]
  | succ t ih =>
    have hstep : ownerStep D (t + 1) x = D.boundary.next (ownerStep D t x) :=
      Function.iterate_succ_apply' D.boundary.next t x
    rw [hstep, ih, ← boundaryShift_add, boundaryShift_one]

private theorem owner_ne_next_a1e (D : RadialStrictVoronoiCover 30 radius)
    (hB4 : 4 ≤ D.B) (k : Fin D.B) :
    k ≠ D.boundary.next k := by
  intro h
  have h01 : boundaryShift D k 0 = boundaryShift D k 1 := by
    rw [boundaryShift_zero, boundaryShift_one]; exact h
  have := (boundaryShift_eq_iff D k (by omega : 0 < D.B) (by omega : 1 < D.B)).mp h01
  omega

private theorem boundary_four_distinct_a1e (D : RadialStrictVoronoiCover 30 radius)
    (hB4 : 4 ≤ D.B) (k : Fin D.B) :
    k ≠ D.boundary.next k ∧
    k ≠ ownerStep D 2 k ∧
    k ≠ ownerStep D 3 k ∧
    D.boundary.next k ≠ ownerStep D 2 k ∧
    D.boundary.next k ≠ ownerStep D 3 k ∧
    ownerStep D 2 k ≠ ownerStep D 3 k := by
  have heq : ∀ a b, a < D.B → b < D.B → ownerStep D a k = ownerStep D b k → a = b := by
    intro a b ha hb h
    rw [ownerStep_eq_boundaryShift_a1e, ownerStep_eq_boundaryShift_a1e] at h
    exact (boundaryShift_eq_iff D k ha hb).mp h
  refine ⟨fun h => by have := heq 0 1 (by omega) (by omega) h; omega,
          fun h => by have := heq 0 2 (by omega) (by omega) h; omega,
          fun h => by have := heq 0 3 (by omega) (by omega) h; omega,
          fun h => by have := heq 1 2 (by omega) (by omega) h; omega,
          fun h => by have := heq 1 3 (by omega) (by omega) h; omega,
          fun h => by have := heq 2 3 (by omega) (by omega) h; omega⟩

private theorem cross_sum_of_dir_a1e (D : RadialStrictVoronoiCover 30 radius) (S : Finset D.Face) :
    (∑ f ∈ S, scaledFaceArea D f) =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 := by
  have h := outsideFaces_scaled_area_eq D S
  have htel := lemma_B5_area_telescoping D
  have hpart : (Finset.univ : Finset D.Face) = (Finset.univ \ S) ∪ S :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ S)).symm
  have hu2 := sq_pos_of_pos upperRadius_pos
  have htot : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, ← hpart, ← Finset.sum_div, ← Finset.sum_div, htel]
  have h1 : (∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2 =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) /
        (2 * upperRadius ^ 2) := by
    rw [Finset.sum_div, Finset.sum_div]
    have hsub : (∑ e ∈ directedBoundaryOf D S,
        cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
        (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) /
          (2 * upperRadius ^ 2) := by rw [Finset.sum_div]
    linarith [htot, h, hsub]
  have hmul := congrArg (· * upperRadius ^ 2) h1
  have hL : (∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2 * upperRadius ^ 2 =
      ∑ f ∈ S, scaledFaceArea D f := div_mul_cancel₀ _ hu2.ne'
  have hR : (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) /
      (2 * upperRadius ^ 2) * upperRadius ^ 2 =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 := by
    have hu : upperRadius ^ 2 ≠ 0 := hu2.ne'
    field_simp [hu]
    exact mul_div_cancel_right₀ _ upperRadius_pos.ne'
  rw [hL, hR] at hmul; exact hmul

/-- Generalization of `FlowDuality.ZeroCapEdgeGroups.short_sep_cap_excluded_of_telescope` to any
`kF`-face telescoping cap (`fanF.card = kF`, `D.faces.card - kF ≤ fRem`). -/
theorem short_sep_cap_excluded_of_telescope_kF (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} {a : Fin D.B} {L kF n fRem : ℕ}
    (hL1 : 1 ≤ L) (hLB : L < D.B) (hn_eq : n = D.B - L) (hf_le : D.faces.card - kF ≤ fRem)
    (ha_adj : VoronoiAdjacent D.center s (D.boundary.owner a))
    (hb_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D L a)))
    (hshort : chainPolarSpan D L a < 2 * Real.arcsin (2 / M0))
    (fanF : Finset D.Face) (hfanF_card : fanF.card = kF)
    (htel : (∑ j : Fin L, scaledSectorArea D (ownerStep D j.val a)) -
        (∑ f ∈ fanF, scaledFaceArea D f) =
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2)
    {tauN gN gD : Int}
    (hRow : (n, fRem, tauN, gN, gD) ∈
      ([(12, 38, 1169837685, 1, 2), (13, 35, 1146511781, 7, 10),
        (14, 34, 1128410974, 3, 20), (15, 33, 1113647128, 1, 5)] : List (Nat × Nat × Int × Int × Int))) :
    False := by
  have hchk := checkShortSepSingleCaps_ok
  unfold checkShortSepSingleCaps at hchk
  have hrowOk := List.all_eq_true.mp hchk (n, fRem, tauN, gN, gD) hRow
  clear hchk
  dsimp only at hrowOk
  set cutIv := FixedIv.ofFrac 71 125
  set twoAsin2M := FixedIv.scaleInt 2 asin2MIv
  set m2 := FixedIv.sq m30Iv
  set sinCut := FixedIv.sin cutIv
  set tauIv := FixedIv.ofFrac tauN 1000000000
  set dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) (n : Int)
  generalize hown : ownerFnIv q30Iv dlIv = ownRes at hrowOk
  cases ownRes with
  | none => simp only at hrowOk; cases hrowOk
  | some q4 =>
    rcases q4 with ⟨_, _, hvIv, hpIv⟩
    generalize hell : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv tauIv = ellRes at hrowOk
    cases ellRes with
    | none => simp only at hrowOk; cases hrowOk
    | some evp =>
      rcases evp with ⟨evIv, epIv⟩
      dsimp only at hrowOk
      set cLo := min hpIv.lo epIv.lo
      by_cases hbad : (cLo ≤ 0 || tauIv.lo ≤ cutIv.hi || twoAsin2M.lo ≤ tauIv.hi) = true
      · rw [ite_eq_left hbad] at hrowOk; cases hrowOk
      rw [ite_eq_right hbad] at hrowOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrowOk
      have hparams : 12 ≤ n ∧ 0 < gN ∧ 0 < gD := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
        rcases hRow with ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ |
          ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ <;> decide
      let fanE : Finset (Fin D.B) := Finset.univ.image (fun j : Fin L => ownerStep D j.val a)
      let remE : Finset (Fin D.B) := Finset.univ \ fanE
      have hinj_e : Set.InjOn (fun j : Fin L => ownerStep D j.val a)
          ((Finset.univ : Finset (Fin L)) : Set (Fin L)) := fun i _ j _ h => by
        dsimp only at h; rw [ownerStep_eq_boundaryShift_a1e, ownerStep_eq_boundaryShift_a1e] at h
        exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
      have hfanE_card : fanE.card = L := by
        unfold fanE; rw [Finset.card_image_of_injOn hinj_e]; simp
      have hremE_card : remE.card = n := by
        unfold remE
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hfanE_card]; omega
      have hF_rem_le : (Finset.univ \ fanF : Finset D.Face).card ≤ fRem := by
        have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, hfanF_card]
        omega
      have hgeom_cap : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
          (cross (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
          orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2) / upperRadius ^ 2 ≤
          (fRem : ℝ) * A0 := by
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and,
            true_iff]; exact em' _
        have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ fanF) ∪ fanF := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and,
            true_iff]; exact em' _
        have hsec_fan : (∑ j ∈ fanE, scaledSectorArea D j) =
            ∑ j : Fin L, scaledSectorArea D (ownerStep D j.val a) := by
          unfold fanE; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
        have hdiff_eq : (∑ j ∈ remE, scaledSectorArea D j) +
            (cross (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
            orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2) =
            ∑ f ∈ Finset.univ \ fanF, scaledFaceArea D f := by
          have hB5 := lemma_B5_area_telescoping D
          rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hsec_fan] at hB5
          rw [hpartF, Finset.sum_union disjoint_sdiff_self_left] at hB5
          linarith only [hB5, htel]
        rw [← add_div, hdiff_eq, Finset.sum_div]
        calc
          _ ≤ ∑ _ ∈ Finset.univ \ fanF, A0 :=
            Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
          _ = ((Finset.univ \ fanF : Finset D.Face).card : ℝ) * A0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (fRem : ℝ) * A0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hF_rem_le) A0_pos.le
      set dCap := chainPolarSpan D L a
      have hdCap_pos : 0 < dCap := by
        unfold dCap chainPolarSpan
        exact Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hrem_sum : (∑ j ∈ remE, scaledPolarGap D j) = 2 * Real.pi - dCap := by
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and,
            true_iff]; exact em' _
        have hfan_sum : (∑ j ∈ fanE, scaledPolarGap D j) = dCap := by
          unfold fanE dCap chainPolarSpan; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
        have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
        rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hfan_sum] at h2pi; linarith
      set p0 := scaledCenter D (D.boundary.owner a)
      set pG := scaledCenter D (D.boundary.owner (ownerStep D L a))
      set r1 := scaledNormRadius D (D.boundary.owner a)
      set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D L a))
      have hr1 := lemma_B1_radial_band D hT.1 a
      have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D L a)
      have hid := chainPolarSpan_angle_identity D hT.1 a (r := L) (by omega)
      have h2a2M_lt_pi : 2 * Real.arcsin (2 / M0) < Real.pi := by
        have h1 := asin2MIv_contains.2
        have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
        have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
        push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
        linarith [Real.pi_gt_three]
      have hang_eq : angle p0 pG = dCap := by
        have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
      have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin dCap := by
        rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]
        field_simp [upperRadius_pos.ne']; ring
      have hheron := heron_two_edge_cap_bound upperRadius_pos
        (scaled_voronoiAdjacent_sqDist_lt D hT.1 ha_adj).le
        (scaled_voronoiAdjacent_sqDist_lt D hT.1 hb_adj).le
      have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) =
          ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 := by
        have h := sqDist_div_U_sq_eq_chordSq p0 pG
        rw [hang_eq, chordSq_eq_cos] at h
        have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by ring
        rw [h4, h]; dsimp only [r1, r2, p0, pG, scaledNormRadius]; ring
      have hz_lt4 : ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 < 4 := by
        have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
        rw [← hz_eq, div_lt_iff₀ hu4]
        linarith [scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj]
      have hcap_ge_raw : (1 / 2) * r1 * r2 * Real.sin dCap -
          Real.sqrt ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) *
            (4 - ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4)) ≤
          (cross p0 pG / 2 - orient (scaledCenter D s) p0 pG / 2) / upperRadius ^ 2 := by
        rw [sub_div, hcr_eq, ← hz_eq]
        have habs := le_abs_self (orient (scaledCenter D s) p0 pG)
        have hdiv : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 ≤
            |orient (scaledCenter D s) p0 pG| / (2 * upperRadius ^ 2) := by
          have : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 =
              orient (scaledCenter D s) p0 pG / (2 * upperRadius ^ 2) := by ring
          rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
        linarith [hheron]
      by_cases hd_ge : (71 / 125 : ℝ) ≤ dCap
      · have hell_ge := (radial_descent_ellM hr1.1.le hr1.2.le hr2.1.le hr2.2.le hd_ge hshort hz_lt4).trans hcap_ge_raw
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        set tauV : ℝ := (tauN : ℝ) / 1000000000
        set dlV : ℝ := (2 * Real.pi - tauV) / (n : ℝ)
        have htauC : tauIv.Contains tauV := FixedIv.ofFrac_contains (by decide)
        have hdlC : dlIv.Contains dlV := by
          have h := FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
            (FixedIv.sub_contains FixedIv.twoPi_contains htauC)
          simpa only [Int.cast_natCast] using h
        have htau_ge : (71 / 125 : ℝ) < tauV := by
          have h1 := (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)).2
          have hlt : (cutIv.hi : ℝ) / (S : ℝ) < (tauIv.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hbad.1.2) S_pos_real
          exact lt_of_le_of_lt h1 (hlt.trans_le htauC.1)
        have htau_lt : tauV < 2 * Real.arcsin (2 / M0) := by
          have h1 : (tauIv.hi : ℝ) / (S : ℝ) < (twoAsin2M.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hbad.2) S_pos_real
          have h2 : twoAsin2M.Contains (2 * Real.arcsin (2 / M0)) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 asin2MIv_contains
          exact lt_of_le_of_lt htauC.2 (h1.trans_le h2.1)
        have hdl_pos : 0 < dlV := by
          dsimp only [dlV]
          exact div_pos (by linarith [htau_lt, h2a2M_lt_pi]) (by exact_mod_cast (show 0 < n by omega))
        have hdl_lt : dlV < 2 * Real.arcsin upperRadius := by
          have htau_gt11 : (111 / 100 : ℝ) < tauV := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
            dsimp only [tauV]
            rcases hRow with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ |
              ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ <;> norm_num
          have h2a := alpha30Iv_contains.1
          have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
          have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
          have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hparams.1
          have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
          dsimp only [dlV]; rw [div_lt_iff₀ (by linarith)]; nlinarith
        obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
        obtain ⟨hevC, hepC⟩ := ellMValDerIv_sound hell htauC
        clear hown hell
        set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
        have hc_le_hp : cVal ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) := by
          have h1 : (cLo : ℝ) / (S : ℝ) ≤ (hpIv.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpIv.lo epIv.lo)) S_pos_real.le
          have hring : (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
              (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) := by ring
          rw [hring]; exact h1.trans hhpC.1
        have hc_le_ep : cVal ≤ ellMDeriv tauV :=
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hpIv.lo epIv.lo)) S_pos_real.le).trans hepC.1
        have hrem_lb : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            cVal * (2 * Real.pi - dCap) ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
          rw [← hrem_sum, Finset.mul_sum, Finset.sum_div]
          have hconst : (n : ℝ) * (threeEdgeH upperRadius dlV -
              ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) =
              ∑ _ ∈ remE, (threeEdgeH upperRadius dlV -
                ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                  (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) := by
            rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
          rw [hconst, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap_a1e hdl_pos hdl_lt hc_le_hp D hT.1 j
        have hcap_tan := ellMFn_tangent_le ⟨htau_ge, htau_lt⟩ ⟨hd_ge, hshort⟩
        have hcap_lb : ellMFn tauV - ellMDeriv tauV * tauV + cVal * dCap ≤ ellMFn dCap := by
          have hmc := mul_le_mul_of_nonneg_right hc_le_ep hdCap_pos.le
          linarith only [hcap_tan, hmc]
        have htot_le : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            (ellMFn tauV - ellMDeriv tauV * tauV) + 2 * Real.pi * cVal ≤ (fRem : ℝ) * A0 := by
          have hpi_eq : cVal * (2 * Real.pi - dCap) + cVal * dCap = 2 * Real.pi * cVal := by ring
          linarith only [hgeom_cap, hrem_lb, hell_ge, hcap_lb, hpi_eq]
        have hhpC' : hpIv.Contains ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) := by
          rw [show (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
            (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) by ring]
          exact hhpC
        have hscN := scaleNat_contains_a1e n (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdlC))
        have hlowC := FixedIv.add_contains
          (FixedIv.add_contains hscN (FixedIv.sub_contains hevC (FixedIv.mul_contains hepC htauC)))
          (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo))
        have hgapC := FixedIv.sub_contains hlowC (scaleNat_contains_a1e fRem a0Iv_contains)
        have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) :=
          FixedIv.ofFrac_contains hparams.2.2.ne'
        have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) :=
          div_pos (Int.cast_pos.mpr hparams.2.1) (Int.cast_pos.mpr hparams.2.2)
        have hstrict := fixedIv_lt_of_hi_lt_lo_a1e hgC hgapC hrowOk.1
        linarith only [htot_le, hg_pos, hstrict]
      · push Not at hd_ge
        have hlowOk := hrowOk.2
        clear hown hell hbad hrowOk
        by_cases h1213 : n = 12 ∨ n = 13
        · have hb : (n == 12 || n == 13) = true := by rcases h1213 with rfl | rfl <;> decide
          rw [hb] at hlowOk
          simp only [↓reduceIte, decide_eq_true_eq] at hlowOk
          have hsubC : (FixedIv.sub (FixedIv.sub FixedIv.twoPi
              (FixedIv.scaleInt (2 * n : Int) alpha30Iv)) cutIv).Contains
              (2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125) := by
            have h2n : (FixedIv.scaleInt (2 * n : Int) alpha30Iv).Contains
                ((2 * n : ℝ) * Real.arcsin upperRadius) := by
              have h := FixedIv.scaleInt_contains (2 * n : Int) alpha30Iv_contains
              simpa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
            exact FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains h2n)
              (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide))
          have hgt0 : 0 < 2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125 :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast hlowOk) S_pos_real) hsubC.1
          have hrem_le : 2 * Real.pi - dCap ≤ (n : ℝ) * (2 * Real.arcsin upperRadius) := by
            rw [← hrem_sum]
            calc _ ≤ ∑ _ ∈ remE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => by
                  have hb3 := (lemma_B3_scaled D hT.1 j).2
                  have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
                  have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
                  rw [alphaMax_Q0_eq] at h1 h2; linarith
              _ = (n : ℝ) * (2 * Real.arcsin upperRadius) := by
                rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
          linarith
        · have hb : (n == 12 || n == 13) = false := by
            have h1 : n ≠ 12 := fun h => h1213 (Or.inl h)
            have h2 : n ≠ 13 := fun h => h1213 (Or.inr h)
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
          rw [hb] at hlowOk
          simp only [Bool.false_eq_true, ↓reduceIte] at hlowOk
          set dLowIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi cutIv) (n : Int)
          cases hownL : ownerFnIv q30Iv dLowIv with
          | none => rw [hownL] at hlowOk; cases hlowOk
          | some q4L =>
            rcases q4L with ⟨_, _, hLowIv, hpLowIv⟩
            rw [hownL] at hlowOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlowOk
            have hn14 : 14 ≤ n := by
              have := hparams.1
              have h1 : n ≠ 12 := fun h => h1213 (Or.inl h)
              have h2 : n ≠ 13 := fun h => h1213 (Or.inr h)
              omega
            set dLow : ℝ := (2 * Real.pi - 71 / 125) / (n : ℝ)
            have hcutC : cutIv.Contains (71 / 125 : ℝ) := by
              simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)
            have hdLowC : dLowIv.Contains dLow := by
              have h := FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
                (FixedIv.sub_contains FixedIv.twoPi_contains hcutC)
              simpa only [Int.cast_natCast] using h
            have hdLow_pos : 0 < dLow := by
              dsimp only [dLow]
              exact div_pos (by linarith only [Real.pi_gt_three]) (by exact_mod_cast (show 0 < n by omega))
            have hdLow_lt : dLow < 2 * Real.arcsin upperRadius := by
              have h2a := alpha30Iv_contains.1
              have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
              have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
              push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
              have hn14R : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn14
              have hpi : Real.pi < 31416 / 10000 := by linarith only [Real.pi_lt_d4]
              dsimp only [dLow]; rw [div_lt_iff₀ (by linarith only [hn14R])]
              nlinarith only [h2a, hdiv, hn14R, hpi]
            obtain ⟨_, _, hhLC, hhpLC, _⟩ := ownerFnIv_sound hownL hdLowC
            clear hownL
            have hhpLC' : hpLowIv.Contains ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) := by
              rw [show (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2)) =
                (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (radialLogDeriv upperRadius (dLow / 2) * Real.sin dLow + Real.cos dLow) by ring]
              exact hhpLC
            have hhp_gt_halfM2 : (1 / 2) * M0 ^ 2 <
                (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                  (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2)) := by
              have hm2H : (FixedIv.divPosInt m2 2).Contains ((1 / 2) * M0 ^ 2) := by
                have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.sq_contains m30Iv_contains)
                convert h using 1; norm_num; ring
              have hsubC := FixedIv.sub_contains hhpLC' hm2H
              have hpos : (0 : ℝ) < ((FixedIv.sub hpLowIv (FixedIv.divPosInt m2 2)).lo : ℝ) / (S : ℝ) :=
                div_pos (Int.cast_pos.mpr hlowOk.1) S_pos_real
              linarith only [hsubC.1, hpos]
            have hrem_tan : (n : ℝ) * threeEdgeH upperRadius dLow +
                ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                  (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) * (71 / 125 - dCap) ≤
                (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
              set sL := (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))
              have h1 : (∑ j ∈ remE, (threeEdgeH upperRadius dLow - sL * dLow + sL * scaledPolarGap D j)) ≤
                  (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
                rw [Finset.sum_div]
                exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap_a1e hdLow_pos hdLow_lt le_rfl D hT.1 j
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                hremE_card, ← Finset.mul_sum, hrem_sum] at h1
              have hnd : (n : ℝ) * dLow = 2 * Real.pi - 71 / 125 := by
                have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
                dsimp only [dLow]; field_simp [hn0]
              have hlin : (n : ℝ) * threeEdgeH upperRadius dLow - (n : ℝ) * (sL * dLow) +
                  sL * (2 * Real.pi - dCap) =
                  (n : ℝ) * threeEdgeH upperRadius dLow + sL * (71 / 125 - dCap) := by
                linear_combination -sL * hnd
              linarith only [h1, hlin]
            have hcap_low : (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 - (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) ≤
                (cross p0 pG / 2 - orient (scaledCenter D s) p0 pG / 2) / upperRadius ^ 2 := by
              have hrt_le2 : Real.sqrt ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) *
                  (4 - ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4)) ≤ 2 := by
                apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩
                nlinarith only [sq_nonneg ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) - 2)]
              have hsin_diff : Real.sin (71 / 125) - Real.sin dCap ≤ 71 / 125 - dCap := by
                have h := Real.abs_sin_sub_sin_le (71 / 125) dCap
                have h1 := (abs_le.mp h).2
                rw [abs_of_nonneg (by linarith only [hd_ge])] at h1; exact h1
              have hM2_le : M0 ^ 2 ≤ r1 * r2 := by
                rw [_root_.sq]
                exact mul_le_mul hr1.1.le hr2.1.le (by unfold M0; linarith only [Q0_gt_four])
                  (by unfold M0 at *; linarith only [Q0_gt_four, hr1.1])
              have hsin_nn : 0 ≤ Real.sin dCap := Real.sin_nonneg_of_nonneg_of_le_pi hdCap_pos.le
                (by linarith only [hd_ge, Real.pi_gt_three])
              have h1 : (1 / 2) * M0 ^ 2 * Real.sin dCap ≤ (1 / 2) * r1 * r2 * Real.sin dCap := by
                have := mul_le_mul_of_nonneg_right
                  (by linarith only [hM2_le] : (1 / 2) * M0 ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
                linarith only [this]
              have h2 : (1 / 2) * M0 ^ 2 * (Real.sin (71 / 125) - Real.sin dCap) ≤
                  (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) :=
                mul_le_mul_of_nonneg_left hsin_diff (by positivity)
              linarith only [hcap_ge_raw, hrt_le2, h1, h2]
            have hgn_le : (n : ℝ) * threeEdgeH upperRadius dLow +
                (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 ≤ (fRem : ℝ) * A0 := by
              have hpos_diff : 0 < 71 / 125 - dCap := by linarith only [hd_ge]
              have hslope_gain : (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) ≤
                  ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                    (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) *
                    (71 / 125 - dCap) :=
                mul_le_mul_of_nonneg_right hhp_gt_halfM2.le hpos_diff.le
              linarith only [hgeom_cap, hrem_tan, hcap_low, hslope_gain]
            have hsinCutC : sinCut.Contains (Real.sin (71 / 125)) := FixedIv.sin_contains hcutC
            have h2C : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
              simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
            have hmSinC : (FixedIv.divPosInt (FixedIv.mul m2 sinCut) 2).Contains
                ((1 / 2) * M0 ^ 2 * Real.sin (71 / 125)) := by
              have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) hsinCutC)
              convert h using 1; norm_num; ring
            have hgnC := FixedIv.sub_contains
              (FixedIv.add_contains (scaleNat_contains_a1e n hhLC) hmSinC) h2C
            have hgLowC := FixedIv.sub_contains hgnC (scaleNat_contains_a1e fRem a0Iv_contains)
            have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) :=
              FixedIv.ofFrac_contains hparams.2.2.ne'
            have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) :=
              div_pos (Int.cast_pos.mpr hparams.2.1) (Int.cast_pos.mpr hparams.2.2)
            have hstrict := fixedIv_lt_of_hi_lt_lo_a1e hgC hgLowC hlowOk.2
            linarith only [hgn_le, hg_pos, hstrict]

/-- Pure-kernel interval certificate excluding `cm4Deg5` (`L = 3, kF = 5, n = 13, fRem = 37`)
on `m = 30, B = 16` via `τ = 88/100 > 4 * arcsin upperRadius` (`+0.431` surplus!). -/
def checkCm4B16Row : Bool :=
  let n : Nat := 13
  let fRem : Nat := 37
  let cutIv := FixedIv.ofFrac 71 125
  let tauIv := FixedIv.ofFrac 88 100
  let dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) (n : Int)
  let fourAlpha := FixedIv.scaleInt 4 alpha30Iv
  let twoAsin2M := FixedIv.scaleInt 2 asin2MIv
  let lowOk := (FixedIv.sub (FixedIv.sub FixedIv.twoPi
    (FixedIv.scaleInt (2 * n : Int) alpha30Iv)) cutIv).lo > 0
  match ownerFnIv q30Iv dlIv, DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv tauIv with
  | some (_, _, hvIv, hpIv), some (evIv, epIv) =>
    let lhs := FixedIv.add (FixedIv.scaleInt (n : Int) hvIv) evIv
    let rhs := FixedIv.scaleInt (fRem : Int) a0Iv
    fourAlpha.hi < tauIv.lo && cutIv.hi < tauIv.lo &&
    tauIv.hi < twoAsin2M.lo && 0 < epIv.lo && epIv.hi ≤ hpIv.lo &&
    rhs.hi < lhs.lo && lowOk
  | _, _ => false

theorem cm4B16Row_ok : checkCm4B16Row = true := by
  decide +kernel

/-- Exact sector-minus-face telescoping identity for any `L`-edge cap `S` backed by `p`
with `directedBoundaryOf D S = {(o_0, o_1)..., (o_{L-1}, o_L), (o_L, p), (p, o_0)}`. -/
private theorem leaf_arc_tel_of_dir (D : RadialStrictVoronoiCover 30 radius)
    (k0 : Fin D.B) {L : ℕ} (hLB : L < D.B) {p : Fin D.m} (hpInt : p ∈ D.interiorSites)
    (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin L)).image fun j =>
        (D.boundary.owner (ownerStep D j.val k0),
         D.boundary.owner (D.boundary.next (ownerStep D j.val k0)))) ∪
      {(D.boundary.owner (ownerStep D L k0), p), (p, D.boundary.owner k0)}) :
    (∑ j : Fin L, scaledSectorArea D (ownerStep D j.val k0)) -
      (∑ f ∈ S, scaledFaceArea D f) =
    cross (scaledCenter D (D.boundary.owner k0))
      (scaledCenter D (D.boundary.owner (ownerStep D L k0))) / 2 -
    orient (scaledCenter D p) (scaledCenter D (D.boundary.owner k0))
      (scaledCenter D (D.boundary.owner (ownerStep D L k0))) / 2 := by
  have hnb : ∀ k : Fin D.B, p ≠ D.boundary.owner k := fun k h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p).mp hpInt (h ▸ D.boundary.owner_boundary k)
  let eArc : Finset (Fin D.m × Fin D.m) := (Finset.univ : Finset (Fin L)).image fun j =>
    (D.boundary.owner (ownerStep D j.val k0),
     D.boundary.owner (D.boundary.next (ownerStep D j.val k0)))
  have hinj : Function.Injective (fun j : Fin L =>
      (D.boundary.owner (ownerStep D j.val k0),
       D.boundary.owner (D.boundary.next (ownerStep D j.val k0)))) := fun i j h => by
    have h1 := D.owner_injective (congrArg Prod.fst h)
    rw [ownerStep_eq_boundaryShift_a1e, ownerStep_eq_boundaryShift_a1e] at h1
    exact Fin.ext ((boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1)
  have hnot1 : (D.boundary.owner (ownerStep D L k0), p) ∉ eArc := by
    intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact hnb _ (congrArg Prod.snd hj).symm
  have hnot2 : (p, D.boundary.owner k0) ∉ eArc := by
    intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact hnb _ (congrArg Prod.fst hj).symm
  have hnePair : (D.boundary.owner (ownerStep D L k0), p) ≠ (p, D.boundary.owner k0) :=
    fun h => hnb _ (congrArg Prod.fst h).symm
  have hdisj : Disjoint eArc {(D.boundary.owner (ownerStep D L k0), p), (p, D.boundary.owner k0)} :=
    Finset.disjoint_right.mpr fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hface := cross_sum_of_dir_a1e D S
  rw [hDir, Finset.sum_union hdisj, Finset.sum_pair hnePair,
    Finset.sum_image (fun i _ j _ h => hinj h)] at hface
  have hsec : (∑ j : Fin L, scaledSectorArea D (ownerStep D j.val k0)) =
      (∑ j : Fin L, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0)))
        (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D j.val k0))))) / 2 := by
    simp_rw [scaledSectorArea_eq_half_cross, ← Finset.sum_div]
  rw [hsec, hface]
  unfold orient DiskCovering.Geometry.Basic.vsub
  simp only [cross]; ring

/-- Partial closure of `hNoCm4B16` on `m = 30, B = 16, a = 1`: unconditionally excludes
`cm4LeftEar`, `cm4RightEar`, and `cm4Deg5` with `chainPolarSpan D 3 lf.k0 ≤ 88/100`,
leaving only the long-span `cm4Deg5` residual `hLong` (where single-cap `n = 13, fRem = 37`
fails to close above `dCap ≈ 0.91`, reaching `-0.1346` even with coupled 16-edge footprint bounds). -/
theorem hNoCm4B16_of_long_deg5 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB16 : D.B = 16) (_ha1 : attachedLeafCount D = 1)
    (hLong : ∀ lf : PhysicalLeaf3Step D, fanDegree D lf.x = 3 →
      (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0 → False) :
    ∀ x ∈ attachedLeafSites D, fanDegree D x = 2 := by
  intro x hx
  cases attachedLeaf_classify D hT x hx with
  | leaf4 _ _ h2 => exact h2
  | cm4LeftEar _ _ hEar _ _ _ =>
    exfalso
    have hpos : 1 ≤ singleEarCount D :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩⟩
    have h0 := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB16 hpos
    omega
  | cm4RightEar _ _ hEar _ _ _ =>
    exfalso
    have hpos : 1 ≤ singleEarCount D :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩⟩
    have h0 := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB16 hpos
    omega
  | cm4Deg5 lf hxEq hfan3 _ =>
    exfalso
    have hrow := cm4B16Row_ok
    dsimp only [checkCm4B16Row] at hrow
    cases hown : ownerFnIv q30Iv (FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi (FixedIv.ofFrac 88 100)) ((13 : Nat) : Int)) with
    | none => rw [hown] at hrow; cases hrow
    | some q4 =>
      rcases q4 with ⟨_, _, hvIv, hpIv⟩
      cases hell : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv (FixedIv.ofFrac 88 100) with
      | none => rw [hown, hell] at hrow; cases hrow
      | some evp =>
        rcases evp with ⟨evIv, epIv⟩
        rw [hown, hell] at hrow
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        rcases hrow with ⟨⟨⟨⟨⟨⟨h4aLt, hcutLt⟩, htauLt⟩, hepPos⟩, hepLeHp⟩, hRhsLt⟩, hLowOk⟩
        let n : Nat := 13
        let fRem : Nat := 37
        let cutIv := FixedIv.ofFrac 71 125
        let tauIv := FixedIv.ofFrac 88 100
        let dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) (n : Int)
        let fourAlpha := FixedIv.scaleInt 4 alpha30Iv
        let twoAsin2M := FixedIv.scaleInt 2 asin2MIv
        have hst := lf.sites_distinct
        have ha_adj : VoronoiAdjacent D.center lf.p (D.boundary.owner lf.k0) :=
          adjacent_of_face D lf.f1 hst.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
        have hb_adj : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 3 lf.k0)) :=
          adjacent_of_face D lf.f4 hst.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
        have hDir' : directedBoundaryOf D lf.faces =
            ((Finset.univ : Finset (Fin 3)).image fun j =>
              (D.boundary.owner (ownerStep D j.val lf.k0),
               D.boundary.owner (D.boundary.next (ownerStep D j.val lf.k0)))) ∪
            {(D.boundary.owner (ownerStep D 3 lf.k0), lf.p), (lf.p, D.boundary.owner lf.k0)} := by
          rw [lf.hDir]; ext e
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · left; exact ⟨⟨0, by decide⟩, rfl⟩
            · left; exact ⟨⟨1, by decide⟩,
                Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm)⟩
            · left; exact ⟨⟨2, by decide⟩,
                Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0).symm)⟩
            · right; exact Or.inl rfl
            · right; exact Or.inr rfl
          · rintro (⟨⟨j, hj⟩, rfl⟩ | rfl | rfl)
            · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
              · left; rfl
              · right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0))
              · right; right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0))
            · right; right; right; left; rfl
            · right; right; right; right; rfl
        have htel := leaf_arc_tel_of_dir D lf.k0 (by omega : 3 < D.B) lf.p_int lf.faces hDir'
        let fanE : Finset (Fin D.B) := Finset.univ.image fun j : Fin 3 => ownerStep D j.val lf.k0
        let remE : Finset (Fin D.B) := Finset.univ \ fanE
        have hinj_e : Set.InjOn (fun j : Fin 3 => ownerStep D j.val lf.k0)
            ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := fun i _ j _ h => by
          dsimp only at h; rw [ownerStep_eq_boundaryShift_a1e, ownerStep_eq_boundaryShift_a1e] at h
          exact Fin.ext ((boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h)
        have hfanE_card : fanE.card = 3 := by
          unfold fanE; rw [Finset.card_image_of_injOn hinj_e]; simp
        have hremE_card : remE.card = n := by
          unfold remE
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            hfanE_card]; omega
        have heul := face_count_euler D
        have hF_rem_le : (Finset.univ \ lf.faces : Finset D.Face).card ≤ fRem := by
          have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, lf.hCard]
          omega
        set dCap := chainPolarSpan D 3 lf.k0
        have hdCap_pos : 0 < dCap :=
          Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
            ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
        have hdCap_le_tau : dCap ≤ (88 : ℝ) / 100 := by
          by_contra hlt; push Not at hlt; exact hLong lf (hxEq ▸ hfan3) hlt
        set tauV : ℝ := (88 : ℝ) / 100
        set dlV : ℝ := (2 * Real.pi - tauV) / (n : ℝ)
        have htauC : tauIv.Contains tauV := by
          simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 88) (den := 100) (by decide)
        have hcutC : cutIv.Contains (71 / 125 : ℝ) := by
          simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)
        have h2a2MC : twoAsin2M.Contains (2 * Real.arcsin (2 / M0)) := by
          simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 asin2MIv_contains
        have hcut_lt_tau : (71 / 125 : ℝ) < tauV := fixedIv_lt_of_hi_lt_lo_a1e hcutC htauC hcutLt
        have htau_lt_2a2M : tauV < 2 * Real.arcsin (2 / M0) := fixedIv_lt_of_hi_lt_lo_a1e htauC h2a2MC htauLt
        have hdCap_lt_tau : dCap ≤ tauV := hdCap_le_tau
        have hdCap_lt_2a2M : dCap < 2 * Real.arcsin (2 / M0) := lt_of_le_of_lt hdCap_lt_tau htau_lt_2a2M
        have hrem_sum : (∑ j ∈ remE, scaledPolarGap D j) = 2 * Real.pi - dCap := by
          have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
            ext z; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
          have hfan_sum : (∑ j ∈ fanE, scaledPolarGap D j) = dCap := by
            unfold fanE dCap chainPolarSpan; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
          have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
          rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hfan_sum] at h2pi; linarith
        have hrem_le_26a : 2 * Real.pi - dCap ≤ (n : ℝ) * (2 * Real.arcsin upperRadius) := by
          rw [← hrem_sum]
          calc _ ≤ ∑ _ ∈ remE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => by
                have hb3 := (lemma_B3_scaled D hT.1 j).2
                have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
                have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
                rw [alphaMax_Q0_eq] at h1 h2; linarith
            _ = (n : ℝ) * (2 * Real.arcsin upperRadius) := by
                rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
        have hdCap_ge_cut : (71 / 125 : ℝ) ≤ dCap := by
          have hsubC : (FixedIv.sub (FixedIv.sub FixedIv.twoPi
              (FixedIv.scaleInt (2 * n : Int) alpha30Iv)) cutIv).Contains
              (2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125) := by
            have h2n : (FixedIv.scaleInt (2 * n : Int) alpha30Iv).Contains
                ((2 * n : ℝ) * Real.arcsin upperRadius) := by
              have h := FixedIv.scaleInt_contains (2 * n : Int) alpha30Iv_contains
              simpa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
            exact FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains h2n) hcutC
          have hgt0 : 0 < 2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125 :=
            lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hLowOk) S_pos_real) hsubC.1
          have hrem2 : 2 * Real.pi - dCap ≤ (n : ℝ) * (2 * Real.arcsin upperRadius) := hrem_le_26a
          have hgt0' : 0 < 2 * Real.pi - 26 * Real.arcsin upperRadius - 71 / 125 := by
            have : (2 : ℝ) * (n : ℝ) = 26 := by norm_num [n]
            linarith only [hgt0, show (2 : ℝ) * (n : ℝ) * Real.arcsin upperRadius = 26 * Real.arcsin upperRadius by rw [this]]
          have hrem2' : 2 * Real.pi - dCap ≤ 26 * Real.arcsin upperRadius := by
            have : (n : ℝ) * (2 * Real.arcsin upperRadius) = 26 * Real.arcsin upperRadius := by
              show (13 : ℝ) * (2 * Real.arcsin upperRadius) = _; ring
            linarith only [hrem2, this]
          linarith only [hgt0', hrem2']
        have hgeom_cap : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
            (cross (scaledCenter D (D.boundary.owner lf.k0))
              (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2 -
            orient (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))
              (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2) / upperRadius ^ 2 ≤
            (fRem : ℝ) * A0 := by
          have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
            ext z; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
          have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ lf.faces) ∪ lf.faces := by
            ext z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
          have hsec_fan : (∑ j ∈ fanE, scaledSectorArea D j) =
              ∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val lf.k0) := by
            unfold fanE; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
          have hdiff_eq : (∑ j ∈ remE, scaledSectorArea D j) +
              (cross (scaledCenter D (D.boundary.owner lf.k0))
                (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2 -
              orient (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))
                (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2) =
              ∑ f ∈ Finset.univ \ lf.faces, scaledFaceArea D f := by
            have hB5 := lemma_B5_area_telescoping D
            rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hsec_fan] at hB5
            rw [hpartF, Finset.sum_union disjoint_sdiff_self_left] at hB5
            linarith only [hB5, htel]
          rw [← add_div, hdiff_eq, Finset.sum_div]
          calc _ ≤ ∑ _ ∈ Finset.univ \ lf.faces, A0 :=
                Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
            _ = ((Finset.univ \ lf.faces : Finset D.Face).card : ℝ) * A0 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (fRem : ℝ) * A0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hF_rem_le) A0_pos.le
        set p0 := scaledCenter D (D.boundary.owner lf.k0)
        set pG := scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))
        set r1 := scaledNormRadius D (D.boundary.owner lf.k0)
        set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0))
        have hr1 := lemma_B1_radial_band D hT.1 lf.k0
        have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D 3 lf.k0)
        have hid := chainPolarSpan_angle_identity D hT.1 lf.k0 (r := 3) (by omega)
        have h2a2M_lt_pi : 2 * Real.arcsin (2 / M0) < Real.pi := by
          have h1 := asin2MIv_contains.2
          have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
          have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
          linarith [Real.pi_gt_three]
        have hang_eq : angle p0 pG = dCap := by
          have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
        have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin dCap := by
          rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
        have hheron := heron_two_edge_cap_bound upperRadius_pos
          (scaled_voronoiAdjacent_sqDist_lt D hT.1 ha_adj).le
          (scaled_voronoiAdjacent_sqDist_lt D hT.1 hb_adj).le
        have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) =
            ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 := by
          have h := sqDist_div_U_sq_eq_chordSq p0 pG
          rw [hang_eq, chordSq_eq_cos] at h
          have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by ring
          rw [h4, h]; dsimp only [r1, r2, p0, pG, scaledNormRadius]; ring
        have hz_lt4 : ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 < 4 := by
          have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
          rw [← hz_eq, div_lt_iff₀ hu4]
          linarith [scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj]
        have hcap_ge_raw : (1 / 2) * r1 * r2 * Real.sin dCap -
            Real.sqrt ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) *
              (4 - ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4)) ≤
            (cross p0 pG / 2 - orient (scaledCenter D lf.p) p0 pG / 2) / upperRadius ^ 2 := by
          rw [sub_div, hcr_eq, ← hz_eq]
          have habs := le_abs_self (orient (scaledCenter D lf.p) p0 pG)
          have hdiv : orient (scaledCenter D lf.p) p0 pG / 2 / upperRadius ^ 2 ≤
              |orient (scaledCenter D lf.p) p0 pG| / (2 * upperRadius ^ 2) := by
            have : orient (scaledCenter D lf.p) p0 pG / 2 / upperRadius ^ 2 =
                orient (scaledCenter D lf.p) p0 pG / (2 * upperRadius ^ 2) := by ring
            rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
          linarith [hheron]
        have hell_ge := (radial_descent_ellM hr1.1.le hr1.2.le hr2.1.le hr2.2.le
          hdCap_ge_cut hdCap_lt_2a2M hz_lt4).trans hcap_ge_raw
        have hdlC : dlIv.Contains dlV := by
          have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < (n : Int))
            (FixedIv.sub_contains FixedIv.twoPi_contains htauC)
          simpa only [Int.cast_natCast] using h
        have hdl_pos : 0 < dlV := by
          dsimp only [dlV]; exact div_pos (by dsimp only [tauV]; linarith [Real.pi_gt_three]) (by norm_num [n])
        have hdl_lt : dlV < 2 * Real.arcsin upperRadius := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by norm_num [n]
          have : (n : ℝ) * dlV = 2 * Real.pi - tauV := by
            dsimp only [dlV]; exact mul_div_cancel₀ _ hn_pos.ne'
          have : (n : ℝ) * dlV ≤ 2 * Real.pi - dCap := by linarith only [this, hdCap_lt_tau]
          by_contra hge; push Not at hge
          have h1 : (n : ℝ) * (2 * Real.arcsin upperRadius) ≤ (n : ℝ) * dlV := mul_le_mul_of_nonneg_left hge hn_pos.le
          have h2 : (n : ℝ) * dlV = 2 * Real.pi - tauV := by dsimp only [dlV]; exact mul_div_cancel₀ _ hn_pos.ne'
          -- At tauV = 0.88, dlV = 0.4156 < 0.4396 = 2 * arcsin U.
          have h44 : (2 * Real.pi - tauV) / 13 < 2 * Real.arcsin upperRadius := by
            have := FixedIv.divPosInt_contains (by decide : (0 : Int) < 13)
              (FixedIv.sub_contains FixedIv.twoPi_contains htauC)
            have h2a := FixedIv.scaleInt_contains 2 alpha30Iv_contains
            have hchk : decide ((FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi (FixedIv.ofFrac 88 100)) 13).hi <
                (FixedIv.scaleInt 2 alpha30Iv).lo) = true := by decide +kernel
            exact fixedIv_lt_of_hi_lt_lo_a1e (by simpa only [Int.cast_ofNat] using this)
              (by simpa only [Int.cast_ofNat] using h2a) (of_decide_eq_true hchk)
          exact absurd (by dsimp only [dlV, n]; exact h44) (not_lt.mpr hge)
        obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
        obtain ⟨hevC, hepC⟩ := ellMValDerIv_sound hell htauC
        -- Jensen on `threeEdgeH` over `remE`, then tangent at `dlV` (`dAvg > dlV`, `ep ≤ hp`).
        set dAvg : ℝ := (2 * Real.pi - dCap) / (n : ℝ)
        have hdAvg_mem : dAvg ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) := by
          refine ⟨div_nonneg (by linarith [hdCap_lt_2a2M, h2a2M_lt_pi]) (by norm_num [n]), ?_⟩
          dsimp only [dAvg]; rw [div_le_iff₀ (by norm_num [n])]; linarith only [hrem_le_26a]
        have hjensen : (n : ℝ) * threeEdgeH upperRadius dAvg ≤
            (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
          have hgap_mem : ∀ j ∈ remE, scaledPolarGap D j ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) :=
            fun j _ => ⟨((lemma_B4_ccw_order D hT.1).2.2.1 j).le, by
              have hb3 := (lemma_B3_scaled D hT.1 j).2
              have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
              have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
              rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]⟩
          have hj := threeEdgeH_convexOn.map_sum_le (t := remE) (w := fun _ => (1 : ℝ) / (n : ℝ))
            (p := scaledPolarGap D) (fun _ _ => by norm_num [n])
            (by rw [Finset.sum_const, nsmul_eq_mul, hremE_card]; norm_num [n]) hgap_mem
          have harg : (∑ j ∈ remE, (1 / (n : ℝ)) • scaledPolarGap D j) = dAvg := by
            simp_rw [smul_eq_mul, ← Finset.mul_sum, hrem_sum]; dsimp only [dAvg]; ring
          rw [harg] at hj
          have hj2 : (n : ℝ) * threeEdgeH upperRadius dAvg ≤
              ∑ j ∈ remE, threeEdgeH upperRadius (scaledPolarGap D j) := by
            simp_rw [smul_eq_mul, ← Finset.mul_sum] at hj
            have hmul := mul_le_mul_of_nonneg_left hj (by norm_num [n] : (0 : ℝ) ≤ (n : ℝ))
            rw [← mul_assoc, show (n : ℝ) * (1 / (n : ℝ)) = 1 by norm_num [n], one_mul] at hmul
            exact hmul
          rw [Finset.sum_div]
          exact hj2.trans (Finset.sum_le_sum fun j _ => threeEdgeH_le_scaledSectorArea D hT.1 j)
        have hsin_dl : Real.sin (dlV / 2) < upperRadius := by
          have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by linarith only [hdl_pos, Real.pi_pos]) (Real.arcsin_le_pi_div_two _)
            (by linarith only [hdl_lt] : dlV / 2 < Real.arcsin upperRadius)
          rwa [Real.sin_arcsin (by linarith only [upperRadius_lt_one, upperRadius_pos]) upperRadius_lt_one.le] at h
        have hnn_dl : 0 ≤ Real.sin (dlV / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith only [hdl_pos])
          (by linarith only [hdl_lt, Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos])
        have htanH := convex_tangent_le threeEdgeH_convexOn ⟨hdl_pos, hdl_lt⟩
          (hasDerivAt_threeEdgeH upperRadius_pos.ne' (by nlinarith only [hsin_dl, hnn_dl])) hdAvg_mem
        have hep_le_hp : ellMDeriv tauV ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) := by
          have hdiv : (epIv.hi : ℝ) / (S : ℝ) ≤ (hpIv.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr hepLeHp) S_pos_real.le
          have hcomm : radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV =
              Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2) := by ring
          linarith only [hepC.2, hdiv, hhpC.1, hcomm]
        have hdiff_nn : 0 ≤ dAvg - dlV := by
          dsimp only [dAvg, dlV]; exact div_le_div_of_nonneg_right (by linarith only [hdCap_lt_tau]) (by norm_num [n])
            |> sub_nonneg.mpr
        have htanE := ellMFn_tangent_le ⟨hcut_lt_tau, htau_lt_2a2M⟩ ⟨hdCap_ge_cut, hdCap_lt_2a2M⟩
        have hcomb : (n : ℝ) * threeEdgeH upperRadius dlV + ellMFn tauV ≤ (fRem : ℝ) * A0 := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by norm_num [n]
          have hndiff : (n : ℝ) * (dAvg - dlV) = tauV - dCap := by
            dsimp only [dAvg, dlV]; rw [← sub_div, mul_div_cancel₀ _ hn_pos.ne']; ring
          have h1 := mul_le_mul_of_nonneg_right hep_le_hp hdiff_nn
          have hstep : threeEdgeH upperRadius dlV + ellMDeriv tauV * (dAvg - dlV) ≤
              threeEdgeH upperRadius dAvg := by
            have hA : threeEdgeH upperRadius dlV + ellMDeriv tauV * (dAvg - dlV) ≤
                threeEdgeH upperRadius dlV +
                  (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                    (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) *
                    (dAvg - dlV) := add_le_add_right h1 _
            have htanH' := htanH
            exact hA.trans (by linarith only [htanH'])
          have h2 := mul_le_mul_of_nonneg_left hstep hn_pos.le
          have hexp : (n : ℝ) * (threeEdgeH upperRadius dlV + ellMDeriv tauV * (dAvg - dlV)) =
              (n : ℝ) * threeEdgeH upperRadius dlV + ellMDeriv tauV * ((n : ℝ) * (dAvg - dlV)) := by ring
          rw [hexp, hndiff] at h2
          have htanE' : ellMFn tauV - ellMDeriv tauV * (tauV - dCap) ≤ ellMFn dCap := by
            linarith only [htanE]
          have hsumA : (n : ℝ) * threeEdgeH upperRadius dlV + ellMFn tauV ≤
              (n : ℝ) * threeEdgeH upperRadius dAvg + ellMFn dCap := by linarith only [h2, htanE']
          exact (hsumA.trans (add_le_add hjensen hell_ge)).trans hgeom_cap
        have hstrict := fixedIv_lt_of_hi_lt_lo_a1e
          (scaleNat_contains_a1e fRem a0Iv_contains)
          (FixedIv.add_contains (scaleNat_contains_a1e n hhvC) hevC) hRhsLt
        linarith only [hcomb, hstrict]

/-! ## Section 2: Unified `a = 1, e2 = 0` Excised-Arc Telescope & Fan Bounds -/

private theorem excisedComplex_startIdx_inj_a1e {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Function.Injective fun b : Fin B0 => (E.blocks b).startIdx := by
  intro b1 b2 heq; dsimp only at heq; by_contra hne
  have h1 : (E.blocks b1).startIdx ∈ (E.blocks b1).excisedBndEdges := by
    cases E.blocks b1 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  have h2 : (E.blocks b2).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    cases E.blocks b2 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  rw [← heq] at h2
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ b1) (Finset.mem_univ b2) hne) h1 h2

private theorem all_nonQuad_of_e2_zero_a1e {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E) (he2 : cert.e2 = 0) :
    ∀ b : Fin cert.B0, isQuadBlock (E.blocks b) = false := fun b => by
  cases h : isQuadBlock (E.blocks b) with
  | false => rfl
  | true =>
    have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
    rw [hWF.quad2_count, he2] at hp; omega

private theorem leaf4_dir_a1e (D : RadialStrictVoronoiCover 30 radius) (lf : PhysicalLeaf4 D) :
    directedBoundaryOf D ({lf.f1, lf.f2, lf.f3, lf.f4} : Finset D.Face) =
      ((Finset.univ : Finset (Fin 2)).image fun j =>
        (D.boundary.owner (ownerStep D j.val lf.k0),
         D.boundary.owner (D.boundary.next (ownerStep D j.val lf.k0)))) ∪
      {(D.boundary.owner (ownerStep D 2 lf.k0), lf.p), (lf.p, D.boundary.owner lf.k0)} := by
  have hTdir : ∀ (f : D.Face) (u v w : Fin D.m), f.val = {u, v, w} →
      (u, v) ∈ directedEdges (positiveTriangle f) →
      directedEdges (positiveTriangle f) = {(u, v), (v, w), (w, u)} := by
    intro f u v w hfv hdir
    have htri := positiveTriangle_valid D.normalizedCover f
    have htv : (positiveTriangle f).vertices = {u, v, w} :=
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f).trans hfv
    have hc3 : f.val.card = 3 := f.card
    rw [hfv] at hc3
    have huv : u ≠ v := fun h => by
      subst h
      have h1 : ({u, u, w} : Finset (Fin D.m)).card ≤ 2 := by
        rw [show ({u, u, w} : Finset (Fin D.m)) = {u, w} by ext z; simp]; exact Finset.card_le_two
      omega
    have huw : u ≠ w := fun h => by
      subst h
      have h1 : ({u, v, u} : Finset (Fin D.m)).card ≤ 2 := by
        rw [show ({u, v, u} : Finset (Fin D.m)) = {u, v} by ext z; simp; tauto]; exact Finset.card_le_two
      omega
    have hvw : v ≠ w := fun h => by
      subst h
      have h1 : ({u, v, v} : Finset (Fin D.m)).card ≤ 2 := by
        rw [show ({u, v, v} : Finset (Fin D.m)) = {u, v} by ext z; simp]; exact Finset.card_le_two
      omega
    have hfol := following_edges htri hdir (by rw [htv]; simp) huw.symm hvw.symm
    have hsub : ({(u, v), (v, w), (w, u)} : Finset (Fin D.m × Fin D.m)) ⊆ directedEdges (positiveTriangle f) := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl; exact hdir; exact hfol.1; exact hfol.2
    have hcard : ({(u, v), (v, w), (w, u)} : Finset (Fin D.m × Fin D.m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq, huv, huw, hvw]),
        Finset.card_insert_of_notMem (by simp [Prod.mk.injEq, hvw]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by
      have hle : (directedEdges (positiveTriangle f)).card ≤ 3 := by
        unfold directedEdges
        exact (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega)).symm
  have hswap2 : ∀ {α : Type} [DecidableEq α] (u v w : α), ({w, u, v} : Finset α) = {u, v, w} := fun u v w => by
    rw [Finset.insert_comm w u {v}, Finset.pair_comm w v]
  have hd1 := hTdir lf.f1 lf.p (D.boundary.owner lf.k0) lf.x lf.hf1_val lf.hf1_dir
  have hd2 := hTdir lf.f2 (D.boundary.owner lf.k0) (D.boundary.owner (D.boundary.next lf.k0)) lf.x
    (by rw [lf.hf2_val]; exact hswap2 _ _ _) lf.hf2_dir
  have hd3 := hTdir lf.f3 (D.boundary.owner (D.boundary.next lf.k0)) (D.boundary.owner (ownerStep D 2 lf.k0)) lf.x
    (by rw [lf.hf3_val]; exact hswap2 _ _ _) lf.hf3_dir
  have hd4 := hTdir lf.f4 (D.boundary.owner (ownerStep D 2 lf.k0)) lf.p lf.x
    (by rw [lf.hf4_val, Finset.insert_comm lf.x _ {lf.p}, Finset.pair_comm lf.x lf.p]) lf.hf4_dir
  set v0 := D.boundary.owner lf.k0
  set v1 := D.boundary.owner (D.boundary.next lf.k0)
  set v2 := D.boundary.owner (ownerStep D 2 lf.k0)
  set vp := lf.p; set vx := lf.x
  have hbi : ({lf.f1, lf.f2, lf.f3, lf.f4} : Finset D.Face).biUnion (fun f => directedEdges (positiveTriangle f)) =
      {(vp, v0), (v0, vx), (vx, vp), (v0, v1), (v1, vx), (vx, v0),
       (v1, v2), (v2, vx), (vx, v1), (v2, vp), (vp, vx), (vx, v2)} := by
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
      hd1, hd2, hd3, hd4]
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  obtain ⟨hp0, hp1, hp2, hx0, hx1, hx2, h01, h12, h02⟩ := lf.sites_distinct
  have hpx : vp ≠ vx := lf.p_ne_x
  unfold directedBoundaryOf DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges
  rw [hbi]
  ext ⟨u, w⟩
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact (h2 (by simp)).elim
    · exact (h2 (by simp)).elim
    · exact Or.inl ⟨⟨0, by decide⟩, rfl, rfl⟩
    · exact (h2 (by simp)).elim
    · exact (h2 (by simp)).elim
    · exact Or.inl ⟨⟨1, by decide⟩, rfl, congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm⟩
    · exact (h2 (by simp)).elim
    · exact (h2 (by simp)).elim
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact (h2 (by simp)).elim
    · exact (h2 (by simp)).elim
  · rintro (⟨⟨j, hj⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · refine ⟨by simp [v0, v1, ownerStep], ?_⟩
        intro hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hp1 h1.symm
        · exact h01 h1.symm
        · exact hp0 h2.symm
        · exact h01 h1.symm
        · exact hx0 h2.symm
        · exact hx1 h1.symm
        · exact h02 h2
        · exact h12 h1
        · exact hx1 h1.symm
        · exact h12 h1
        · exact hp1 h1.symm
        · exact hx1 h1.symm
      · have h2e : ownerStep D 2 lf.k0 = D.boundary.next (ownerStep D 1 lf.k0) :=
          (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm
        refine ⟨by right; right; right; right; right; right; left; exact ⟨rfl, congrArg D.boundary.owner h2e.symm⟩, ?_⟩
        intro hr
        have hv2 : D.boundary.owner (D.boundary.next (ownerStep D 1 lf.k0)) = v2 :=
          congrArg D.boundary.owner h2e.symm
        rw [hv2] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hp2 h1.symm
        · exact h02 h1.symm
        · exact hp1 h2.symm
        · exact h02 h1.symm
        · exact h12 h1.symm
        · exact hx2 h1.symm
        · exact h12 h1.symm
        · exact hx1 h2.symm
        · exact hx2 h1.symm
        · exact hp1 h2.symm
        · exact hp2 h1.symm
        · exact hx2 h1.symm
    · refine ⟨by simp [v2, vp], ?_⟩
      intro hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h02 h2.symm
      · exact hp0 h1
      · exact hpx h1
      · exact hp0 h1
      · exact hp1 h1
      · exact hpx h1
      · exact hp1 h1
      · exact hp2 h1
      · exact hpx h1
      · exact hp2 h1
      · exact hx2 h2.symm
      · exact hpx h1
    · refine ⟨by simp [vp, v0], ?_⟩
      intro hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp0 h1.symm
      · exact hpx h2
      · exact hx0 h1.symm
      · exact hp1 h2
      · exact h01 h1
      · exact hx0 h1.symm
      · exact h01 h1
      · exact h02 h1
      · exact hx0 h1.symm
      · exact h02 h1
      · exact hp0 h1.symm
      · exact hx0 h1.symm

/-- Unified per-block properties for all 4 block kinds in `a = 1, e2 = 0` excised complexes
generated by `K4ExcisedClosureData`. -/
private theorem block_tel_a1e
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (hWF : K4ExcisedWellFormed D cert ec.E) (he2 : cert.e2 = 0)
    (s : Fin D.m) (hsSh : s ∈ ShellSites D)
    (b : Fin cert.B0)
    (hApex : (∃ hNL : isLeafBlock (ec.E.blocks b) = false,
        blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL = s) ∨
      blockLeafParent (ec.E.blocks b) = some s) :
    let blkF : Finset D.Face :=
      if hNL : isLeafBlock (ec.E.blocks b) = false then
        insert (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL)
          (ec.E.blocks b).excisedFaces
      else (ec.E.blocks b).excisedFaces
    (blkF.card = match ec.E.blocks b with
      | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) ∧
    (∑ j : Fin (ec.E.blocks b).stepLen,
        scaledSectorArea D (ownerStep D j.val (ec.E.blocks b).startIdx)) -
      (∑ f ∈ blkF, scaledFaceArea D f) =
    (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx)) -
     cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ec.E.blocks b).startIdx))) / 2 ∧
    VoronoiAdjacent D.center s (D.boundary.owner (ec.E.blocks b).startIdx) ∧
    VoronoiAdjacent D.center s (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx) := by
  intro blkF
  have hnotB : s ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hsSh
  have hNQ := all_nonQuad_of_e2_zero_a1e hWF he2 b
  have hEndB : ownerStep D (ec.E.blocks b).stepLen (ec.E.blocks b).startIdx =
      (ec.E.blocks (finRotate cert.B0 b)).startIdx := ec.E.chained b
  by_cases hNL : isLeafBlock (ec.E.blocks b) = false
  · have hap : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL = s := by
      rcases hApex with ⟨_, h⟩ | hpar
      · exact h
      · exfalso; cases hb : ec.E.blocks b <;> simp [blockLeafParent, isLeafBlock, hb] at hpar hNL
    have hsp := blockBackingFace_spec ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL
    have hnotMem : blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL ∉
        (ec.E.blocks b).excisedFaces := fun hm =>
      (Finset.mem_sdiff.mp hsp.1).2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hm⟩)
    have hne1 : D.boundary.owner (ec.E.blocks b).startIdx ≠ s :=
      fun h => hnotB (h ▸ D.boundary.owner_boundary _)
    have hne2 : D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx ≠ s :=
      fun h => hnotB (h ▸ D.boundary.owner_boundary _)
    have hadj1 : VoronoiAdjacent D.center s (D.boundary.owner (ec.E.blocks b).startIdx) :=
      adjacent_of_face D _ hne1.symm (by rw [hsp.2.2.1, hap]; simp) (by rw [hsp.2.2.1]; simp)
    have hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx) :=
      adjacent_of_face D _ hne2.symm (by rw [hsp.2.2.1, hap]; simp) (by rw [hsp.2.2.1]; simp)
    have hback_area : scaledFaceArea D (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL) =
        (cross (scaledCenter D (D.boundary.owner (ec.E.blocks b).startIdx))
               (scaledCenter D (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx)) +
         cross (scaledCenter D (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx))
               (scaledCenter D s) +
         cross (scaledCenter D s)
               (scaledCenter D (D.boundary.owner (ec.E.blocks b).startIdx))) / 2 := by
      have hde := hsp.2.2.2; rw [hap] at hde
      unfold scaledFaceArea; rw [hde]
      have hne_a : (D.boundary.owner (ec.E.blocks b).startIdx,
          D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx) ∉
          ({(D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx, s),
            (s, D.boundary.owner (ec.E.blocks b).startIdx)} : Finset (Fin D.m × Fin D.m)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hne2 h2
        · exact hne1 h1
      have hne_b : (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx, s) ≠
          (s, D.boundary.owner (ec.E.blocks b).startIdx) := fun h => hne2 (congrArg Prod.fst h)
      rw [Finset.sum_insert hne_a, Finset.sum_pair hne_b]
      dsimp only; ring
    have hblkF_eq : blkF = insert (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL)
        (ec.E.blocks b).excisedFaces := dite_eq_left hNL
    cases hb : ec.E.blocks b with
    | forwardQuad _ _ => simp [isQuadBlock, hb] at hNQ
    | backwardQuad _ _ => simp [isQuadBlock, hb] at hNQ
    | leaf4 _ _ => simp [isLeafBlock, hb] at hNL
    | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hb] at hNL
    | ordinary k =>
      have hadj1' : VoronoiAdjacent D.center s (D.boundary.owner k) := by
        simpa [hb, K4ExcisionBlock.startIdx] using hadj1
      have hnext : D.boundary.next k = (ec.E.blocks (finRotate cert.B0 b)).startIdx := by
        simpa [hb, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx, ownerStep] using hEndB
      refine ⟨?_, ?_, hadj1', hadj2⟩
      · rw [hblkF_eq, hb]; simp [K4ExcisionBlock.excisedFaces]
      · rw [hblkF_eq, hb]
        have hsum1 : ∑ f ∈ insert (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL)
            (∅ : Finset D.Face), scaledFaceArea D f =
            scaledFaceArea D (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL) := by simp
        change (∑ j : Fin 1, scaledSectorArea D (ownerStep D j.val k)) -
            (∑ f ∈ insert (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL) ∅,
              scaledFaceArea D f) =
          (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx)) -
           cross (scaledCenter D s) (scaledCenter D (D.boundary.owner k))) / 2
        rw [Fin.sum_univ_one, Fin.val_zero, ownerStep, Function.iterate_zero_apply,
          scaledSectorArea_eq_half_cross, hsum1, hback_area,
          show (ec.E.blocks b).startIdx = k by rw [hb]; rfl, ← hnext]
        dsimp only [cross]; ring
    | singleEar kEar hEar =>
      have hadj1' : VoronoiAdjacent D.center s (D.boundary.owner (ownerPrev D kEar)) := by
        simpa [hb, K4ExcisionBlock.startIdx] using hadj1
      refine ⟨?_, ?_, hadj1', hadj2⟩
      · rw [hblkF_eq, Finset.card_insert_of_notMem hnotMem, hb]; simp [K4ExcisionBlock.excisedFaces]
      · have h0eq : (ec.E.blocks b).startIdx = ownerPrev D kEar := by rw [hb]; rfl
        have h1eq : ownerStep D 1 (ownerPrev D kEar) = kEar := ownerNext_ownerPrev D kEar
        have h2eq : (ec.E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next kEar := by
          have hE := hEndB; rw [hb] at hE
          change ownerStep D 2 (ownerPrev D kEar) = (ec.E.blocks (finRotate cert.B0 b)).startIdx at hE
          rw [← hE]; change D.boundary.next (D.boundary.next (ownerPrev D kEar)) = _
          rw [ownerNext_ownerPrev D kEar]
        have hEar_area : scaledFaceArea D (boundaryEdgeFace D kEar) =
            (cross (scaledCenter D (D.boundary.owner (ownerPrev D kEar))) (scaledCenter D (D.boundary.owner kEar)) +
             cross (scaledCenter D (D.boundary.owner kEar)) (scaledCenter D (D.boundary.owner (D.boundary.next kEar))) +
             cross (scaledCenter D (D.boundary.owner (D.boundary.next kEar))) (scaledCenter D (D.boundary.owner (ownerPrev D kEar)))) / 2 := by
          set fE := boundaryEdgeFace D kEar
          have hfPrev : fE = boundaryEdgeFace D (ownerPrev D kEar) := by
            rw [← boundaryPrev_eq_ownerPrev D kEar]; exact hEar.symm
          have hdir : (D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar) ∈
              directedEdges (positiveTriangle fE) := by
            have hr : D.boundary.owner kEar ∈ fE.val := by
              have := boundaryEdgeFace_mem_right D (ownerPrev D kEar)
              rw [ownerNext_ownerPrev] at this; exact hfPrev ▸ this
            have hl : D.boundary.owner (ownerPrev D kEar) ∈ fE.val :=
              hfPrev ▸ boundaryEdgeFace_mem_left D (ownerPrev D kEar)
            have h := boundary_face_directed D.boundary D.normalizedCover D.rho_half (ownerPrev D kEar) fE hl
              (by rwa [ownerNext_ownerPrev])
            rwa [ownerNext_ownerPrev] at h
          have hfv : fE.val = {D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar,
              D.boundary.owner (D.boundary.next kEar)} := by
            have h := rawOOOEars_face_val D hEar; rwa [boundaryPrev_eq_ownerPrev D kEar] at h
          have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
          have hne_pk : D.boundary.owner (ownerPrev D kEar) ≠ D.boundary.owner kEar := fun h => by
            have hk := D.owner_injective h
            have h1 : boundaryShift D (ownerPrev D kEar) 0 = boundaryShift D (ownerPrev D kEar) 1 := by
              rw [boundaryShift_zero, boundaryShift_one, ownerNext_ownerPrev, hk]
            exact absurd ((boundaryShift_eq_iff D _ (by show 0 < D.boundary.count; omega)
              (by show 1 < D.boundary.count; omega)).mp h1) (by decide)
          have hne_pn : D.boundary.owner (ownerPrev D kEar) ≠ D.boundary.owner (D.boundary.next kEar) := fun h => by
            have hk := D.owner_injective h
            have h1 : boundaryShift D (ownerPrev D kEar) 0 = boundaryShift D (ownerPrev D kEar) 2 := by
              rw [boundaryShift_zero, show (2 : ℕ) = 1 + 1 from rfl, ← boundaryShift_add,
                boundaryShift_one, boundaryShift_one, ownerNext_ownerPrev, hk]
            exact absurd ((boundaryShift_eq_iff D _ (by show 0 < D.boundary.count; omega)
              (by show 2 < D.boundary.count; omega)).mp h1) (by decide)
          have hne_kn : D.boundary.owner kEar ≠ D.boundary.owner (D.boundary.next kEar) := fun h => by
            have hk := D.owner_injective h
            have h1 : boundaryShift D kEar 0 = boundaryShift D kEar 1 := by
              rw [boundaryShift_zero, boundaryShift_one]; exact hk
            exact absurd ((boundaryShift_eq_iff D _ (by show 0 < D.boundary.count; omega)
              (by show 1 < D.boundary.count; omega)).mp h1) (by decide)
          have htri := positiveTriangle_valid D.normalizedCover fE
          have htv : (positiveTriangle fE).vertices =
              {D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar,
               D.boundary.owner (D.boundary.next kEar)} :=
            (positiveTriangle_vertices fE).trans hfv
          have hfol := following_edges htri hdir (by rw [htv]; simp) hne_pn.symm hne_kn.symm
          have hde : directedEdges (positiveTriangle fE) =
              {(D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar),
               (D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)),
               (D.boundary.owner (D.boundary.next kEar), D.boundary.owner (ownerPrev D kEar))} := by
            have hsub : ({(D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar),
                (D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)),
                (D.boundary.owner (D.boundary.next kEar), D.boundary.owner (ownerPrev D kEar))} :
                Finset (Fin D.m × Fin D.m)) ⊆ directedEdges (positiveTriangle fE) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl; exact hdir; exact hfol.1; exact hfol.2
            have hcard3 : ({(D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar),
                (D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)),
                (D.boundary.owner (D.boundary.next kEar), D.boundary.owner (ownerPrev D kEar))} :
                Finset (Fin D.m × Fin D.m)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq, hne_pk, hne_pn, hne_kn]),
                Finset.card_insert_of_notMem (by simp [Prod.mk.injEq, hne_kn]), Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le hsub (by
              have hle : (directedEdges (positiveTriangle fE)).card ≤ 3 := by
                unfold directedEdges
                exact (Finset.card_insert_le _ _).trans
                  (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
              omega)).symm
          unfold scaledFaceArea; rw [hde]
          rw [Finset.sum_insert (by simp [Prod.mk.injEq, hne_pk, hne_pn, hne_kn]),
            Finset.sum_pair (by simp [Prod.mk.injEq, hne_kn])]
          dsimp only; ring
        rw [hblkF_eq, Finset.sum_insert hnotMem]
        have hexcE : (ec.E.blocks b).excisedFaces = {boundaryEdgeFace D kEar} := by rw [hb]; rfl
        rw [hexcE, Finset.sum_singleton]
        have hsec2 : (∑ j : Fin (K4ExcisionBlock.singleEar kEar hEar).stepLen,
            scaledSectorArea D (ownerStep D j.val (K4ExcisionBlock.singleEar kEar hEar).startIdx)) =
            scaledSectorArea D (ownerPrev D kEar) + scaledSectorArea D kEar := by
          change (∑ j : Fin 2, scaledSectorArea D (ownerStep D j.val (ownerPrev D kEar))) = _
          rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ownerStep, Function.iterate_zero_apply,
            ownerStep, Function.iterate_one, ownerNext_ownerPrev]
        rw [hsec2, scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross,
          hback_area, hEar_area]
        simp only [h0eq, h2eq, ownerNext_ownerPrev,
          show (K4ExcisionBlock.singleEar kEar hEar).startIdx = ownerPrev D kEar from rfl]
        dsimp only [cross]; ring
  · have hL : isLeafBlock (ec.E.blocks b) = true := Bool.eq_true_of_not_eq_false hNL
    have hpar : blockLeafParent (ec.E.blocks b) = some s := by
      rcases hApex with ⟨h, _⟩ | h; exact (hNL h).elim; exact h
    have hblkF_eq : blkF = (ec.E.blocks b).excisedFaces := dite_eq_right hNL
    have h7 : 7 ≤ D.B := seven_le_boundary D
    cases hb : ec.E.blocks b with
    | ordinary _ => simp [isLeafBlock, hb] at hL
    | singleEar _ _ => simp [isLeafBlock, hb] at hL
    | forwardQuad _ _ => simp [isLeafBlock, hb] at hL
    | backwardQuad _ _ => simp [isLeafBlock, hb] at hL
    | leaf4 lf pp' =>
      have hpEq : lf.p = s := by simp [blockLeafParent, hb] at hpar; exact hpar
      have hst := lf.sites_distinct
      have hfd := lf.faces_distinct
      have hcard4 : ({lf.f1, lf.f2, lf.f3, lf.f4} : Finset D.Face).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hfd.1, hfd.2.1, hfd.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hfd.2.2.2.1, hfd.2.2.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hfd.2.2.2.2.2]), Finset.card_singleton]
      have htel := leaf_arc_tel_of_dir D lf.k0 (by omega : 2 < D.B) lf.p_int _ (leaf4_dir_a1e D lf)
      have hend : (ec.E.blocks (finRotate cert.B0 b)).startIdx = ownerStep D 2 lf.k0 := by
        simpa [hb, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx] using hEndB.symm
      have hadj1 : VoronoiAdjacent D.center s (D.boundary.owner lf.k0) :=
        hpEq ▸ adjacent_of_face D lf.f1 hst.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
      have hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D 2 lf.k0)) :=
        hpEq ▸ adjacent_of_face D lf.f4 hst.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
      refine ⟨by rw [hblkF_eq, hb]; exact hcard4, ?_, hadj1, by rwa [hend]⟩
      rw [hblkF_eq, hb]; simp only [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen]
      change (∑ j : Fin 2, scaledSectorArea D (ownerStep D j.val lf.k0)) -
          (∑ f ∈ {lf.f1, lf.f2, lf.f3, lf.f4}, scaledFaceArea D f) =
        (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx)) -
         cross (scaledCenter D s) (scaledCenter D (D.boundary.owner lf.k0))) / 2
      rw [hend, htel, hpEq]
      unfold orient DiskCovering.Geometry.Basic.vsub; simp only [cross]; ring
    | leaf4Cm4 kStart uMid leafSite leafShell padV pp' hPA hPD hAu hUb excFaces =>
      have hpEq : padV.1 = s := by simp [blockLeafParent, hb] at hpar; exact hpar
      have hcm := ec.cm4 b; rw [hb] at hcm
      obtain ⟨lf, pp'', hEqB, hLE⟩ := hcm
      have hEq' : K4ExcisionBlock.leaf4Cm4 kStart uMid leafSite leafShell padV pp' hPA hPD hAu hUb excFaces =
          lf.toBlock pp'' := hEqB
      have hkEq : kStart = lf.k0 := congrArg K4ExcisionBlock.startIdx hEq'
      have hEqFaces : excFaces = lf.faces := congrArg K4ExcisionBlock.excisedFaces hEq'
      have hwfB := hWF.leaf4Cm4_wf b; simp only [Leaf4Cm4WellFormed, hb] at hwfB
      have hpEqLf : padV.1 = lf.p := by
        have hpa_in : padV.1 ∈ lf.faces.biUnion (fun f => f.val) := by
          obtain ⟨fS, _, hfS, _, hfSv, _⟩ := hwfB.2.2.2.2.2.2.2.2.2.2
          have hfS' : fS ∈ lf.faces := hEqFaces ▸ hfS
          exact Finset.mem_biUnion.mpr ⟨fS, hfS', by rw [hfSv]; simp⟩
        obtain ⟨f, hf, hpf⟩ := Finset.mem_biUnion.mp hpa_in
        have hm := lf.hSub f hf hpf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h | h | h
        · exact h
        · exfalso
          exact (Finset.mem_sdiff.mp hwfB.2.2.1).2 (by
            rw [hLE, h]; exact Finset.mem_singleton_self _)
        · exact (hnotB (hpEq ▸ h ▸ D.boundary.owner_boundary _)).elim
        · exact (hnotB (hpEq ▸ h ▸ D.boundary.owner_boundary _)).elim
        · exact (hnotB (hpEq ▸ h ▸ D.boundary.owner_boundary _)).elim
        · exact (hnotB (hpEq ▸ h ▸ D.boundary.owner_boundary _)).elim
      have hDir' : directedBoundaryOf D lf.faces =
          ((Finset.univ : Finset (Fin 3)).image fun j =>
            (D.boundary.owner (ownerStep D j.val lf.k0),
             D.boundary.owner (D.boundary.next (ownerStep D j.val lf.k0)))) ∪
          {(D.boundary.owner (ownerStep D 3 lf.k0), lf.p), (lf.p, D.boundary.owner lf.k0)} := by
        rw [lf.hDir]; ext e
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · left; exact ⟨⟨0, by decide⟩, rfl⟩
          · left; exact ⟨⟨1, by decide⟩,
              Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm)⟩
          · left; exact ⟨⟨2, by decide⟩,
              Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0).symm)⟩
          · right; exact Or.inl rfl
          · right; exact Or.inr rfl
        · rintro (⟨⟨j, hj⟩, rfl⟩ | rfl | rfl)
          · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · left; rfl
            · right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0))
            · right; right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0))
          · right; right; right; left; rfl
          · right; right; right; right; rfl
      have htel := leaf_arc_tel_of_dir D lf.k0 (by omega : 3 < D.B) lf.p_int lf.faces hDir'
      have hend : (ec.E.blocks (finRotate cert.B0 b)).startIdx = ownerStep D 3 lf.k0 := by
        simpa [hb, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx, hkEq] using hEndB.symm
      have hst := lf.sites_distinct
      have hsEqLf : s = lf.p := hpEq.symm.trans hpEqLf
      have hadj1 : VoronoiAdjacent D.center s (D.boundary.owner lf.k0) :=
        hsEqLf.symm ▸ adjacent_of_face D lf.f1 hst.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
      have hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D 3 lf.k0)) :=
        hsEqLf.symm ▸ adjacent_of_face D lf.f4 hst.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
      refine ⟨by rw [hblkF_eq, hb]; simp only [K4ExcisionBlock.excisedFaces, hEqFaces, lf.hCard], ?_,
        by simp only [K4ExcisionBlock.startIdx, hkEq]; exact hadj1, by rwa [hend]⟩
      rw [hblkF_eq, hb]; simp only [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen, hEqFaces]
      change (∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val kStart)) -
          (∑ f ∈ lf.faces, scaledFaceArea D f) =
        (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ec.E.blocks (finRotate cert.B0 b)).startIdx)) -
         cross (scaledCenter D s) (scaledCenter D (D.boundary.owner kStart))) / 2
      rw [hkEq, hend, htel, hsEqLf]
      unfold orient DiskCovering.Geometry.Basic.vsub; simp only [cross]; ring

/-- Unified `a = 1, e2 = 0` contiguous sub-arc telescoping identity over ANY combination of
`.ordinary`, `.singleEar`, `.leaf4`, and `.leaf4Cm4` blocks sharing apex `s ∈ ShellSites D`. -/
theorem excised_arc_sector_face_telescope_a1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (hWF : K4ExcisedWellFormed D cert ec.E) (he2 : cert.e2 = 0)
    {s : Fin D.m} (hsSh : s ∈ ShellSites D)
    (bStart : Fin cert.B0) {g : ℕ} (hgPos : 0 < g)
    (hApex : ∀ t : Nat, t < g →
      (∃ hNL : isLeafBlock (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = false,
        blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf ((finRotate cert.B0)^[t] bStart) hNL = s) ∨
      blockLeafParent (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = some s)
    (hL_lt : ((List.range g).map fun u => (ec.E.blocks ((finRotate cert.B0)^[u] bStart)).stepLen).sum < D.B) :
    let a := (ec.E.blocks bStart).startIdx
    let L := ((List.range g).map fun u => (ec.E.blocks ((finRotate cert.B0)^[u] bStart)).stepLen).sum
    let kF := ((List.range g).map fun u =>
      match ec.E.blocks ((finRotate cert.B0)^[u] bStart) with
      | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0).sum
    ∃ fanF : Finset D.Face,
      fanF.card = kF ∧
      VoronoiAdjacent D.center s (D.boundary.owner a) ∧
      VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D L a)) ∧
      (∑ j : Fin L, scaledSectorArea D (ownerStep D j.val a)) -
        (∑ f ∈ fanF, scaledFaceArea D f) =
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 := by
  intro a L kF
  let blkAt (t : Nat) : Fin cert.B0 := (finRotate cert.B0)^[t] bStart
  let arcLen (t : Nat) : Nat := ((List.range t).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum
  let blkF (b : Fin cert.B0) : Finset D.Face :=
    if hNL : isLeafBlock (ec.E.blocks b) = false then
      insert (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL)
        (ec.E.blocks b).excisedFaces
    else (ec.E.blocks b).excisedFaces
  have harc_succ (t : Nat) : arcLen (t + 1) = arcLen t + (ec.E.blocks (blkAt t)).stepLen := by
    simp [arcLen, List.range_succ]
  have harc_mono {t1 t2 : Nat} (hle : t1 ≤ t2) : arcLen t1 ≤ arcLen t2 := by
    have hd : ∀ d : Nat, arcLen t1 ≤ arcLen (t1 + d) := fun d => by
      induction d with
      | zero => simp
      | succ d ih => rw [show t1 + (d + 1) = (t1 + d) + 1 by omega, harc_succ]; omega
    simpa [show t1 + (t2 - t1) = t2 by omega] using hd (t2 - t1)
  have hEndPos (t : Nat) : ownerStep D (arcLen t) a = (ec.E.blocks (blkAt t)).startIdx := by
    induction t with
    | zero => simp [arcLen, blkAt, ownerStep, a]
    | succ t ih =>
      rw [harc_succ]
      change D.boundary.next^[arcLen t + (ec.E.blocks (blkAt t)).stepLen] a = _
      change D.boundary.next^[arcLen t] a = _ at ih
      rw [Nat.add_comm (arcLen t), Function.iterate_add_apply, ih]
      change ownerStep D (ec.E.blocks (blkAt t)).stepLen (ec.E.blocks (blkAt t)).startIdx = _
      rw [ec.E.chained (blkAt t)]; congr 2; dsimp only [blkAt]; rw [Function.iterate_succ_apply']
  have hblk_inj : Set.InjOn (fun t : Fin g => blkAt t.val)
      ((Finset.univ : Finset (Fin g)) : Set (Fin g)) := by
    intro i _ j _ hij; dsimp only at hij
    have hstep : ownerStep D (arcLen i.val) a = ownerStep D (arcLen j.val) a := by
      rw [hEndPos i.val, hEndPos j.val, hij]
    rw [ownerStep_eq_boundaryShift_a1e, ownerStep_eq_boundaryShift_a1e] at hstep
    have heq := (boundaryShift_eq_iff D a
      (lt_of_le_of_lt (harc_mono (Nat.le_of_lt i.isLt)) hL_lt)
      (lt_of_le_of_lt (harc_mono (Nat.le_of_lt j.isLt)) hL_lt)).mp hstep
    by_contra hne
    have hpos : ∀ b : Fin cert.B0, 1 ≤ (ec.E.blocks b).stepLen := fun b => by
      cases ec.E.blocks b <;> simp [K4ExcisionBlock.stepLen]
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · have h1 := harc_mono (show i.val + 1 ≤ j.val by omega); have h2 := harc_succ i.val
      have h3 := hpos (blkAt i.val); omega
    · have h1 := harc_mono (show j.val + 1 ≤ i.val by omega); have h2 := harc_succ j.val
      have h3 := hpos (blkAt j.val); omega
  have hnotB : s ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hsSh
  have hback_inj : ∀ (i j : Fin g) (hi : isLeafBlock (ec.E.blocks (blkAt i.val)) = false)
      (hj : isLeafBlock (ec.E.blocks (blkAt j.val)) = false),
      blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt i.val) hi =
      blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) hj → i = j := by
    intro i j hi hj heq
    have hspI := blockBackingFace_spec ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt i.val) hi
    have hspJ := blockBackingFace_spec ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) hj
    have hapJ : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) hj = s := by
      rcases hApex j.val j.isLt with ⟨_, h⟩ | hpar
      · exact h
      · exfalso
        cases hb : ec.E.blocks (blkAt j.val) <;> rw [hb] at hpar hj <;>
          simp only [blockLeafParent, isLeafBlock, reduceCtorEq, Bool.true_eq_false] at hpar hj
    have hde : (D.boundary.owner (ec.E.blocks (blkAt i.val)).startIdx,
        D.boundary.owner (ec.E.blocks (finRotate cert.B0 (blkAt i.val))).startIdx) ∈
        directedEdges (positiveTriangle (blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) hj)) := by
      rw [← heq, hspI.2.2.2]; exact Finset.mem_insert_self _ _
    rw [hspJ.2.2.2, hapJ] at hde
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hde
    rcases hde with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hblk_inj (Finset.mem_univ i) (Finset.mem_univ j) (excisedComplex_startIdx_inj_a1e ec.E (D.owner_injective h1))
    · exact (hnotB (h2 ▸ D.boundary.owner_boundary _)).elim
    · exact (hnotB (h1 ▸ D.boundary.owner_boundary _)).elim
  have hdisj_bf : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint
      (fun t => blkF (blkAt t.val)) := by
    intro i _ j _ hij; change Disjoint (blkF (blkAt i.val)) (blkF (blkAt j.val))
    rw [Finset.disjoint_left]; intro f hfi hfj
    have hmem_exc : ∀ (t : Fin g), f ∈ blkF (blkAt t.val) →
        (∃ hNL : isLeafBlock (ec.E.blocks (blkAt t.val)) = false,
          f = blockBackingFace ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt t.val) hNL) ∨
        f ∈ (ec.E.blocks (blkAt t.val)).excisedFaces := by
      intro t ht; dsimp only [blkF] at ht
      by_cases hNL : isLeafBlock (ec.E.blocks (blkAt t.val)) = false
      · rw [dite_eq_left hNL] at ht; rcases Finset.mem_insert.mp ht with rfl | h'
        · exact Or.inl ⟨hNL, rfl⟩
        · exact Or.inr h'
      · rw [dite_eq_right hNL] at ht; exact Or.inr ht
    rcases hmem_exc i hfi with ⟨hi, hfiE⟩ | hfiE <;> rcases hmem_exc j hfj with ⟨hj, hfjE⟩ | hfjE
    · exact hij (hback_inj i j hi hj (hfiE.symm.trans hfjE))
    · exact (Finset.mem_sdiff.mp (blockBackingFace_spec ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt i.val) hi).1).2
        (hfiE ▸ Finset.mem_biUnion.mpr ⟨blkAt j.val, Finset.mem_univ _, hfjE⟩)
    · exact (Finset.mem_sdiff.mp (blockBackingFace_spec ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) hj).1).2
        (hfjE ▸ Finset.mem_biUnion.mpr ⟨blkAt i.val, Finset.mem_univ _, hfiE⟩)
    · exact Finset.disjoint_left.mp
        (ec.E.faces_disjoint (Finset.mem_univ (blkAt i.val)) (Finset.mem_univ (blkAt j.val))
          (fun h => hij (hblk_inj (Finset.mem_univ i) (Finset.mem_univ j) h))) hfiE hfjE
  let fanF : Finset D.Face := (Finset.univ : Finset (Fin g)).biUnion fun t => blkF (blkAt t.val)
  have hbt := fun t : Fin g => block_tel_a1e D hT ec hWF he2 s hsSh (blkAt t.val) (hApex t.val t.isLt)
  have hfanF_card : fanF.card = kF := by
    rw [Finset.card_biUnion hdisj_bf]
    have hsum_range : ∀ (m : Nat) (fn : Nat → Nat),
        (∑ t : Fin m, fn t.val) = ((List.range m).map fn).sum := fun m fn => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
        simp only [Fin.val_castSucc, Fin.val_last, List.map_singleton, List.sum_singleton, ih]
    calc ∑ t : Fin g, (blkF (blkAt t.val)).card
        = ∑ t : Fin g, (match ec.E.blocks (blkAt t.val) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) :=
          Finset.sum_congr rfl fun t _ => (hbt t).1
      _ = kF := by
          dsimp only [kF]
          exact hsum_range g (fun u => match ec.E.blocks (blkAt u) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0)
  have hsec_split (m : Nat) :
      (∑ j : Fin (arcLen m), scaledSectorArea D (ownerStep D j.val a)) =
      ∑ t : Fin m, ∑ j : Fin (ec.E.blocks (blkAt t.val)).stepLen,
        scaledSectorArea D (ownerStep D (arcLen t.val + j.val) a) := by
    induction m with
    | zero => change (∑ j : Fin 0, _) = ∑ t : Fin 0, _; simp
    | succ m ih =>
      have hcast : ∀ (p q : Nat) (h : p = q),
          (∑ j : Fin p, scaledSectorArea D (ownerStep D j.val a)) =
          ∑ j : Fin q, scaledSectorArea D (ownerStep D j.val a) := by intro p q h; subst h; rfl
      rw [hcast (arcLen (m + 1)) (arcLen m + (ec.E.blocks (blkAt m)).stepLen) (harc_succ m),
        Fin.sum_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]; rw [ih, Fin.sum_univ_castSucc]; rfl
  have hstep_tel (t : Fin g) :
      (∑ j : Fin (ec.E.blocks (blkAt t.val)).stepLen,
        scaledSectorArea D (ownerStep D (arcLen t.val + j.val) a)) -
      (∑ f ∈ blkF (blkAt t.val), scaledFaceArea D f) =
      (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t.val + 1)) a))) -
       cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen t.val) a)))) / 2 := by
    have hs1 : ∀ j : Fin (ec.E.blocks (blkAt t.val)).stepLen,
        ownerStep D (arcLen t.val + j.val) a = ownerStep D j.val (ec.E.blocks (blkAt t.val)).startIdx := fun j => by
      change D.boundary.next^[arcLen t.val + j.val] a = _
      rw [Nat.add_comm (arcLen t.val), Function.iterate_add_apply]
      change D.boundary.next^[j.val] (ownerStep D (arcLen t.val) a) = _
      rw [hEndPos t.val]; rfl
    have hrot : finRotate cert.B0 (blkAt t.val) = blkAt (t.val + 1) :=
      (Function.iterate_succ_apply' _ _ _).symm
    simp_rw [hs1]
    have h := (hbt t).2.1
    rw [hrot, ← hEndPos (t.val + 1)] at h
    conv_rhs at h => rw [← hEndPos t.val]
    simpa only [blkF] using h
  have hteles : ∀ (m : Nat),
      (∑ t : Fin m,
        (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t.val + 1)) a))) -
         cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen t.val) a)))) / 2) =
      (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen m) a))) -
       cross (scaledCenter D s) (scaledCenter D (D.boundary.owner a))) / 2 := by
    intro m; induction m with
    | zero => simp [arcLen, ownerStep]
    | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring
  have hAdj0 : VoronoiAdjacent D.center s (D.boundary.owner a) := by
    have h := (hbt ⟨0, hgPos⟩).2.2.1; simpa [blkAt, a] using h
  have hAdjG : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D L a)) := by
    have h := (hbt ⟨g - 1, by omega⟩).2.2.2
    have hrot : finRotate cert.B0 (blkAt (g - 1)) = blkAt g := by
      dsimp only [blkAt]
      rw [show (finRotate cert.B0)^[g] bStart = (finRotate cert.B0)^[(g - 1) + 1] bStart by congr 1; omega,
        Function.iterate_succ_apply']
    rw [hrot, ← hEndPos g] at h; exact h
  refine ⟨fanF, hfanF_card, hAdj0, hAdjG, ?_⟩
  rw [hsec_split g, Finset.sum_biUnion hdisj_bf, ← Finset.sum_sub_distrib]
  simp_rw [hstep_tel]; rw [hteles g]
  have hsub : cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D L a))) -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) =
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D L a))) -
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner a)) := by
    unfold orient DiskCovering.Geometry.Basic.vsub; simp only [cross]; ring
  rw [← sub_div, hsub]

/-- Helper: prove `chainPolarSpan D (arcLen g) a < 2 * arcsin (2 / M0)` for any contiguous
sub-arc of length `g` around apex `s ∈ ShellSites D` whose step lengths are `≤ 3`. -/
private theorem arc_short_span_a1e
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (hWF : K4ExcisedWellFormed D cert ec.E) (he2 : cert.e2 = 0)
    {s : Fin D.m} (hsSh : s ∈ ShellSites D)
    (bStart : Fin cert.B0) {g : ℕ} (hgPos : 0 < g)
    (hApex : ∀ t : Nat, t < g →
      (∃ hNL : isLeafBlock (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = false,
        blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf ((finRotate cert.B0)^[t] bStart) hNL = s) ∨
      blockLeafParent (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = some s)
    (hL_lt : ((List.range g).map fun u => (ec.E.blocks ((finRotate cert.B0)^[u] bStart)).stepLen).sum < D.B) :
    chainPolarSpan D (((List.range g).map fun u => (ec.E.blocks ((finRotate cert.B0)^[u] bStart)).stepLen).sum)
      (ec.E.blocks bStart).startIdx < 2 * Real.arcsin (2 / M0) := by
  let blkAt (t : Nat) : Fin cert.B0 := (finRotate cert.B0)^[t] bStart
  let arcLen (t : Nat) : Nat := ((List.range t).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum
  let a := (ec.E.blocks bStart).startIdx
  have harc_succ (t : Nat) : arcLen (t + 1) = arcLen t + (ec.E.blocks (blkAt t)).stepLen := by
    simp [arcLen, List.range_succ]
  have harc_mono {t1 t2 : Nat} (hle : t1 ≤ t2) : arcLen t1 ≤ arcLen t2 := by
    have hd : ∀ d : Nat, arcLen t1 ≤ arcLen (t1 + d) := fun d => by
      induction d with
      | zero => simp
      | succ d ih => rw [show t1 + (d + 1) = (t1 + d) + 1 by omega, harc_succ]; omega
    simpa [show t1 + (t2 - t1) = t2 by omega] using hd (t2 - t1)
  have hEndPos (t : Nat) : ownerStep D (arcLen t) a = (ec.E.blocks (blkAt t)).startIdx := by
    induction t with
    | zero => simp [arcLen, blkAt, ownerStep, a]
    | succ t ih =>
      rw [harc_succ]
      change D.boundary.next^[arcLen t + (ec.E.blocks (blkAt t)).stepLen] a = _
      change D.boundary.next^[arcLen t] a = _ at ih
      rw [Nat.add_comm (arcLen t), Function.iterate_add_apply, ih]
      change ownerStep D (ec.E.blocks (blkAt t)).stepLen (ec.E.blocks (blkAt t)).startIdx = _
      rw [ec.E.chained (blkAt t)]; congr 2; dsimp only [blkAt]; rw [Function.iterate_succ_apply']
  have hAdjAt : ∀ t ≤ g, VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D (arcLen t) a)) := by
    intro t ht
    by_cases hlt : t < g
    · rw [hEndPos t]
      exact (block_tel_a1e D hT ec hWF he2 s hsSh (blkAt t) (hApex t hlt)).2.2.1
    · have htEq : t = g := by omega
      have h := (block_tel_a1e D hT ec hWF he2 s hsSh (blkAt (g - 1)) (hApex (g - 1) (by omega))).2.2.2
      have hrot : finRotate cert.B0 (blkAt (g - 1)) = blkAt t := by
        dsimp only [blkAt]
        rw [show (finRotate cert.B0)^[t] bStart = (finRotate cert.B0)^[(g - 1) + 1] bStart by congr 1; omega,
          Function.iterate_succ_apply']
      rw [hrot, ← hEndPos t] at h; exact h
  have h1gap_lt : ∀ k : Fin D.B, scaledPolarGap D k < 9 / 20 := fun k => by
    have hb3 := (lemma_B3_scaled D hT.1 k).2
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 k).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next k)).2
    rw [alphaMax_Q0_eq] at h1 h2
    have h2a := alpha30Iv_contains.2
    have hlt : 40 * alpha30Iv.hi < 9 * S := by decide +kernel
    have hdiv : ((40 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < ((9 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
    linarith only [hb3, h1, h2, h2a, hdiv]
  have h2a2M_lt : 2 * Real.arcsin (2 / M0) < 12 / 10 := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
    linarith only [h1, hdiv]
  have hspan_add : ∀ (a1 a2 : Nat) (x : Fin D.B),
      chainPolarSpan D (a1 + a2) x = chainPolarSpan D a1 x + chainPolarSpan D a2 (ownerStep D a1 x) := by
    intro a1 a2 x; unfold chainPolarSpan; rw [Fin.sum_univ_add]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_; congr 1
    show D.boundary.next^[a1 + t.val] x = D.boundary.next^[t.val] (D.boundary.next^[a1] x)
    rw [Nat.add_comm a1 t.val, Function.iterate_add_apply]
  have hspan_le_steps : ∀ (r : Nat) (a0 : Fin D.B), chainPolarSpan D r a0 ≤ (r : ℝ) * (9 / 20) := by
    intro r; induction r with
    | zero => intro a0; simp [chainPolarSpan]
    | succ r ih =>
      intro a0
      rw [show r + 1 = 1 + r by omega, hspan_add,
        show chainPolarSpan D 1 a0 = scaledPolarGap D a0 by simp [chainPolarSpan, ownerStep]]
      have := h1gap_lt a0; have := ih (ownerStep D 1 a0); push_cast; linarith
  have hpair_ang : ∀ {i j : Fin D.B},
      VoronoiAdjacent D.center s (D.boundary.owner i) →
      VoronoiAdjacent D.center s (D.boundary.owner j) →
      angle (scaledCenter D (D.boundary.owner i)) (scaledCenter D (D.boundary.owner j)) <
        2 * Real.arcsin (2 / M0) := by
    intro i j hi hj
    have hri := (lemma_B1_radial_band D hT.1 i).1
    have hrj := (lemma_B1_radial_band D hT.1 j).1
    have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    have hdist := scaled_two_step_sqDist_lt D hT.1 hi.symm hj
    set p := scaledCenter D (D.boundary.owner i)
    set q := scaledCenter D (D.boundary.owner j)
    have hsq_eq : sqDist p q / upperRadius ^ 2 =
        (scaledNormRadius D (D.boundary.owner i) - scaledNormRadius D (D.boundary.owner j)) ^ 2 +
        4 * scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j) *
          Real.sin (angle p q / 2) ^ 2 := by
      rw [sqDist_div_U_sq_eq_chordSq]; unfold chordSq; rfl
    have hlt16 : sqDist p q / upperRadius ^ 2 < 16 := by
      rw [div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith
    have hM2 : M0 ^ 2 < scaledNormRadius D (D.boundary.owner i) *
        scaledNormRadius D (D.boundary.owner j) := by
      rw [_root_.sq]; exact mul_lt_mul hri hrj.le hM0_pos (by linarith)
    have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc p q).1])
        (by linarith [(angle_mem_Icc p q).2, Real.pi_pos])
    have hsin_lt : Real.sin (angle p q / 2) < 2 / M0 := by
      rw [lt_div_iff₀ hM0_pos]
      have h1 : 4 * M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 < 16 := by
        have hle := mul_le_mul_of_nonneg_right (by linarith : 4 * M0 ^ 2 ≤
          4 * (scaledNormRadius D (D.boundary.owner i) *
            scaledNormRadius D (D.boundary.owner j))) (sq_nonneg (Real.sin (angle p q / 2)))
        rw [hsq_eq] at hlt16
        linarith [sq_nonneg (scaledNormRadius D (D.boundary.owner i) -
          scaledNormRadius D (D.boundary.owner j))]
      nlinarith [mul_nonneg hsin_nn hM0_pos.le]
    have h2M : 2 / M0 ≤ 1 := by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]
    have has := Real.arcsin_lt_arcsin (by linarith) hsin_lt h2M
    rw [Real.arcsin_sin (by linarith [(angle_mem_Icc p q).1, Real.pi_pos])
      (by linarith [(angle_mem_Icc p q).2])] at has
    linarith
  have hStepLe3 (b : Fin cert.B0) : (ec.E.blocks b).stepLen ≤ 3 := by
    cases ec.E.blocks b <;> simp [K4ExcisionBlock.stepLen]
  have hshort_all : ∀ t ≤ g, chainPolarSpan D (arcLen t) a < 2 * Real.arcsin (2 / M0) := by
    intro t; induction t with
    | zero =>
      intro _
      change (∑ _ : Fin 0, scaledPolarGap D _) < 2 * Real.arcsin (2 / M0)
      rw [Fin.sum_univ_zero]
      have hM0_pos : 0 < M0 := by unfold M0; rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac]; norm_num
      linarith [Real.arcsin_pos.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hM0_pos)]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep_le : chainPolarSpan D (ec.E.blocks (blkAt t)).stepLen (ownerStep D (arcLen t) a) ≤ 27 / 20 := by
        have h1 := hspan_le_steps (ec.E.blocks (blkAt t)).stepLen (ownerStep D (arcLen t) a)
        have h2 : ((ec.E.blocks (blkAt t)).stepLen : ℝ) ≤ 3 := by exact_mod_cast hStepLe3 _
        linarith
      have htot_lt : chainPolarSpan D (arcLen (t + 1)) a < 3 := by
        rw [harc_succ, hspan_add]; linarith
      have hid := chainPolarSpan_angle_identity D hT.1 a (r := arcLen (t + 1))
        (lt_of_le_of_lt (harc_mono ht) hL_lt).le
      have hang := hpair_ang (by simpa [arcLen, ownerStep] using hAdjAt 0 (by omega)) (hAdjAt (t + 1) ht)
      change angle (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t + 1)) a))) < _ at hang
      rw [hid.2.2.2.2, min_lt_iff] at hang
      rcases hang with h1 | h2
      · exact h1
      · linarith [Real.pi_gt_three]
  exact hshort_all g le_rfl

/-- **Master `a = 1, e2 = 0` Excised-Fan Bound** on `m = 30, B ∈ {17, 18}`:
- non-leaf fan: `fan.fanBnds.length ≤ max 3 (fanDegree D s)`;
- `.leaf4` fan: `fan.fanBnds.length ≤ 3` (so `gL + gR ≤ 2 ≤ 4`);
- `.leaf4Cm4` fan: `fan.fanBnds.length ≤ 1` (so `gL + gR = 0`, closing all `21/21` `kind = 103` slices!). -/
theorem a1_excised_fan_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB1718 : D.B = 17 ∨ D.B = 18)
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (hWF : K4ExcisedWellFormed D cert ec.E) (ha1 : cert.a = 1) (he2 : cert.e2 = 0)
    (hQ0 : quadCapCount D = 0)
    (hConn : DeepGraphConnected D) (hCoreE : ExcisedCoreBlockCover D ec.E)
    (idx : Fin (extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE).size) :
    let P := extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    ((∀ b ∈ fan.fanBnds, isLeafBlock (ec.E.blocks b) = false) →
      fan.fanBnds.length ≤ max 3 (fanDegree D (P.vertex idx))) ∧
    ((∃ b ∈ fan.fanBnds, match ec.E.blocks b with | .leaf4 _ _ => True | _ => False) →
      fan.fanBnds.length ≤ 3) ∧
    ((∃ b ∈ fan.fanBnds, match ec.E.blocks b with | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => True | _ => False) →
      fan.fanBnds.length ≤ 1) := by
  intro P fan
  set s := P.vertex idx
  have hsSh : s ∈ ShellSites D := by
    have hm : s ∈ excisedInteriorSites ec.E ∩
        DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := P.vertex_mem idx
    rw [excisedInteriorSites_inter_shell ec.E] at hm
    exact (Finset.mem_sdiff.mp hm).1
  have hStepLe3 (b : Fin cert.B0) : (ec.E.blocks b).stepLen ≤ 3 := by
    cases ec.E.blocks b <;> simp [K4ExcisionBlock.stepLen]
  have hStepGe1 (b : Fin cert.B0) : 1 ≤ (ec.E.blocks b).stepLen := by
    cases ec.E.blocks b <;> simp [K4ExcisionBlock.stepLen]
  have hNQ := all_nonQuad_of_e2_zero_a1e hWF he2
  have hLeafUniq : ∀ b1 b2 : Fin cert.B0,
      isLeafBlock (ec.E.blocks b1) = true → isLeafBlock (ec.E.blocks b2) = true → b1 = b2 := by
    intro b1 b2 h1 h2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hWF.leaf_count.trans ha1)
    have m1 : b1 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have m2 : b2 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    exact (Finset.mem_singleton.mp m1).trans (Finset.mem_singleton.mp m2).symm
  have hB18_noEar : D.B = 18 → ∀ b : Fin cert.B0,
      isLeafBlock (ec.E.blocks b) = false → ec.E.blocks b = .ordinary (ec.E.blocks b).startIdx := by
    intro h18 b hNL
    have haPos : 1 ≤ attachedLeafCount D := by
      have hc := hWF.leaf_count.trans ha1
      unfold attachedLeafCount; rw [← ec.leafEq]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      have hxb : x ∈ Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (ec.E.blocks i) = true := by
        rw [hx]; simp
      have hLx := (Finset.mem_filter.mp hxb).2
      have hle : (ec.E.blocks x).excisedLeaves ⊆ ec.E.excisedLeafSites :=
        Finset.subset_biUnion_of_mem (fun i : Fin cert.B0 => (ec.E.blocks i).excisedLeaves) (Finset.mem_univ x)
      have hneL : (ec.E.blocks x).excisedLeaves.Nonempty := by
        cases hblk : ec.E.blocks x <;> simp [isLeafBlock, K4ExcisionBlock.excisedLeaves, hblk] at hLx ⊢
      exact Finset.card_pos.mpr (hneL.mono hle)
    have he10 : singleEarCount D = 0 := by
      by_contra hne
      have := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 (by omega); omega
    have hq := hNQ b
    cases hb : ec.E.blocks b with
    | ordinary _ => rfl
    | singleEar kEar hEar =>
      exfalso
      have hSE : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D kEar :=
        ⟨hEar, fun hq => by
          have hpos : 0 < quadCapCount D :=
            Finset.card_pos.mpr ⟨kEar, Finset.mem_filter.mpr ⟨Finset.mem_univ kEar, hq⟩⟩
          omega⟩
      have hpos : 0 < singleEarCount D :=
        Finset.card_pos.mpr ⟨kEar, Finset.mem_filter.mpr ⟨Finset.mem_univ kEar, hSE⟩⟩
      omega
    | forwardQuad _ _ => simp [isQuadBlock, hb] at hq
    | backwardQuad _ _ => simp [isQuadBlock, hb] at hq
    | leaf4 _ _ => simp [isLeafBlock, hb] at hNL
    | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hb] at hNL
  have hSubArc : ∀ {g : ℕ} (hgPos : 0 < g) (bSpec : Fin cert.B0),
      g ≤ fan.fanBnds.length → bSpec ∈ fan.fanBnds →
      ∃ (bStart : Fin cert.B0) (idxSpec : Fin g),
        (finRotate cert.B0)^[idxSpec.val] bStart = bSpec ∧
        (∀ t < g, (finRotate cert.B0)^[t] bStart ∈ fan.fanBnds) ∧
        (∀ t < g,
          (∃ hNL : isLeafBlock (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = false,
            blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf ((finRotate cert.B0)^[t] bStart) hNL = s) ∨
          blockLeafParent (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = some s) := by
    intro g hgPos bSpec hgLen hbSpec
    rw [fan.bnds_eq_arc] at hbSpec
    obtain ⟨r0, _, hr0⟩ := List.mem_map.mp hbSpec
    let s0 := min r0.val (fan.fanBnds.length - g)
    let bStart := (finRotate cert.B0)^[s0]
      (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx ec.E hWF.leaf4Cm4_wf P ((finRotate P.size).symm idx))
    have hblkIn : ∀ t < g, (finRotate cert.B0)^[t] bStart ∈ fan.fanBnds := fun t ht => by
      rw [fan.bnds_eq_arc]
      exact List.mem_map.mpr ⟨⟨s0 + t, by omega⟩, List.mem_finRange _, by
        dsimp only [bStart]; rw [← Function.iterate_add_apply, Nat.add_comm]⟩
    refine ⟨bStart, ⟨r0.val - s0, by omega⟩, ?_, hblkIn, fun t ht => (fan.mem_bnds_iff _).mp (hblkIn t ht)⟩
    dsimp only [bStart]; rw [← Function.iterate_add_apply, show r0.val - s0 + s0 = r0.val by omega, hr0]
  have heul := face_count_euler D
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1: non-leaf fan ⇒ `fan.fanBnds.length ≤ max 3 (fanDegree D s)`
    intro hAllNL
    by_cases hallOrd : ∀ b ∈ fan.fanBnds, ec.E.blocks b = .ordinary (ec.E.blocks b).startIdx
    · have hSub : fan.fanBnds.toFinset.image (fun b => (ec.E.blocks b).startIdx) ⊆ shellBoundaryEdges D s := by
        intro k hk; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
        have hb' := List.mem_toFinset.mp hb
        have hNL := hAllNL b hb'
        have hsp := blockBackingFace_spec ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL
        have hnext : (ec.E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next (ec.E.blocks b).startIdx := by
          have hc := ec.E.chained b; rw [hallOrd b hb'] at hc; exact hc.symm
        have hEqF := boundaryEdgeFace_unique D (ec.E.blocks b).startIdx
          (by rw [hsp.2.2.1]; simp) (by rw [hsp.2.2.1, hnext]; simp)
        have hval := hsp.2.2.1
        rw [hEqF, boundaryEdgeFace_val D (ec.E.blocks b).startIdx, hnext] at hval
        have hnotB : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL ∉ BoundarySites D :=
          Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsp.2.1).1
        have hm : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL ∈
            ({D.boundary.owner (ec.E.blocks b).startIdx,
              D.boundary.owner (D.boundary.next (ec.E.blocks b).startIdx),
              boundaryEdgeApex D (ec.E.blocks b).startIdx} : Finset (Fin D.m)) := by rw [hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hapEq : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL =
            boundaryEdgeApex D (ec.E.blocks b).startIdx := by
          rcases hm with h | h | h
          · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
          · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
          · exact h
        rcases (fan.mem_bnds_iff b).mp hb' with ⟨_, hap⟩ | hpar
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hapEq.symm.trans hap⟩
        · exfalso; cases hblk : ec.E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
      have hLe : fan.fanBnds.length ≤ fanDegree D s := by
        calc fan.fanBnds.length = fan.fanBnds.toFinset.card :=
              (List.toFinset_card_of_nodup fan.bnds_nodup).symm
          _ = (fan.fanBnds.toFinset.image (fun b => (ec.E.blocks b).startIdx)).card :=
              (Finset.card_image_of_injective _ (excisedComplex_startIdx_inj_a1e ec.E)).symm
          _ ≤ (shellBoundaryEdges D s).card := Finset.card_le_card hSub
          _ = fanDegree D s := rfl
      exact hLe.trans (le_max_right _ _)
    · by_contra hgt; push Not at hgt
      have hlen4 : 4 ≤ fan.fanBnds.length := by omega
      push Not at hallOrd; obtain ⟨bEar, hbEarMem, hbEarNO⟩ := hallOrd
      have hB17 : D.B = 17 := by
        rcases hB1718 with h17 | h18; exact h17
        exact absurd (hB18_noEar h18 bEar (hAllNL bEar hbEarMem)) hbEarNO
      obtain ⟨bStart, idxE, hAtE, hIn, hAp⟩ := hSubArc (g := 4) (by decide) bEar hlen4 hbEarMem
      let blkAt (t : Nat) := (finRotate cert.B0)^[t] bStart
      have hbEar2 : 2 ≤ (ec.E.blocks bEar).stepLen := by
        have hNL := hAllNL bEar hbEarMem; have hq := hNQ bEar
        cases hb : ec.E.blocks bEar <;>
          simp [isLeafBlock, isQuadBlock, K4ExcisionBlock.startIdx, K4ExcisionBlock.stepLen, hb] at hNL hq hbEarNO ⊢
      have hL5 : 5 ≤ ((List.range 4).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum := by
        have hsum := fun (t : Nat) => hStepGe1 (blkAt t)
        rcases (show idxE.val = 0 ∨ idxE.val = 1 ∨ idxE.val = 2 ∨ idxE.val = 3 by omega) with h | h | h | h <;>
        · have heq : (ec.E.blocks (blkAt idxE.val)).stepLen = (ec.E.blocks bEar).stepLen := by
            dsimp only [blkAt]; rw [hAtE]
          rw [h] at heq; simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons,
            List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
          have := hsum 0; have := hsum 1; have := hsum 2; have := hsum 3; omega
      have hL12 : ((List.range 4).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum ≤ 12 := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil]
        have := hStepLe3 (blkAt 0); have := hStepLe3 (blkAt 1); have := hStepLe3 (blkAt 2)
        have := hStepLe3 (blkAt 3); omega
      have hL_lt : ((List.range 4).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum < D.B := by omega
      obtain ⟨_, _, hA0, hAG, _⟩ := excised_arc_sector_face_telescope_a1 D hT ec hWF he2 hsSh bStart (by decide) hAp hL_lt
      have hsh := arc_short_span_a1e D hT ec hWF he2 hsSh bStart (by decide) hAp hL_lt
      exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hL_lt hA0 hAG hsh (by omega)
  · -- Branch 2: `.leaf4` fan ⇒ `fan.fanBnds.length ≤ 3` (`gL + gR ≤ 2 ≤ 4`)
    rintro ⟨bLeaf, hbLeafMem, hbLeafKind⟩
    by_contra hgt; push Not at hgt
    obtain ⟨bStart, idxL, hAtL, hIn, hAp⟩ := hSubArc (g := 4) (by decide) bLeaf hgt hbLeafMem
    let blkAt (t : Nat) := (finRotate cert.B0)^[t] bStart
    have hbLeafIs : isLeafBlock (ec.E.blocks bLeaf) = true := by
      cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
    have hbLeaf2 : (ec.E.blocks bLeaf).stepLen = 2 := by
      cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
    have hL5 : 5 ≤ ((List.range 4).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum := by
      have hsum := fun (t : Nat) => hStepGe1 (blkAt t)
      rcases (show idxL.val = 0 ∨ idxL.val = 1 ∨ idxL.val = 2 ∨ idxL.val = 3 by omega) with h | h | h | h <;>
      · have heq : (ec.E.blocks (blkAt idxL.val)).stepLen = 2 := by
          dsimp only [blkAt]; rw [hAtL, hbLeaf2]
        rw [h] at heq; simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
        have := hsum 0; have := hsum 1; have := hsum 2; have := hsum 3; omega
    have hL12 : ((List.range 4).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum ≤ 12 := by
      simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil]
      have := hStepLe3 (blkAt 0); have := hStepLe3 (blkAt 1); have := hStepLe3 (blkAt 2)
      have := hStepLe3 (blkAt 3); omega
    have hL_lt : ((List.range 4).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum < D.B := by
      rcases hB1718 with h | h <;> omega
    obtain ⟨fanF, hCard, hA0, hAG, htel⟩ := excised_arc_sector_face_telescope_a1 D hT ec hWF he2 hsSh bStart (by decide) hAp hL_lt
    have hsh := arc_short_span_a1e D hT ec hWF he2 hsSh bStart (by decide) hAp hL_lt
    rcases hB1718 with hB17 | hB18
    · exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hL_lt hA0 hAG hsh (by omega)
    · have hOtherOrd : ∀ t < 4, t ≠ idxL.val →
          ec.E.blocks (blkAt t) = .ordinary (ec.E.blocks (blkAt t)).startIdx := by
        intro t ht hne
        have hNL : isLeafBlock (ec.E.blocks (blkAt t)) = false := by
          cases hLb : isLeafBlock (ec.E.blocks (blkAt t)) with
          | false => rfl
          | true =>
            exfalso
            have hEq := hLeafUniq _ _ hLb hbLeafIs
            have hEq2 : (finRotate cert.B0)^[t] bStart = (finRotate cert.B0)^[idxL.val] bStart :=
              hEq.trans hAtL.symm
            have hLenLe : 4 ≤ cert.B0 := by
              have := fan.bnds_nodup.length_le_card; simp only [Fintype.card_fin] at this; omega
            have hval : ∀ (n : Nat) (x : Fin cert.B0), ((finRotate cert.B0)^[n] x).val = (x.val + n) % cert.B0 := by
              intro n; induction n with
              | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
              | succ m ih =>
                intro x; rw [Function.iterate_succ_apply',
                  DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih,
                  Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            have hvE := congrArg Fin.val hEq2; rw [hval, hval] at hvE
            have hs := bStart.isLt
            have hmod : ∀ k < cert.B0, (bStart.val + k) % cert.B0 =
                if bStart.val + k < cert.B0 then bStart.val + k else bStart.val + k - cert.B0 := by
              intro k hk; split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
              calc (bStart.val + k) % cert.B0 = ((bStart.val + k - cert.B0) + cert.B0) % cert.B0 := by congr 1; omega
                _ = (bStart.val + k - cert.B0) % cert.B0 := Nat.add_mod_right _ _
                _ = bStart.val + k - cert.B0 := Nat.mod_eq_of_lt (by omega)
            rw [hmod t (by omega), hmod idxL.val (by omega)] at hvE
            exact hne (by split_ifs at hvE <;> omega)
        exact hB18_noEar hB18 (blkAt t) hNL
      have hL5Eq : ((List.range 4).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum = 5 := by
        have hstL : (ec.E.blocks (blkAt idxL.val)).stepLen = 2 := by dsimp only [blkAt]; rw [hAtL, hbLeaf2]
        have hstO : ∀ u < 4, u ≠ idxL.val → (ec.E.blocks (blkAt u)).stepLen = 1 := fun u hu hne => by
          rw [hOtherOrd u hu hne]; rfl
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, zero_add]
        have hL0 := hstL; have hO0 := hstO 0 (by decide); have hO1 := hstO 1 (by decide)
        have hO2 := hstO 2 (by decide); have hO3 := hstO 3 (by decide)
        fin_cases idxL
        · change (ec.E.blocks (blkAt 0)).stepLen = 2 at hL0
          rw [hL0, hO1 (by decide), hO2 (by decide), hO3 (by decide)]; rfl
        · change (ec.E.blocks (blkAt 1)).stepLen = 2 at hL0
          rw [hO0 (by decide), hL0, hO2 (by decide), hO3 (by decide)]; rfl
        · change (ec.E.blocks (blkAt 2)).stepLen = 2 at hL0
          rw [hO0 (by decide), hO1 (by decide), hL0, hO3 (by decide)]; rfl
        · change (ec.E.blocks (blkAt 3)).stepLen = 2 at hL0
          rw [hO0 (by decide), hO1 (by decide), hO2 (by decide), hL0]; rfl
      have hkF7 : fanF.card = 7 := by
        rw [hCard]
        have hfl : (match ec.E.blocks (blkAt idxL.val) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 4 := by
          dsimp only [blkAt]; rw [hAtL]; cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
        have hfo : ∀ u < 4, u ≠ idxL.val → (match ec.E.blocks (blkAt u) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 1 :=
          fun u hu hne => by rw [hOtherOrd u hu hne]
        dsimp only [blkAt] at hfl hfo
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, zero_add]
        have hL0 := hfl; have hO0 := hfo 0 (by decide); have hO1 := hfo 1 (by decide)
        have hO2 := hfo 2 (by decide); have hO3 := hfo 3 (by decide)
        have hadd4 : ∀ a b c d : Nat, a = 4 → b = 1 → c = 1 → d = 1 →
            a + 0 + (b + 0) + (c + 0) + (d + 0) = 7 := by omega
        have hadd4' : ∀ a b c d : Nat, a = 1 → b = 4 → c = 1 → d = 1 →
            a + 0 + (b + 0) + (c + 0) + (d + 0) = 7 := by omega
        have hadd4'' : ∀ a b c d : Nat, a = 1 → b = 1 → c = 4 → d = 1 →
            a + 0 + (b + 0) + (c + 0) + (d + 0) = 7 := by omega
        have hadd4''' : ∀ a b c d : Nat, a = 1 → b = 1 → c = 1 → d = 4 →
            a + 0 + (b + 0) + (c + 0) + (d + 0) = 7 := by omega
        fin_cases idxL
        · dsimp only [Fin.val_mk] at hL0 hO0 hO1 hO2 hO3
          exact hadd4 _ _ _ _ hL0 (hO1 (by decide)) (hO2 (by decide)) (hO3 (by decide))
        · dsimp only [Fin.val_mk] at hL0 hO0 hO1 hO2 hO3
          exact hadd4' _ _ _ _ (hO0 (by decide)) hL0 (hO2 (by decide)) (hO3 (by decide))
        · dsimp only [Fin.val_mk] at hL0 hO0 hO1 hO2 hO3
          exact hadd4'' _ _ _ _ (hO0 (by decide)) (hO1 (by decide)) hL0 (hO3 (by decide))
        · dsimp only [Fin.val_mk] at hL0 hO0 hO1 hO2 hO3
          exact hadd4''' _ _ _ _ (hO0 (by decide)) (hO1 (by decide)) (hO2 (by decide)) hL0
      exact short_sep_cap_excluded_of_telescope_kF D hT (kF := 7) (n := 13) (fRem := 35)
        (tauN := 1146511781) (gN := 7) (gD := 10)
        (by omega) hL_lt (by omega) (by omega) hA0 hAG hsh fanF hkF7 htel (by simp)
  · -- Branch 3: `.leaf4Cm4` fan ⇒ `fan.fanBnds.length ≤ 1` (`gL + gR = 0`).
    rintro ⟨bLeaf, hbLeafMem, hbLeafKind⟩
    by_contra hgt; push Not at hgt
    obtain ⟨bStart, idxL, hAtL, hIn, hAp⟩ := hSubArc (g := 2) (by decide) bLeaf hgt hbLeafMem
    let blkAt (t : Nat) := (finRotate cert.B0)^[t] bStart
    have hbLeafIs : isLeafBlock (ec.E.blocks bLeaf) = true := by
      cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
    have hbLeaf3 : (ec.E.blocks bLeaf).stepLen = 3 := by
      cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
    have hrotNe : blkAt 0 ≠ blkAt 1 := by
      intro heq
      have hB0ge2 : 2 ≤ cert.B0 := by
        have h := fan.bnds_nodup.length_le_card; simp only [Fintype.card_fin] at h; omega
      have hval : ((finRotate cert.B0 bStart).val) = (bStart.val + 1) % cert.B0 :=
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val bStart
      have hv := congrArg Fin.val heq; simp only [blkAt, Function.iterate_zero_apply, Function.iterate_one] at hv
      rw [hval] at hv; have hs := bStart.isLt
      by_cases hlt : bStart.val + 1 < cert.B0
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hEq : bStart.val + 1 = cert.B0 := by omega
        rw [hEq, Nat.mod_self] at hv; omega
    let otherT : Nat := if idxL.val = 0 then 1 else 0
    have hOtherLt : otherT < 2 := by dsimp only [otherT]; split_ifs <;> decide
    have hOtherNe : blkAt otherT ≠ bLeaf := by
      rw [← hAtL]; dsimp only [otherT]; split_ifs with h0
      · rw [h0]; exact hrotNe.symm
      · rw [show idxL.val = 1 by omega]; exact hrotNe
    have hOtherNL : isLeafBlock (ec.E.blocks (blkAt otherT)) = false := by
      cases hLb : isLeafBlock (ec.E.blocks (blkAt otherT)) with
      | false => rfl
      | true => exact absurd (hLeafUniq _ _ hLb hbLeafIs) hOtherNe
    have hOtherCases : ec.E.blocks (blkAt otherT) = .ordinary (ec.E.blocks (blkAt otherT)).startIdx ∨
        ∃ kE hE, ec.E.blocks (blkAt otherT) = .singleEar kE hE := by
      have hq := hNQ (blkAt otherT)
      cases hb : ec.E.blocks (blkAt otherT) with
      | ordinary _ => exact Or.inl (by simp [K4ExcisionBlock.startIdx])
      | singleEar kE hE => exact Or.inr ⟨kE, hE, rfl⟩
      | forwardQuad _ _ => simp [isQuadBlock, hb] at hq
      | backwardQuad _ _ => simp [isQuadBlock, hb] at hq
      | leaf4 _ _ => simp [isLeafBlock, hb] at hOtherNL
      | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hb] at hOtherNL
    have hL_sum : ((List.range 2).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum =
        3 + (ec.E.blocks (blkAt otherT)).stepLen := by
      simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, zero_add]
      have hstL : (ec.E.blocks (blkAt idxL.val)).stepLen = 3 := by dsimp only [blkAt]; rw [hAtL, hbLeaf3]
      dsimp only [otherT]; split_ifs with h0
      · rw [h0] at hstL; omega
      · rw [show idxL.val = 1 by omega] at hstL; omega
    have hOtherLe2 : (ec.E.blocks (blkAt otherT)).stepLen ≤ 2 := by
      rcases hOtherCases with ho | ⟨_, _, hs⟩
      · rw [ho]; simp [K4ExcisionBlock.stepLen]
      · rw [hs]; simp [K4ExcisionBlock.stepLen]
    have hL_lt : ((List.range 2).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum < D.B := by
      rcases hB1718 with h | h <;> omega
    obtain ⟨fanF, hCard, hA0, hAG, htel⟩ := excised_arc_sector_face_telescope_a1 D hT ec hWF he2 hsSh bStart (by decide) hAp hL_lt
    have hsh := arc_short_span_a1e D hT ec hWF he2 hsSh bStart (by decide) hAp hL_lt
    rcases hOtherCases with ho | ⟨kE, hE, hsE⟩
    · have hL4 : ((List.range 2).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum = 4 := by
        rw [hL_sum, ho]; rfl
      have hkF6 : fanF.card = 6 := by
        rw [hCard]
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, zero_add]
        have hfl : (match ec.E.blocks (blkAt idxL.val) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 5 := by
          dsimp only [blkAt]; rw [hAtL]; cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
        have hfo : (match ec.E.blocks (blkAt otherT) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 1 := by
          rw [ho]
        dsimp only [otherT] at hfo
        have hadd2 : ∀ a b : Nat, a = 5 → b = 1 → a + 0 + (b + 0) = 6 := by omega
        have hadd2' : ∀ a b : Nat, a = 1 → b = 5 → a + 0 + (b + 0) = 6 := by omega
        dsimp only [blkAt, otherT] at hfl hfo
        fin_cases idxL
        · dsimp only [Fin.val_mk, ↓reduceIte] at hfl hfo; exact hadd2 _ _ hfl hfo
        · dsimp only [Fin.val_mk] at hfl hfo; rw [ite_eq_right (by decide : (1 : Nat) ≠ 0)] at hfo
          exact hadd2' _ _ hfo hfl
      rcases hB1718 with hB17 | hB18
      · exact short_sep_cap_excluded_of_telescope_kF D hT (kF := 6) (n := 13) (fRem := 35)
          (tauN := 1146511781) (gN := 7) (gD := 10)
          (by omega) hL_lt (by omega) (by omega) hA0 hAG hsh fanF hkF6 htel (by simp)
      · exact short_sep_cap_excluded_of_telescope_kF D hT (kF := 6) (n := 14) (fRem := 34)
          (tauN := 1128410974) (gN := 3) (gD := 20)
          (by omega) hL_lt (by omega) (by omega) hA0 hAG hsh fanF hkF6 htel (by simp)
    · rcases hB1718 with hB17 | hB18
      · have hL5 : ((List.range 2).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum = 5 := by
          rw [hL_sum, hsE]; rfl
        exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hL_lt hA0 hAG hsh (by omega)
      · have ho := hB18_noEar hB18 (blkAt otherT) hOtherNL
        rw [hsE] at ho; cases ho

private theorem canonStep_singlePocket_mem_a1e
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D) (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) (ha1 : cert.a = 1) :
    let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
      D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val
    ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip _ _ _ _ _ _ _ => tip ∈ survivingSinglePocketSites D E
      | _ => True := by
  intro CD j
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
  let st := extractExcisedCoreStep D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
    hWF.leaf_per_site_le_one hNoP3 (fun i p hp => hWF.a_pos_no_double_leaf (by omega) i p hp) P CR
  change match DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step with
    | .singlePocket tip _ _ _ _ _ _ _ => tip ∈ survivingSinglePocketSites D E
    | _ => True
  by_cases hBnd : CR.outerCoreApex j ∈ BoundarySites D
  · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO D hT hConn E
        hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P CR j hBnd).step := by
      simp [st, extractExcisedCoreStep, hBnd]
    rw [hst]; trivial
  · by_cases hSingle : CR.outerCoreApex j ∈ survivingSinglePocketSites D E
    · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket D hT hConn E
          hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one P CR j hSingle).step := by
        simp [st, extractExcisedCoreStep, hBnd, hSingle]
      rw [hst]
      dsimp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket, DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf]
      exact hSingle
    · have hNotS1 : (st j).step.isSinglePocket = false :=
        Bool.eq_false_iff.mpr (fun h => hSingle ((st j).isSingle_iff.mp h))
      cases hst : (st j).step with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hNotS1; cases hNotS1
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

private theorem leaf4_fanDegree_eq_two (D : RadialStrictVoronoiCover 30 radius)
    (hB4 : 4 ≤ D.B) (lf : PhysicalLeaf4 D) :
    fanDegree D lf.x = 2 := by
  have hst := lf.sites_distinct
  have hb4 := boundary_four_distinct_a1e D hB4 lf.k0
  have hne01 : lf.k0 ≠ D.boundary.next lf.k0 := hb4.1
  have hsub : shellBoundaryEdges D lf.x = {lf.k0, D.boundary.next lf.k0} := by
    ext k; simp only [shellBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hap
      have hxF : lf.x ∈ (boundaryEdgeFace D k).val := hap ▸ (boundaryEdgeApex_spec D k).1
      have hInc : boundaryEdgeFace D k ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D lf.x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩
      rw [lf.hIncX] at hInc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
      have hnb : ∀ j : Fin D.B, lf.p ≠ D.boundary.owner j := fun j h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary j)
      have hxl : ∀ j : Fin D.B, lf.x ≠ D.boundary.owner j := fun j h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp
          (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
          (h ▸ D.boundary.owner_boundary j)
      rcases hInc with h1 | h2 | h3 | h4
      · exfalso
        have hm := boundaryEdgeFace_mem_left D k; rw [h1, lf.hf1_val] at hm
        have hm' := boundaryEdgeFace_mem_right D k; rw [h1, lf.hf1_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h <;> rcases hm' with h' | h' | h' <;>
          first | exact hnb _ h.symm | exact hnb _ h'.symm | exact hxl _ h.symm | exact hxl _ h'.symm |
            exact owner_ne_next_a1e D hB4 k (D.owner_injective (h.trans h'.symm))
      · left
        have hm := boundaryEdgeFace_mem_left D k; rw [h2, lf.hf2_val] at hm
        have hm' := boundaryEdgeFace_mem_right D k; rw [h2, lf.hf2_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h
        · exact (hxl _ h.symm).elim
        · exact D.owner_injective h
        · rcases hm' with h' | h' | h'
          · exact (hxl _ h'.symm).elim
          · exact (hb4.2.1 (by
              have heq := D.owner_injective h; have hne := D.owner_injective h'
              have h2 : D.boundary.next (D.boundary.next lf.k0) = lf.k0 := heq ▸ hne
              simpa [ownerStep, Function.iterate_succ_apply'] using h2.symm)).elim
          · exact (owner_ne_next_a1e D hB4 k (D.owner_injective (h.trans h'.symm))).elim
      · right
        have hm := boundaryEdgeFace_mem_left D k; rw [h3, lf.hf3_val] at hm
        have hm' := boundaryEdgeFace_mem_right D k; rw [h3, lf.hf3_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h
        · exact (hxl _ h.symm).elim
        · exact D.owner_injective h
        · rcases hm' with h' | h' | h'
          · exact (hxl _ h'.symm).elim
          · exact (hb4.2.2.2.2.1 (by
              have heq := D.owner_injective h; have hne := D.owner_injective h'
              have h3' : D.boundary.next (ownerStep D 2 lf.k0) = D.boundary.next lf.k0 := heq ▸ hne
              simpa [ownerStep, Function.iterate_succ_apply'] using h3'.symm)).elim
          · exact (owner_ne_next_a1e D hB4 k (D.owner_injective (h.trans h'.symm))).elim
      · exfalso
        have hm := boundaryEdgeFace_mem_left D k; rw [h4, lf.hf4_val] at hm
        have hm' := boundaryEdgeFace_mem_right D k; rw [h4, lf.hf4_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h <;> rcases hm' with h' | h' | h' <;>
          first | exact hnb _ h.symm | exact hnb _ h'.symm | exact hxl _ h.symm | exact hxl _ h'.symm |
            exact owner_ne_next_a1e D hB4 k (D.owner_injective (h.trans h'.symm))
    · rintro (rfl | rfl)
      · have hEq : boundaryEdgeFace D lf.k0 = lf.f2 :=
          (boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)).symm
        have hsp := boundaryEdgeApex_spec D lf.k0; rw [hEq, lf.hf2_val] at hsp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp.1 with h | h | h; exact h; exact (hsp.2.1 h).elim; exact (hsp.2.2 h).elim
      · have hEq : boundaryEdgeFace D (D.boundary.next lf.k0) = lf.f3 :=
          (boundaryEdgeFace_unique D (D.boundary.next lf.k0) (by rw [lf.hf3_val]; simp)
            (by rw [lf.hf3_val]; simp [ownerStep])).symm
        have hsp := boundaryEdgeApex_spec D (D.boundary.next lf.k0); rw [hEq, lf.hf3_val] at hsp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp.1 with h | h | h; exact h; exact (hsp.2.1 h).elim
        exact (hsp.2.2 (by simpa [ownerStep] using h)).elim
  unfold fanDegree; rw [hsub, Finset.card_pair hne01]

/-- Direct bridge from `a1_excised_fan_bounds` to the `core_g_le`, `core_gLp_le`, and
`singlePocket_g_le` bounds for ANY `canonicalizeCorridorDecomp_sameCert_gThr` output (`a = 1, e2 = 0`). -/
theorem a1_canon_fan_g3_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB1718 : D.B = 17 ∨ D.B = 18)
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (lk : K4LeafKindMatchesCert D cert)
    (hchk : checkK4Slice cert = true) (hMatch : MatchesK4Family D cert)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D) (hCoreE : ExcisedCoreBlockCover D ec.E)
    (hWF : K4ExcisedWellFormed D cert ec.E)
    (hNoP3 : ∀ v ∈ survivingPureShell D ec.E, (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1)
    (hNo00 : K4No00Guard D cert)
    (ha1 : cert.a = 1) (he2 : cert.e2 = 0)
    {gMax s1gMax gLpMax : ℕ}
    (hGMax : 4 ≤ gMax) (hS1g3 : 3 ≤ s1gMax)
    (hGLpOk : cert.kind ≠ .v4fCm4 → 2 ≤ gLpMax)
    (hTipOk : ∀ s ∈ survivingSinglePocketSites D ec.E, fanDegree D s ≤ s1gMax)
    (hSigLp :
      (∀ j : Fin (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
          D hT hchk hMatch ec.E hGThr hConn hCoreE hWF hNoP3 hNo00).val.R,
        let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
          D hT hchk hMatch ec.E hGThr hConn hCoreE hWF hNoP3 hNo00).val
        (CD.core_sig j).isLp = true → (CD.core_sig j).g = 0 ∧
          isLeafBlock (ec.E.blocks ((CD.coreFanBnds j).getD (CD.core_sig j).gL (CD.coreStartPos j))) = true) ∧
      (∀ j : Fin (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
          D hT hchk hMatch ec.E hGThr hConn hCoreE hWF hNoP3 hNo00).val.R,
        let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
          D hT hchk hMatch ec.E hGThr hConn hCoreE hWF hNoP3 hNo00).val
        match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = true → tipSig.g = 0 ∧
              isLeafBlock (ec.E.blocks (fanB.getD tipSig.gL (CD.stepStartPos j))) = true
        | _ => True)) :
    let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
      D hT hchk hMatch ec.E hGThr hConn hCoreE hWF hNoP3 hNo00).val
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ gMax) ∧
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = true → (CD.core_sig j).gL + (CD.core_sig j).gR ≤ gLpMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ =>
          (tipSig.isLp = false → tipSig.g ≤ min gMax s1gMax) ∧
          (tipSig.isLp = true → tipSig.gL + tipSig.gR ≤ gLpMax)
      | _ => True) := by
  intro CD
  let hRes := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
    D hT hchk hMatch ec.E hGThr hConn hCoreE hWF hNoP3 hNo00
  let P := extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE
  let fan := excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  let st := extractExcisedCoreStep D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
    hWF.leaf_per_site_le_one hNoP3
    (fun i p hp => hWF.a_pos_no_double_leaf (by omega) i p hp) P CR
  have hNoLeafNL : (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (ec.E.blocks i) = false) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ => tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (ec.E.blocks i) = false
        | _ => True) := hRes.property.2.2.1
  have hLeafIn : ∀ (bs : List (Fin cert.B0)) (sig : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig) (dflt : Fin cert.B0),
      sig.isLp = true →
      bs.length = sig.fanBlocks →
      isLeafBlock (ec.E.blocks (bs.getD sig.gL dflt)) = true →
      (∀ idx : Fin P.size, bs = (fan idx).fanBnds → sig.gL + sig.gR ≤ gLpMax) := by
    intro bs sig dflt hLp hlen hLb idx hEq
    have hfb := a1_excised_fan_bounds D hT hm30 hB1718 ec hWF ha1 he2 (hMatch.e2_eq.trans he2) hConn hCoreE idx
    have hlen' : (fan idx).fanBnds.length = 1 + sig.gL + sig.gR := by
      rw [← hEq, hlen]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hLp]
    have hgl : sig.gL < bs.length := by rw [hlen]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hLp]; omega
    set b := bs[sig.gL]'hgl
    have hbMem : b ∈ (fan idx).fanBnds := hEq ▸ List.getElem_mem hgl
    rw [List.getD_eq_getElem bs dflt hgl] at hLb
    cases hbK : ec.E.blocks b with
    | ordinary _ => rw [hbK] at hLb; simp [isLeafBlock] at hLb
    | singleEar _ _ => rw [hbK] at hLb; simp [isLeafBlock] at hLb
    | forwardQuad _ _ => rw [hbK] at hLb; simp [isLeafBlock] at hLb
    | backwardQuad _ _ => rw [hbK] at hLb; simp [isLeafBlock] at hLb
    | leaf4 lf _ =>
      have h3 := hfb.2.1 ⟨b, hbMem, by simp [hbK]⟩
      have hxMem : lf.x ∈ attachedLeafSites D := by
        rw [← ec.leafEq]
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by rw [hbK]; simp [K4ExcisionBlock.excisedLeaves]⟩
      have hNe : cert.kind ≠ .v4fCm4 := fun hcm =>
        ((lk lf.x hxMem).2 hcm).1 (leaf4_fanDegree_eq_two D (by have := seven_le_boundary D; omega) lf)
      have := hGLpOk hNe; rw [hlen'] at h3; omega
    | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
      have h1 := hfb.2.2 ⟨b, hbMem, by simp [hbK]⟩; rw [hlen'] at h1; omega
  have hg4 := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hgReq4 : gReqByB D.B ≤ 4 := by rcases hB1718 with h | h <;> simp [gReqByB, h]
  refine ⟨fun j hNL => ?_, fun j hLp => ?_, fun j => ?_⟩
  · have hEq : CD.coreFanBnds j = (fan (st j).idxCore).fanBnds := rfl
    have hlen := CD.coreFanBnds_len j; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNL] at hlen
    have hfb := (a1_excised_fan_bounds D hT hm30 hB1718 ec hWF ha1 he2 (hMatch.e2_eq.trans he2) hConn hCoreE (st j).idxCore).1
      (hEq ▸ hNoLeafNL.1 j hNL)
    have hSh : P.vertex (st j).idxCore ∈ ShellSites D := by
      have hm := (st j).idxCore_eq; rw [hm]; exact (Finset.mem_sdiff.mp (CD.core_surv j)).1
    have hdg : fanDegree D (P.vertex (st j).idxCore) ≤ 4 :=
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D hSh).trans (hg4.1.trans hgReq4)
    have hfb' : (fan (st j).idxCore).fanBnds.length ≤ max 3 (fanDegree D (P.vertex (st j).idxCore)) := hfb
    rw [← hlen, hEq]; omega
  · have hEq : CD.coreFanBnds j = (fan (st j).idxCore).fanBnds := rfl
    exact hLeafIn (CD.coreFanBnds j) (CD.core_sig j) (CD.coreStartPos j) hLp
      (CD.coreFanBnds_len j) (hSigLp.1 j hLp).2 (st j).idxCore hEq
  · have hSLp := hSigLp.2 j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      dsimp only [CD] at hSLp; rw [hst] at hSLp
      have hlen := (CD.step_len_ok j); rw [hst] at hlen
      obtain ⟨fanF0, hStEq⟩ : ∃ fanF0, (st j).step = .singlePocket tip tipSig fSss fL fR fanF0 fanB fanP := by
        have hEq0 : DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step =
            .singlePocket tip tipSig fSss fL fR fanF fanB fanP := hst
        cases h0 : (st j).step with
        | directSSO _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
        | singlePocket t' ts' s' l' r' f' b' p' =>
          rw [h0] at hEq0; unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf at hEq0
          injection hEq0 with ht hts hs hl hr _ hb hp; subst ht hts hs hl hr hb hp; exact ⟨f', rfl⟩
      have hss := (st j).single_shell_spec _ _ _ _ _ _ _ _ hStEq
      have hAdv2 : (st j).stepAdv = 2 := by have := (st j).stepAdv_eq; rw [hStEq] at this; exact this
      have hB1 := (st j).fanBnds_eq
      rw [hStEq, hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hB1
      simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ, Function.iterate_zero_apply] at hB1
      have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds := List.append_cancel_left hB1
      have hShP := (st j).shellSites_perm
      have hTipVert : P.vertex (finRotate P.size (st j).idxCore) = tip := by
        rw [hStEq, hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hShP
        simp only [K4CorridorStep.shellSites, List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ,
          Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one] at hShP
        rw [(st j).idxCore_eq] at hShP
        exact List.mem_singleton.mp ((List.Perm.cons_inv hShP).symm.mem_iff.mp List.mem_cons_self)
      refine ⟨fun hNL => ?_, fun hLp => ?_⟩
      · have hNoL := hNoLeafNL.2 j; rw [hst] at hNoL
        have hfb := (a1_excised_fan_bounds D hT hm30 hB1718 ec hWF ha1 he2 (hMatch.e2_eq.trans he2) hConn hCoreE
          (finRotate P.size (st j).idxCore)).1 (hFanBEq ▸ hNoL hNL)
        have hfb' : (fan (finRotate P.size (st j).idxCore)).fanBnds.length ≤
            max 3 (fanDegree D (P.vertex (finRotate P.size (st j).idxCore))) := hfb
        rw [hTipVert] at hfb'
        have hsigG : fanB.length = tipSig.g := by
          have := hlen.1; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNL] at this; exact this
        have hdg : fanDegree D tip ≤ s1gMax := hTipOk tip hss.2.1
        have hdg4 : fanDegree D tip ≤ 4 := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hss.2.1).1).1).1).trans (hg4.1.trans hgReq4)
        rw [← hsigG, hFanBEq]
        exact hfb'.trans (max_le (le_min (by omega) hS1g3) (le_min (hdg4.trans hGMax) hdg))
      · exact hLeafIn fanB tipSig (CD.stepStartPos j) hLp hlen.1 (hSLp hLp).2
          (finRotate P.size (st j).idxCore) hFanBEq

/-! ## Section 3: Helper Profile & Unified `a = 1` Edge-Closed Slice Engine -/

private theorem initSliceEnv_mTau_a1e {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.mTau = decide (sl.mTauMode > 0) := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      generalize hsz : ((((if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)).foldl
        (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
          acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey).size != pr.pot.nBlk) = bsz at hinit
      cases bsz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hinit
        cases hSK : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap (K := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey) _ with
        | none => rw [hSK] at hinit; cases hinit
        | some skMap =>
          cases hPsi : Array.mapM (m := Option) _ _ with
          | none => rw [hSK, hPsi] at hinit; cases hinit
          | some psiBlks =>
            rw [hSK, hPsi] at hinit; cases hinit
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
            split at hpr
            · cases hpr
            · split at hpr
              · cases hpr
              · cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => simp [hk] at hpr
                | some _ =>
                  cases hds : bun.donors[sl.pid]? with
                  | none => simp [hk, hds] at hpr
                  | some ds =>
                    cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                    | none => simp [hk, hds, hdm] at hpr
                    | some dm =>
                      simp only [hk, hds, hdm] at hpr
                      generalize hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards _ ||
                        !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget _) = b1 at hpr
                      cases b1
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                        generalize hg2 : (pot.nPB != _ || pot.nQ != _ || pot.nT != _) = b2 at hpr
                        cases b2
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                          cases hpr; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx]
                        · simp only [↓reduceIte] at hpr; cases hpr
                      · simp only [↓reduceIte] at hpr; cases hpr
      · simp only [↓reduceIte] at hinit; cases hinit

private theorem decodeFdBundlePair_unpack_a1e {fd : Nat}
    {pi : Fin 20} {bi : Nat} {rawB rawP : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h : decodeFdBundlePair fd = some (pi, bi, rawB, rawP, bun, pots)) :
    ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc fd = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawB ∧
      (k4PotPayloads pi)[bi].decode = some rawP ∧
      decodeK4RawBundle rawB = some bun ∧
      decodeK4Pot rawP = some pots := by
  unfold decodeFdBundlePair at h
  cases hL : k4BundleLoc fd with
  | none => rw [hL] at h; cases h
  | some loc =>
    rcases loc with ⟨pi', bi'⟩
    rw [hL] at h; dsimp only at h
    cases hBA : (k4BunPayloads pi')[bi']? with
    | none => rw [hBA] at h; cases h
    | some bPay =>
      cases hPA : (k4PotPayloads pi')[bi']? with
      | none => rw [hBA, hPA] at h; cases h
      | some pPay =>
        rw [hBA, hPA] at h; dsimp only at h
        cases hd1 : bPay.decode with
        | none => rw [hd1] at h; cases h
        | some rb =>
          cases hd2 : pPay.decode with
          | none => rw [hd1, hd2] at h; cases h
          | some rp =>
            rw [hd1, hd2] at h; dsimp only at h
            cases hbn : decodeK4RawBundle rb with
            | none => rw [hbn] at h; cases h
            | some bn =>
              cases hpt : decodeK4Pot rp with
              | none => rw [hbn, hpt] at h; cases h
              | some pt =>
                rw [hbn, hpt] at h; cases h
                obtain ⟨hbi, hBEq⟩ := Array.getElem?_eq_some_iff.mp hBA
                obtain ⟨hpi, hPEq⟩ := Array.getElem?_eq_some_iff.mp hPA
                exact ⟨hbi, hpi, rfl, by rwa [hBEq], by rwa [hPEq], hbn, hpt⟩

private theorem a1_profile_gReq_bounds_a1e {bun : K4RawBundle} {sl : K4RawSlice}
    (ha1 : sl.a = 1) (hk101 : bun.kind = 101)
    (hPr : checkA1SliceFullProfile bun sl = true) :
    gReqByB sl.B ≤ sl.gMax ∧ gReqByB sl.B ≤ sl.gLpMax ∧
    (sl.s1gMax = 3 ∨ sl.s1gMax = 4) ∧ (sl.B = 16 → sl.s1gMax = 3) ∧
    (sl.B = 16 → sl.sMin = 0 ∧ sl.e1 = 0 ∧ sl.d ≠ 1) := by
  have hB1618 : sl.B = 16 ∨ sl.B = 17 ∨ sl.B = 18 := by
    have hc := a1FullProfile_common_pub ha1 hPr
    have := hc.2.2.2.2.2.2.2.2.2.2.2.1
    have := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hg4 : gReqByB sl.B ≤ 4 := by rcases hB1618 with h | h | h <;> simp [gReqByB, h]
  unfold checkA1SliceFullProfile at hPr
  have hna : (sl.a != 1) = false := by rw [ha1]; rfl
  simp only [hna, hk101, show (101 == 103) = false by decide, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq] at hPr
  have hB' := hPr.2
  by_cases hs1 : sl.sMin = 1
  · simp only [hs1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hB'
    obtain ⟨⟨⟨⟨⟨hgM, hs1M⟩, hgLM⟩, _⟩, _⟩, hdB⟩ := hB'
    have hne16 : sl.B ≠ 16 := by
      intro h16; rw [h16] at hdB
      split_ifs at hdB <;> simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hdB <;> omega
    exact ⟨hgM ▸ hg4, hgLM ▸ hg4, Or.inr hs1M, fun h => absurd h hne16, fun h => absurd h hne16⟩
  · simp only [hs1, ↓reduceIte] at hB'
    by_cases hd1 : sl.d = 1
    · simp only [hd1, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hB'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hgM⟩, hs1M⟩, hgLM⟩, _⟩, _⟩, h1718⟩ := hB'
      have hne16 : sl.B ≠ 16 := by rcases h1718 with h | h <;> omega
      exact ⟨hgM ▸ hg4, hgLM ▸ hg4, Or.inr hs1M, fun h => absurd h hne16, fun h => absurd h hne16⟩
    · simp only [hd1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hB'
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hS0⟩, _⟩, _⟩, _⟩, _⟩, hgLE⟩, hRest⟩ := hB'
      by_cases h16 : sl.B = 16
      · simp only [h16, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hRest
        exact ⟨by simp [gReqByB, h16, hRest.1.1.2], by simp [gReqByB, h16, hgLE, hRest.1.1.2],
          Or.inl hRest.1.2, fun _ => hRest.1.2, fun _ => ⟨hS0, hRest.1.1.1, hd1⟩⟩
      · simp only [h16, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hRest
        exact ⟨hRest.1.1 ▸ hg4, hgLE ▸ hRest.1.1 ▸ hg4, Or.inl hRest.1.2,
          fun h => absurd h h16, fun h => absurd h h16⟩

private theorem a1_cm4_profile_g_bounds {bun : K4RawBundle} {sl : K4RawSlice}
    (ha1 : sl.a = 1) (hk103 : bun.kind = 103)
    (hPr : checkA1SliceFullProfile bun sl = true) :
    sl.gMax = 4 ∧ sl.s1gMax = 4 ∧ sl.gLpMax = 0 ∧ sl.sMin = 0 ∧ sl.useIc = 0 ∧
    sl.gThrPrice = 0 ∧ sl.lamEar = 0 := by
  unfold checkA1SliceFullProfile at hPr
  have hna : (sl.a != 1) = false := by rw [ha1]; rfl
  simp only [hna, hk103, show (103 == 103) = true by decide, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq] at hPr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hgM, hs1M⟩, hgLM⟩, _⟩, hS0⟩, hIc0⟩, hGT0⟩, hLam0⟩, _⟩, _⟩ := hPr.2
  exact ⟨hgM, hs1M, hgLM, hS0, hIc0, hGT0, hLam0⟩

private theorem a1_profile_g_ge_four_of_B1718 {bun : K4RawBundle} {sl : K4RawSlice}
    (ha1 : sl.a = 1) (hk13 : bun.kind = 101 ∨ bun.kind = 103)
    (hPr : checkA1SliceFullProfile bun sl = true)
    (hB1718 : bun.kind = 103 ∨ sl.B = 17 ∨ sl.B = 18) :
    sl.gMax = 4 ∧ (sl.s1gMax = 3 ∨ sl.s1gMax = 4) ∧
    (bun.kind = 101 → sl.gLpMax = 4) ∧ (bun.kind = 103 → sl.gLpMax = 0) := by
  rcases hk13 with hk | hk
  · have hB : sl.B = 17 ∨ sl.B = 18 := by rcases hB1718 with h | h; rw [hk] at h; cases h; exact h
    have hg := a1_profile_gReq_bounds_a1e ha1 hk hPr
    have h4 : gReqByB sl.B = 4 := by rcases hB with h | h <;> simp [gReqByB, h]
    have hle := a1FullProfile_common_pub ha1 hPr
    exact ⟨by omega, hg.2.2.1, fun _ => by omega, fun h => by rw [hk] at h; cases h⟩
  · have hc := a1_cm4_profile_g_bounds ha1 hk hPr
    exact ⟨hc.1, Or.inr hc.2.1, (fun h => by rw [hk] at h; cases h), (fun _ => hc.2.2.1)⟩

private theorem a1_kind103_B_eq_16_or_17
    {pi : Fin 20} {bi si : Nat} {rawBun : Array Int} {bun : K4RawBundle}
    (hbi : bi < (k4BunPayloads pi).size) (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun) (hsi : si < bun.slices.size)
    (ha1 : (bun.slices.getD si default).a = 1) (hk : bun.kind = 103) :
    (bun.slices.getD si default).B = 16 ∨ (bun.slices.getD si default).B = 17 := by
  have hAll : (List.finRange 20).all (fun p =>
      allIdx (k4BunPayloads p).size fun b =>
        match (k4BunPayloads p)[b]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => false
        | some bn =>
          allIdx bn.slices.size fun s =>
            let sl := bn.slices.getD s default
            if sl.a == 1 && bn.kind == 103 then decide (sl.B = 16 ∨ sl.B = 17) else true) = true := by
    native_decide
  have hh := (allIdx_iff _ _).mp (List.all_eq_true.mp hAll pi (List.mem_finRange pi)) bi hbi
  simp only [Array.getElem?_eq_getElem hbi, Option.bind_some, hdB, hB] at hh
  have hs := (allIdx_iff _ _).mp hh si hsi
  simp only [ha1, hk, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hs
  exact hs

private theorem fd197_3_degDMax_eq_9 :
    (match decodeFdBundlePair 197 with
      | some (_, _, _, _, b, _) => (b.slices.getD 3 default).degDMax == 9
      | none => false) = true := by native_decide

/-- Free-`cert` wrapper proving `a1_canon_fan_g3_bounds` + `e1 = 0` `gLp` bound on
`canonicalizeCorridorDecomp` (keeping `cert` abstract avoids unfolding `materializeK4SliceCert`). -/
private theorem canon_no00_false_g3_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB1718 : D.B = 17 ∨ D.B = 18)
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (lk : K4LeafKindMatchesCert D cert)
    (hchk : checkK4Slice cert = true) (hMatch : MatchesK4Family D cert)
    (hGuards : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D) (hCoreE : ExcisedCoreBlockCover D ec.E)
    (hWF : K4ExcisedWellFormed D cert ec.E)
    (hNoP3 : ∀ v ∈ survivingPureShell D ec.E, (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (hNo00F : cert.no00 = false)
    (ha1 : cert.a = 1) (he2 : cert.e2 = 0) (hSurvC2 : survivingDoublePocketCount D ec.E = 0)
    {gMax s1gMax gLpMax : ℕ}
    (hGMax : 4 ≤ gMax) (hS1g3 : 3 ≤ s1gMax)
    (hGLpOk : cert.kind ≠ .v4fCm4 → 2 ≤ gLpMax)
    (hCm4Lp0 : cert.e1 = 0 → cert.kind = .v4fCm4 ∧ gLpMax = 0 ∧ s1gMax = 4)
    (hTipOk : ∀ s ∈ survivingSinglePocketSites D ec.E, fanDegree D s ≤ s1gMax) :
    let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp D hT hchk hMatch ec.E
      hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ gMax) ∧
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = true → (CD.core_sig j).gL + (CD.core_sig j).gR ≤ gLpMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ =>
          (tipSig.isLp = false → tipSig.g ≤ min gMax s1gMax) ∧
          (tipSig.isLp = true →
            tipSig.gL + tipSig.gR ≤ gLpMax ∧
            (cert.e1 = 0 → cert.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ s1gMax + 1))
      | _ => True) := by
  cases cert; dsimp only at hNo00F; subst hNo00F
  intro CD
  have hRes0 := canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr D hT hchk hMatch
    ec.E (fun h => Or.inl (hGuards.gThr_witness h)) hConn hCoreE hWF
    hNoP3 (K4No00Guard.of_false rfl) hm30 ha1 hSurvC2
  have hG3_0 := a1_canon_fan_g3_bounds D hT hm30 hB1718 ec lk hchk hMatch
    (fun h => Or.inl (hGuards.gThr_witness h)) hConn hCoreE hWF
    hNoP3 (K4No00Guard.of_false rfl) ha1 he2 hGMax hS1g3 hGLpOk hTipOk hRes0.2
  refine ⟨hG3_0.1, hG3_0.2.1, fun j => ?_⟩
  have hj := hG3_0.2.2 j
  dsimp only [CD]
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert
    DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.k4CorridorDecomp_rebind_no00
  dsimp only
  generalize hstEq : (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch
    ec.E (fun h => Or.inl (hGuards.gThr_witness h)) hConn hCoreE hWF
    hNoP3 (K4No00Guard.of_false rfl)).val.step j = st at hj ⊢
  cases st with
  | directSSO _ => trivial
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
    refine ⟨hj.1, fun hLp => ⟨hj.2 hLp, fun he1z _ => ?_⟩⟩
    have ⟨_, hLp0, hs4⟩ := hCm4Lp0 he1z
    have := hj.2 hLp; omega

/-- Unified `a = 1` matched-slice closer with ALL `e1 = 0`, `e1 > 0`, `kind = 101`, AND `kind = 103`
`core_g_le` / `core_gLp_le` / `singlePocket_g_le` cutoffs discharged unconditionally via
`a1_canon_fan_g3_bounds`. -/
private theorem k4A1_close_matched_slice_edge
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {pi : Fin 20} {bi si : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hDegKind : ∀ x ∈ attachedLeafSites D,
      (bun.kind = 101 → fanDegree D x = 2) ∧
      (bun.kind = 103 → fanDegree D x ≠ 2 ∧
        (fanDegree D x = 3 → singleEarCount D = (bun.slices.getD si default).e1) ∧
        (fanDegree D x = 1 → singleEarCount D = (bun.slices.getD si default).e1 + 1)))
    (hSMinOk : (bun.slices.getD si default).sMin = 1 → 2 ≤ singlePocketCount D)
    (hD1Ok : bun.kind = 101 → (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = (bun.slices.getD si default).degDMin)
    (hCm4D1Ok : bun.kind = 103 → (bun.slices.getD si default).d = 1 →
      (bun.slices.getD si default).B = 16 → (bun.slices.getD si default).e1 = 0 →
      (bun.slices.getD si default).degDMax = 8 → singleEarCount D = 0 →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ 8)
    (hTip3IfS1Max3 : bun.kind = 101 → (bun.slices.getD si default).s1gMax = 3 →
      maxTipFanDegree D ≤ 3) :
    False := by
  have hShOk := k4ShardOnlineOk_of_parity hParity pi
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) hShOk
  have hGuard := checkK4BundlePayloadAllGuards_of_shard
    (by unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4ShardPayloadsAllGuards
        simp only [Bool.and_eq_true]
        exact ⟨⟨actualK4AllShardGuards.witnessGuards pi, actualK4AllShardGuards.fanSpanGuard pi⟩,
          actualK4AllShardGuards.no00Guard pi⟩) hbi
  have hPrRaw := a1FullProfile_of_loc hbi hdB hB hsi
  obtain ⟨_, hk13, hE2Zero, hMC2Zero, _, _, hNo00Sl, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    a1FullProfile_common_pub ha1Sl hPrRaw
  refine k4_slice_payload_final_closed_a1 D hT hm30 hbi hpi hcache
    (hBunOk bi hbi hpi) hGuard hdB hdP hB hP hsi box hBox hC2Box hMem ha1Sl ?_ ?_
  · intro env pi1 entries hinit _ x hx
    have hwf := initSliceEnv_wf hcache hinit
    have he1Eq : (materializeK4SliceCert env pi1 entries).e1 = (bun.slices.getD si default).e1 :=
      hwf.2.2.2.2.2.2.2.2.2.1
    have hNE : bun.kind = 101 → (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := fun hk => by
      have h := hwf.1.kind_eq; rw [hwf.2.1, hk] at h
      change env.knd ≠ .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; rw [← h]; decide
    have hEQ : bun.kind = 103 → (materializeK4SliceCert env pi1 entries).kind = .v4fCm4 := fun hk => by
      have h := hwf.1.kind_eq; rw [hwf.2.1, hk] at h
      change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
    rcases hk13 with hk | hk
    · exact ⟨fun _ => (hDegKind x hx).1 hk, fun hc => absurd hc (hNE hk)⟩
    · exact ⟨fun hc => absurd (hEQ hk) hc, fun _ => by have h := (hDegKind x hx).2 hk; rwa [he1Eq]⟩
  · intro env pi1 entries hwf hinit hSlOk hchk hMatch hGuards hConn lk ec hCoreE hStab
    have hwfAll := initSliceEnv_wf hcache hinit
    have hpEq := hwfAll.2.2.2.2.1
    have ha1C : (materializeK4SliceCert env pi1 entries).a = 1 :=
      hwfAll.2.2.2.2.2.2.2.2.2.2.1.trans ha1Sl
    have he2C0 : (materializeK4SliceCert env pi1 entries).e2 = 0 :=
      hwfAll.2.2.2.2.2.2.2.2.2.2.2.1.trans hE2Zero
    have hNo00F : (materializeK4SliceCert env pi1 entries).no00 = false := by
      change env.c.no00 = false; rw [initSliceEnv_no00_eq hinit, hNo00Sl]; rfl
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT) hStab).2
    let hNoP3 := noP3_a1_of_m30 D hT hm30 ec.E
    let hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
        D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4) :=
      fun h => by rw [hNo00F] at h; cases h
    let CDsub := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp D hT hchk hMatch ec.E
      hGuards hConn hCoreE hWF hNoP3 hNo00Case
    have hFaceLens := CDsub.property.1
    have hNoLeafInNonLp := CDsub.property.2.2.1
    have hc2D : doublePocketCount D = 0 :=
      DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.c2_zero_of_domainBox (cert := materializeK4SliceCert env pi1 entries)
        (by rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox hcache hinit box]; exact hBox)
        hMem
        (by change env.c.maxC2 = false; rw [hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMC2Zero]; rfl)
    obtain ⟨hGeom, hSigLp⟩ := canonicalizeCorridorDecomp_geomDataA1 D hT hchk hMatch ec.E
      hGuards hConn hCoreE hWF hNoP3 hNo00Case hm30 ha1C hc2D
    have hGMaxEq : env.p.gMax = (bun.slices.getD si default).gMax := congrArg (·.gMax) hpEq
    have hGLpEq : env.p.gLpMax = (bun.slices.getD si default).gLpMax := congrArg (·.gLpMax) hpEq
    have hS1gEq : env.p.s1gMax = (bun.slices.getD si default).s1gMax := congrArg (·.s1gMax) hpEq
    have hSubS1 := a1_survivingSinglePocket_subset_singlePocket D hT ec.E ec.leafEq
      (hMatch.a_eq.trans ha1C) hc2D
    have hG3 :
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = false → (CDsub.val.core_sig j).g ≤ env.p.gMax) ∧
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = true →
          (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ env.p.gLpMax) ∧
        (∀ j : Fin CDsub.val.R, match CDsub.val.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ =>
              (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
              (tipSig.isLp = true →
                tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
                ((materializeK4SliceCert env pi1 entries).e1 = 0 →
                  (materializeK4SliceCert env pi1 entries).e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
          | _ => True) := by
      by_cases hE1K : 0 < (bun.slices.getD si default).e1 ∨ bun.kind = 103
      · have hB1718 : D.B = 17 ∨ D.B = 18 := by
          have hBM := (a1_match_counts_of_box D hk13 ha1Sl hMC2Zero hBox hMem).1
          have hPrC := a1FullProfile_common_pub ha1Sl hPrRaw
          rcases hk13 with hk | hk
          · simp only [hk, show ¬(101 = 103) by decide, ↓reduceIte] at hBM
            have hne16 : (bun.slices.getD si default).B ≠ 16 := fun h16 => by
              have h0 := (a1_profile_gReq_bounds_a1e ha1Sl hk hPrRaw).2.2.2.2 h16
              rcases hE1K with hp | hcm
              · omega
              · rw [hk] at hcm; cases hcm
            have := hPrC.2.2.2.2.2.2.2.2.2.2.2.1; have := hPrC.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
          · simp only [hk, ↓reduceIte] at hBM
            have h1617 := a1_kind103_B_eq_16_or_17 hbi hdB hB hsi ha1Sl hk
            rcases h1617 with h | h <;> omega
        have hGb := a1_profile_g_ge_four_of_B1718 ha1Sl hk13 hPrRaw (by
          rcases hE1K with _ | hcm
          · rcases (id hk13) with hk | hk
            · have hBM := (a1_match_counts_of_box D hk13 ha1Sl hMC2Zero hBox hMem).1
              simp only [hk, show ¬(101 = 103) by decide, ↓reduceIte] at hBM
              exact Or.inr (by omega)
            · exact Or.inl hk
          · exact Or.inl hcm)
        have hTipOk : ∀ s ∈ survivingSinglePocketSites D ec.E, fanDegree D s ≤ env.p.s1gMax := by
          intro s hs
          have hle : fanDegree D s ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) (hSubS1 hs)
          rcases hGb.2.1 with hs3 | hs4
          · rcases hk13 with hk | hk
            · have := hTip3IfS1Max3 hk hs3; rw [hS1gEq, hs3]; omega
            · have := (a1_cm4_profile_g_bounds ha1Sl hk hPrRaw).2.1; omega
          · have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
            have hg4' : gReqByB D.B ≤ 4 := by rcases hB1718 with h | h <;> simp [gReqByB, h]
            rw [hS1gEq, hs4]; exact hle.trans (hg.2.2.trans hg4')
        have hGLpOk : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 → 2 ≤ env.p.gLpMax := fun hne => by
          rcases hk13 with hk | hk
          · have := hGb.2.2.1 hk; rw [hGLpEq, this]; decide
          · exfalso; apply hne
            have h := hwfAll.1.kind_eq; rw [hwfAll.2.1, hk] at h
            change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        have hG3Res := canon_no00_false_g3_bounds D hT hm30 hB1718 ec lk hchk hMatch hGuards hConn hCoreE hWF
          hNoP3 hNo00Case hNo00F ha1C he2C0
          (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.a1_doublePocket_zero_of_c2_zero D ec.E hc2D
            (fun s hs => (noP3_pureShell_of_cover D hT hm30 s hs).1)).1
          (gMax := env.p.gMax) (s1gMax := env.p.s1gMax) (gLpMax := env.p.gLpMax)
          (by rw [hGMaxEq, hGb.1])
          (by rw [hS1gEq]; rcases hGb.2.1 with h | h <;> omega)
          hGLpOk
          (fun he1z => by
            have hcm : bun.kind = 103 := by
              rcases hE1K with hp | hcm
              · exfalso; have := hwfAll.2.2.2.2.2.2.2.2.2.1.symm.trans he1z; omega
              · exact hcm
            have hc := a1_cm4_profile_g_bounds ha1Sl hcm hPrRaw
            refine ⟨?_, by rw [hGLpEq, hc.2.2.1], by rw [hS1gEq, hc.2.1]⟩
            have h := hwfAll.1.kind_eq; rw [hwfAll.2.1, hcm] at h
            change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm)
          hTipOk
        refine ⟨hG3Res.1, hG3Res.2.1, fun j => ?_⟩
        have hj := hG3Res.2.2 j
        dsimp only [CDsub] at *
        cases hst : (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp D hT hchk hMatch ec.E
            hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hj; exact hj
      · push Not at hE1K
        have he1Sl0 : (bun.slices.getD si default).e1 = 0 := by omega
        have hk101 : bun.kind = 101 := by rcases hk13 with h | h; exact h; exact (hE1K.2 h).elim
        have he1C0 : (materializeK4SliceCert env pi1 entries).e1 = 0 :=
          hwfAll.2.2.2.2.2.2.2.2.2.1.trans he1Sl0
        have hSigLe := a1_e0_sig_le_fanDegree_auto CDsub.val (hWF.leaf_count.trans ha1C)
          hGeom hFaceLens
          ⟨hNoLeafInNonLp.1, fun j => by
            have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
          hSigLp he1C0 he2C0
        have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
        have hB_eq : D.B = (bun.slices.getD si default).B := by
          have h := (a1_match_counts_of_box D hk13 ha1Sl hMC2Zero hBox hMem).1
          simp only [hk101, show ¬(101 = 103) by decide, ↓reduceIte] at h; exact h.symm
        have hB1618 : 16 ≤ D.B ∧ D.B ≤ 18 := by
          have h := a1FullProfile_common_pub ha1Sl hPrRaw
          rw [hB_eq]; exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        have hGReqEq : gReqByB D.B ≤ env.p.gMax ∧ gReqByB D.B ≤ env.p.gLpMax ∧
            (env.p.s1gMax = 3 ∨ env.p.s1gMax = 4) := by
          have h := a1_profile_gReq_bounds_a1e ha1Sl hk101 hPrRaw
          rw [hGMaxEq, hGLpEq, hS1gEq, hB_eq]; exact ⟨h.1, h.2.1, h.2.2.1⟩
        have hTipBound : maxTipFanDegree D ≤ min env.p.gMax env.p.s1gMax := by
          rcases hGReqEq.2.2 with hs3 | hs4
          · have ht3 := hTip3IfS1Max3 hk101 (hS1gEq.symm.trans hs3)
            have hgm3 : 3 ≤ env.p.gMax := by
              have : 3 ≤ gReqByB D.B := by
                rcases (show D.B = 16 ∨ D.B = 17 ∨ D.B = 18 by omega) with h | h | h <;> simp [gReqByB, h]
              exact this.trans hGReqEq.1
            omega
          · have ht4 : maxTipFanDegree D ≤ 4 := by
              have : gReqByB D.B ≤ 4 := by
                rcases (show D.B = 16 ∨ D.B = 17 ∨ D.B = 18 by omega) with h | h | h <;> simp [gReqByB, h]
              exact hg.2.2.trans this
            have hgm4 : 4 ≤ env.p.gMax := by
              have hne16 : D.B ≠ 16 := fun h16 => by
                have := (a1_profile_gReq_bounds_a1e ha1Sl hk101 hPrRaw).2.2.2.1 (hB_eq.symm.trans h16)
                rw [← hS1gEq] at this; omega
              have : 4 ≤ gReqByB D.B := by
                rcases (show D.B = 17 ∨ D.B = 18 by omega) with h | h <;> simp [gReqByB, h]
              exact this.trans hGReqEq.1
            omega
        refine ⟨fun j hNL => (hSigLe.1 j).1 hNL |>.trans
            ((Finset.le_sup (f := fanDegree D) (a1_core_not_singlePocket CDsub.val j)).trans
              (hg.2.1.trans hGReqEq.1)),
          fun j hLp => (hSigLe.1 j).2 hLp |>.trans
            ((Finset.le_sup (f := fanDegree D) (a1_core_not_singlePocket CDsub.val j)).trans
              (hg.2.1.trans hGReqEq.2.1)),
          fun j => ?_⟩
        have hS := hSigLe.2 j
        cases hst : CDsub.val.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
          rw [hst] at hS
          have htipS1 : tip ∈ singlePocketSites D := by
            have hP := canonStep_singlePocket_mem_a1e D hT (checkK4Slice_no00_false hchk)
              ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
               hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
              ec.E (fun h => Or.inl (hGuards.gThr_witness h)) hConn hCoreE
              ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
               hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
              hNoP3 (K4No00Guard.of_false rfl) ha1C j
            have hst' : (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT
                (checkK4Slice_no00_false hchk) _ ec.E _ hConn hCoreE _ hNoP3 _).val.step j =
                .singlePocket tip tipSig fSss fL fR fanF fanB fanP := hst
            rw [hst'] at hP; exact hSubS1 hP
          have htipLe : fanDegree D tip ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) htipS1
          exact ⟨fun hNL => (hS.1 hNL).trans (htipLe.trans hTipBound),
                 fun hLp => ⟨(hS.2 hLp).trans (htipLe.trans (hg.2.2.trans hGReqEq.2.1)),
                 fun _ _ => by have := (hS.2 hLp).trans (htipLe.trans hTipBound); omega⟩⟩
    have hD1 := a1_d1_all_14_degD1_bounds hcache hbi hdB hB hsi hinit D hT hm30 hMatch lk ha1Sl hc2D
      (fun hk hd1 => by
        rw [show env.p.degDMin = (bun.slices.getD si default).degDMin from congrArg (·.degDMin) hpEq]
        exact hD1Ok hk hd1)
      hCm4D1Ok
    have hIC := fun hIc => a1_d2_intCore_domain_and_dddOpt_closed hcache hbi hdB hB hsi hinit hSlOk
      D hT hm30 ec.E CDsub.val hMatch (by
        have hSC := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E
          hGuards hConn hCoreE hWF hNoP3 hNo00Case
        have hGAt := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend.k4ExcisedPocketGuards_a1_of_m30 D hT hMatch hGuards ec hm30 ha1C
          (by change env.c.maxC2 = false; rw [hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMC2Zero]; rfl)
          hc2D
          (by
            have hEx : (bun.slices.getD si default).exactS = 0 :=
              (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.2.1
            change env.c.exactS = false; rw [hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx]; rfl)
          (by
            have hAl : (bun.slices.getD si default).allowS1 = 1 :=
              (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.1
            change env.c.allowS1 = true; rw [hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAl]; rfl)
          (by by_cases hs1 : (materializeK4SliceCert env pi1 entries).sMin = 1
              · exact Or.inr ⟨hs1, Or.inl (hSMinOk (hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hs1))⟩
              · left
                have hPr := hPrRaw; unfold checkA1SliceFullProfile at hPr
                have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
                simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPr
                have hs0 : (bun.slices.getD si default).sMin = 0 := by
                  by_contra hne; have hb := hPr.2
                  by_cases hk : bun.kind = 103
                  · rw [ite_eq_left hk] at hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hne hb.1.1.1.1.1.2
                  · rw [ite_eq_right hk] at hb
                    by_cases hs1' : (bun.slices.getD si default).sMin = 1
                    · exact hs1 (hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs1')
                    · rw [ite_eq_right hs1'] at hb
                      by_cases hd1' : (bun.slices.getD si default).d = 1
                      · rw [ite_eq_left hd1'] at hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hne hb.1.1.1.1.1.1.1.1.1.2
                      · rw [ite_eq_right hd1'] at hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hne hb.1.1.1.1.1.1.2
                exact hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs0)
        exact hGAt.castCounts hSC.1 hSC.2) ec.leafEq ha1Sl hIc
    exact {
      core_g_le := hG3.1
      core_gLp_le := hG3.2.1
      singlePocket_g_le := fun j => by
        have hj := hG3.2.2 j; revert hj; cases CDsub.val.step j <;> exact id
      degD1_bounds := hD1
      intCore_domain := fun hIc => by
        obtain ⟨r, e, hmem, hfv, hne, hv, hddd⟩ := (hIC hIc).1
        exact ⟨r, e, hmem, hfv, hne, hv, List.Perm.of_eq hddd⟩
      intCore_dddOpt := fun hIc => (hIC hIc).2
      sMin_one_ok := fun hs1 => Or.inl (hSMinOk (hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hs1))
    }

/-- Unified excised-cover closer working for BOTH `kind = 101` (`embeddedLeafLive10Table ++
embeddedLeafG4Table`, `17` entries) AND `kind = 103` (`fd[196, 197, 199, 200]`), discharging
ALL `e1 = 0`, `e1 > 0`, `kind = 101`, AND `kind = 103` fan cutoffs unconditionally via
`a1_canon_fan_g3_bounds`. -/
private theorem k4_excised_any_slice_closed
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (_hCm4B16Long : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → attachedLeafCount D = 1 →
      ∀ lf : PhysicalLeaf3Step D, fanDegree D lf.x = 3 →
        (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0 → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd2D : 2 ≤ deepCount D)
    (hEmb : EmbeddedLeafInDoublePocketCase D)
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D)
    (E : K4ExcisedComplex D (attachedLeafActiveB0 D x))
    (hPure : survivingPureShell D E = excisedPureShell D x)
    (hSngEq : survivingSinglePocketSites D E = excisedPureShell D x)
    (hDp : survivingDoublePocketCount D E = 0)
    {pi : Fin 20} {bi si : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (_hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hMem : excisedDomainPointWithTip D x ∈ box)
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hB1618 : D.B = 16 ∨ D.B = 17 ∨ D.B = 18)
    (hDegKind : ∀ z ∈ attachedLeafSites D,
      (bun.kind = 101 → fanDegree D z = 2) ∧
      (bun.kind = 103 → fanDegree D z ≠ 2 ∧
        (fanDegree D z = 3 → singleEarCount D = (bun.slices.getD si default).e1) ∧
        (fanDegree D z = 1 → singleEarCount D = (bun.slices.getD si default).e1 + 1)))
    (hS1gOk : ∀ s ∈ survivingSinglePocketSites D E,
      fanDegree D s ≤ (bun.slices.getD si default).s1gMax)
    (hGThrWit : 0 < (bun.slices.getD si default).gThrPrice →
      ∃ s ∈ survivingSinglePocketSites D E, (bun.slices.getD si default).gThrPrice ≤ fanDegree D s) :
    False := by
  have hShOk := k4ShardOnlineOk_of_parity hParity pi
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) hShOk
  have hGuard := checkK4BundlePayloadAllGuards_of_shard
    (by unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4ShardPayloadsAllGuards
        simp only [Bool.and_eq_true]
        exact ⟨⟨actualK4AllShardGuards.witnessGuards pi, actualK4AllShardGuards.fanSpanGuard pi⟩,
          actualK4AllShardGuards.no00Guard pi⟩) hbi
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4BundlePayloadAllGuards at hGuard
  simp only [Bool.and_eq_true] at hGuard
  obtain ⟨_, hCm4, hNd⟩ := checkRawSliceWitnessGuards_of_bundlePayload hGuard.1.1 hdB hB hsi
  have hok := hBunOk bi hbi hpi
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundlePayload at hok
  rw [hdB, hdP] at hok; dsimp only at hok; rw [hB, hP] at hok; dsimp only at hok
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hSlOk := (allIdx_iff _ _).mp hok.2 si hsi
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool at hSlOk
  cases hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none with
  | none => rw [hinit] at hSlOk; cases hSlOk
  | some env =>
    rw [hinit] at hSlOk
    have hwfAll := initSliceEnv_wf hcache hinit
    have ⟨hwf, hKndN, _, _, hpEq, _, hBEqEnv, hKEqEnv, hdEq, he1Eq, haEq, he2Eq, hfLoEq, hfHiEq,
      hsMinEq, hExactSEq, hAllowS1Eq, hMaxC2Eq, hGThrEq, hNtEq⟩ := hwfAll
    obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ := checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
    let cert := materializeK4SliceCert env pi1 entries
    have hOnline := checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
    have hPrRaw := a1FullProfile_of_loc hbi hdB hB hsi
    obtain ⟨hnt30, hk13, he2Sl, hmc2Sl, hAllowS1Sl, hExactSSl, hNo00Sl, hMTauSl, hOOSepSl, hRegSl,
      _, _, _, _, hCap4Sl, _, _, hgLpLe4⟩ := a1FullProfile_common_pub ha1Sl hPrRaw
    have hG := checkK4Slice_full_guards hchk
    have ha1C : cert.a = 1 := haEq.trans ha1Sl
    have he2C0 : cert.e2 = 0 := he2Eq.trans he2Sl
    have hMaxC2 : cert.maxC2 = false := by change env.c.maxC2 = false; rw [hMaxC2Eq, hmc2Sl]; rfl
    have hExactS : cert.exactS = false := by change env.c.exactS = false; rw [hExactSEq, hExactSSl]; rfl
    have hAllowS1 : env.c.allowS1 = true := by rw [hAllowS1Eq, hAllowS1Sl]; rfl
    have hNo00F : cert.no00 = false := by change env.c.no00 = false; rw [initSliceEnv_no00_eq hinit, hNo00Sl]; rfl
    have hOOSep0 : env.p.ooCutSep = 0 := by rw [hpEq]; exact hOOSepSl
    have hMTauF : cert.mTau = false := by
      change env.c.mTau = false; rw [initSliceEnv_mTau_a1e hinit, hMTauSl]; decide
    have hRegNe0 : env.p.reg ≠ 0 := by rw [hpEq]; change (bun.slices.getD si default).reg ≠ 0; omega
    have hCap4 : 4 ≤ env.p.degCap := by rw [hpEq]; exact hCap4Sl
    have hBoxI := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
    have hB_D : D.B = cert.B + (if cert.kind = .v4fCm4 then 1 else 0) := by
      have m := hBoxI.2.1; unfold checkRawSliceMatchesBox at hBox
      rcases hk13 with hk | hk <;> rw [hk] at hBox <;>
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
          show (103 == 103) = true by decide, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
          add_zero, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox
      · have hKnd : cert.kind = .v4f := by
          have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4f
          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        rw [hBox.1.1.1.1.1.1.1.1.1.1.1.1.2] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint,
          extractDomainPoint, Int.ofNat_le] at m
        rw [hKnd]; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, ↓reduceIte, add_zero]
        change D.B = env.c.B; rw [hBEqEnv]; omega
      · have hKnd : cert.kind = .v4fCm4 := by
          have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4fCm4
          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        rw [hBox.1.1.1.1.1.1.1.1.1.1.1.1.2] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint,
          extractDomainPoint, Int.ofNat_le] at m
        rw [hKnd]; simp only [↓reduceIte]; change D.B = env.c.B + 1; rw [hBEqEnv]; omega
    have hK_D : shellCount D = cert.K + cert.a := by
      have m := hBoxI.2.2.1; unfold checkRawSliceMatchesBox at hBox
      rcases hk13 with hk | hk <;> rw [hk] at hBox <;>
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
          show (103 == 103) = true by decide, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox <;>
        rw [hBox.1.1.1.1.1.1.1.1.1.1.1.2] at m <;>
        (simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint,
          extractDomainPoint, Int.ofNat_le] at m; change shellCount D = env.c.K + env.c.a; rw [hKEqEnv, haEq]; omega)
    have hd_D : deepCount D = cert.d := by
      have m := hBoxI.2.2.2.1; unfold checkRawSliceMatchesBox at hBox
      rcases hk13 with hk | hk <;> rw [hk] at hBox <;>
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
          show (103 == 103) = true by decide, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox <;>
        rw [hBox.1.1.1.1.1.1.1.1.1.1.2] at m <;>
        (simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint,
          extractDomainPoint, Int.ofNat_le] at m; change deepCount D = env.c.d; rw [hdEq]; omega)
    have he1_D : singleEarCount D = cert.e1 +
        (if cert.kind = .v4fCm4 ∧ ∃ x ∈ attachedLeafSites D, fanDegree D x = 1 then 1 else 0) := by
      rcases hk13 with hk | hk
      · have hKnd : cert.kind = .v4f := by
          have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4f
          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        have m := hBoxI.2.2.2.2.1; unfold checkRawSliceMatchesBox at hBox; rw [hk] at hBox
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Option.getD_none, Bool.and_eq_true, beq_iff_eq] at hBox
        rw [hBox.1.1.1.1.1.1.1.1.1.2] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint,
          extractDomainPoint, Int.ofNat_le] at m
        rw [hKnd]; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, false_and, ↓reduceIte, add_zero]
        change singleEarCount D = env.c.e1; rw [he1Eq]; omega
      · have hKnd : cert.kind = .v4fCm4 := by
          have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4fCm4
          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        have hd := (hDegKind x hx).2 hk
        have h103 := hd.1; have h3 := hd.2.1; have h1 := hd.2.2
        have hfd : fanDegree D x = 3 ∨ fanDegree D x = 1 := by
          cases attachedLeaf_classify D hT x hx with
          | leaf4 _ _ h2 => exact absurd h2 h103
          | cm4Deg5 _ _ h3' _ => exact Or.inl h3'
          | cm4LeftEar _ _ _ h1' _ _ => exact Or.inr h1'
          | cm4RightEar _ _ _ h1' _ _ => exact Or.inr h1'
        obtain ⟨x0, _, hx0Eq, _⟩ := hEmb.2.2.2.2
        have hxe : x = x0 := Finset.mem_singleton.mp (hx0Eq ▸ hx)
        rw [hKnd]; simp only [true_and]
        rcases hfd with h3' | h1'
        · rw [ite_eq_right (fun ⟨z, hz, hz1⟩ => by
            have hze : z = x0 := Finset.mem_singleton.mp (hx0Eq ▸ hz)
            rw [hze, ← hxe, h3'] at hz1; cases hz1)]
          exact (h3 h3').trans (by rw [add_zero]; change (bun.slices.getD si default).e1 = env.c.e1; exact he1Eq.symm)
        · rw [ite_eq_left ⟨x, hx, h1'⟩]; exact (h1 h1').trans (by change _ = env.c.e1 + 1; rw [he1Eq])
    have he2_D : quadCapCount D = cert.e2 := by
      have m := hBoxI.2.2.2.2.2.1; unfold checkRawSliceMatchesBox at hBox
      rcases hk13 with hk | hk <;> rw [hk] at hBox <;>
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
          show (103 == 103) = true by decide, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox <;>
        rw [hBox.1.1.1.1.1.1.1.1.2] at m <;>
        (simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint,
          extractDomainPoint, Int.ofNat_le] at m; change quadCapCount D = env.c.e2; rw [he2Eq]; omega)
    have ha_D : attachedLeafCount D = cert.a := hEmb.2.2.1.trans ha1C.symm
    have hf_ge : cert.fLo ≤ (dddFaces D).card := by
      have m := hBoxI.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint] at m
      change env.c.fLo ≤ (dddFaces D).card; rw [hfLoEq]
      have hF : (dddFaceCount D : Int) = ((dddFaces D).card : Int) := by
        unfold dddFaceCount; congr 1; congr 1; ext f
        simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_dddFaces_iff,
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces]
      have hfL : ((bun.slices.getD si default).fLo : Int) ≤ box.f.lo := by
        unfold checkRawSliceMatchesBox at hBox
        rcases hk13 with hk | hk <;> rw [hk] at hBox <;>
          simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
            show (103 == 103) = true by decide, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
            Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox <;> exact hBox.1.1.1.1.1.1.2
      omega
    have hf_le : (dddFaces D).card ≤ cert.fHi := by
      have m := hBoxI.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint] at m
      change (dddFaces D).card ≤ env.c.fHi; rw [hfHiEq]
      have hF : (dddFaceCount D : Int) = ((dddFaces D).card : Int) := by
        unfold dddFaceCount; congr 1; congr 1; ext f
        simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_dddFaces_iff,
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces]
      have hfH : box.f.hi ≤ ((bun.slices.getD si default).fHi : Int) := by
        unfold checkRawSliceMatchesBox at hBox
        rcases hk13 with hk | hk <;> rw [hk] at hBox <;>
          simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
            show (103 == 103) = true by decide, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
            Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox <;> exact hBox.1.1.1.1.1.2
      omega
    have hBFull_eq : D.B = cert.BFull := by
      by_cases hcm : cert.kind = .v4fCm4
      · have hbf := (hG.kind_leafCut hcm).2.2.2.2.1; simp only [hcm, ↓reduceIte] at hB_D; exact hB_D.trans hbf
      · have hkv : cert.kind = .v4f := by
          rcases hk13 with hk | hk
          · have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4f
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          · exfalso; apply hcm; have h := hwf.kind_eq; rw [hKndN, hk] at h
            change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        have hbf := (hG.kind_standard hkv).2; simp only [hcm, ↓reduceIte, add_zero] at hB_D; exact hB_D.trans hbf
    -- **Patch #6**: ONLY place `hMatchesC2Patch` is invoked.
    let hMatch : MatchesK4Family D cert := {
      m_eq := hm30.trans (by change 30 = env.c.nTarget; rw [hNtEq, hnt30])
      BFull_eq := hBFull_eq
      B_eq := by
        by_cases hcm : cert.kind = .v4fCm4
        · simp only [hcm, ↓reduceIte] at hB_D ⊢; omega
        · simp only [hcm, ↓reduceIte, add_zero] at hB_D ⊢; exact hB_D.symm
      d_eq := hd_D
      e1_eq := by
        by_cases hcm : cert.kind = .v4fCm4
        · simp only [hcm, true_and, ↓reduceIte] at he1_D ⊢
          by_cases h1 : ∃ z ∈ attachedLeafSites D, fanDegree D z = 1
          · rw [ite_eq_left h1] at he1_D; exact Or.inr he1_D
          · rw [ite_eq_right h1] at he1_D; exact Or.inl he1_D
        · simp only [hcm, false_and, ↓reduceIte, add_zero] at he1_D ⊢; exact he1_D
      e2_eq := he2_D
      a_eq := ha_D
      K_eq := hK_D
      f_ge := hf_ge
      f_le := hf_le
      c2_zero := fun _ ha0 => by omega
      c2_le_one := fun hmc => by rw [hMaxC2] at hmc; cases hmc
    }
    have lk : K4LeafKindMatchesCert D cert :=
      k4LeafKindMatchesCert_of_a1_classify D hT hMatch ha1C fun z hz => by
        rcases hk13 with hk | hk
        · have hNE : cert.kind ≠ .v4fCm4 := by
            have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd ≠ .v4fCm4
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; rw [← h]; decide
          exact ⟨fun _ => (hDegKind z hz).1 hk, fun h => absurd h hNE⟩
        · have hEQ : cert.kind = .v4fCm4 := by
            have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4fCm4
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          exact ⟨fun h => absurd hEQ h, fun _ => by
            have h := (hDegKind z hz).2 hk
            have he1C : cert.e1 = (bun.slices.getD si default).e1 := he1Eq
            rwa [he1C]⟩
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
    have hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    obtain ⟨x1, _, hx1Eq, _, _, _, _, _, _, _⟩ := hEmb.2.2.2.2
    have hxEq1 : x = x1 := Finset.mem_singleton.mp (hx1Eq ▸ hx)
    have hEcPure : survivingPureShell D ec.E = excisedPureShell D x := by
      ext w; simp only [survivingPureShell, K4ExcisedComplex.survivingShell, excisedPureShell,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, ec.leafEq, hx1Eq, hxEq1]
      exact ⟨fun ⟨hp, _, hne⟩ => ⟨hp, hne⟩, fun ⟨hp, hne⟩ => ⟨hp, (Finset.mem_filter.mp hp).1, hne⟩⟩
    have hEcDp0 : survivingDoublePocketCount D ec.E = 0 := by
      have hEq : survivingDoublePocketEdges D ec.E = survivingDoublePocketEdges D E := by
        ext ed; simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges, Finset.mem_filter,
          hEcPure, hPure]
      unfold survivingDoublePocketCount; rw [hEq]; exact hDp
    have hEcSngEq : survivingSinglePocketSites D ec.E = survivingSinglePocketSites D E := by
      ext w; simp only [survivingSinglePocketSites, Finset.mem_filter, hEcPure, hPure]
    have hGThrWitE : 0 < cert.gThrPrice → ∃ s ∈ ec.E.survivingShell, cert.gThrPrice ≤ fanDegree D s := by
      intro hpos
      have hposSl : 0 < (bun.slices.getD si default).gThrPrice := by
        change 0 < env.c.gThr at hpos; rwa [hGThrEq] at hpos
      obtain ⟨s, hs, hfd⟩ := hGThrWit hposSl
      rw [← hEcSngEq] at hs
      exact ⟨s, (Finset.mem_inter.mp (Finset.mem_filter.mp hs).1).2, by
        change env.c.gThr ≤ _; rw [hGThrEq]; exact hfd⟩
    have hStab : K4LeafExcisionStable D cert ec.E := {
      no_double := fun _ _ p _ hpMem => by
        have hemp : survivingDoublePocketEdges D ec.E = ∅ := Finset.card_eq_zero.mp hEcDp0
        unfold survivingDoublePocketSites at hpMem; rw [hemp] at hpMem; simp at hpMem
      gThr_surv := fun _ hge2 => hGThrWitE (by omega)
    }
    have hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT) hStab).2
    have hNoP3 := noP3_a1_of_m30 D hT hm30 ec.E
    have hNo00 := no00_a1_of_false D hNo00F
    have hConn := deepGraphConnected_of_m30 D hT hm30
    have hGThrFn : 0 < cert.gThrPrice →
        (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
        (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
          (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s) :=
      fun h => let ⟨s, hs, hle⟩ := hGThrWitE h; Or.inl ⟨s, (Finset.mem_sdiff.mp hs).1, hle⟩
    let CDsub := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
      hGThrFn hConn hCoreE hWF hNoP3 hNo00
    have hFaceLens := CDsub.property.1
    have hNoLeafInNonLp := CDsub.property.2.2.1
    have hSigInv := CDsub.property.2.2.2
    obtain ⟨hGeom, hSigLp⟩ := canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr D hT hchk hMatch ec.E
      hGThrFn hConn hCoreE hWF hNoP3 hNo00 hm30 ha1C hEcDp0
    have hSubCounts := canonicalizeCorridorDecomp_sameCert_counts_gThr D hT hchk hMatch ec.E
      hGThrFn hConn hCoreE hWF hNoP3 hNo00
    have hsMinLe1 : (bun.slices.getD si default).sMin ≤ 1 := by
      unfold checkA1SliceFullProfile at hPrRaw
      have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
      simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPrRaw
      have hb := hPrRaw.2
      by_cases hk : bun.kind = 103
      · rw [ite_eq_left hk] at hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; omega
      · rw [ite_eq_right hk] at hb
        by_cases hs1' : (bun.slices.getD si default).sMin = 1
        · omega
        · rw [ite_eq_right hs1'] at hb
          by_cases hd1' : (bun.slices.getD si default).d = 1
          · rw [ite_eq_left hd1'] at hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; omega
          · rw [ite_eq_right hd1'] at hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; omega
    have hSngPos : 1 ≤ survivingSinglePocketCount D ec.E := by
      change 1 ≤ (survivingSinglePocketSites D ec.E).card
      rw [hEcSngEq, hSngEq]
      obtain ⟨x2, y2, hx2Eq, hedEq, hxy2, _, _, _, _, _⟩ := hEmb.2.2.2.2
      have hxEq2 : x = x2 := Finset.mem_singleton.mp (hx2Eq ▸ hx)
      have hyIn : y2 ∈ excisedPureShell D x := by
        have hedM : ({x2, y2} : Finset (Fin D.m)) ∈ doublePocketEdges D := by rw [hedEq]; simp
        obtain ⟨_, u, v, huP, hvP, _, hpeq, _, _⟩ := Finset.mem_filter.mp hedM
        have hyP : y2 ∈ pureShellSites D := by
          have hm : y2 ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hpeq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> assumption
        have hxy : y2 ≠ x := by rw [hxEq2]; exact hxy2.symm
        exact Finset.mem_sdiff.mpr ⟨hyP, by simp [hxy]⟩
      exact Finset.card_pos.mpr ⟨y2, hyIn⟩
    have hGuardsAt : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedPocketGuards D ec.E cert := {
      sMin_le := by
        have : cert.sMin ≤ 1 := by change env.c.sMin ≤ 1; rw [hsMinEq]; exact hsMinLe1
        omega
      exactS_eq := fun h => by rw [hExactS] at h; cases h
      allowS1_false := fun h => by change env.c.allowS1 = false at h; rw [hAllowS1] at h; cases h
      c2_zero := fun _ => hEcDp0
      c2_le_one := fun h => by rw [hMaxC2] at h; cases h
      gThr_witness := hGThrFn
      c2_price_guard := fun h _ => by rw [hMaxC2] at h; cases h
    }
    have hGuardsCast := hGuardsAt.castCounts hSubCounts.1 hSubCounts.2
    have hC2Zero : CDsub.val.c2Count = 0 := hGuardsCast.c2_zero hMaxC2
    have hB0Ge13 : 13 ≤ cert.B0 := by
      unfold DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0
      change 13 ≤ env.c.B - env.c.a - env.c.e1 - 2 * env.c.e2
      rw [hBEqEnv, haEq, he1Eq, he2Eq, ha1Sl, he2Sl]
      have hPrC := a1FullProfile_common_pub ha1Sl hPrRaw
      have hE1Le2 := hPrC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rcases hB1618 with h16 | h17 | h18
      · have hk101 : bun.kind = 101 := by
          rcases hk13 with hk | hk; exact hk
          exfalso; have hKnd : cert.kind = .v4fCm4 := by
            have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4fCm4
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          rw [hKnd, h16] at hB_D; simp only [↓reduceIte] at hB_D
          have := hPrC.2.2.2.2.2.2.2.2.2.2.2.1; change 16 = env.c.B + 1 at hB_D; rw [hBEqEnv] at hB_D; omega
        have hKnd : cert.kind = .v4f := by
          have h := hwf.kind_eq; rw [hKndN, hk101] at h; change env.knd = .v4f
          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        rw [hKnd, h16] at hB_D; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, ↓reduceIte, add_zero] at hB_D
        change 16 = env.c.B at hB_D; rw [hBEqEnv] at hB_D
        have h0 := (a1_profile_gReq_bounds_a1e ha1Sl hk101 hPrRaw).2.2.2.2 hB_D.symm; omega
      · rcases hk13 with hk | hk
        · have hKnd : cert.kind = .v4f := by
            have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4f
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          rw [hKnd, h17] at hB_D; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, ↓reduceIte, add_zero] at hB_D
          change 17 = env.c.B at hB_D; rw [hBEqEnv] at hB_D; omega
        · have hKnd : cert.kind = .v4fCm4 := by
            have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4fCm4
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          rw [hKnd, h17] at hB_D; simp only [↓reduceIte] at hB_D
          change 17 = env.c.B + 1 at hB_D; rw [hBEqEnv] at hB_D; omega
      · have he10 : singleEarCount D = 0 := hEmb.1.elim (fun h => by omega)
          (fun h => h.elim (fun h => by omega) (fun h => h.2))
        have he1Sl0 : (bun.slices.getD si default).e1 = 0 := by
          rcases hk13 with hk | hk
          · have hKnd : cert.kind = .v4f := by
              have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4f
              simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
            rw [hKnd] at he1_D; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, false_and, ↓reduceIte, add_zero] at he1_D
            change singleEarCount D = env.c.e1 at he1_D; rw [he1Eq] at he1_D; omega
          · have hKnd : cert.kind = .v4fCm4 := by
              have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4fCm4
              simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
            rw [hKnd] at he1_D; change singleEarCount D = env.c.e1 + _ at he1_D; rw [he1Eq] at he1_D; omega
        have hB16Le := hPrC.2.2.2.2.2.2.2.2.2.2.2.1; omega
    have hGLpSpan : env.p.gLpMax + 2 ≤ cert.B0 := by
      rw [show env.p.gLpMax = (bun.slices.getD si default).gLpMax from congrArg (·.gLpMax) hpEq]; omega
    have hGMaxEq : env.p.gMax = (bun.slices.getD si default).gMax := congrArg (·.gMax) hpEq
    have hGLpEq : env.p.gLpMax = (bun.slices.getD si default).gLpMax := congrArg (·.gLpMax) hpEq
    have hS1gEq : env.p.s1gMax = (bun.slices.getD si default).s1gMax := congrArg (·.s1gMax) hpEq
    have hTipMemS1 :=
      canonStep_singlePocket_mem_a1e D hT hchk hMatch ec.E hGThrFn hConn hCoreE hWF hNoP3 hNo00 ha1C
    have hG3 :
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = false → (CDsub.val.core_sig j).g ≤ env.p.gMax) ∧
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = true →
          (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ env.p.gLpMax) ∧
        (∀ j : Fin CDsub.val.R, match CDsub.val.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ =>
              (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
              (tipSig.isLp = true →
                tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
                ((materializeK4SliceCert env pi1 entries).e1 = 0 →
                  (materializeK4SliceCert env pi1 entries).e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
          | _ => True) := by
      rcases hB1618 with hB16 | hB1718
      · have hk101 : bun.kind = 101 := by
          rcases hk13 with hk | hk; exact hk
          exfalso; have hKnd : cert.kind = .v4fCm4 := by
            have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4fCm4
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          rw [hKnd, hB16] at hB_D; simp only [↓reduceIte] at hB_D
          have := (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.2.2.2.2.2.2.2.1
          change 16 = env.c.B + 1 at hB_D; rw [hBEqEnv] at hB_D; omega
        have hKnd : cert.kind = .v4f := by
          have h := hwf.kind_eq; rw [hKndN, hk101] at h; change env.knd = .v4f
          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
        have hB16Sl : (bun.slices.getD si default).B = 16 := by
          rw [hKnd, hB16] at hB_D; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, ↓reduceIte, add_zero] at hB_D
          change 16 = env.c.B at hB_D; rw [hBEqEnv] at hB_D; exact hB_D.symm
        have hB16P := a1_profile_gReq_bounds_a1e ha1Sl hk101 hPrRaw
        have he1Sl0 := (hB16P.2.2.2.2 hB16Sl).2.1
        have he1C0 : cert.e1 = 0 := he1Eq.trans he1Sl0
        have hSigLe := a1_e0_sig_le_fanDegree_auto CDsub.val (hWF.leaf_count.trans ha1C)
          hGeom hFaceLens
          ⟨hNoLeafInNonLp.1, fun k => by
            have h := hNoLeafInNonLp.2 k; cases hst' : CDsub.val.step k <;> rw [hst'] at h <;> exact h⟩
          hSigLp he1C0 he2C0
        have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
        have hG3M : 3 ≤ env.p.gMax := by rw [hGMaxEq]; have := hB16P.1; rw [hB16Sl, gReqByB] at this; exact this
        have hG3L : 3 ≤ env.p.gLpMax := by rw [hGLpEq]; have := hB16P.2.1; rw [hB16Sl, gReqByB] at this; exact this
        have hS3 : env.p.s1gMax = 3 := by rw [hS1gEq]; exact hB16P.2.2.2.1 hB16Sl
        have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
        have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
        refine ⟨fun j hNL => (hSigLe.1 j).1 hNL |>.trans
            ((Finset.le_sup (f := fanDegree D) (a1_core_not_singlePocket CDsub.val j)).trans (hgC3.trans hG3M)),
          fun j hLp => (hSigLe.1 j).2 hLp |>.trans
            ((Finset.le_sup (f := fanDegree D) (a1_core_not_singlePocket CDsub.val j)).trans (hgC3.trans hG3L)),
          fun j => ?_⟩
        have hS := hSigLe.2 j; have hM := hTipMemS1 j
        cases hst : CDsub.val.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
          rw [hst] at hS hM
          have htip3 : fanDegree D tip ≤ 3 := by
            have := hS1gOk tip (hEcSngEq ▸ hM); rwa [← hS1gEq, hS3] at this
          exact ⟨fun hNL => (hS.1 hNL).trans (by omega),
                 fun hLp => ⟨(hS.2 hLp).trans (by omega), fun _ _ => by have := (hS.2 hLp).trans htip3; omega⟩⟩
      · have hGb := a1_profile_g_ge_four_of_B1718 ha1Sl hk13 hPrRaw (by
          rcases hk13 with hk | hk
          · have hKnd : cert.kind = .v4f := by
              have h := hwf.kind_eq; rw [hKndN, hk] at h; change env.knd = .v4f
              simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
            rw [hKnd] at hB_D; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, ↓reduceIte, add_zero] at hB_D
            exact Or.inr (by rw [← hBEqEnv]; change cert.B = 17 ∨ cert.B = 18; rwa [← hB_D])
          · exact Or.inl hk)
        have hG3_0 := a1_canon_fan_g3_bounds D hT hm30 hB1718 ec lk hchk hMatch hGThrFn hConn hCoreE hWF
          hNoP3 hNo00 ha1C he2C0 (gMax := env.p.gMax) (s1gMax := env.p.s1gMax) (gLpMax := env.p.gLpMax)
          (by rw [hGMaxEq, hGb.1])
          (by rw [hS1gEq]; rcases hGb.2.1 with h | h <;> omega)
          (fun hne => by
            rcases hk13 with hk | hk
            · rw [hGLpEq, hGb.2.2.1 hk]; decide
            · exfalso; apply hne; have h := hwf.kind_eq; rw [hKndN, hk] at h
              change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm)
          (fun s hs => by rw [hS1gEq]; exact hS1gOk s (hEcSngEq ▸ hs))
          hSigLp
        refine ⟨hG3_0.1, hG3_0.2.1, fun j => ?_⟩
        have hj := hG3_0.2.2 j; have hM := hTipMemS1 j
        cases hst : CDsub.val.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
          rw [hst] at hj hM
          refine ⟨hj.1, fun hLp => ⟨hj.2 hLp, fun he1z he2z => ?_⟩⟩
          have hSigLe := a1_e0_sig_le_fanDegree_auto CDsub.val (hWF.leaf_count.trans ha1C)
            hGeom hFaceLens
            ⟨hNoLeafInNonLp.1, fun k => by
              have h := hNoLeafInNonLp.2 k; cases hst' : CDsub.val.step k <;> rw [hst'] at h <;> exact h⟩
            hSigLp he1z he2z
          have hS := hSigLe.2 j; rw [hst] at hS
          have htipLe : fanDegree D tip ≤ env.p.s1gMax := by rw [hS1gEq]; exact hS1gOk tip (hEcSngEq ▸ hM)
          have := (hS.2 hLp).trans htipLe; omega
    have hIC := fun hIc => a1_d2_intCore_domain_and_dddOpt_closed hcache hbi hdB hB hsi hinit hSlOk
      D hT hm30 ec.E CDsub.val hMatch hGuardsCast ec.leafEq ha1Sl hIc
    have hD2Sl : 2 ≤ (bun.slices.getD si default).d := by
      have : cert.d = (bun.slices.getD si default).d := hdEq
      rw [← this, ← hd_D]; exact hd2D
    have hD2Min : 2 ≤ cert.d → env.p.degDMin ≤ env.p.degCap := fun _ => by
      have hA1P := all_20_a1ParamGuards_ok pi
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkA1ShardParamGuard at hA1P
      have hBi := (allIdx_iff _ _).mp hA1P bi hbi
      simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
      have hSlP := (allIdx_iff _ _).mp hBi si hsi
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkA1SliceParamGuard at hSlP
      have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
      simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hSlP
      rcases hSlP.1.1.1.1.1.2 with hn | hle
      · exfalso; have := of_decide_eq_false hn; omega
      · rw [hpEq]; exact hle
    have hTauCov := tauIntCovers_of_loc hbi hdB hB hsi
    have hPB : K4SliceParamBoundsA1 D cert ec.E env entries CDsub.val := {
      gLp_span := hGLpSpan
      core_g_le := hG3.1
      core_gLp_le := hG3.2.1
      reg_ok := fun hr => (hRegNe0 hr).elim
      singlePocket_bounds := fun j => by
        have hj := hG3.2.2 j; revert hj; cases CDsub.val.step j <;> exact id
      deep_deg_bounds := fun v hv => by
        have hd4 := interior_degree_ge_four D (DeepSites_subset_interior D hv)
        refine ⟨?_, hCap4, hD2Min, ?_, fun h1 => by change env.c.d = 1 at h1; omega,
          fun h1 _ => by change env.c.d = 1 at h1; omega, ?_⟩
        · by_cases hgt : 4 < env.p.degDMin
          · exact a1_degMin_5_of_b17_e1_2_dge2 hcache hbi hdB hB hsi hinit D hT hm30 hMatch
              hD2Sl hgt v hv
          · exact (Nat.le_of_not_lt hgt).trans hd4
        · intro hpos
          by_cases hlt : env.p.degDMax < env.p.degCap
          · exact a1_degMax_7_of_b17_e1_2 hcache hbi hdB hB hsi hinit D hT hm30 hMatch hpos hlt v hv
          · exact (Nat.min_le_right _ _).trans (Nat.le_of_not_lt hlt)
        · intro hd2 hb0
          have hDPos' : ∀ w ∈ DeepSites D, 1 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D w := fun w hw => by
            rcases CDsub.val.deep_euler with h1 | ⟨_, hPos⟩
            · change env.c.d = 1 at h1; change 2 ≤ env.c.d at hd2; omega
            · exact hPos w hw
          exact deepBranchCount_zero_tauAll_and_idx_of_cover hcache hinit D hMatch hd2 hDPos'
            (Or.inr (by rw [hpEq]; exact hTauCov)) hv hb0
      intCore_domain := fun hIc => by
        obtain ⟨r, e', hmem, hfv, hne, hv, hddd⟩ := (hIC hIc).1
        exact ⟨r, e', hmem, hfv, hne, hv, List.Perm.of_eq hddd, fun hm => by rw [hMTauF] at hm; cases hm⟩
    }
    have hLeafCard : ec.E.excisedLeafSites.card = cert.a := by rw [ec.leafEq]; exact hMatch.a_eq
    have hAutoDom := k4AutoParamsDomain_a1 hcache hinit D ec.E CDsub.val hMatch ha1C hC2Zero hGeom.hR4
      hGeom.ddsVerts_nodup (leaf4Cm4WellFormed_of_excisedClosureData ec) hLeafCard
      ⟨fun j => ⟨fun h => hSigInv.1 j h, fun hLp =>
         let h := hSigLp.1 j hLp; ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩⟩,
       fun j => by
         have h1 := hSigInv.2 j; have h2 := hSigLp.2 j
         cases hst : CDsub.val.step j with
         | directSSO _ => trivial
         | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
         | singlePocket _ _ _ _ _ _ _ _ =>
           rw [hst] at h1 h2
           exact ⟨h1.1, h1.2, fun hLp =>
             let hh := h2 hLp; ⟨hh.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩⟩⟩⟩ hPB
    have hFanLt : ∀ j : Fin CDsub.val.R,
        (CDsub.val.core_sig j).fanBlocks < cert.B0 ∧ (CDsub.val.step j).fanBnds.length < cert.B0 := by
      intro j
      refine ⟨?_, ?_⟩
      · unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
        cases hLp : (CDsub.val.core_sig j).isLp
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hG3.1 j hLp
          have : env.p.gMax ≤ 4 := by rw [hGMaxEq]; exact (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          omega
        · simp only [↓reduceIte]; have := hG3.2.1 j hLp; omega
      · have hSL := CDsub.val.step_len_ok j; have hS1 := hG3.2.2 j
        cases hst : CDsub.val.step j with
        | directSSO _ => dsimp only [K4CorridorStep.fanBnds, List.length_nil]; omega
        | singlePocket _ tipSig _ _ _ _ fanB _ =>
          rw [hst] at hSL hS1; dsimp only [K4CorridorStep.fanBnds]
          rw [hSL.1]; unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
          cases hLp : tipSig.isLp
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 := hS1.1 hLp
            have h2 : min env.p.gMax env.p.s1gMax ≤ 4 := (Nat.min_le_left _ _).trans (by
              rw [hGMaxEq]; exact (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            omega
          · simp only [↓reduceIte]; have h1 := (hS1.2 hLp).1; omega
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exfalso
          have hc0 : ((List.finRange CDsub.val.R).filter fun k => (CDsub.val.step k).isDoublePocket).length = 0 :=
            CDsub.val.doublePocket_count_eq.trans hC2Zero
          have hmem : j ∈ (List.finRange CDsub.val.R).filter fun k => (CDsub.val.step k).isDoublePocket :=
            List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩
          have hpos := List.length_pos_of_mem hmem; omega
    let L := k4OnlineKeyLabeling_a1 hcache hinit hSlOk hNd hpi1 D ec.E CDsub.val hMatch
      hGuardsCast hFaceLens
      ⟨hNoLeafInNonLp.1, fun j => by
        have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
      hAutoDom hGeom ha1C hAllowS1 hMaxC2 hOOSep0
      hFanLt (fun hIc => (hIC hIc).2) (a1_ddZero_of_fHi_pos hcache hbi hdB hB hsi hinit ha1C)
    have hClosed := k4Witness_balance_and_compat_of_keyLabelingDM hcache hinit hSlOk hCm4
      hpi1 hentSpec D ec.E CDsub.val hMatch ec.cm4Kind
      ⟨hNoLeafInNonLp.1, fun j => by
        have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
      hAutoDom hNd hGuardsCast hFaceLens L
      (fun pp P hPad => excisedComplexWithPad_zeroFootprintBalance_of_cm4 ec pp P hPad)
    obtain ⟨hBal, hPShell, ⟨hCompat⟩, hDom⟩ := hClosed
    exact k4Online_slice_excluded_of_excised D hT hchk hMatch
      (excisedComplexWithPad ec.E (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
      (onlineWitnessDualPriceData D hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm)
      hBal (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceCertifiedK2Oracle hwf) (onlineAutomatonSchema env entries) env entries
      hOnline (corridorDecompWithPad CDsub.val (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
      hGuardsCast hPShell hCompat hDom

/-! ## Section 4: `hLeafKind101`, `k4A1SliceClosed_edge_final`, and `a1ExcisedClose_edge_final` -/

/-- Exact `kind = 103` bundle slot lookup for `B ∈ {17, 18}, d ∈ {2, 3}, e1 ≤ 2`
(`fd[196, 197, 199, 200]`) when `fanDegree D x ≠ 2` on `EmbeddedLeafInDoublePocketCase D`. -/
theorem hLeafKind101_of_parity_c2
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hCm4B16Long : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → attachedLeafCount D = 1 →
      ∀ lf : PhysicalLeaf3Step D, fanDegree D lf.x = 3 →
        (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0 → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd2D : 2 ≤ deepCount D)
    (hEmb : EmbeddedLeafInDoublePocketCase D)
    (x : Fin D.m) (hx : x ∈ attachedLeafSites D)
    (E : K4ExcisedComplex D (attachedLeafActiveB0 D x))
    (hPure : survivingPureShell D E = excisedPureShell D x)
    (hSngEq : survivingSinglePocketSites D E = excisedPureShell D x)
    (hDp : survivingDoublePocketCount D E = 0) :
    fanDegree D x = 2 := by
  by_contra hne2
  have hB1718 : D.B = 17 ∨ D.B = 18 := by
    rcases hEmb.1 with ⟨h16, _⟩ | ⟨h17, _⟩ | ⟨h18, _⟩
    · exact absurd (hNoCm4B16_of_long_deg5 D hT hm30 h16 hEmb.2.2.1 (hCm4B16Long D hT hm30 h16 hEmb.2.2.1) x hx) hne2
    · exact Or.inl h17
    · exact Or.inr h18
  have hK10 := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.embeddedLeaf_shellCount_ge_ten D hT hm30 hEmb
  have hsum := (residual_graph_conservation D hT).1
  have hfd_cases : fanDegree D x = 3 ∨ fanDegree D x = 1 := by
    cases attachedLeaf_classify D hT x hx with
    | leaf4 _ _ h2 => exact absurd h2 hne2
    | cm4Deg5 _ _ h3 _ => exact Or.inl h3
    | cm4LeftEar _ _ _ h1 _ _ => exact Or.inr h1
    | cm4RightEar _ _ _ h1 _ _ => exact Or.inr h1
  obtain ⟨x0, _, hx0Eq, _⟩ := hEmb.2.2.2.2
  have hUniq : ∀ z ∈ attachedLeafSites D, z = x := fun z hz => by
    have h1 := Finset.mem_singleton.mp (hx0Eq ▸ hz)
    have h2 := Finset.mem_singleton.mp (hx0Eq ▸ hx)
    exact h1.trans h2.symm
  have hPickRow : ∀ {Bf d e1 f101 s101 f5 s5 fe se : Nat},
      (Bf, d, e1, f101, s101, f5, s5, fe, se) ∈ a1KindRerouteTable →
      D.B = Bf → deepCount D = d → singleEarCount D = e1 → False := by
    intro Bf d e1 f101 s101 f5 s5 fe se hMemT hB hd he1
    have hCk := List.all_eq_true.mp a1_kind_reroute_table_ok _ hMemT
    simp only [Bool.and_eq_true] at hCk
    have hF := List.all_eq_true.mp a1_kind_reroute_fhi_ok _ hMemT
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hF
    have hfLe : dddFaceCount D ≤ (if d = 2 then 0 else if d = 3 then 1 else 2) := by
      split_ifs with h2 h3
      · rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]
      · exact dddFaceCount_le_one_of_deepCount_eq_three D (by omega)
      · have := dddFaceCount_le_fMaxPlanarNonOuterplanar D
        have hd4 : d = 4 := by rcases hB1718 with h | h <;> omega
        rw [hd4] at hd; simpa [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar, hd] using this
    have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
    have hgReq4 : gReqByB D.B ≤ 4 := by rcases hB1718 with h | h <;> simp [gReqByB, h]
    have hMemDef : ∀ (esl fHi : Nat),
        (if d = 2 then 0 else if d = 3 then 1 else 2) ≤ fHi →
        esl ≤ e1 ∧ e1 ≤ esl + 1 →
        excisedDomainPointWithTip D x ∈ a1MatchBoxFor 103 Bf (30 - Bf - d) d esl fHi := by
      intro esl fHi hfOk hEs
      have hc1Le : singlePocketCount D + 1 ≤ shellCount D := by
        obtain ⟨x1, y1, hx1Eq, hedEq, hxy1, _, hny, _, _, _⟩ := hEmb.2.2.2.2
        have hxEq1 : x = x1 := Finset.mem_singleton.mp (hx1Eq ▸ hx)
        have hedM : ({x1, y1} : Finset (Fin D.m)) ∈ doublePocketEdges D := by rw [hedEq]; simp
        obtain ⟨_, u, v, huP, hvP, _, hpeq, _, _⟩ := Finset.mem_filter.mp hedM
        have hx1P : x1 ∈ pureShellSites D := by
          have hm : x1 ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hpeq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> assumption
        have hy1P : y1 ∈ pureShellSites D := by
          have hm : y1 ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hpeq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> assumption
        have hy1Adj : VoronoiAdjacent D.center y1 x1 := by
          have hm : x1 ∈ neighbors D.center y1 ∩ pureShellSites D := by rw [hny]; simp
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
        have hy1NotS1 : y1 ∉ singlePocketSites D := fun h =>
          (Finset.mem_filter.mp h).2 x1 hx1P hy1Adj
        have hsub1 : insert y1 (singlePocketSites D) ⊆ excisedPureShell D x := by
          intro w hw
          simp only [Finset.mem_insert] at hw
          rcases hw with rfl | hS1
          · exact Finset.mem_sdiff.mpr ⟨hy1P, by simp [hxEq1, hxy1.symm]⟩
          · have hwP := (Finset.mem_filter.mp hS1).1
            have hwx : w ≠ x := fun h => by
              subst h; rw [hxEq1] at hS1
              exact (Finset.mem_filter.mp hS1).2 y1 hy1P hy1Adj.symm
            exact Finset.mem_sdiff.mpr ⟨hwP, by simp [hwx]⟩
        have hsub2 : excisedPureShell D x ⊆ ShellSites D :=
          (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
        have hcard := Finset.card_le_card (hsub1.trans hsub2)
        rwa [Finset.card_insert_of_notMem hy1NotS1] at hcard
      have heTipLe : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 4 :=
        (Finset.sup_le fun s hs =>
          (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1).trans (hg.1.trans hgReq4))
      rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hm30]
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hB]
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint]; omega
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hd]
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint]; omega
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hEmb.2.1]
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hEmb.2.2.1]
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint]; omega
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint]
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint]
        exact hg.2.1.trans hgReq4
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip]; exact heTipLe
      · simp [a1MatchBoxFor, a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint]; omega
      · cases (excisedDomainPointWithTip D x).regime <;> rfl
    have hCloseSlot : ∀ (fd si esl : Nat),
        checkA1KindSlot fd si 103 (Bf - 1) (29 - Bf - d) d esl = true →
        a1FHiOf fd si = a1FHiOf f101 s101 →
        esl ≤ e1 ∧ e1 ≤ esl + 1 →
        (fanDegree D x = 3 → e1 = esl) → (fanDegree D x = 1 → e1 = esl + 1) → False := by
      intro fd si esl hSlot hfEq hEs h3 h1
      unfold checkA1KindSlot at hSlot
      unfold a1FHiOf at hfEq
      cases hD : decodeFdBundlePair fd with
      | none => rw [hD] at hSlot; cases hSlot
      | some v =>
        rcases v with ⟨pi, bi, rB, rP, bn, pt⟩
        rw [hD] at hSlot
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSlot
        obtain ⟨hbi, hpi, _, hdB, hdP, hBn, hPt⟩ := decodeFdBundlePair_unpack_a1e hD
        obtain ⟨⟨hsiLt, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKnd, hNt⟩, hBs⟩, hKs⟩, hds⟩, hEs'⟩, hE2⟩, hAs⟩, hMc⟩, hS0⟩, hfL⟩, hEx⟩, hAl⟩, hGT⟩⟩ := hSlot
        have hKeq : 29 - Bf - d + 1 = 30 - Bf - d := by rcases hB1718 with h | h <;> omega
        have hfHiEq : (bn.slices.getD si default).fHi = a1FHiOf f101 s101 := by
          rw [hD] at hfEq; exact hfEq
        have hBslEq : (bn.slices.getD si default).B + 1 = Bf := by
          rcases hB1718 with h | h <;> omega
        let bx := a1MatchBoxFor 103 Bf (30 - Bf - d) d esl (a1FHiOf f101 s101)
        have hBox : checkRawSliceMatchesBox bn (bn.slices.getD si default) bx none = true := by
          unfold checkRawSliceMatchesBox bx a1MatchBoxFor a1DefaultMatchBox mkK4RouteBoxG
          rw [hKnd, hNt, hBs, hKs, hds, hEs', hE2, hAs, hMc, hS0, hfL, hfHiEq, hEx, hAl, hGT]
          simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (103 == 103) = true by decide,
            show ((0 : Nat) == 1) = false by decide, show ((1 : Nat) == 1) = true by decide,
            ↓reduceIte, Bool.false_eq_true, Bool.not_true, Option.getD_none, hKeq,
            Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_refl, true_and, and_true,
            Nat.cast_zero, Nat.cast_one]
          have hBfEq : Bf - 1 + 1 = Bf := by rcases hB1718 with h | h <;> omega
          rw [hBfEq]
          repeat' first | constructor | rfl
        have hC2 : checkRawSliceC2PriceBoxGuard (bn.slices.getD si default) bx = true := by
          unfold checkRawSliceC2PriceBoxGuard; rw [hMc]; rfl
        have hS1g : (bn.slices.getD si default).s1gMax = 4 :=
          (a1_cm4_profile_g_bounds hAs hKnd (a1FullProfile_of_loc hbi hdB hBn hsiLt)).2.1
        exact k4_excised_any_slice_closed hParity hCm4B16Long D hT hm30 hd2D hEmb hx E hPure hSngEq hDp
          hbi hpi hdB hdP hBn hPt hsiLt bx hBox hC2 (hMemDef esl _ hF.1.1 hEs) hAs (Or.inr hB1718)
          (fun z hz => ⟨(fun h => by rw [hKnd] at h; cases h), fun _ =>
            ⟨by rw [hUniq z hz]; exact hne2,
             fun h => by rw [hUniq z hz] at h; rw [he1, hEs', h3 h],
             fun h => by rw [hUniq z hz] at h; rw [he1, hEs', h1 h]⟩⟩)
          (fun s hs => by
            rw [hS1g]; exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
              (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hs).1).1).1).trans
              (hg.1.trans hgReq4))
          (fun hp => by rw [hGT] at hp; omega)
    rcases hfd_cases with h3 | h1
    · exact hCloseSlot f5 s5 e1 hCk.1.2 hF.1.2.symm ⟨le_rfl, Nat.le_succ _⟩ (fun _ => rfl) (fun h => by omega)
    · have he1Pos : 1 ≤ e1 := he1 ▸ attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx h1
      have hSlotE : checkA1KindSlot fe se 103 (Bf - 1) (29 - Bf - d) d (e1 - 1) = true := by
        have h := hCk.2; simp only [beq_false_of_ne (by omega : e1 ≠ 0), Bool.false_eq_true, ↓reduceIte] at h; exact h
      have hfeEq : a1FHiOf fe se = a1FHiOf f101 s101 := by
        have h := hF.2; simp only [show e1 ≠ 0 by omega, ↓reduceIte] at h; exact (beq_iff_eq.mp h).symm
      exact hCloseSlot fe se (e1 - 1) hSlotE hfeEq ⟨by omega, by omega⟩ (fun h => by omega) (fun _ => by omega)
  rcases hB1718 with hB17 | hB18
  · have hE1 := hEmb.1.elim (fun h => by omega) (fun h => h.elim (fun h => h.2) (fun h => by omega))
    rcases (show deepCount D = 2 ∨ deepCount D = 3 by omega) with hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
    · exact hPickRow (f101 := 44)  (s101 := 0) (f5 := 197) (s5 := 2) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hPickRow (f101 := 64)  (s101 := 0) (f5 := 199) (s5 := 2) (fe := 197) (se := 2) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hPickRow (f101 := 102) (s101 := 0) (f5 := 200) (s5 := 2) (fe := 199) (se := 2) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hPickRow (f101 := 45)  (s101 := 0) (f5 := 197) (s5 := 1) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hPickRow (f101 := 65)  (s101 := 0) (f5 := 199) (s5 := 1) (fe := 197) (se := 1) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hPickRow (f101 := 103) (s101 := 0) (f5 := 200) (s5 := 1) (fe := 199) (se := 1) (by simp [a1KindRerouteTable]) hB17 hd he1
  · have he1 := hEmb.1.elim (fun h => by omega) (fun h => h.elim (fun h => by omega) (fun h => h.2))
    have hd : deepCount D = 2 := by omega
    exact hPickRow (f101 := 74) (s101 := 0) (f5 := 196) (s5 := 3) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB18 hd he1

/-- Final `k4A1SliceClosed` theorem matching the exact
residual dispatch `k4A1SliceClosed` signature, eliminating both `hNoCm4B16`
and `hE1OrCm4Cutoffs` (depending only on `hParity` and `hB17D1OpenChain`). -/
theorem k4A1SliceClosed_edge_final
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hB17D1OpenChain : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D →
      D.m = 30 → D.B = 17 → deepCount D = 1 →
      quadCapCount D = 0 → attachedLeafCount D = 1 → doublePocketCount D = 0 →
      ((singleEarCount D = 1 ∧ ∀ v ∈ DeepSites D, siteDegree D v = 8) ∨
       singleEarCount D = 2) → False)
    (hCm4B16Long : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → attachedLeafCount D = 1 →
      ∀ lf : PhysicalLeaf3Step D, fanDegree D lf.x = 3 →
        (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0 → False) :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat}
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (_hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
      (_hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (_hsi : si < bun.slices.size)
      (box : DomainBox)
      (_hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
      (_hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
      (_hMem : extractDomainPoint D ∈ box)
      (_ha1 : (bun.slices.getD si default).a = 1),
      False := by
  intro D hT pi bi si rawBun rawPot bun pots hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem ha1Sl
  have hm30 := a1_m_eq_30_of_box D hbi hdB hB hsi hBox hMem ha1Sl
  have hPrRaw := a1FullProfile_of_loc hbi hdB hB hsi
  obtain ⟨_, hk13, hE2Zero, hMC2Zero, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    a1FullProfile_common_pub ha1Sl hPrRaw
  obtain ⟨hBM, _, _, _, he2M, ha1D, _, hc2D, _, _⟩ :=
    a1_match_counts_of_box D hk13 ha1Sl hMC2Zero hBox hMem
  have hK9 : 9 ≤ shellCount D := a1_shellCount_ge_nine_of_m30 D hT hm30 (by omega)
  have he2D : quadCapCount D = 0 := he2M.trans hE2Zero
  have hBD_cases : D.B = 16 ∨ D.B = 17 ∨ D.B = 18 := by
    rcases hk13 with hk | hk
    · simp only [hk, show ¬(101 = 103) by decide, ↓reduceIte] at hBM
      have hPrC := a1FullProfile_common_pub ha1Sl hPrRaw; omega
    · simp only [hk, ↓reduceIte] at hBM
      have hs := a1_kind103_B_eq_16_or_17 hbi hdB hB hsi ha1Sl hk; omega
  have hB1718_e1 : (D.B = 17 → singleEarCount D ≤ 2) ∧ (D.B = 18 → singleEarCount D = 0) := by
    refine ⟨fun h17 => ?_, fun h18 => ?_⟩
    · rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, _, hBs⟩ | ⟨h18, _, _⟩
      · rcases hBs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he1⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · omega
    · by_contra hne
      have h0 := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 (by omega); omega
  rcases hBD_cases with hB16 | hB1718
  · have hk101 : bun.kind = 101 := by
      rcases hk13 with hk | hk; exact hk
      exfalso; simp only [hk, ↓reduceIte] at hBM
      have hPrC := a1FullProfile_common_pub ha1Sl hPrRaw; omega
    have hB16Sl : (bun.slices.getD si default).B = 16 := by
      simp only [hk101, show ¬(101 = 103) by decide, ↓reduceIte] at hBM; exact hBM.trans hB16
    have hS0E0 := (a1_profile_gReq_bounds_a1e ha1Sl hk101 hPrRaw).2.2.2.2 hB16Sl
    have hgT3 : maxTipFanDegree D ≤ 3 :=
      (unconditional_maxFanDegree_le_gReqByB D hT hm30).2.2.trans (by simp [hB16, gReqByB])
    exact k4A1_close_matched_slice_edge hParity D hT hm30 hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem ha1Sl
      (fun x hx => ⟨fun _ => hNoCm4B16_of_long_deg5 D hT hm30 hB16 ha1D (hCm4B16Long D hT hm30 hB16 ha1D) x hx, fun h => by rw [hk101] at h; cases h⟩)
      (fun h => by rw [hS0E0.1] at h; cases h)
      (fun _ hd1 => absurd hd1 hS0E0.2.2)
      (fun h => by rw [hk101] at h; cases h)
      (fun _ _ => hgT3)
  · have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
    have hdPos : 1 ≤ deepCount D := hdPos_of_cover D hT
    by_cases hd1 : deepCount D = 1
    · obtain ⟨x0, hx0Eq⟩ := Finset.card_eq_one.mp (show (attachedLeafSites D).card = 1 from ha1D)
      have hx0 : x0 ∈ attachedLeafSites D := by rw [hx0Eq]; simp
      have hUniq : ∀ x ∈ attachedLeafSites D, x = x0 := fun x hx => by
        rw [hx0Eq] at hx; exact Finset.mem_singleton.mp hx
      obtain ⟨v0, hv0Eq⟩ := Finset.card_eq_one.mp
        (show (DeepSites D).card = 1 by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card]; exact hd1)
      have hv0 : v0 ∈ DeepSites D := by rw [hv0Eq]; simp
      have hvUniq : ∀ v ∈ DeepSites D, v = v0 := fun v hv => by
        rw [hv0Eq] at hv; exact Finset.mem_singleton.mp hv
      have hD1Go : ∀ (fd si' knd Bsl esl : Nat),
          checkA1KindSlot fd si' knd Bsl (29 - D.B - 1) 1 esl = true →
          (if knd = 103 then Bsl + 1 = D.B else Bsl = D.B) →
          (if knd = 103 then esl ≤ singleEarCount D ∧ singleEarCount D ≤ esl + 1 else singleEarCount D = esl) →
          a1FHiOf fd si' = 0 →
          (knd = 101 → ∀ v ∈ DeepSites D, siteDegree D v = a1DegMinOf fd si') →
          knd ∈ ([101, 103] : List Nat) →
          (knd = 103 → Bsl = 16 → esl = 0 → fd = 197 ∧ si' = 3) →
          (∀ x ∈ attachedLeafSites D,
            (knd = 101 → fanDegree D x = 2) ∧
            (knd = 103 → fanDegree D x ≠ 2 ∧
              (fanDegree D x = 3 → singleEarCount D = esl) ∧
              (fanDegree D x = 1 → singleEarCount D = esl + 1))) → False := by
        intro fd si' knd Bsl esl hSlot hBsl hEsl hfHi hDegOk hkL hNot196_6 hDK
        unfold checkA1KindSlot at hSlot; unfold a1FHiOf at hfHi; unfold a1DegMinOf at hDegOk
        cases hD : decodeFdBundlePair fd with
        | none => rw [hD] at hSlot; cases hSlot
        | some v =>
          rcases v with ⟨pi', bi', rB', rP', bn', pt'⟩
          rw [hD] at hSlot hfHi hDegOk
          dsimp only at hfHi hDegOk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSlot
          obtain ⟨hbi', hpi', hLoc', hdB', hdP', hBn', hPt'⟩ := decodeFdBundlePair_unpack_a1e hD
          obtain ⟨⟨hsiLt', _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKnd, hNt⟩, hBs⟩, hKs⟩, hds⟩, hEs⟩, hE2⟩, hAs⟩, hMc⟩, hS0⟩, hfL⟩, hEx⟩, hAl⟩, hGT⟩⟩ := hSlot
          have hKeq : 29 - D.B - 1 + 1 = 30 - D.B - 1 := by rcases hB1718 with h | h <;> omega
          let bx := a1MatchBoxFor knd D.B (30 - D.B - 1) 1 esl 0
          have hBox' : checkRawSliceMatchesBox bn' (bn'.slices.getD si' default) bx none = true := by
            unfold checkRawSliceMatchesBox bx a1MatchBoxFor a1DefaultMatchBox mkK4RouteBoxG
            rw [hKnd, hNt, hBs, hKs, hds, hEs, hE2, hAs, hMc, hS0, hfL, hfHi, hEx, hAl, hGT]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkL
            rcases hkL with rfl | rfl <;>
              simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
                show (103 == 103) = true by decide, show ((0 : Nat) == 1) = false by decide,
                show ((1 : Nat) == 1) = true by decide, Bool.false_eq_true, Bool.not_true,
                ↓reduceIte, Option.getD_none, add_zero, Bool.and_eq_true, beq_iff_eq,
                decide_eq_true_eq, le_refl, true_and, and_true, Nat.cast_zero, Nat.cast_one] at hBsl ⊢ <;>
              simp only [hBsl, hKeq, true_and, and_true] <;>
              repeat' first | constructor | rfl | omega | exact congrArg (fun n : Nat => IntInterval.point (n : Int)) hBsl.symm
          have hC2' : checkRawSliceC2PriceBoxGuard (bn'.slices.getD si' default) bx = true := by
            unfold checkRawSliceC2PriceBoxGuard; rw [hMc]; rfl
          have hMem' : extractDomainPoint D ∈ bx :=
            mem_a1MatchBoxFor
              (mem_a1DefaultMatchBox D hT hm30 rfl hd1 rfl he2D ha1D hc2D
                (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])) hEsl
          have hs1_4 : (bn'.slices.getD si' default).s1gMax = 4 := by
            have hPr' := a1FullProfile_of_loc hbi' hdB' hBn' hsiLt'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkL
            rcases hkL with rfl | rfl
            · unfold checkA1SliceFullProfile at hPr'
              have hna : ((bn'.slices.getD si' default).a != 1) = false := by rw [hAs]; rfl
              simp only [hna, hKnd, hds, hS0, show (101 == 103) = false by decide,
                show ¬((0 : Nat) = 1) by decide,
                Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPr'
              exact hPr'.2.1.1.1.1.2
            · exact (a1_cm4_profile_g_bounds hAs hKnd hPr').2.1
          exact k4A1_close_matched_slice_edge hParity D hT hm30 hbi' hpi' hdB' hdP' hBn' hPt'
            hsiLt' bx hBox' hC2' hMem' hAs
            (fun x hx => ⟨fun hk => (hDK x hx).1 (hKnd ▸ hk), fun hk => by rw [hEs]; exact (hDK x hx).2 (hKnd ▸ hk)⟩)
            (fun h => by rw [hS0] at h; cases h)
            (fun hk _ => hDegOk (hKnd ▸ hk))
            (fun hk _ h16 he0 hd8 _ => by
              have ⟨hf, hs⟩ := hNot196_6 (hKnd ▸ hk) (hBs ▸ h16) (hEs ▸ he0)
              subst hf; subst hs
              have h9 := fd197_3_degDMax_eq_9
              rw [hD] at h9; have := beq_iff_eq.mp h9; omega)
            (fun _ hs3 => by rw [hs1_4] at hs3; cases hs3)
      have hD1Slot : ∀ {fd si' knd B K d e1 dMin : Nat},
          (fd, si', knd, B, K, d, e1, dMin) ∈ a1D1SlotList →
          checkA1KindSlot fd si' knd B K d e1 = true ∧ a1FHiOf fd si' = 0 ∧ a1DegMinOf fd si' = dMin := by
        intro fd si' knd B K d e1 dMin hm
        have h := List.all_eq_true.mp a1_d1_slots_ok _ hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
      cases attachedLeaf_classify D hT x0 hx0 with
      | leaf4 _ _ h2 =>
        rcases hB1718 with h17 | h18
        · have hE1 := hB1718_e1.1 h17
          rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
          · have hdLo := a1_d1_b17_deg_ge_six_of_c2_zero D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inl (by omega)) v0 hv0
            have hdHi := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 h17 he1 v0 hv0
            rcases (show siteDegree D v0 = 6 ∨ siteDegree D v0 = 7 ∨ siteDegree D v0 = 8 ∨ siteDegree D v0 = 9 by omega) with hd | hd | hd | hd
            · have hs := hD1Slot (fd := 148) (si' := 5) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 148 5 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
            · have hs := hD1Slot (fd := 148) (si' := 1) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 7) (by simp [a1D1SlotList])
              exact hD1Go 148 1 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
            · have hs := hD1Slot (fd := 148) (si' := 2) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 8) (by simp [a1D1SlotList])
              exact hD1Go 148 2 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
            · have hs := hD1Slot (fd := 148) (si' := 3) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 9) (by simp [a1D1SlotList])
              exact hD1Go 148 3 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
          · have hdLo := a1_d1_b17_deg_ge_six_of_c2_zero D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inl (by omega)) v0 hv0
            have hdHi := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 h17 he1 v0 hv0
            rcases (show siteDegree D v0 = 6 ∨ siteDegree D v0 = 7 ∨ siteDegree D v0 = 8 by omega) with hd | hd | hd
            · have hs := hD1Slot (fd := 148) (si' := 10) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 148 10 101 17 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
            · have hs := hD1Slot (fd := 148) (si' := 11) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 1) (dMin := 7) (by simp [a1D1SlotList])
              exact hD1Go 148 11 101 17 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
            · exact hB17D1OpenChain D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inl ⟨he1, fun v hv => by rw [hvUniq v hv, hd]⟩)
          · exact hB17D1OpenChain D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inr he1)
        · have he1 := hB1718_e1.2 h18
          have hdV := a1_d1_kind103_fd196_5_deg_bounds D hT hm30 h18 hd1 he2D (by omega) v0 hv0
          rcases (show siteDegree D v0 = 5 ∨ siteDegree D v0 = 6 ∨ siteDegree D v0 = 7 ∨ siteDegree D v0 = 8 by omega) with hd | hd | hd | hd
          · have hs := hD1Slot (fd := 148) (si' := 14) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 5) (by simp [a1D1SlotList])
            exact hD1Go 148 14 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
              (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
              (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
          · have hs := hD1Slot (fd := 148) (si' := 15) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
            exact hD1Go 148 15 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
              (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
              (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
          · have hs := hD1Slot (fd := 148) (si' := 16) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 7) (by simp [a1D1SlotList])
            exact hD1Go 148 16 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
              (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
              (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
          · have hs := hD1Slot (fd := 148) (si' := 17) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 8) (by simp [a1D1SlotList])
            exact hD1Go 148 17 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
              (fun _ v hv => by rw [hvUniq v hv, hd, hs.2.2]) (by decide) (fun h => by cases h)
              (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => by cases h⟩)
      | cm4Deg5 _ _ h3 _ =>
        rcases hB1718 with h17 | h18
        · have hE1 := hB1718_e1.1 h17
          rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
          · have hs := hD1Slot (fd := 197) (si' := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
            exact hD1Go 197 3 103 16 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
              (fun h => by cases h) (by decide) (fun _ _ _ => ⟨rfl, rfl⟩)
              (fun x hx => ⟨(fun h => by cases h), fun _ => ⟨by rw [hUniq x hx, h3]; decide, fun _ => he1, fun h => by rw [hUniq x hx, h3] at h; cases h⟩⟩)
          · have hs := hD1Slot (fd := 199) (si' := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
            exact hD1Go 199 3 103 16 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
              (fun h => by cases h) (by decide) (fun _ _ h => by cases h)
              (fun x hx => ⟨(fun h => by cases h), fun _ => ⟨by rw [hUniq x hx, h3]; decide, fun _ => he1, fun h => by rw [hUniq x hx, h3] at h; cases h⟩⟩)
          · exact hB17D1OpenChain D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inr he1)
        · have he1 := hB1718_e1.2 h18
          have hs := hD1Slot (fd := 196) (si' := 5) (knd := 103) (B := 17) (K := 10) (d := 1) (e1 := 0) (dMin := 5) (by simp [a1D1SlotList])
          exact hD1Go 196 5 103 17 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
            (fun h => by cases h) (by decide) (fun _ h _ => by omega)
            (fun x hx => ⟨(fun h => by cases h), fun _ => ⟨by rw [hUniq x hx, h3]; decide, fun _ => he1, fun h => by rw [hUniq x hx, h3] at h; cases h⟩⟩)
      | cm4LeftEar _ _ _ h1 _ _ =>
        have he1Pos := attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx0 h1
        rcases hB1718 with h17 | h18
        · have hE1 := hB1718_e1.1 h17
          rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1
          · have hs := hD1Slot (fd := 197) (si' := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
            exact hD1Go 197 3 103 16 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
              (fun h => by cases h) (by decide) (fun _ _ _ => ⟨rfl, rfl⟩)
              (fun x hx => ⟨(fun h => by cases h), fun _ => ⟨by rw [hUniq x hx, h1]; decide, (fun h => by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
          · have hs := hD1Slot (fd := 199) (si' := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
            exact hD1Go 199 3 103 16 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
              (fun h => by cases h) (by decide) (fun _ _ h => by cases h)
              (fun x hx => ⟨(fun h => by cases h), fun _ => ⟨by rw [hUniq x hx, h1]; decide, (fun h => by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
        · have := hB1718_e1.2 h18; omega
      | cm4RightEar _ _ _ h1 _ _ =>
        have he1Pos := attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx0 h1
        rcases hB1718 with h17 | h18
        · have hE1 := hB1718_e1.1 h17
          rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1
          · have hs := hD1Slot (fd := 197) (si' := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
            exact hD1Go 197 3 103 16 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
              (fun h => by cases h) (by decide) (fun _ _ _ => ⟨rfl, rfl⟩)
              (fun x hx => ⟨(fun h => by cases h), fun _ => ⟨by rw [hUniq x hx, h1]; decide, (fun h => by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
          · have hs := hD1Slot (fd := 199) (si' := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
            exact hD1Go 199 3 103 16 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
              (fun h => by cases h) (by decide) (fun _ _ h => by cases h)
              (fun x hx => ⟨(fun h => by cases h), fun _ => ⟨by rw [hUniq x hx, h1]; decide, (fun h => by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
        · have := hB1718_e1.2 h18; omega
    · have hd2 : 2 ≤ deepCount D := by omega
      obtain ⟨_, si', pi', bi', rB', rP', bn', pt', box', hbi', hpi', _, hdB', hdP', hBn', hPt',
        hSiLt', ha1', hs0', hBox', hC2', hMem', hDK'⟩ :=
        a1_dge2_kind_matched_slice D hT hm30 hB1718 hK9 hd2 hB1718_e1 he2D ha1D hc2D
      -- Reroute ALL `kind = 101, s1gMax = 3, maxTipFanDegree D = 4` (incl. `e1 > 0`!) into `fd[214..220]`.
      by_cases hg4 : bn'.kind = 101 ∧ (bn'.slices.getD si' default).s1gMax = 3 ∧ maxTipFanDegree D = 4
      · have hc1Ge2 : 2 ≤ singlePocketCount D := by
          by_contra hlt
          rcases (show singlePocketCount D = 0 ∨ singlePocketCount D = 1 by omega) with h0 | h1
          · have hemp : singlePocketSites D = ∅ := Finset.card_eq_zero.mp h0
            have := hg4.2.2; simp [maxTipFanDegree, hemp] at this
          · have := a1_maxTipFanDegree_le_three_of_c1_eq_one_cover D hT hm30 ha1D hc2D h1; omega
        have hIsS0 := List.all_eq_true.mp a1_kind101_dge2_s0_partition_ok pi' (List.mem_finRange pi')
        have hBi := (allIdx_iff _ _).mp hIsS0 bi' hbi'
        simp only [Array.getElem?_eq_getElem hbi', Option.bind_some, hdB', hBn'] at hBi
        have hSl := (allIdx_iff _ _).mp hBi si' hSiLt'
        have hPr' := a1FullProfile_common_pub ha1' (a1FullProfile_of_loc hbi' hdB' hBn' hSiLt')
        have hMC' := a1_match_counts_of_box D hPr'.2.1 ha1' hPr'.2.2.2.1 hBox' hMem'
        have hd2S : 2 ≤ (bn'.slices.getD si' default).d := hMC'.2.2.1 ▸ hd2
        simp only [ha1', hg4.1, hs0', decide_eq_true hd2S, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hSl
        rcases hSl with hK8 | hLive
        · exfalso; have : shellCount D ≤ 8 := by rw [hMC'.2.1]; omega
          omega
        · unfold isLive101Dge2S0 at hLive
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hLive
          rcases hLive with ⟨fd0, hfd0M, hL0, hSi0⟩ | ⟨⟨fdHi, fdLo⟩, hPairM, hLL, hSi0⟩
          · have hK9Eq : shellCount D = 9 := by
              rw [hMC'.2.1]
              have hCk : ([24, 25, 26, 27, 46, 66, 104, 75] : List Nat).all (fun f =>
                  match decodeFdBundlePair f with
                  | some (_, _, _, _, b, _) => decide ((b.slices.getD 0 default).B = 16 ∨ (b.slices.getD 0 default).K + 1 = 9)
                  | none => false) = true := by native_decide
              have hf := List.all_eq_true.mp hCk fd0 hfd0M
              have hD0 : decodeFdBundlePair fd0 = some (pi', bi', rB', rP', bn', pt') := by
                unfold decodeFdBundlePair; rw [hL0]; dsimp only
                rw [Array.getElem?_eq_getElem hbi', Array.getElem?_eq_getElem hpi']
                dsimp only; rw [hdB', hdP']; dsimp only; rw [hBn', hPt']
              rw [hD0] at hf; simp only [decide_eq_true_eq] at hf
              rw [hSi0] at hMC'; rcases hf with h16 | h9
              · exfalso; simp only [hg4.1, show ¬(101 = 103) by decide, ↓reduceIte] at hMC'; omega
              · rw [hSi0]; exact h9
            have := a1_maxTipFanDegree_le_three_of_K_eq_nine D hT hm30 hK9Eq ha1D hc2D; omega
          · subst hSi0
            have hCk := List.all_eq_true.mp a1_sMin0_g4_reroute_pairs_ok (fdHi, fdLo) hPairM
            cases hDH : decodeFdBundlePair fdHi with
            | none => simp [hDH] at hCk
            | some vH =>
              rcases vH with ⟨pH, bH, rBH, rPH, bnH, ptH⟩
              cases hDL : decodeFdBundlePair fdLo with
              | none => simp [hDH, hDL] at hCk
              | some vL =>
                rcases vL with ⟨pL, bL, rBL, rPL, bnL, ptL⟩
                simp only [hDH, hDL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCk
                obtain ⟨⟨hSzH, _, _, _⟩, hRest⟩ := hCk
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKndH, _⟩, hNtH⟩, _⟩, hAH⟩, _⟩, hE2H⟩, _⟩, hMcH⟩, _⟩,
                  hBH⟩, hKH⟩, hdH⟩, hE1H⟩, hfLH⟩, hfHH⟩, hS1H⟩, hGTH⟩, _⟩, hS1gH⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hRest
                obtain ⟨hbiH, hpiH, _, hdBH, hdPH, hBnH, hPtH⟩ := decodeFdBundlePair_unpack_a1e hDH
                obtain ⟨_, _, hLocL, hdBL, _, hBnL, _⟩ := decodeFdBundlePair_unpack_a1e hDL
                have hPb : (pL, bL) = (pi', bi') := Option.some.inj (hLocL.symm.trans hLL)
                have hpE : pL = pi' := congrArg Prod.fst hPb
                have hbE : bL = bi' := congrArg Prod.snd hPb
                subst hpE; subst hbE
                have hrE : rBL = rB' := Option.some.inj (hdBL.symm.trans hdB')
                subst hrE
                have hbEq : bnL = bn' := Option.some.inj (hBnL.symm.trans hBn')
                subst hbEq
                set sH := bnH.slices.getD 0 default
                let boxH : DomainBox :=
                  mkK4RouteBoxG 30 sH.B (sH.K + 1) sH.d sH.e1 0 1 1 (sH.K + 1) 0 0 sH.fLo sH.fHi 0 4 4 4
                have h0Lt : 0 < bnH.slices.size := by omega
                have hBoxH : checkRawSliceMatchesBox bnH sH boxH none = true := by
                  unfold checkRawSliceMatchesBox boxH mkK4RouteBoxG
                  rw [hKndH, hNtH, hE2H, hAH, hMcH, hS1H, hGTH]
                  have hExact0 := (a1FullProfile_common_pub hAH (a1FullProfile_of_loc hbiH hdBH hBnH h0Lt)).2.2.2.2.2.1
                  have hAllow1 := (a1FullProfile_common_pub hAH (a1FullProfile_of_loc hbiH hdBH hBnH h0Lt)).2.2.2.2.1
                  rw [hExact0, hAllow1]
                  simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
                    show ((0 : Nat) == 1) = false by decide, show ((1 : Nat) == 1) = true by decide,
                    Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.getD_none, add_zero,
                    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_refl, true_and, and_true,
                    Nat.cast_zero, Nat.cast_one]
                  repeat' constructor
                have hC2H : checkRawSliceC2PriceBoxGuard sH boxH = true := by
                  unfold checkRawSliceC2PriceBoxGuard; rw [hMcH]; rfl
                have hMemH : extractDomainPoint D ∈ boxH := by
                  have hg' := unconditional_maxFanDegree_le_gReqByB D hT hm30
                  have hg4' : gReqByB D.B ≤ 4 := by rcases hB1718 with h | h <;> simp [gReqByB, h]
                  have hc1Le : singlePocketCount D ≤ shellCount D :=
                    Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                  simp only [hg4.1, show ¬(101 = 103) by decide, ↓reduceIte] at hMC'
                  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simp [boxH, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm30]
                  · simp [boxH, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint]; omega
                  · simp [boxH, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint]; omega
                  · simp [boxH, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint]; omega
                  · simp [boxH, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint]; omega
                  · simp [boxH, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2D]
                  · simp [boxH, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha1D]
                  · simp [boxH, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
                  · simp [boxH, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint, hc2D]
                  · simp [boxH, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; exact hg'.2.1.trans hg4'
                  · simp [boxH, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
                  · simp [boxH, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
                  · cases (extractDomainPoint D).regime <;> rfl
                exact k4A1_close_matched_slice_edge hParity D hT hm30 hbiH hpiH hdBH hdPH hBnH hPtH
                  h0Lt boxH hBoxH hC2H hMemH hAH
                  (fun x hx => ⟨fun _ => (hDK' x hx).1 hg4.1, fun h => by rw [hKndH] at h; cases h⟩)
                  (fun _ => hc1Ge2)
                  (fun _ hd1 => by
                    have : deepCount D = sH.d := by
                      simp only [hg4.1, show ¬(101 = 103) by decide, ↓reduceIte] at hMC'
                      exact hMC'.2.2.1.trans hdH.symm
                    change sH.d = 1 at hd1; omega)
                  (fun h => by rw [hKndH] at h; cases h)
                  (fun _ hs3 => by change sH.s1gMax = 3 at hs3; have : sH.s1gMax = 4 := hS1gH; omega)
      · exact k4A1_close_matched_slice_edge hParity D hT hm30 hbi' hpi' hdB' hdP' hBn' hPt'
          hSiLt' box' hBox' hC2' hMem' ha1' hDK'
          (fun h => by rw [hs0'] at h; cases h)
          (fun _ hd1 => by
            have := (a1_match_counts_of_box D (a1FullProfile_common_pub ha1' (a1FullProfile_of_loc hbi' hdB' hBn' hSiLt')).2.1
              ha1' (a1FullProfile_common_pub ha1' (a1FullProfile_of_loc hbi' hdB' hBn' hSiLt')).2.2.2.1 hBox' hMem').2.2.1
            omega)
          (fun _ hd1 => by
            have := (a1_match_counts_of_box D (a1FullProfile_common_pub ha1' (a1FullProfile_of_loc hbi' hdB' hBn' hSiLt')).2.1
              ha1' (a1FullProfile_common_pub ha1' (a1FullProfile_of_loc hbi' hdB' hBn' hSiLt')).2.2.2.1 hBox' hMem').2.2.1
            omega)
          (fun hk hs3 => by
            have hle4 : maxTipFanDegree D ≤ 4 :=
              (unconditional_maxFanDegree_le_gReqByB D hT hm30).2.2.trans (by rcases hB1718 with h | h <;> simp [gReqByB, h])
            have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hg4 ⟨hk, hs3, h4⟩
            omega)

/-- Final `a1ExcisedClose` theorem matching the exact
residual dispatch `a1ExcisedClose` signature, eliminating both `hLeafKind101`
and `hE1ExcisedG` (depending only on `hParity` and `hMatchesC2Patch`). -/
theorem a1ExcisedClose_edge_final
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hCm4B16Long : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → attachedLeafCount D = 1 →
      ∀ lf : PhysicalLeaf3Step D, fanDegree D lf.x = 3 →
        (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0 → False) :
    ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D →
      ∀ (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
        x ∈ attachedLeafSites D →
        survivingPureShell D E = excisedPureShell D x →
        survivingSinglePocketCount D E = singlePocketCount D + 1 →
        survivingDoublePocketCount D E = 0 →
        ∀ e ∈ embeddedLeafTargetTable,
          ∀ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
            (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
            k4BundleLoc e.fdIdx = some (pi, bi) →
            ((k4BunPayloads pi)[bi]'hbi).decode = some rawBun →
            ((k4PotPayloads pi)[bi]'hpi).decode = some rawPot →
            decodeK4RawBundle rawBun = some bun → decodeK4Pot rawPot = some pots →
            e.si < bun.slices.size →
            checkRawSliceMatchesBox bun (bun.slices.getD e.si default) e.box none = true →
            checkRawSliceC2PriceBoxGuard (bun.slices.getD e.si default) e.box = true →
            excisedDomainPoint D ∈ e.box → False := by
  intro D hT x E hx hPure hSng hDp e he pi bi rawBun rawPot bun pots hbi hpi hLoc hdB _ hB _ _ hBox _ hMem
  obtain ⟨hm30D, hd2D, hEmb⟩ := embeddedLeaf_of_excised_hyp D hT hx hPure hSng hDp he hbi hLoc hdB hB hBox hMem
  have hSurvSngEq : survivingSinglePocketSites D E = excisedPureShell D x := by
    have hsub : survivingSinglePocketSites D E ⊆ survivingPureShell D E := Finset.filter_subset _ _
    have hcard : (survivingPureShell D E).card ≤ (survivingSinglePocketSites D E).card := by
      change (survivingPureShell D E).card ≤ survivingSinglePocketCount D E
      have hNoP3 := noP3_a1_of_m30 D hT hm30D E
      have hEmp : survivingDoublePocketEdges D E = ∅ := Finset.card_eq_zero.mp hDp
      have hPart := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_partition_of_maxDeg_le_one E hNoP3
      have hD0 : survivingDoublePocketSites D E = ∅ := by unfold survivingDoublePocketSites; rw [hEmp]; simp
      rw [survivingSinglePocketCount, hPart.1, hD0, Finset.union_empty]
    rw [← hPure]; exact Finset.eq_of_subset_of_card_le hsub hcard
  have hFan2 : ∀ z ∈ attachedLeafSites D, fanDegree D z = 2 := fun z hz => by
    have hzx : z = x := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hEmb.2.2.1
      exact (Finset.mem_singleton.mp (hw ▸ hz)).trans (Finset.mem_singleton.mp (hw ▸ hx)).symm
    subst hzx
    exact hLeafKind101_of_parity_c2 hParity hCm4B16Long D hT hm30D hd2D hEmb z hz E hPure hSurvSngEq hDp
  -- Reuse exact `17`-entry `embeddedLeafLive10Table ++ embeddedLeafG4Table` router.
  have hK10 := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.embeddedLeaf_shellCount_ge_ten D hT hm30D hEmb
  have hsum := (residual_graph_conservation D hT).1
  have he2 : quadCapCount D = 0 := hEmb.2.1
  have ha1 : attachedLeafCount D = 1 := hEmb.2.2.1
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30D
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have heTipLe : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ gReqByB D.B :=
    Finset.sup_le fun s hs =>
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1).trans hg.1
  have hc1p_le : singlePocketCount D + 1 ≤ shellCount D := by
    rw [← hSng]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans
      ((DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E).trans (Finset.filter_subset _ _)))
  have hWit4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x = 4 →
      ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4 := fun h4 => by
    have hNe : (excisedPureShell D x).Nonempty := by
      rw [← hSurvSngEq]; exact Finset.card_pos.mp (by change 0 < survivingSinglePocketCount D E; omega)
    obtain ⟨s, hs, hEq⟩ := Finset.exists_mem_eq_sup _ hNe (fanDegree D)
    exact ⟨s, hSurvSngEq.symm ▸ hs, hEq.symm.trans h4⟩
  have hMemMk : ∀ {B K d e1 c1Lo fHi gCHi gTLo gTHi : Nat},
      D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      c1Lo ≤ singlePocketCount D + 1 → dddFaceCount D ≤ fHi →
      maxCoreFanDegree D ≤ gCHi →
      gTLo ≤ DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x →
      DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ gTHi →
      excisedDomainPointWithTip D x ∈
        mkK4RouteBoxG 30 B K d e1 0 1 c1Lo K 0 0 0 fHi 0 gCHi gTLo gTHi := by
    intro B K d e1 c1Lo fHi gCHi gTLo gTHi hB hK hd he1 hc1Lo hfHi hgcH hgtL hgtH
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hm30D]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hB]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hK]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hd]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, he1]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, he2]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, ha1]
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint]
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint]; omega
    · cases (excisedDomainPointWithTip D x).regime <;> rfl
  have hCloseE : ∀ (e' : FdSliceRouteEntry),
      e' ∈ (embeddedLeafLive10Table ++ embeddedLeafG4Table) →
      (D.B = 16 ∨ D.B = 17 ∨ D.B = 18) →
      excisedDomainPointWithTip D x ∈ e'.box →
      (e' ∈ embeddedLeafG4Table → ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4) → False := by
    intro e' he' hB1618 hMem' hG4W
    have hMeta := List.all_eq_true.mp excised17_meta_ok e' he'
    change (match decodeFdBundlePair e'.fdIdx with
      | some (_, _, _, _, bn, pt) =>
        let sl := bn.slices.getD e'.si default
        decide (e'.si < bn.slices.size ∧ e'.si < pt.size ∧ 2 ≤ sl.d ∧ 13 ≤ sl.B - 1 - sl.e1 ∧
          sl.sMin ≤ 1 ∧ gReqByB sl.B ≤ sl.gMax ∧ gReqByB sl.B ≤ sl.gLpMax ∧
          e'.box.gCore.hi ≤ (sl.gMax : Int) ∧
          e'.box.gTip.hi ≤ (min sl.gMax sl.s1gMax : Int)) &&
        bn.nTarget == 30 && bn.kind == 101 && sl.a == 1 && sl.e2 == 0 && sl.maxC2 == 0 &&
        checkRawSliceMatchesBox bn sl e'.box none &&
        checkRawSliceC2PriceBoxGuard sl e'.box
      | none => false) = true at hMeta
    cases hDec : decodeFdBundlePair e'.fdIdx with
    | none => rw [hDec] at hMeta; cases hMeta
    | some v =>
      rcases v with ⟨pi', bi', rB', rP', bn', pt'⟩
      rw [hDec] at hMeta
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMeta
      obtain ⟨hbi', hpi', _, hdB', hdP', hBn', hPt'⟩ := decodeFdBundlePair_unpack_a1e hDec
      rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨hNums, _⟩, hk101⟩, ha1Sl⟩, _⟩, _⟩, hBox'⟩, hC2'⟩
      exact k4_excised_any_slice_closed hParity hCm4B16Long D hT hm30D hd2D hEmb hx E hPure
        hSurvSngEq hDp hbi' hpi' hdB' hdP' hBn' hPt' hNums.1 e'.box hBox' hC2' hMem' ha1Sl hB1618
        (fun z hz => ⟨fun _ => hFan2 z hz, fun h => by rw [hk101] at h; cases h⟩)
        (fun s hs => by
          have htipLe : fanDegree D s ≤ DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x :=
            Finset.le_sup (f := fanDegree D) (hSurvSngEq ▸ hs)
          have hle := ((DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff e'.box _).mp hMem').2.2.2.2.2.2.2.2.2.2.1
          unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hle
          have hhi := of_decide_eq_true ((Bool.and_eq_true _ _).mp hle).2
          change (DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x : Int) ≤ e'.box.gTip.hi at hhi
          have htipB := hNums.2.2.2.2.2.2.2.2
          have hminLe : (min (bn'.slices.getD e'.si default).gMax (bn'.slices.getD e'.si default).s1gMax : Int) ≤
              (bn'.slices.getD e'.si default).s1gMax := by exact_mod_cast Nat.min_le_right _ _
          omega)
        (fun hp => by
          rcases List.mem_append.mp he' with hL | hG4
          · exfalso
            have hCk : embeddedLeafLive10Table.all (fun e'' =>
                match decodeFdBundlePair e''.fdIdx with
                | some (_, _, _, _, bn, _) => (bn.slices.getD e''.si default).gThrPrice == 0
                | none => false) = true := by native_decide
            have hf := List.all_eq_true.mp hCk e' hL; rw [hDec] at hf
            have := beq_iff_eq.mp hf; omega
          · obtain ⟨s, hs, h4⟩ := hG4W hG4
            have hCk : embeddedLeafG4Table.all (fun e'' =>
                match decodeFdBundlePair e''.fdIdx with
                | some (_, _, _, _, bn, _) => (bn.slices.getD e''.si default).gThrPrice == 4
                | none => false) = true := by native_decide
            have hf := List.all_eq_true.mp hCk e' hG4; rw [hDec] at hf
            have := beq_iff_eq.mp hf; exact ⟨s, hs, by omega⟩)
  have hPair : ∀ {B K d e1 fHi fdL fdG : Nat},
      D.B = B → (B = 17 ∨ B = 18) → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      dddFaceCount D ≤ fHi → maxCoreFanDegree D ≤ 4 →
      DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 4 →
      (⟨fdL, 0, mkK4RouteBoxG 30 B K d e1 0 1 0 K 0 0 0 fHi 0 4 0 3⟩ : FdSliceRouteEntry) ∈ embeddedLeafLive10Table →
      (⟨fdG, 0, mkK4RouteBoxG 30 B K d e1 0 1 1 K 0 0 0 fHi 0 4 4 4⟩ : FdSliceRouteEntry) ∈ embeddedLeafG4Table →
      False := by
    intro B K d e1 fHi fdL fdG hB hB1718 hK hd he1 hfHi hgC hgT hL hG
    by_cases h4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x = 4
    · exact hCloseE _ (List.mem_append_right _ hG) (Or.inr (hB ▸ hB1718))
        (hMemMk hB hK hd he1 (by omega) hfHi hgC (by omega) hgT) (fun _ => hWit4 h4)
    · have hNotG : (⟨fdL, 0, mkK4RouteBoxG 30 B K d e1 0 1 0 K 0 0 0 fHi 0 4 0 3⟩ : FdSliceRouteEntry) ∉ embeddedLeafG4Table := by
        have hCk : embeddedLeafLive10Table.all (fun a => !embeddedLeafG4Table.contains a) = true := by decide
        have := List.all_eq_true.mp hCk _ hL
        simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at this; exact this
      exact hCloseE _ (List.mem_append_left _ hL) (Or.inr (hB ▸ hB1718))
        (hMemMk hB hK hd he1 (Nat.zero_le _) hfHi hgC (Nat.zero_le _) (by omega)) (fun h => absurd h hNotG)
  rcases hEmb.1 with ⟨hB16, he1⟩ | ⟨hB17, he1Le2⟩ | ⟨hB18, he1⟩
  · have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 3 := by simpa [hB16, gReqByB] using heTipLe
    have hNoG : ∀ e' ∈ embeddedLeafLive10Table, e' ∉ embeddedLeafG4Table := fun e' hL => by
      have hCk : embeddedLeafLive10Table.all (fun a => !embeddedLeafG4Table.contains a) = true := by decide
      have := List.all_eq_true.mp hCk e' hL
      simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at this; exact this
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
    · exact hCloseE ⟨24, 0, mkK4RouteBoxG 30 16 12 2 0 0 1 0 12 0 0 0 0 0 3 0 3⟩
        (List.mem_append_left _ (by simp [embeddedLeafLive10Table])) (Or.inl hB16)
        (hMemMk hB16 (by omega) hd he1 (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC3 (Nat.zero_le _) hgT3)
        (fun h => absurd h (hNoG _ (by simp [embeddedLeafLive10Table])))
    · exact hCloseE ⟨25, 0, mkK4RouteBoxG 30 16 11 3 0 0 1 0 11 0 0 0 1 0 3 0 3⟩
        (List.mem_append_left _ (by simp [embeddedLeafLive10Table])) (Or.inl hB16)
        (hMemMk hB16 (by omega) hd he1 (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC3 (Nat.zero_le _) hgT3)
        (fun h => absurd h (hNoG _ (by simp [embeddedLeafLive10Table])))
    · exact hCloseE ⟨26, 0, mkK4RouteBoxG 30 16 10 4 0 0 1 0 10 0 0 0 2 0 3 0 3⟩
        (List.mem_append_left _ (by simp [embeddedLeafLive10Table])) (Or.inl hB16)
        (hMemMk hB16 (by omega) hd he1 (Nat.zero_le _) (by simpa [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar, hd] using hfMax) hgC3 (Nat.zero_le _) hgT3)
        (fun h => absurd h (hNoG _ (by simp [embeddedLeafLive10Table])))
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 4 := by simpa [hB17, gReqByB] using heTipLe
    rcases (show deepCount D = 2 ∨ deepCount D = 3 by omega) with hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
    · exact hPair (K := 11) (fdL := 44) (fdG := 214) hB17 (Or.inl rfl) (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 11) (fdL := 64) (fdG := 215) hB17 (Or.inl rfl) (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 11) (fdL := 102) (fdG := 216) hB17 (Or.inl rfl) (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 10) (fdL := 45) (fdG := 217) hB17 (Or.inl rfl) (by omega) hd he1 (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 10) (fdL := 65) (fdG := 218) hB17 (Or.inl rfl) (by omega) hd he1 (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 10) (fdL := 103) (fdG := 219) hB17 (Or.inl rfl) (by omega) hd he1 (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
    have hgT4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 4 := by simpa [hB18, gReqByB] using heTipLe
    have hd : deepCount D = 2 := by omega
    exact hPair (K := 10) (fdL := 74) (fdG := 220) hB18 (Or.inr rfl) (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
      (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapEdgeBounds
