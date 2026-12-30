module

public import DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapEdgeBounds
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4
meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
meta import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapEdgeBounds

@[expose] public section

/-!
Complete closure of `hCm4B16Long` and `hNoCm4B16` via the certified `B16Cm4`
(`w16_fam05_b16_cm4_bundle`, `kind = 103, B = 15, B_full = 16, a = 1, e1 = 0, e2 = 0,
d ∈ {2, 3, 4, 5}, fHi = d - 2`) flow-duality shard together with an unconditional
`decide +kernel` exclusion of the single extra `d = 5, f_DDD = 4` corner:

1. **Section 1 — Finite Native Guards on `FlowDuality.B16Cm4`**:
   - Proves `checkShardNativeGuardsPayloads`, `checkK4ShardPayloadsFanSpanGuard`,
     `checkK4ShardPayloadsWitnessGuards`, `checkK4ShardPayloadsNo00Guard`,
     `FlowDuality.Dispatch.checkA1ShardParamGuard`, `checkA1ShardDdZeroGuarded`,
     `checkBuildTauIntCovers` (for all `4` slices), `b16Cm4_flowShardVerified`, and
     exact header decoding for `si ∈ {0, 1, 2, 3}`.

2. **Section 2 — Unconditional Exclusion of `B = 16, d = 5, f_DDD = 4, a = 1, cm4Deg5`**:
   - `b16_cm4Deg5_d5_f4_excluded` (**zero** extra hypotheses, not even `hParityB16Cm4`
     or `hMatchesC2Patch`!): combines `exists_interior_deg4_ddd_of_d5_f4` +
     `deg4_star_deficit_lower` (`37 * A0 - (4 * A0 - 4) = 33 * A0 + 4` cap on `univ \ lf.faces`)
     with:
     - `dCap ≤ 88/100`: already ruled out by `FlowDuality.OneCapEdgeBounds.hNoCm4B16_of_long_deg5`;
     - `88/100 < dCap ≤ 1`: single-row tangent check at `τ = 1` (margin `+0.260`);
     - `1 < dCap < 1184/1000`: 17-step monotone `FixedIv.cos` staircase proving
       `β(r) ≤ 136/1000 + (351/1000) * (r - 375/100)`, plus a `16 × 12` `FixedIv` box cover
       on `[1, 1184/1000] × [Q0 - 1, 42/10]` coupling `s = (r0 + r3) / 2` across
       `2 * h(d_ab/2) + 11 * h(d_11) + ell(r0, r3, τ) > 33 * A0 + 4` (margin `+0.032`);
     - `1184/1000 ≤ dCap`: `2 * (Q0 - 1)^2 * (1 - cos(1184/1000)) > 16`, contradicting
       `scaled_two_step_sqDist_lt`.

3. **Section 3 — `B = 16, a = 1, e1 = 0, e2 = 0, cm4Deg5` Fan Bounds & `B16Cm4` Closure**:
   - `a1_excised_fan_bounds_b16`: proves non-leaf fan length `≤ max 3 (fanDegree D s) ≤ 3 ≤ 4`
     and `.leaf4Cm4` fan length `≤ 1` (`gL + gR = 0 = gLpMax`) via `short_sep` row
     `(12, 38, 1169837685, 1, 2)` (`kF = 6`, `n = 12`, `fRem = 36 ≤ 38`).
   - `b16_cm4Deg5_refuted_of_c2_zero` and `hNoCm4B16_of_c2_zero`: depend **only** on
     `hParityB16Cm4` (zero `hMatchesC2Patch` needed!).
   - *Honest contract note on `c2 = 1`*: `b16_doublePocketCount_le_one_of_cover` yields
     `doublePocketCount D ≤ 1` at `B = 16`. When `doublePocketCount D = 1` (possible only for
     `d ∈ {2, 3, 4}` with the leaf embedded in the unique double pocket), `B16Cm4` carries
     `maxC2 = 0` and `FlowAndDPRealization.MatchesK4Family.c2_zero` still demands un-excised
     `doublePocketCount D = 0`, so the standalone `b16_cm4Deg5_refuted` / `hCm4B16Long_closed` /
     `hNoCm4B16_closed` invoke `hMatchesC2Patch` (Patch #6) solely for that `c2 = 1 → 0`
     field bridge.

4. **Section 4 — End-to-End Exports Plugging Straight into `FlowDuality.OneCapEdgeBounds`**:
   - `b16_cm4Deg5_refuted`, `hCm4B16Long_closed`, `hNoCm4B16_closed`,
     `k4A1SliceClosed_all_closed`, and `a1ExcisedClose_all_closed`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapShortCut

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Basic.VectorAngle (angle)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation (positiveTriangle directedEdges)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Certificates.FlowDuality
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget Q0_gt_four upperRadius_pos upperRadius_lt_one rho_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount face_count_euler adjacent_of_face interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation a0Iv a0Iv_contains)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea
   scaledSectorArea_eq_half_cross lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order
   lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (betaOfS chordSq chordSq_eq_cos)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos face_deficit_nonneg)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real S_ne_zero_real)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv threeEdgeH hasDerivAt_threeEdgeH)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep chainPolarSpan alphaMax_Q0_eq betaOfS_scaledNormRadius
   scaledFootprintHalfAngle_mem sqDist_div_U_sq_eq_chordSq
   scaled_two_step_sqDist_lt scaled_voronoiAdjacent_sqDist_lt)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites singlePocketSites
   singlePocketCount doublePocketEdges doublePocketCount DeepSites_subset_interior
   boundaryShift boundaryShift_zero boundaryShift_one boundaryShift_add
   boundaryShift_eq_iff disjoint_boundary_shell disjoint_shell_deep
   isRawOOOEars singleEarIndices)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (PhysicalLeaf3Step attachedLeaf_classify directedBoundaryOf outsideFaces_scaled_area_eq)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainBox extractDomainPoint gReqByB maxCoreFanDegree maxTipFanDegree
   dddFaceCount dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family PadParams dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4CorridorStep isLeafBlock isQuadBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex K4ExcisionBlock checkK4Slice_full_guards)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketSites
   survivingSinglePocketCount survivingDoublePocketCount blockLeafParent
   blockBackingFace blockBackingApex blockBackingFace_spec
   excised_outer_fan_structure extractExcisedPatchData extractExcisedCoreStep
   excisedInteriorSites excisedInteriorSites_inter_shell
   K4No00Guard K4ExcisedWellFormed ExcisedCoreBlockCover Leaf4Cm4WellFormed)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2VerifiedCache K2CacheVerified SliceEnv K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   sliceAutoParams buildDonorMaps checkRawSliceMatchesBox checkK4OnlineShardPayloads
   checkK4OnlineSliceEnv_checkK4Slice checkK4OnlineSliceEnv_complete
   materializeK4SliceCert onlineAutomatonSchema)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised k4Online_slice_excluded_of_excised
   checkK4OnlineShardPayloads_bundle_ok excisedComplexWithPad)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (K4ExcisedClosureData checkRawSliceC2PriceBoxGuard checkRawSliceWitnessGuards_of_bundlePayload
   checkK4ShardPayloadsWitnessGuards K4LeafKindMatchesCert K4LeafExcisionStable
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   corridorDecompWithPad witnessPadParamsOf onlineWitnessDualPriceData
   excisedComplexWithPad_zeroFootprintBalance_of_cm4
   k4Witness_balance_and_compat_of_keyLabelingDM sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   checkK4ShardPayloadsFanSpanGuard checkRawSliceFanSpanGuard_of_bundlePayload
   canonicalizeCorridorDecomp_sameCert_counts_gThr exists_interior_deg4_ddd_of_d5_f4
   deg4_star_deficit_lower)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (checkK4ShardPayloadsNo00Guard checkK4ShardPayloadsAllGuards
   checkK4BundlePayloadAllGuards_of_shard checkRawSliceNo00Guard_of_bundlePayload
   initSliceEnv_no00_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
  (nkK2Evaluator FlowShardVerified checkShardNativeGuardsPayloads)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (q30Iv m30Iv alpha30Iv asin2MIv q30Iv_contains m30Iv_contains alpha30Iv_contains
   ownerFnIv ellMValDerIv)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaledFaceArea_div_U_sq_lt ownerFnIv_sound ellMValDerIv_sound ellMFn ellMDeriv
   ellMFn_tangent_le radial_descent_ellM heron_two_edge_cap_bound threeEdgeH_convexOn
   threeEdgeH_le_scaledSectorArea convex_tangent_le scaledFaceArea_div_U_sq_lt_A0
   asin2MIv_contains chainPolarSpan_angle_identity
   unconditional_maxFanDegree_le_gReqByB dddFaceCount_le_fMaxPlanarNonOuterplanar)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (ob2_one_deep_b15_b16_excluded_of_cover quadCap_implies_b18_e1_zero noP3_pureShell_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover b16_doublePocketCount_le_one_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch (EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting (excisedPureShell)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (actualK4_hK2)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
  (checkBuildTauIntCovers buildTauInt_mem_of_check checkA1ShardDdZeroGuarded
   checkA1SliceDdZeroGuarded ddZeroFromTables_eq_ddEdgesZeroPriceA1)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable (embeddedLeafTargetTable excisedDomainPoint)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
  (ddEdgesZeroPriceA1 K4SliceParamBoundsA1 K4CorridorGeomDataA1
   k4LeafKindMatchesCert_of_a1_classify leaf4Cm4WellFormed_of_excisedClosureData
   noP3_a1_of_m30 no00_a1_of_false k4ExcisedPocketGuards_a1_of_m30
   k4AutoParamsDomain_a1 k4OnlineKeyLabeling_a1)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
  (deepBranchCount_zero_tauAll_and_idx_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
  (canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr a1_k4LeafExcisionStable_of_m30)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
  (a1_survivingSinglePocket_subset_singlePocket a1_core_not_singlePocket)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
  (a1_shellCount_ge_nine_of_m30 a1DefaultMatchBox a1MatchBoxFor mem_a1MatchBoxFor mem_a1DefaultMatchBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapEdgeBounds
  (short_sep_cap_excluded_of_telescope_kF hNoCm4B16_of_long_deg5
   excised_arc_sector_face_telescope_a1 k4A1SliceClosed_edge_final a1ExcisedClose_edge_final)

open scoped BigOperators Classical

/-! ## Section 1: Finite Native Guards & Header Decoding on `FlowDuality.B16Cm4` -/

theorem b16Cm4_nativeGuards_ok :
    checkShardNativeGuardsPayloads B16Cm4.bundlePayloads = true := by
  native_decide

theorem b16Cm4_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard B16Cm4.bundlePayloads = true := by
  native_decide

theorem b16Cm4_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards B16Cm4.bundlePayloads = true := by
  native_decide

theorem b16Cm4_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard B16Cm4.bundlePayloads = true := by
  native_decide

theorem b16Cm4_a1ParamGuard_ok :
    DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkA1ShardParamGuard B16Cm4.bundlePayloads = true := by
  native_decide

theorem b16Cm4_a1DdZeroGuarded_ok :
    checkA1ShardDdZeroGuarded B16Cm4.bundlePayloads = true := by
  native_decide

theorem b16Cm4_flowShardVerified :
    FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 where
  shardOk := B16Cm4.checked
  guardsOk := b16Cm4_nativeGuards_ok

def checkB16Cm4SliceHeader (bun : K4RawBundle) (pots : Array K4PotSlice) (si : Nat) : Bool :=
  let sl := bun.slices.getD si default
  decide (si < bun.slices.size ∧ si < pots.size) &&
  bun.kind == 103 && bun.nTarget == 30 &&
  sl.B == 15 && sl.K == 11 - si && sl.d == 2 + si &&
  sl.e1 == 0 && sl.e2 == 0 && sl.a == 1 &&
  sl.fLo == 0 && sl.fHi == si &&
  sl.allowS1 == 1 && sl.sMin == 0 && sl.exactS == 0 && sl.maxC2 == 0 &&
  sl.gMax == 4 && sl.gLpMax == 0 && sl.s1gMax == 4 &&
  sl.degCap == 8 && sl.degDMin == 4 && sl.degDMax == 8 &&
  sl.useIc == 0 && sl.reg == 1 && sl.no00 == 0 &&
  sl.mTauMode == 0 && sl.ooCutSep == 0 && sl.factoredC6 == 0 &&
  sl.gThrPrice == 0 && sl.lamEar == 0 && sl.etp == 1 && sl.ees == 1 &&
  sl.exclCore.isEmpty &&
  checkBuildTauIntCovers (sliceAutoParams bun sl)

def checkB16Cm4Headers : Bool :=
  match B16Cm4.bundlePayloads[0]?, B16Cm4.potPayloads[0]? with
  | some bp, some pp =>
    match bp.decode, pp.decode with
    | some rb, some rp =>
      match decodeK4RawBundle rb, decodeK4Pot rp with
      | some bun, some pots =>
        decide (bun.slices.size = 4 ∧ pots.size = 4) &&
        allIdx 4 fun si => checkB16Cm4SliceHeader bun pots si
      | _, _ => false
    | _, _ => false
  | _, _ => false

theorem b16Cm4_headers_ok : checkB16Cm4Headers = true := by
  native_decide

private theorem b16Cm4_unpack :
    ∃ (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      (B16Cm4.bundlePayloads[0]'(by decide)).decode = some rawBun ∧
      (B16Cm4.potPayloads[0]'(by decide)).decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      bun.slices.size = 4 ∧ pots.size = 4 ∧
      ∀ si < 4, checkB16Cm4SliceHeader bun pots si = true := by
  have h := b16Cm4_headers_ok
  unfold checkB16Cm4Headers at h
  have hB0 : 0 < B16Cm4.bundlePayloads.size := by decide
  have hP0 : 0 < B16Cm4.potPayloads.size := by decide
  simp only [Array.getElem?_eq_getElem hB0, Array.getElem?_eq_getElem hP0] at h
  cases hdB : (B16Cm4.bundlePayloads[0]'hB0).decode with
  | none => rw [hdB] at h; cases h
  | some rb =>
    cases hdP : (B16Cm4.potPayloads[0]'hP0).decode with
    | none => rw [hdB, hdP] at h; cases h
    | some rp =>
      rw [hdB, hdP] at h; dsimp only at h
      cases hBn : decodeK4RawBundle rb with
      | none => rw [hBn] at h; cases h
      | some bn =>
        cases hPt : decodeK4Pot rp with
        | none => rw [hBn, hPt] at h; cases h
        | some pt =>
          rw [hBn, hPt] at h; dsimp only at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨rb, rp, bn, pt, rfl, rfl, hBn, hPt, h.1.1, h.1.2, (allIdx_iff _ _).mp h.2⟩

private theorem initSliceEnv_dm_eq_b16 {cache : K2VerifiedCache} {bun : K4RawBundle}
    {sl : K4RawSlice} {pot : K4PotSlice} {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    ∃ ds, bun.donors[sl.pid]? = some ds ∧ buildDonorMaps ds = some env.dm := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    have hprDm : ∃ ds, bun.donors[sl.pid]? = some ds ∧ buildDonorMaps ds = some pr.dm := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
      by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
      · simp [h1] at hpr
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
        by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
        · simp [h2] at hpr
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
          cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
          | none => simp [hk] at hpr
          | some _ =>
            cases hd : bun.donors[sl.pid]? with
            | none => simp [hk, hd] at hpr
            | some ds =>
              cases hm : buildDonorMaps ds with
              | none => simp [hk, hd, hm] at hpr
              | some dm =>
                simp only [hk, hd, hm, Option.ite_none_left_eq_some, Option.some.injEq] at hpr
                rw [← hpr.2.2]; exact ⟨ds, rfl, hm⟩
    have hEnvDm : env.dm = pr.dm := by
      cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
      | none => rw [htb] at hinit; cases hinit
      | some tb =>
        rw [htb] at hinit; dsimp only at hinit
        by_cases hsv :
            (((Array.foldl (fun acc s => acc.add (if (pr.c.a == 1) = true then s.sv else s.svStd))
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16)
              (if pr.isD1Prune = true then #[] else Array.filter (fun s => s.xb == 2) pr.sigs)).toSorted
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey).size != pr.pot.nBlk) = true
        · simp only [hsv, ↓reduceIte] at hinit; cases hinit
        · simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hinit
          split at hinit
          · simp only [Option.some.injEq] at hinit; rw [← hinit]
          · cases hinit
    rw [hEnvDm]; exact hprDm

private theorem initSliceEnv_mTau_useIc_b16 {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.mTau = decide (sl.mTauMode > 0) ∧ env.c.useIc = (sl.useIc == 1) := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      by_cases hsv :
          (((Array.foldl (fun acc s => acc.add (if (pr.c.a == 1) = true then s.sv else s.svStd))
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16)
            (if pr.isD1Prune = true then #[] else Array.filter (fun s => s.xb == 2) pr.sigs)).toSorted
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey).size != pr.pot.nBlk) = true
      · simp only [hsv, ↓reduceIte] at hinit; cases hinit
      · simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hinit
        split at hinit
        · simp only [Option.some.injEq] at hinit; subst hinit
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
          by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
          · simp [h1] at hpr
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
            by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
            · simp [h2] at hpr
            · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
              cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
              | none => simp [hk] at hpr
              | some _ =>
                cases hd : bun.donors[sl.pid]? with
                | none => simp [hk, hd] at hpr
                | some ds =>
                  cases hm : buildDonorMaps ds with
                  | none => simp [hk, hd, hm] at hpr
                  | some dm =>
                    simp only [hk, hd, hm, Option.ite_none_left_eq_some, Option.some.injEq] at hpr
                    rw [← hpr.2.2]; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx]
        · cases hinit

private theorem b16Cm4_ddEdgesZeroPrice
    {eval : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (B16Cm4.bundlePayloads[0]'(by decide)).decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    {si : Nat} (hsi : si < bun.slices.size)
    {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
    (ha1 : env.c.a = 1) (hfPos : 0 < env.c.fHi) :
    2 < env.c.d ∧ ddEdgesZeroPriceA1 env = true := by
  have hwf := initSliceEnv_wf hcache hinit
  have hExtra := DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.initSliceEnv_extra_fields hinit
  obtain ⟨ds, hds, hdm⟩ := initSliceEnv_dm_eq_b16 hinit
  have hpEq := hwf.2.2.2.2.1
  have hdEq : env.c.d = (bun.slices.getD si default).d := hwf.2.2.2.2.2.2.2.2.1
  have haEq : env.c.a = (bun.slices.getD si default).a := hwf.2.2.2.2.2.2.2.2.2.2.1
  have hfEq : env.c.fHi = (bun.slices.getD si default).fHi := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSh := b16Cm4_a1DdZeroGuarded_ok
  unfold checkA1ShardDdZeroGuarded at hSh
  have hBi := (allIdx_iff _ _).mp hSh 0 (by decide)
  simp only [Array.getElem?_eq_getElem (by decide : 0 < B16Cm4.bundlePayloads.size), hdB, hB] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  unfold checkA1SliceDdZeroGuarded at hSl
  have haSl : (bun.slices.getD si default).a = 1 := haEq.symm.trans ha1
  have hfSl : (bun.slices.getD si default).fHi ≠ 0 := by omega
  have hcond : ((bun.slices.getD si default).a != 1 || (bun.slices.getD si default).fHi == 0) = false := by
    rw [haSl, beq_false_of_ne hfSl]; rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hds, hdm, Bool.and_eq_true,
    decide_eq_true_eq] at hSl
  refine ⟨by omega, ?_⟩
  rw [← ddZeroFromTables_eq_ddEdgesZeroPriceA1, hExtra.2.2.2.2.2.2.2.1, hpEq]
  exact hSl.2

/-! ## Section 2: Unconditional Exclusion of `B = 16, d = 5, f_DDD = 4, a = 1, cm4Deg5` -/

private theorem scaleNat_contains_b16 (n : ℕ) {a : FixedIv} {x : ℝ} (ha : a.Contains x) :
    (FixedIv.scaleInt (n : Int) a).Contains ((n : ℝ) * x) := by
  simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (n : Int) ha

private theorem fixedIv_lt_b16 {a b : FixedIv} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hlt : a.hi < b.lo) : x < y :=
  lt_of_le_of_lt ha.2 <| lt_of_lt_of_le
    (div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real) hb.1

private theorem ownerStep_eq_boundaryShift_b16 (D : RadialStrictVoronoiCover 30 radius)
    (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
  induction t with
  | zero => simp [ownerStep, boundaryShift_zero]
  | succ t ih =>
    have hstep : ownerStep D (t + 1) x = D.boundary.next (ownerStep D t x) :=
      Function.iterate_succ_apply' D.boundary.next t x
    rw [hstep, ih, ← boundaryShift_add, boundaryShift_one]

private theorem cross_sum_of_dir_b16 (D : RadialStrictVoronoiCover 30 radius) (S : Finset D.Face) :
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

private theorem leaf_arc_tel_b16 (D : RadialStrictVoronoiCover 30 radius)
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
    DiskCovering.Geometry.Rod.orient (scaledCenter D p)
      (scaledCenter D (D.boundary.owner k0))
      (scaledCenter D (D.boundary.owner (ownerStep D L k0))) / 2 := by
  let eArc : Finset (Fin D.m × Fin D.m) := (Finset.univ : Finset (Fin L)).image fun j =>
    (D.boundary.owner (ownerStep D j.val k0),
     D.boundary.owner (D.boundary.next (ownerStep D j.val k0)))
  have hnb : ∀ j : Fin D.B, p ≠ D.boundary.owner j := fun j h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p).mp hpInt (h ▸ D.boundary.owner_boundary j)
  have hinj : Function.Injective fun j : Fin L =>
      (D.boundary.owner (ownerStep D j.val k0),
       D.boundary.owner (D.boundary.next (ownerStep D j.val k0))) := by
    intro i j h
    have h1 := D.owner_injective (congrArg Prod.fst h)
    rw [ownerStep_eq_boundaryShift_b16, ownerStep_eq_boundaryShift_b16] at h1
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
  have hface := cross_sum_of_dir_b16 D S
  rw [hDir, Finset.sum_union hdisj, Finset.sum_pair hnePair,
    Finset.sum_image (fun i _ j _ h => hinj h)] at hface
  have hsec : (∑ j : Fin L, scaledSectorArea D (ownerStep D j.val k0)) =
      (∑ j : Fin L, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0)))
        (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D j.val k0))))) / 2 := by
    simp_rw [scaledSectorArea_eq_half_cross, ← Finset.sum_div]
  rw [hsec, hface]
  unfold DiskCovering.Geometry.Rod.orient DiskCovering.Geometry.Basic.vsub
  simp only [cross]; ring

private theorem threeEdgeH_tangent_le_b16 {x dl : ℝ}
    (hx_pos : 0 < x) (hx_lt : x < 2 * Real.arcsin upperRadius)
    (hdl_mem : dl ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius)) :
    threeEdgeH upperRadius x +
      ((1 / 2) * radialRho upperRadius (x / 2) ^ 2 *
        (Real.cos x + Real.sin x * radialLogDeriv upperRadius (x / 2))) * (dl - x) ≤
      threeEdgeH upperRadius dl := by
  have hsin : Real.sin (x / 2) < upperRadius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith only [hx_pos, Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) (by linarith only [hx_lt] : x / 2 < Real.arcsin upperRadius)
    rwa [Real.sin_arcsin (by linarith only [upperRadius_lt_one, upperRadius_pos]) upperRadius_lt_one.le] at h
  have hnn : 0 ≤ Real.sin (x / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hx_pos])
    (by linarith only [hx_lt, Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos])
  exact convex_tangent_le threeEdgeH_convexOn ⟨hx_pos, hx_lt⟩
    (hasDerivAt_threeEdgeH upperRadius_pos.ne' (by nlinarith only [hsin, hnn])) hdl_mem

/-- Upper bound `dCap < 1184/1000` for any 2-step-bounded cap (`2*(Q0-1)^2*(1-cos 1.184) > 16`). -/
def checkD5F4TauMax : Bool :=
  let rMin := FixedIv.sub q30Iv FixedIv.one
  let tMax := FixedIv.ofFrac 1184 1000
  let lhs := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq rMin) (FixedIv.sub FixedIv.one (FixedIv.cos tMax)))
  decide (16 * S < lhs.lo)

theorem d5f4TauMax_ok : checkD5F4TauMax = true := by decide +kernel

/-- Single-row tangent check covering `88/100 < dCap ≤ 1` against `33 * A0 + 4`. -/
def checkD5F4LowRow : Bool :=
  let tauIv := FixedIv.ofFrac 100 100
  let dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) 13
  let rhs := FixedIv.add (FixedIv.scaleInt 33 a0Iv) (FixedIv.ofInt 4)
  let twoAlpha := FixedIv.scaleInt 2 alpha30Iv
  match ownerFnIv q30Iv dlIv, ellMValDerIv tauIv with
  | some (_, _, hvIv, hpIv), some (evIv, epIv) =>
    let lhs := FixedIv.add (FixedIv.scaleInt 13 hvIv) evIv
    decide (0 < dlIv.lo ∧ dlIv.hi < twoAlpha.lo ∧
      0 < epIv.lo ∧ epIv.hi ≤ hpIv.lo ∧
      tauIv.hi < (FixedIv.scaleInt 2 asin2MIv).lo ∧
      rhs.hi < lhs.lo)
  | _, _ => false

theorem d5f4LowRow_ok : checkD5F4LowRow = true := by decide +kernel

/-- `17`-step monotone `FixedIv.cos` staircase proving
`betaOfS Q0 r ≤ 136/1000 + (351/1000) * (r - 375/100)` for all `r ≥ Q0 - 1`. -/
def d5f4AlphaPts : List Int :=
  [3586, 3638, 3668, 3688, 3703, 3716, 3727, 3737, 3747,
   3757, 3768, 3780, 3794, 3811, 3834, 3868, 3926, 4063]

def checkD5F4AlphaStep (loM hiM : Int) : Bool :=
  let loIv := FixedIv.ofFrac loM 1000
  let hiIv := FixedIv.ofFrac hiM 1000
  let linIv := FixedIv.add (FixedIv.ofFrac 136 1000)
    (FixedIv.mul (FixedIv.ofFrac 351 1000) (FixedIv.sub loIv (FixedIv.ofFrac 375 100)))
  let q2m1 := FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one
  let num := FixedIv.add (FixedIv.sq hiIv) q2m1
  let den := FixedIv.scaleInt 2 (FixedIv.mul q30Iv hiIv)
  match FixedIv.div num den with
  | none => false
  | some rhsIv =>
    let cosL := FixedIv.cos linIv
    decide (0 ≤ linIv.lo ∧ linIv.hi < FixedIv.pi.lo ∧ cosL.hi < rhsIv.lo)

def checkD5F4AlphaAll : Bool :=
  let pairs := d5f4AlphaPts.zip d5f4AlphaPts.tail
  let rMin := FixedIv.sub q30Iv FixedIv.one
  let rMaxSq := FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one
  let linTop := FixedIv.add (FixedIv.ofFrac 136 1000)
    (FixedIv.mul (FixedIv.ofFrac 351 1000) (FixedIv.sub (FixedIv.ofFrac 4063 1000) (FixedIv.ofFrac 375 100)))
  decide ((FixedIv.ofFrac 3586 1000).hi < rMin.lo ∧
    (FixedIv.sq (FixedIv.ofFrac 4063 1000)).hi < rMaxSq.lo ∧
    alpha30Iv.hi < linTop.lo) &&
  pairs.all (fun p => checkD5F4AlphaStep p.1 p.2)

theorem d5f4AlphaAll_ok : checkD5F4AlphaAll = true := by decide +kernel

private theorem betaOfS_linear_le_b16 {r : ℝ} (hr : Q0 - 1 ≤ r) :
    betaOfS Q0 r ≤ (136 : ℝ) / 1000 + (351 : ℝ) / 1000 * (r - (375 : ℝ) / 100) := by
  have hall := d5f4AlphaAll_ok
  unfold checkD5F4AlphaAll at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hall
  obtain ⟨⟨h3586, h4063, hTop⟩, hPairs⟩ := hall
  have hrMinC : (FixedIv.sub q30Iv FixedIv.one).Contains (Q0 - 1) :=
    FixedIv.sub_contains q30Iv_contains FixedIv.one_contains
  have hr3586 : (3586 : ℝ) / 1000 < r :=
    lt_of_lt_of_le (fixedIv_lt_b16 (FixedIv.ofFrac_contains (num := 3586) (den := 1000) (by decide))
      hrMinC h3586) hr
  have hLinTopC : (FixedIv.add (FixedIv.ofFrac 136 1000)
      (FixedIv.mul (FixedIv.ofFrac 351 1000)
        (FixedIv.sub (FixedIv.ofFrac 4063 1000) (FixedIv.ofFrac 375 100)))).Contains
      ((136 : ℝ) / 1000 + (351 : ℝ) / 1000 * ((4063 : ℝ) / 1000 - (375 : ℝ) / 100)) :=
    FixedIv.add_contains (FixedIv.ofFrac_contains (by decide))
      (FixedIv.mul_contains (FixedIv.ofFrac_contains (by decide))
        (FixedIv.sub_contains (FixedIv.ofFrac_contains (by decide)) (FixedIv.ofFrac_contains (by decide))))
  by_cases hge : (4063 : ℝ) / 1000 ≤ r
  · have hA_le : betaOfS Q0 r ≤ Real.arcsin upperRadius := by
      have hrPos : 0 < r := by linarith [Q0_gt_four]
      have hQ : 0 < Q0 := by linarith [Q0_gt_four]
      have hq2 : 0 < Q0 ^ 2 - 1 := by nlinarith [Q0_gt_four]
      have hs : 0 < Real.sqrt (Q0 ^ 2 - 1) := Real.sqrt_pos.mpr hq2
      have hsq : Real.sqrt (Q0 ^ 2 - 1) ^ 2 = Q0 ^ 2 - 1 := Real.sq_sqrt hq2.le
      have hmin : (Q0 ^ 2 - 1) / (Q0 * Real.sqrt (Q0 ^ 2 - 1)) ≤ (r ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff_nn : 0 ≤ Q0 * Real.sqrt (Q0 ^ 2 - 1) * (r - Real.sqrt (Q0 ^ 2 - 1)) ^ 2 :=
          mul_nonneg (mul_pos hQ hs).le (sq_nonneg _)
        calc (Q0 ^ 2 - 1) * (2 * Q0 * r)
            = 2 * Q0 * Real.sqrt (Q0 ^ 2 - 1) ^ 2 * r := by rw [hsq]; ring
          _ ≤ (r ^ 2 + Real.sqrt (Q0 ^ 2 - 1) ^ 2) * (Q0 * Real.sqrt (Q0 ^ 2 - 1)) := by
              nlinarith [hdiff_nn]
          _ = (r ^ 2 + Q0 ^ 2 - 1) * (Q0 * Real.sqrt (Q0 ^ 2 - 1)) := by rw [hsq]; ring
      have hcos_eq : Real.cos (Real.arcsin upperRadius) = Real.sqrt (Q0 ^ 2 - 1) / Q0 := by
        rw [Real.cos_arcsin, show (upperRadius : ℝ) = 1 / Q0 by
          unfold Q0; rw [one_div_one_div]]
        have h1 : 1 - (1 / Q0) ^ 2 = (Q0 ^ 2 - 1) / Q0 ^ 2 := by field_simp [hQ.ne']
        rw [h1, Real.sqrt_div hq2.le, Real.sqrt_sq hQ.le]
      have hmin' : Real.cos (Real.arcsin upperRadius) ≤ (r ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * r) := by
        rw [hcos_eq]
        have hEq : (Q0 ^ 2 - 1) / (Q0 * Real.sqrt (Q0 ^ 2 - 1)) = Real.sqrt (Q0 ^ 2 - 1) / Q0 := by
          rw [div_eq_div_iff (by positivity) hQ.ne']
          calc (Q0 ^ 2 - 1) * Q0 = Q0 * (Q0 ^ 2 - 1) := by ring
            _ = Q0 * Real.sqrt (Q0 ^ 2 - 1) ^ 2 := by rw [hsq]
            _ = Real.sqrt (Q0 ^ 2 - 1) * (Q0 * Real.sqrt (Q0 ^ 2 - 1)) := by ring
        linarith
      unfold betaOfS
      by_cases h1 : 1 ≤ (r ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * r)
      · rw [Real.arccos_eq_zero.mpr h1]
        exact Real.arcsin_nonneg.mpr upperRadius_pos.le
      · calc Real.arccos ((r ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * r))
            ≤ Real.arccos (Real.cos (Real.arcsin upperRadius)) := Real.arccos_le_arccos hmin'
          _ = Real.arcsin upperRadius := Real.arccos_cos
              (Real.arcsin_nonneg.mpr upperRadius_pos.le)
              (by linarith [Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos])
    have hlt := fixedIv_lt_b16 alpha30Iv_contains hLinTopC hTop
    linarith
  · push Not at hge
    have h4063Sq : ((4063 : ℝ) / 1000) ^ 2 < Q0 ^ 2 - 1 :=
      fixedIv_lt_b16 (FixedIv.sq_contains (FixedIv.ofFrac_contains (num := 4063) (den := 1000) (by decide)))
        (FixedIv.sub_contains (FixedIv.sq_contains q30Iv_contains) FixedIv.one_contains) h4063
    have hCover : ∃ p ∈ d5f4AlphaPts.zip d5f4AlphaPts.tail,
        (p.1 : ℝ) / 1000 ≤ r ∧ r ≤ (p.2 : ℝ) / 1000 ∧ p.2 ≤ 4063 := by
      have hList : ∀ (l : List Int), l ≠ [] → (∀ x ∈ l, x ≤ 4063) →
          ∀ (a : Int), a ≤ 4063 → (a : ℝ) / 1000 ≤ r →
          (∀ b, l.getLast? = some b → r ≤ (b : ℝ) / 1000) →
          ∃ p ∈ (a :: l).zip l, (p.1 : ℝ) / 1000 ≤ r ∧ r ≤ (p.2 : ℝ) / 1000 ∧ p.2 ≤ 4063 := by
        intro l
        induction l with
        | nil => intro hne; exact absurd rfl hne
        | cons b rest ih =>
          intro _ hle a _ ha hlast
          by_cases hrb : r ≤ (b : ℝ) / 1000
          · exact ⟨(a, b), List.mem_cons_self, ha, hrb, hle b List.mem_cons_self⟩
          · push Not at hrb
            cases rest with
            | nil =>
              exact absurd (hlast b rfl) (not_le.mpr hrb)
            | cons c rest' =>
              have hlast' : ∀ d, (c :: rest').getLast? = some d → r ≤ (d : ℝ) / 1000 :=
                fun d hd => hlast d hd
              obtain ⟨p, hp, h1, h2, h3⟩ := ih (by simp) (fun x hx => hle x (List.mem_cons_of_mem _ hx))
                b (hle b List.mem_cons_self) hrb.le hlast'
              exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2, h3⟩
      exact hList d5f4AlphaPts.tail (by decide) (by decide) 3586 (by decide) hr3586.le
        (fun b hb => by
          have : b = 4063 := by simpa [d5f4AlphaPts] using hb.symm
          subst this; simpa using hge.le)
    obtain ⟨⟨loM, hiM⟩, hmem, hloR, hhiR, hhi4063⟩ := hCover
    have hstep := hPairs (loM, hiM) hmem
    unfold checkD5F4AlphaStep at hstep; dsimp only at hstep
    set loIv := FixedIv.ofFrac loM 1000
    set hiIv := FixedIv.ofFrac hiM 1000
    set linIv := FixedIv.add (FixedIv.ofFrac 136 1000)
      (FixedIv.mul (FixedIv.ofFrac 351 1000) (FixedIv.sub loIv (FixedIv.ofFrac 375 100)))
    set q2m1 := FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one
    set num := FixedIv.add (FixedIv.sq hiIv) q2m1
    set den := FixedIv.scaleInt 2 (FixedIv.mul q30Iv hiIv)
    cases hdiv : FixedIv.div num den with
    | none => rw [hdiv] at hstep; cases hstep
    | some rhsIv =>
      rw [hdiv] at hstep; simp only [decide_eq_true_eq] at hstep
      have hloC : loIv.Contains ((loM : ℝ) / 1000) := FixedIv.ofFrac_contains (den := 1000) (by decide)
      have hhiC : hiIv.Contains ((hiM : ℝ) / 1000) := FixedIv.ofFrac_contains (den := 1000) (by decide)
      set hlinV : ℝ := (136 : ℝ) / 1000 + (351 : ℝ) / 1000 * ((loM : ℝ) / 1000 - (375 : ℝ) / 100)
      have hlinC : linIv.Contains hlinV :=
        FixedIv.add_contains (FixedIv.ofFrac_contains (num := 136) (den := 1000) (by decide))
          (FixedIv.mul_contains (FixedIv.ofFrac_contains (num := 351) (den := 1000) (by decide))
            (FixedIv.sub_contains hloC (FixedIv.ofFrac_contains (num := 375) (den := 100) (by decide))))
      have hhiPos : (0 : ℝ) < (hiM : ℝ) / 1000 := by
        dsimp only at hhiR; linarith
      have hnumC : num.Contains (((hiM : ℝ) / 1000) ^ 2 + (Q0 ^ 2 - 1)) :=
        FixedIv.add_contains (FixedIv.sq_contains hhiC)
          (FixedIv.sub_contains (FixedIv.sq_contains q30Iv_contains) FixedIv.one_contains)
      have hdenC : den.Contains (2 * Q0 * ((hiM : ℝ) / 1000)) := by
        have h := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains q30Iv_contains hhiC)
        convert h using 1; norm_num; ring
      have hrhsC : rhsIv.Contains ((((hiM : ℝ) / 1000) ^ 2 + (Q0 ^ 2 - 1)) / (2 * Q0 * ((hiM : ℝ) / 1000))) :=
        (FixedIv.div_contains hdiv hnumC hdenC).1
      have hlin_nn : 0 ≤ hlinV :=
        le_trans (div_nonneg (by exact_mod_cast hstep.1) S_pos_real.le) hlinC.1
      have hlin_lt_pi : hlinV < Real.pi :=
        fixedIv_lt_b16 hlinC FixedIv.pi_contains hstep.2.1
      have hcos_lt : Real.cos hlinV <
          (((hiM : ℝ) / 1000) ^ 2 + (Q0 ^ 2 - 1)) / (2 * Q0 * ((hiM : ℝ) / 1000)) :=
        fixedIv_lt_b16 (FixedIv.cos_contains hlinC) hrhsC hstep.2.2
      have hhi_sq_lt : ((hiM : ℝ) / 1000) ^ 2 < Q0 ^ 2 - 1 := by
        have hh : (hiM : ℝ) / 1000 ≤ (4063 : ℝ) / 1000 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hhi4063) (by norm_num)
        nlinarith [hhiPos, h4063Sq]
      have hmono : (((hiM : ℝ) / 1000) ^ 2 + (Q0 ^ 2 - 1)) / (2 * Q0 * ((hiM : ℝ) / 1000)) ≤
          (r ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * r) := by
        have hQ : 0 < Q0 := by linarith [Q0_gt_four]
        have hrPos : 0 < r := by linarith [Q0_gt_four]
        dsimp only at hhiR
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : 0 ≤ ((hiM : ℝ) / 1000 - r) * (Q0 ^ 2 - 1 - r * ((hiM : ℝ) / 1000)) :=
          mul_nonneg (by linarith) (by nlinarith [hhiR, hhi_sq_lt, hhiPos])
        nlinarith [hQ, hfac]
      have hcos_r : Real.cos hlinV ≤ (r ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * r) := hcos_lt.le.trans hmono
      have hb_le : betaOfS Q0 r ≤ hlinV := by
        unfold betaOfS
        calc Real.arccos ((r ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * r))
            ≤ Real.arccos (Real.cos hlinV) := Real.arccos_le_arccos hcos_r
          _ = hlinV := Real.arccos_cos hlin_nn hlin_lt_pi.le
      dsimp only [hlinV] at hb_le; dsimp only at hloR; linarith only [hb_le, hloR]

/-- `16 × 12` `FixedIv` box checker on `τ ∈ [1, 1184/1000], s ∈ [Q0 - 1, 4200/1000]`. -/
def checkD5F4Box (tLoN tHiN sLoN sHiN : Int) : Bool :=
  let tLo := FixedIv.ofFrac tLoN 1000
  let tHi := FixedIv.ofFrac tHiN 1000
  let sLo := FixedIv.ofFrac sLoN 1000
  let sHi := FixedIv.ofFrac sHiN 1000
  let sLoSin := FixedIv.mul sLo (FixedIv.sin (FixedIv.divPosInt tLo 2))
  if decide (2 * S < sLoSin.lo) then true
  else
    let rMin := FixedIv.sub q30Iv FixedIv.one
    let zLo := FixedIv.sq sLoSin
    let pLo := FixedIv.sub (FixedIv.mul (FixedIv.scaleInt 2 rMin) sLo) (FixedIv.sq rMin)
    let rt := FixedIv.sqrt (FixedIv.mul zLo (FixedIv.sub (FixedIv.ofInt 4) zLo))
    let twoAlpha := FixedIv.scaleInt 2 alpha30Iv
    let rhs := FixedIv.add (FixedIv.scaleInt 33 a0Iv) (FixedIv.ofInt 4)
    let capHi := FixedIv.add (FixedIv.scaleInt 2 (FixedIv.add (FixedIv.ofFrac 136 1000)
      (FixedIv.mul (FixedIv.ofFrac 351 1000) (FixedIv.sub sHi (FixedIv.ofFrac 375 100))))) twoAlpha
    let dEq := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tHi) 13
    let cPt := FixedIv.point capHi.hi
    match rt with
    | none => false
    | some rtIv =>
      let eLo := FixedIv.sub (FixedIv.mul (FixedIv.divPosInt pLo 2) (FixedIv.sin tLo)) rtIv
      let baseOk := decide (0 < pLo.lo ∧ 0 < (FixedIv.sin tLo).lo ∧ tHi.hi < FixedIv.halfPi.lo ∧
        2 * S < zLo.lo ∧ zLo.hi < 4 * S)
      if decide (capHi.hi ≤ 2 * dEq.lo) then
        let x1 := FixedIv.divPosInt cPt 2
        let x2 := FixedIv.divPosInt (FixedIv.sub (FixedIv.sub FixedIv.twoPi tHi) cPt) 11
        match ownerFnIv q30Iv x1, ownerFnIv q30Iv x2 with
        | some (_, _, hv1, hp1), some (_, _, hv2, hp2) =>
          let hLo := FixedIv.add (FixedIv.scaleInt 2 hv1) (FixedIv.scaleInt 11 hv2)
          baseOk && decide (0 < x1.lo ∧ x1.hi ≤ x2.lo ∧ x2.hi < twoAlpha.lo ∧
            0 ≤ hp1.lo ∧ hp1.hi ≤ hp2.lo ∧
            rhs.hi < (FixedIv.add hLo eLo).lo)
        | _, _ => false
      else
        match ownerFnIv q30Iv dEq with
        | some (_, _, hv, hp) =>
          let hLo := FixedIv.scaleInt 13 hv
          baseOk && decide (0 < dEq.lo ∧ dEq.hi < twoAlpha.lo ∧ 0 ≤ hp.lo ∧
            rhs.hi < (FixedIv.add hLo eLo).lo)
        | none => false

def checkD5F4Sub (d : Nat) (tLo tHi sLo sHi : Int) : Bool :=
  if checkD5F4Box tLo tHi sLo sHi then true
  else match d with
  | 0 => false
  | d' + 1 =>
    let tm := (tLo + tHi) / 2
    let sm := (sLo + sHi) / 2
    checkD5F4Sub d' tLo tm sLo sm &&
    checkD5F4Sub d' tLo tm sm sHi &&
    checkD5F4Sub d' tm tHi sLo sm &&
    checkD5F4Sub d' tm tHi sm sHi

def checkD5F4Grid : Bool := checkD5F4Sub 6 1000 1184 3586 4200

theorem d5f4Grid_ok : checkD5F4Grid = true := by decide +kernel

private theorem d5f4Sub_exists : ∀ {d : Nat} {tLo tHi sLo sHi : Int} {t s : ℝ},
    checkD5F4Sub d tLo tHi sLo sHi = true →
    (1000 : Int) ≤ tLo → (3586 : Int) ≤ sLo →
    (tLo : ℝ) / 1000 ≤ t → t ≤ (tHi : ℝ) / 1000 →
    (sLo : ℝ) / 1000 ≤ s → s ≤ (sHi : ℝ) / 1000 →
    ∃ t1 t2 s1 s2 : Int,
      (1000 : Int) ≤ t1 ∧ (3586 : Int) ≤ s1 ∧
      (t1 : ℝ) / 1000 ≤ t ∧ t ≤ (t2 : ℝ) / 1000 ∧
      (s1 : ℝ) / 1000 ≤ s ∧ s ≤ (s2 : ℝ) / 1000 ∧
      checkD5F4Box t1 t2 s1 s2 = true := by
  intro d
  induction d with
  | zero =>
    intro tLo tHi sLo sHi t s h ht1 hs1 htL htH hsL hsH
    unfold checkD5F4Sub at h
    cases hb : checkD5F4Box tLo tHi sLo sHi with
    | true => exact ⟨tLo, tHi, sLo, sHi, ht1, hs1, htL, htH, hsL, hsH, hb⟩
    | false => simp [hb] at h
  | succ d' ih =>
    intro tLo tHi sLo sHi t s h ht1 hs1 htL htH hsL hsH
    unfold checkD5F4Sub at h
    cases hb : checkD5F4Box tLo tHi sLo sHi with
    | true => exact ⟨tLo, tHi, sLo, sHi, ht1, hs1, htL, htH, hsL, hsH, hb⟩
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      set tm : Int := (tLo + tHi) / 2
      set sm : Int := (sLo + sHi) / 2
      have htLoHi : tLo ≤ tHi := by
        exact_mod_cast (by linarith : (tLo : ℝ) ≤ (tHi : ℝ))
      have hsLoHi : sLo ≤ sHi := by
        exact_mod_cast (by linarith : (sLo : ℝ) ≤ (sHi : ℝ))
      have htm1 : 1000 ≤ tm := by dsimp only [tm]; omega
      have hsm1 : 3586 ≤ sm := by dsimp only [sm]; omega
      by_cases htM : t ≤ (tm : ℝ) / 1000
      · by_cases hsM : s ≤ (sm : ℝ) / 1000
        · exact ih h1 ht1 hs1 htL htM hsL hsM
        · push Not at hsM; exact ih h2 ht1 hsm1 htL htM hsM.le hsH
      · push Not at htM
        by_cases hsM : s ≤ (sm : ℝ) / 1000
        · exact ih h3 htm1 hs1 htM.le htH hsL hsM
        · push Not at hsM; exact ih h4 htm1 hsm1 htM.le htH hsM.le hsH

private theorem b16_d5_f4_case2_grid (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB16 : D.B = 16)
    (lf : PhysicalLeaf3Step D)
    (remE : Finset (Fin D.B)) (fanE : Finset (Fin D.B))
    (hfanE_def : fanE = Finset.univ.image fun j : Fin 3 => ownerStep D j.val lf.k0)
    (hremE_def : remE = Finset.univ \ fanE)
    (hremE_card : remE.card = 13)
    (hrem_sum : (∑ j ∈ remE, scaledPolarGap D j) = 2 * Real.pi - chainPolarSpan D 3 lf.k0)
    (hgap_mem : ∀ j : Fin D.B, scaledPolarGap D j ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius))
    (hgeom_cap : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
      (cross (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2 -
        DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p)
          (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2) / upperRadius ^ 2 ≤
      33 * A0 + 4)
    (hd_le1 : 1 < chainPolarSpan D 3 lf.k0)
    (hdCap_lt_max : chainPolarSpan D 3 lf.k0 < (1184 : ℝ) / 1000)
    (hdCap_lt_pi : chainPolarSpan D 3 lf.k0 < Real.pi)
    (hr0M : Q0 - 1 < scaledNormRadius D (D.boundary.owner lf.k0))
    (hr3M : Q0 - 1 < scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0)))
    (hz_lt4 : ((scaledNormRadius D (D.boundary.owner lf.k0) -
        scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0))) ^ 2 +
      2 * scaledNormRadius D (D.boundary.owner lf.k0) *
        scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0)) *
        (1 - Real.cos (chainPolarSpan D 3 lf.k0))) / 4 < 4)
    (hcap_ge_raw : (1 / 2) * scaledNormRadius D (D.boundary.owner lf.k0) *
        scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0)) *
        Real.sin (chainPolarSpan D 3 lf.k0) -
      Real.sqrt ((((scaledNormRadius D (D.boundary.owner lf.k0) -
          scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0))) ^ 2 +
        2 * scaledNormRadius D (D.boundary.owner lf.k0) *
          scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0)) *
          (1 - Real.cos (chainPolarSpan D 3 lf.k0))) / 4) *
        (4 - ((scaledNormRadius D (D.boundary.owner lf.k0) -
          scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0))) ^ 2 +
        2 * scaledNormRadius D (D.boundary.owner lf.k0) *
          scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0)) *
          (1 - Real.cos (chainPolarSpan D 3 lf.k0))) / 4)) ≤
      (cross (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2 -
        DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p)
          (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) / 2) / upperRadius ^ 2) :
    False := by
    set p0 := scaledCenter D (D.boundary.owner lf.k0)
    set pG := scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))
    set r0 := scaledNormRadius D (D.boundary.owner lf.k0)
    set r3 := scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0))
    set dCap := chainPolarSpan D 3 lf.k0
    set z := ((r0 - r3) ^ 2 + 2 * r0 * r3 * (1 - Real.cos dCap)) / 4
    set s : ℝ := (r0 + r3) / 2
    set δ : ℝ := (r0 - r3) / 2
    have hQ1 : 0 ≤ Q0 - 1 := by linarith only [Q0_gt_four]
    have hs_ge : Q0 - 1 ≤ s := by dsimp only [s]; linarith only [hr0M, hr3M]
    have hδ_le : |δ| ≤ s - (Q0 - 1) :=
      abs_le.mpr ⟨by dsimp only [s, δ]; linarith only [hr0M], by dsimp only [s, δ]; linarith only [hr3M]⟩
    have hr_prod : 2 * (Q0 - 1) * s - (Q0 - 1) ^ 2 ≤ r0 * r3 := by
      have hsq : δ ^ 2 ≤ (s - (Q0 - 1)) ^ 2 := by
        have := abs_le.mp hδ_le; nlinarith only [this.1, this.2]
      have hid : r0 * r3 = s ^ 2 - δ ^ 2 := by dsimp only [s, δ]; ring
      nlinarith only [hsq, hid]
    have hz_decomp : z = (s * Real.sin (dCap / 2)) ^ 2 + (δ * Real.cos (dCap / 2)) ^ 2 := by
      have hc : 1 - Real.cos dCap = 2 * Real.sin (dCap / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (dCap / 2)
        have hpyth := Real.sin_sq_add_cos_sq (dCap / 2)
        rw [show 2 * (dCap / 2) = dCap by ring] at h2; linarith only [h2, hpyth]
      dsimp only [z, s, δ]; rw [hc]
      have hpyth := Real.sin_sq_add_cos_sq (dCap / 2)
      calc (((r0 - r3) ^ 2 + 2 * r0 * r3 * (2 * Real.sin (dCap / 2) ^ 2)) / 4)
          = ((r0 - r3) / 2) ^ 2 * (Real.sin (dCap / 2) ^ 2 + Real.cos (dCap / 2) ^ 2) +
            ((r0 + r3) / 2) ^ 2 * Real.sin (dCap / 2) ^ 2 -
            ((r0 - r3) / 2) ^ 2 * Real.sin (dCap / 2) ^ 2 := by rw [hpyth]; ring
        _ = ((r0 + r3) / 2 * Real.sin (dCap / 2)) ^ 2 + ((r0 - r3) / 2 * Real.cos (dCap / 2)) ^ 2 := by ring
    have hsin_half_pos : 0 < Real.sin (dCap / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [hd_le1]) (by linarith only [hdCap_lt_pi, Real.pi_pos])
    have hs_sin_lt2 : s * Real.sin (dCap / 2) < 2 := by
      have hsq : (s * Real.sin (dCap / 2)) ^ 2 < 4 := by
        nlinarith only [hz_decomp, hz_lt4, sq_nonneg (δ * Real.cos (dCap / 2))]
      nlinarith only [hsq, mul_pos (by linarith only [hs_ge, Q0_gt_four] : 0 < s) hsin_half_pos]
    have hs_lt_42 : s < (4200 : ℝ) / 1000 := by
      have hsin_ge : Real.sin ((1 : ℝ) / 2) ≤ Real.sin (dCap / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
          (by linarith only [hdCap_lt_max, Real.pi_gt_three]) (by linarith only [hd_le1])
      have h42 : (2 : ℝ) < (4200 : ℝ) / 1000 * Real.sin ((1 : ℝ) / 2) := by
        have hchk : 2 * S < (FixedIv.mul (FixedIv.ofFrac 4200 1000) (FixedIv.sin (FixedIv.ofFrac 1 2))).lo := by
          decide +kernel
        have hC := FixedIv.mul_contains (FixedIv.ofFrac_contains (num := 4200) (den := 1000) (by decide))
          (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 1) (den := 2) (by decide)))
        push_cast at hC
        have hdiv : ((2 * S : Int) : ℝ) / (S : ℝ) <
            ((FixedIv.mul (FixedIv.ofFrac 4200 1000) (FixedIv.sin (FixedIv.ofFrac 1 2))).lo : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (Int.cast_lt.mpr hchk) S_pos_real
        have hL : ((2 * S : Int) : ℝ) / (S : ℝ) = 2 := by
          push_cast; exact mul_div_cancel_right₀ 2 S_ne_zero_real
        rw [hL] at hdiv; exact lt_of_lt_of_le hdiv hC.1
      nlinarith only [hs_sin_lt2, hsin_ge, h42, hs_ge, Q0_gt_four]
    have hs_gt_3586 : (3586 : ℝ) / 1000 < s := by
      have hchk : (FixedIv.ofFrac 3586 1000).hi < (FixedIv.sub q30Iv FixedIv.one).lo := by decide +kernel
      exact lt_of_lt_of_le (fixedIv_lt_b16 (FixedIv.ofFrac_contains (num := 3586) (den := 1000) (by decide))
        (FixedIv.sub_contains q30Iv_contains FixedIv.one_contains) hchk) hs_ge
    let jb : Fin D.B := ownerStep D 3 lf.k0
    let ja : Fin D.B := ownerStep D 15 lf.k0
    have hj_ne : ja ≠ jb := fun h => by
      have h' := h; dsimp only [ja, jb] at h'
      rw [ownerStep_eq_boundaryShift_b16, ownerStep_eq_boundaryShift_b16] at h'
      have := (boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h'; omega
    have hj_in_rem : ∀ t : Nat, 3 ≤ t → t < 16 → ownerStep D t lf.k0 ∈ remE := fun t h3 h16 => by
      rw [hremE_def]; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
      rw [hfanE_def] at hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      rw [ownerStep_eq_boundaryShift_b16, ownerStep_eq_boundaryShift_b16] at hj
      have := (boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp hj; omega
    have hjb_rem : jb ∈ remE := hj_in_rem 3 (by decide) (by decide)
    have hja_rem : ja ∈ remE := hj_in_rem 15 (by decide) (by decide)
    let rem11 : Finset (Fin D.B) := remE \ {ja, jb}
    have hrem11_card : rem11.card = 11 := by
      have hsub : ({ja, jb} : Finset (Fin D.B)) ⊆ remE := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      unfold rem11; rw [Finset.card_sdiff_of_subset hsub, hremE_card, Finset.card_pair hj_ne]
    have hgap_ja : scaledPolarGap D ja ≤
        (136 : ℝ) / 1000 + (351 : ℝ) / 1000 * (r0 - (375 : ℝ) / 100) + Real.arcsin upperRadius := by
      have hnext : D.boundary.next ja = lf.k0 := by
        have hja : ja = ⟨(lf.k0.val + 15) % D.B, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [ja]; rw [ownerStep_eq_boundaryShift_b16]; rfl
        rw [hja]; apply Fin.ext
        have hlt : lf.k0.val < D.B := lf.k0.isLt
        let idx : Fin D.boundary.count := ⟨(lf.k0.val + 15) % D.B, Nat.mod_lt _ (by omega)⟩
        change (D.boundary.next idx).val = lf.k0.val
        have hlt16 : lf.k0.val < 16 := hB16 ▸ hlt
        by_cases h0 : lf.k0.val = 0
        · rw [D.boundary.next_val_of_last idx (by
            change (lf.k0.val + 15) % D.B + 1 = D.B; rw [h0, hB16])]
          exact h0.symm
        · rw [D.boundary.next_val_of_lt idx (by
            change (lf.k0.val + 15) % D.B + 1 < D.B
            have : (lf.k0.val + 15) % 16 + 1 < 16 := by omega
            simpa only [hB16] using this)]
          change (lf.k0.val + 15) % D.B + 1 = lf.k0.val
          have : (lf.k0.val + 15) % 16 + 1 = lf.k0.val := by omega
          simpa only [hB16] using this
      have hb3 := (lemma_B3_scaled D hT.1 ja).2; rw [hnext] at hb3
      have h1 := (scaledFootprintHalfAngle_mem D hT.1 ja).2; rw [alphaMax_Q0_eq] at h1
      have h2 := betaOfS_linear_le_b16 hr0M.le; rw [betaOfS_scaledNormRadius D hT.1 lf.k0] at h2
      linarith only [hb3, h1, h2]
    have hgap_jb : scaledPolarGap D jb ≤
        (136 : ℝ) / 1000 + (351 : ℝ) / 1000 * (r3 - (375 : ℝ) / 100) + Real.arcsin upperRadius := by
      have hb3 := (lemma_B3_scaled D hT.1 jb).2
      have h1 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next jb)).2; rw [alphaMax_Q0_eq] at h1
      have h2 := betaOfS_linear_le_b16 hr3M.le; rw [betaOfS_scaledNormRadius D hT.1 jb] at h2
      linarith only [hb3, h1, h2]
    set sAB : ℝ := scaledPolarGap D ja + scaledPolarGap D jb
    have hsAB_le : sAB ≤ 2 * ((136 : ℝ) / 1000 + (351 : ℝ) / 1000 * (s - (375 : ℝ) / 100)) +
        2 * Real.arcsin upperRadius := by dsimp only [sAB, s]; linarith only [hgap_ja, hgap_jb]
    have hsum11 : (∑ j ∈ rem11, scaledPolarGap D j) = 2 * Real.pi - dCap - sAB := by
      have hsub : ({ja, jb} : Finset (Fin D.B)) ⊆ remE := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have hsp := Finset.sum_sdiff hsub (f := scaledPolarGap D)
      rw [Finset.sum_pair hj_ne, hrem_sum] at hsp; change (∑ j ∈ rem11, _) + _ = _ at hsp
      dsimp only [sAB]; linarith only [hsp]
    set d11 : ℝ := (2 * Real.pi - dCap - sAB) / 11
    have hj_sec : 2 * threeEdgeH upperRadius (sAB / 2) + 11 * threeEdgeH upperRadius d11 ≤
        (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
      have hsub : ({ja, jb} : Finset (Fin D.B)) ⊆ remE := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have h2 : 2 * threeEdgeH upperRadius (sAB / 2) ≤
          threeEdgeH upperRadius (scaledPolarGap D ja) + threeEdgeH upperRadius (scaledPolarGap D jb) := by
        have h := threeEdgeH_convexOn.2 (hgap_mem ja) (hgap_mem jb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h; rw [show (1 / 2 : ℝ) * scaledPolarGap D ja + (1 / 2 : ℝ) * scaledPolarGap D jb = sAB / 2 by
          dsimp only [sAB]; ring] at h; linarith only [h]
      have h11 : 11 * threeEdgeH upperRadius d11 ≤ ∑ j ∈ rem11, threeEdgeH upperRadius (scaledPolarGap D j) := by
        have hj := threeEdgeH_convexOn.map_sum_le (t := rem11) (w := fun _ => (1 : ℝ) / 11)
          (p := scaledPolarGap D) (fun _ _ => by norm_num)
          (by rw [Finset.sum_const, nsmul_eq_mul, hrem11_card]; norm_num)
          (fun j _ => hgap_mem j)
        have harg : (∑ j ∈ rem11, (1 / 11 : ℝ) • scaledPolarGap D j) = d11 := by
          have h1 : (∑ j ∈ rem11, (1 / 11 : ℝ) • scaledPolarGap D j) =
              (1 / 11 : ℝ) * ∑ j ∈ rem11, scaledPolarGap D j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _
          rw [h1, hsum11]; dsimp only [d11]; ring
        rw [harg] at hj
        have hjR : (∑ j ∈ rem11, (1 / 11 : ℝ) • threeEdgeH upperRadius (scaledPolarGap D j)) =
            (1 / 11 : ℝ) * ∑ j ∈ rem11, threeEdgeH upperRadius (scaledPolarGap D j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _
        rw [hjR] at hj; linarith only [hj]
      have hsplit : (∑ j ∈ remE, threeEdgeH upperRadius (scaledPolarGap D j)) =
          threeEdgeH upperRadius (scaledPolarGap D ja) + threeEdgeH upperRadius (scaledPolarGap D jb) +
          ∑ j ∈ rem11, threeEdgeH upperRadius (scaledPolarGap D j) := by
        have hsd := Finset.sum_sdiff hsub (f := fun j => threeEdgeH upperRadius (scaledPolarGap D j))
        rw [Finset.sum_pair hj_ne] at hsd; change (∑ j ∈ rem11, _) + _ = _ at hsd; linarith only [hsd]
      rw [Finset.sum_div]
      exact (show 2 * threeEdgeH upperRadius (sAB / 2) + 11 * threeEdgeH upperRadius d11 ≤
          ∑ j ∈ remE, threeEdgeH upperRadius (scaledPolarGap D j) by
        linarith only [h2, h11, hsplit]).trans
        (Finset.sum_le_sum fun j _ => threeEdgeH_le_scaledSectorArea D hT.1 j)
    obtain ⟨tLoN, tHiN, sLoN, sHiN, htLo1, hsLo1, htLo_le, hdCap_le_tHi, hsLo_le, hs_le_sHi, hBoxOk⟩ :=
      d5f4Sub_exists (d := 6) (tLo := 1000) (tHi := 1184) (sLo := 3586) (sHi := 4200)
        (t := dCap) (s := s) d5f4Grid_ok (le_refl 1000) (le_refl 3586)
        (by norm_num; linarith only [hd_le1]) (by norm_num; linarith only [hdCap_lt_max])
        (by norm_num; linarith only [hs_gt_3586]) (by norm_num; linarith only [hs_lt_42])
    set tLoIv := FixedIv.ofFrac tLoN 1000
    set tHiIv := FixedIv.ofFrac tHiN 1000
    set sLoIv := FixedIv.ofFrac sLoN 1000
    set sHiIv := FixedIv.ofFrac sHiN 1000
    have htLoC : tLoIv.Contains ((tLoN : ℝ) / 1000) := FixedIv.ofFrac_contains (den := 1000) (by decide)
    have htHiC : tHiIv.Contains ((tHiN : ℝ) / 1000) := FixedIv.ofFrac_contains (den := 1000) (by decide)
    have hsLoC : sLoIv.Contains ((sLoN : ℝ) / 1000) := FixedIv.ofFrac_contains (den := 1000) (by decide)
    have hsHiC : sHiIv.Contains ((sHiN : ℝ) / 1000) := FixedIv.ofFrac_contains (den := 1000) (by decide)
    set sLoSinIv := FixedIv.mul sLoIv (FixedIv.sin (FixedIv.divPosInt tLoIv 2))
    have hsLoSinC : sLoSinIv.Contains (((sLoN : ℝ) / 1000) * Real.sin ((tLoN : ℝ) / 1000 / 2)) :=
      FixedIv.mul_contains hsLoC (FixedIv.sin_contains (by
        have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) htLoC
        simpa only [Int.cast_ofNat] using h))
    have htLo_pos : (0 : ℝ) < (tLoN : ℝ) / 1000 := by
      have h2 : (1 : ℝ) ≤ (tLoN : ℝ) / 1000 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]; exact_mod_cast htLo1
      linarith only [h2]
    have hsLo_pos : (0 : ℝ) < (sLoN : ℝ) / 1000 := by
      have h2 : (3586 : ℝ) / 1000 ≤ (sLoN : ℝ) / 1000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsLo1) (by norm_num)
      linarith only [h2]
    have hsSin_le : ((sLoN : ℝ) / 1000) * Real.sin ((tLoN : ℝ) / 1000 / 2) ≤ s * Real.sin (dCap / 2) :=
      mul_le_mul hsLo_le
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos, htLo_pos])
          (by linarith only [hdCap_lt_max, Real.pi_gt_three]) (by linarith only [htLo_le]))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [htLo_pos]) (by linarith only [hdCap_lt_max, Real.pi_gt_three, htLo_le]))
        (by linarith only [hs_ge, Q0_gt_four])
    unfold checkD5F4Box at hBoxOk
    dsimp only at hBoxOk
    by_cases hskip : decide (2 * S < sLoSinIv.lo) = true
    · exfalso
      have hdiv : ((2 * S : Int) : ℝ) / (S : ℝ) < (sLoSinIv.lo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr (of_decide_eq_true hskip)) S_pos_real
      have hL : ((2 * S : Int) : ℝ) / (S : ℝ) = 2 := by
        push_cast; exact mul_div_cancel_right₀ 2 S_ne_zero_real
      rw [hL] at hdiv
      have h2lt : (2 : ℝ) < ((sLoN : ℝ) / 1000) * Real.sin ((tLoN : ℝ) / 1000 / 2) :=
        lt_of_lt_of_le hdiv hsLoSinC.1
      linarith only [h2lt, hsSin_le, hs_sin_lt2]
    · rw [ite_eq_right hskip] at hBoxOk
      set rMinIv := FixedIv.sub q30Iv FixedIv.one
      set zLoIv := FixedIv.sq sLoSinIv
      set pLoIv := FixedIv.sub (FixedIv.mul (FixedIv.scaleInt 2 rMinIv) sLoIv) (FixedIv.sq rMinIv)
      set twoAlpha := FixedIv.scaleInt 2 alpha30Iv
      set rhsIv := FixedIv.add (FixedIv.scaleInt 33 a0Iv) (FixedIv.ofInt 4)
      set capHiIv := FixedIv.add (FixedIv.scaleInt 2 (FixedIv.add (FixedIv.ofFrac 136 1000)
        (FixedIv.mul (FixedIv.ofFrac 351 1000) (FixedIv.sub sHiIv (FixedIv.ofFrac 375 100))))) twoAlpha
      set dEqIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tHiIv) 13
      set cPtIv := FixedIv.point capHiIv.hi
      cases hrt : FixedIv.sqrt (FixedIv.mul zLoIv (FixedIv.sub (FixedIv.ofInt 4) zLoIv)) with
      | none => rw [hrt] at hBoxOk; cases hBoxOk
      | some rtIv =>
        rw [hrt] at hBoxOk; dsimp only at hBoxOk
        set zLoV : ℝ := (((sLoN : ℝ) / 1000) * Real.sin ((tLoN : ℝ) / 1000 / 2)) ^ 2
        set pLoV : ℝ := 2 * (Q0 - 1) * ((sLoN : ℝ) / 1000) - (Q0 - 1) ^ 2
        have hzLoC : zLoIv.Contains zLoV := FixedIv.sq_contains hsLoSinC
        have hpLoC : pLoIv.Contains pLoV := by
          have hrMinC := FixedIv.sub_contains q30Iv_contains FixedIv.one_contains
          have h2r := FixedIv.scaleInt_contains 2 hrMinC
          have h1 := FixedIv.mul_contains h2r hsLoC
          have h2 := FixedIv.sq_contains hrMinC
          have h := FixedIv.sub_contains h1 h2
          convert h using 1
        have hcapHiC : capHiIv.Contains
            (2 * ((136 : ℝ) / 1000 + (351 : ℝ) / 1000 * ((sHiN : ℝ) / 1000 - (375 : ℝ) / 100)) +
              2 * Real.arcsin upperRadius) := by
          have h := FixedIv.add_contains
            (FixedIv.scaleInt_contains 2 (FixedIv.add_contains
              (FixedIv.ofFrac_contains (num := 136) (den := 1000) (by decide))
              (FixedIv.mul_contains (FixedIv.ofFrac_contains (num := 351) (den := 1000) (by decide))
                (FixedIv.sub_contains hsHiC (FixedIv.ofFrac_contains (num := 375) (den := 100) (by decide))))))
            (FixedIv.scaleInt_contains 2 alpha30Iv_contains)
          convert h using 1
        have hsAB_le_cPt : sAB ≤ (capHiIv.hi : ℝ) / (S : ℝ) :=
          le_trans (by linarith only [hsAB_le, hs_le_sHi]) hcapHiC.2
        have hrtC : rtIv.Contains (Real.sqrt (zLoV * (4 - zLoV))) :=
          (FixedIv.sqrt_contains hrt (FixedIv.mul_contains hzLoC
            (FixedIv.sub_contains (FixedIv.ofInt_contains 4) hzLoC))).1
        have heLoC : (FixedIv.sub (FixedIv.mul (FixedIv.divPosInt pLoIv 2) (FixedIv.sin tLoIv)) rtIv).Contains
            ((pLoV / 2) * Real.sin ((tLoN : ℝ) / 1000) - Real.sqrt (zLoV * (4 - zLoV))) :=
          FixedIv.sub_contains
            (FixedIv.mul_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hpLoC)
              (FixedIv.sin_contains htLoC)) hrtC
        have hrhsC : rhsIv.Contains (33 * A0 + 4) := by
          have h := FixedIv.add_contains (scaleNat_contains_b16 33 a0Iv_contains) (FixedIv.ofInt_contains 4)
          simpa only [Nat.cast_ofNat, Int.cast_ofNat] using h
        have hcommon_e : ∀ (hBase : decide (0 < pLoIv.lo ∧ 0 < (FixedIv.sin tLoIv).lo ∧
            tHiIv.hi < FixedIv.halfPi.lo ∧ 2 * S < zLoIv.lo ∧ zLoIv.hi < 4 * S) = true),
            (pLoV / 2) * Real.sin ((tLoN : ℝ) / 1000) - Real.sqrt (zLoV * (4 - zLoV)) ≤
              (cross p0 pG / 2 - DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG / 2) / upperRadius ^ 2 := by
          intro hBase
          simp only [decide_eq_true_eq] at hBase
          have hpLo_pos : 0 < pLoV := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hBase.1) S_pos_real) hpLoC.1
          have hsinLo_pos : 0 < Real.sin ((tLoN : ℝ) / 1000) :=
            lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hBase.2.1) S_pos_real) (FixedIv.sin_contains htLoC).1
          have htHi_lt_hp : (tHiN : ℝ) / 1000 < Real.pi / 2 :=
            fixedIv_lt_b16 htHiC FixedIv.halfPi_contains hBase.2.2.1
          have hzLo_gt2 : 2 < zLoV := by
            have hdiv : ((2 * S : Int) : ℝ) / (S : ℝ) < (zLoIv.lo : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (Int.cast_lt.mpr hBase.2.2.2.1) S_pos_real
            have hL : ((2 * S : Int) : ℝ) / (S : ℝ) = 2 := by
              push_cast; exact mul_div_cancel_right₀ 2 S_ne_zero_real
            rw [hL] at hdiv; exact lt_of_lt_of_le hdiv hzLoC.1
          have hzLo_le_z : zLoV ≤ z := by
            have hnn : 0 ≤ ((sLoN : ℝ) / 1000) * Real.sin ((tLoN : ℝ) / 1000 / 2) :=
              mul_nonneg hsLo_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [htLo_pos])
                (by linarith only [hdCap_lt_pi, htLo_le, Real.pi_pos]))
            have h1 : zLoV ≤ (s * Real.sin (dCap / 2)) ^ 2 :=
              sq_le_sq' (by nlinarith only [hsSin_le, hnn]) hsSin_le
            linarith only [hz_decomp, h1, sq_nonneg (δ * Real.cos (dCap / 2))]
          have hpLo_le_prod : pLoV ≤ r0 * r3 := by
            have : pLoV ≤ 2 * (Q0 - 1) * s - (Q0 - 1) ^ 2 := by dsimp only [pLoV]; nlinarith only [hsLo_le, hQ1]
            exact this.trans hr_prod
          have hsin_mono : Real.sin ((tLoN : ℝ) / 1000) ≤ Real.sin dCap :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos, htLo_pos])
              (by linarith only [hdCap_le_tHi, htHi_lt_hp]) htLo_le
          have hsqrt_mono : Real.sqrt (z * (4 - z)) ≤ Real.sqrt (zLoV * (4 - zLoV)) :=
            Real.sqrt_le_sqrt (by nlinarith only [hzLo_gt2, hzLo_le_z, hz_lt4])
          have hmul_le : (pLoV / 2) * Real.sin ((tLoN : ℝ) / 1000) ≤ (1 / 2) * r0 * r3 * Real.sin dCap := by
            have h1 : (pLoV / 2) * Real.sin ((tLoN : ℝ) / 1000) ≤ (r0 * r3 / 2) * Real.sin dCap :=
              mul_le_mul (by linarith only [hpLo_le_prod]) hsin_mono hsinLo_pos.le (by linarith only [hpLo_pos, hpLo_le_prod])
            linarith only [h1]
          linarith only [hcap_ge_raw, hmul_le, hsqrt_mono]
        have htwoA_C : twoAlpha.Contains (2 * Real.arcsin upperRadius) := by
          simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
        have hdEqC : dEqIv.Contains ((2 * Real.pi - (tHiN : ℝ) / 1000) / 13) := by
          simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 13)
            (FixedIv.sub_contains FixedIv.twoPi_contains htHiC)
        by_cases hbranch : decide (capHiIv.hi ≤ 2 * dEqIv.lo) = true
        · rw [ite_eq_left hbranch] at hBoxOk
          set x1Iv := FixedIv.divPosInt cPtIv 2
          set x2Iv := FixedIv.divPosInt (FixedIv.sub (FixedIv.sub FixedIv.twoPi tHiIv) cPtIv) 11
          cases ho1 : ownerFnIv q30Iv x1Iv with
          | none => rw [ho1] at hBoxOk; cases hBoxOk
          | some q1 =>
            rcases q1 with ⟨_, _, hv1Iv, hp1Iv⟩
            cases ho2 : ownerFnIv q30Iv x2Iv with
            | none => rw [ho1, ho2] at hBoxOk; cases hBoxOk
            | some q2 =>
              rcases q2 with ⟨_, _, hv2Iv, hp2Iv⟩
              rw [ho1, ho2] at hBoxOk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hBoxOk
              obtain ⟨hBase, hx1Pos, hx12, hx2Lt, hhp1Nn, hhp12, hWin⟩ := hBoxOk
              set cPtV : ℝ := (capHiIv.hi : ℝ) / (S : ℝ)
              set x1V : ℝ := cPtV / 2
              set x2V : ℝ := (2 * Real.pi - (tHiN : ℝ) / 1000 - cPtV) / 11
              have hcPtC : cPtIv.Contains cPtV := FixedIv.point_contains capHiIv.hi
              have hx1C : x1Iv.Contains x1V := by
                simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hcPtC
              have hx2C : x2Iv.Contains x2V := by
                simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 11)
                  (FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains htHiC) hcPtC)
              have hx1_pos : 0 < x1V := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hx1Pos) S_pos_real) hx1C.1
              have hx1_le_x2 : x1V ≤ x2V := le_trans hx1C.2 <|
                le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hx12) S_pos_real.le) hx2C.1
              have hx2_lt : x2V < 2 * Real.arcsin upperRadius := fixedIv_lt_b16 hx2C htwoA_C hx2Lt
              obtain ⟨_, _, hhv1C, hhp1C, _⟩ := ownerFnIv_sound ho1 hx1C
              obtain ⟨_, _, hhv2C, hhp2C, _⟩ := ownerFnIv_sound ho2 hx2C
              have hsAB_mem : sAB / 2 ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) :=
                ⟨by linarith only [(hgap_mem ja).1, (hgap_mem jb).1],
                 by linarith only [(hgap_mem ja).2, (hgap_mem jb).2]⟩
              have hd11_mem : d11 ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) := by
                have hlo : 0 ≤ ∑ j ∈ rem11, scaledPolarGap D j := Finset.sum_nonneg fun j _ => (hgap_mem j).1
                have hhi : ∑ j ∈ rem11, scaledPolarGap D j ≤ 11 * (2 * Real.arcsin upperRadius) := by
                  calc _ ≤ ∑ _j ∈ rem11, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => (hgap_mem j).2
                    _ = 11 * (2 * Real.arcsin upperRadius) := by rw [Finset.sum_const, nsmul_eq_mul, hrem11_card]; norm_num
                rw [hsum11] at hlo hhi; exact ⟨by dsimp only [d11]; linarith only [hlo], by dsimp only [d11]; linarith only [hhi]⟩
              have htan1 := threeEdgeH_tangent_le_b16 hx1_pos (lt_of_le_of_lt hx1_le_x2 hx2_lt) hsAB_mem
              have htan2 := threeEdgeH_tangent_le_b16 (lt_of_lt_of_le hx1_pos hx1_le_x2) hx2_lt hd11_mem
              set sl1 := (1 / 2) * radialRho upperRadius (x1V / 2) ^ 2 *
                (Real.cos x1V + Real.sin x1V * radialLogDeriv upperRadius (x1V / 2))
              set sl2 := (1 / 2) * radialRho upperRadius (x2V / 2) ^ 2 *
                (Real.cos x2V + Real.sin x2V * radialLogDeriv upperRadius (x2V / 2))
              have hsl1_nn : 0 ≤ sl1 := by
                have h : (0 : ℝ) ≤ (hp1Iv.lo : ℝ) / (S : ℝ) :=
                  div_nonneg (by exact_mod_cast hhp1Nn) S_pos_real.le
                have hc : radialLogDeriv upperRadius (x1V / 2) * Real.sin x1V + Real.cos x1V =
                    Real.cos x1V + Real.sin x1V * radialLogDeriv upperRadius (x1V / 2) := by ring
                rw [hc] at hhp1C; exact h.trans hhp1C.1
              have hsl1_le2 : sl1 ≤ sl2 := by
                have h := div_le_div_of_nonneg_right (Int.cast_le.mpr hhp12) S_pos_real.le
                have hc1 : radialLogDeriv upperRadius (x1V / 2) * Real.sin x1V + Real.cos x1V =
                    Real.cos x1V + Real.sin x1V * radialLogDeriv upperRadius (x1V / 2) := by ring
                have hc2 : radialLogDeriv upperRadius (x2V / 2) * Real.sin x2V + Real.cos x2V =
                    Real.cos x2V + Real.sin x2V * radialLogDeriv upperRadius (x2V / 2) := by ring
                rw [hc1] at hhp1C; rw [hc2] at hhp2C
                exact (hhp1C.2.trans h).trans hhp2C.1
              have hsl2_nn : 0 ≤ sl2 := hsl1_nn.trans hsl1_le2
              have hrem_lb : 2 * threeEdgeH upperRadius x1V + 11 * threeEdgeH upperRadius x2V ≤
                  2 * threeEdgeH upperRadius (sAB / 2) + 11 * threeEdgeH upperRadius d11 := by
                have hbal : 2 * x1V - sAB ≤ 11 * (d11 - x2V) := by
                  dsimp only [d11, x1V, x2V]; linarith only [hdCap_le_tHi]
                have hposA : 0 ≤ 2 * x1V - sAB := by dsimp only [x1V]; linarith only [hsAB_le_cPt]
                have hm1 := mul_le_mul_of_nonneg_right hsl1_le2 hposA
                have hm2 := mul_le_mul_of_nonneg_left hbal hsl2_nn
                linarith only [htan1, htan2, hm1, hm2]
              have hstrict := fixedIv_lt_b16 hrhsC
                (FixedIv.add_contains
                  (FixedIv.add_contains (scaleNat_contains_b16 2 hhv1C) (scaleNat_contains_b16 11 hhv2C))
                  heLoC) hWin
              have he := hcommon_e (decide_eq_true hBase)
              norm_num at hstrict; linarith only [hgeom_cap, hj_sec, hrem_lb, he, hstrict]
        · rw [ite_eq_right hbranch] at hBoxOk
          cases ho : ownerFnIv q30Iv dEqIv with
          | none => rw [ho] at hBoxOk; cases hBoxOk
          | some q =>
            rcases q with ⟨_, _, hvIv, hpIv⟩
            rw [ho] at hBoxOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hBoxOk
            obtain ⟨hBase, hdPos, hdLt, hhpNn, hWin⟩ := hBoxOk
            set xV : ℝ := (2 * Real.pi - (tHiN : ℝ) / 1000) / 13
            have hx_pos : 0 < xV := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hdPos) S_pos_real) hdEqC.1
            have hx_lt : xV < 2 * Real.arcsin upperRadius := fixedIv_lt_b16 hdEqC htwoA_C hdLt
            obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound ho hdEqC
            set dAvg : ℝ := (2 * Real.pi - dCap) / 13
            have hdAvg_mem : dAvg ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) := by
              refine ⟨div_nonneg (by linarith only [hdCap_lt_pi, Real.pi_pos]) (by norm_num), ?_⟩
              have : ∑ j ∈ remE, scaledPolarGap D j ≤ 13 * (2 * Real.arcsin upperRadius) := by
                calc _ ≤ ∑ _j ∈ remE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => (hgap_mem j).2
                  _ = 13 * (2 * Real.arcsin upperRadius) := by rw [Finset.sum_const, nsmul_eq_mul, hremE_card]; norm_num
              rw [hrem_sum] at this; dsimp only [dAvg]; linarith only [this]
            have hj13 : 13 * threeEdgeH upperRadius dAvg ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
              have hj := threeEdgeH_convexOn.map_sum_le (t := remE) (w := fun _ => (1 : ℝ) / 13)
                (p := scaledPolarGap D) (fun _ _ => by norm_num)
                (by rw [Finset.sum_const, nsmul_eq_mul, hremE_card]; norm_num)
                (fun j _ => hgap_mem j)
              have harg : (∑ j ∈ remE, (1 / 13 : ℝ) • scaledPolarGap D j) = dAvg := by
                have h1 : (∑ j ∈ remE, (1 / 13 : ℝ) • scaledPolarGap D j) =
                    (1 / 13 : ℝ) * ∑ j ∈ remE, scaledPolarGap D j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _
                rw [h1, hrem_sum]; dsimp only [dAvg]; ring
              rw [harg] at hj
              have hjR : (∑ j ∈ remE, (1 / 13 : ℝ) • threeEdgeH upperRadius (scaledPolarGap D j)) =
                  (1 / 13 : ℝ) * ∑ j ∈ remE, threeEdgeH upperRadius (scaledPolarGap D j) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _
              rw [hjR] at hj
              rw [Finset.sum_div]
              exact (by linarith only [hj] : 13 * threeEdgeH upperRadius dAvg ≤ _).trans
                (Finset.sum_le_sum fun j _ => threeEdgeH_le_scaledSectorArea D hT.1 j)
            have htan := threeEdgeH_tangent_le_b16 hx_pos hx_lt hdAvg_mem
            have hsl_nn : 0 ≤ (1 / 2) * radialRho upperRadius (xV / 2) ^ 2 *
                (Real.cos xV + Real.sin xV * radialLogDeriv upperRadius (xV / 2)) := by
              have h : (0 : ℝ) ≤ (hpIv.lo : ℝ) / (S : ℝ) :=
                div_nonneg (by exact_mod_cast hhpNn) S_pos_real.le
              have hc : radialLogDeriv upperRadius (xV / 2) * Real.sin xV + Real.cos xV =
                  Real.cos xV + Real.sin xV * radialLogDeriv upperRadius (xV / 2) := by ring
              rw [hc] at hhpC; exact h.trans hhpC.1
            have hrem_lb : 13 * threeEdgeH upperRadius xV ≤ 13 * threeEdgeH upperRadius dAvg := by
              have hm := mul_le_mul_of_nonneg_left
                (show 0 ≤ dAvg - xV by dsimp only [dAvg, xV]; linarith only [hdCap_le_tHi]) hsl_nn
              linarith only [htan, hm]
            have hstrict := fixedIv_lt_b16 hrhsC (FixedIv.add_contains (scaleNat_contains_b16 13 hhvC) heLoC) hWin
            have he := hcommon_e (decide_eq_true hBase)
            norm_num at hstrict; linarith only [hgeom_cap, hj13, hrem_lb, he, hstrict]

/-- **Unconditional exclusion of `B = 16, d = 5, f_DDD = 4, a = 1, cm4Deg5`**
(zero extra hypotheses — works regardless of `c2`!). -/
theorem b16_cm4Deg5_d5_f4_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (hd5 : deepCount D = 5) (hf4 : (dddFaces D).card = 4)
    (lf : PhysicalLeaf3Step D) (_hfan3 : fanDegree D lf.x = 3)
    (hdCap_gt : (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0) : False := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  obtain ⟨w, hwD, hwDeg4, _⟩ := exists_interior_deg4_ddd_of_d5_f4 D hT hConn hd5 hf4
  obtain ⟨_, _, hS4_def⟩ := deg4_star_deficit_lower D (DeepSites_subset_interior D hwD) hwDeg4
  let S4 : Finset D.Face := Finset.univ.filter fun f => w ∈ f.val
  have hDisjS4 : Disjoint S4 lf.faces := by
    rw [Finset.disjoint_left]; intro f hf4M hfL
    have hwF : w ∈ f.val := (Finset.mem_filter.mp hf4M).2
    have hwSub := lf.hSub f hfL hwF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwSub
    have hnotSh : ∀ u ∈ ShellSites D, w ≠ u := fun u hu h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) hu (h ▸ hwD)
    have hnotB : ∀ k : Fin D.B, w ≠ D.boundary.owner k := fun k h =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp (DeepSites_subset_interior D hwD)
        (h ▸ D.boundary.owner_boundary k)
    rcases hwSub with hp | hx | h0 | h1 | h2 | h3
    · have hpS : lf.p ∈ ShellSites D := by
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_ShellSites_iff]
        exact ⟨lf.p_int, D.boundary.owner lf.k0, D.boundary.owner_boundary lf.k0,
          adjacent_of_face D lf.f1 lf.sites_distinct.1
            (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
      exact hnotSh lf.p hpS hp
    · exact hnotSh lf.x lf.x_shell hx
    · exact hnotB _ h0
    · exact hnotB _ h1
    · exact hnotB _ h2
    · exact hnotB _ h3
  have hS4_sub : S4 ⊆ Finset.univ \ lf.faces := fun f hf =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hDisjS4 hf⟩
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
  have htel := leaf_arc_tel_b16 D lf.k0 (by omega : 3 < D.B) lf.p_int lf.faces hDir'
  let fanE : Finset (Fin D.B) := Finset.univ.image fun j : Fin 3 => ownerStep D j.val lf.k0
  let remE : Finset (Fin D.B) := Finset.univ \ fanE
  have hinj_e : Set.InjOn (fun j : Fin 3 => ownerStep D j.val lf.k0)
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := fun i _ j _ h => by
    dsimp only at h; rw [ownerStep_eq_boundaryShift_b16, ownerStep_eq_boundaryShift_b16] at h
    exact Fin.ext ((boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h)
  have hfanE_card : fanE.card = 3 := by
    unfold fanE; rw [Finset.card_image_of_injOn hinj_e]; simp
  have hremE_card : remE.card = 13 := by
    unfold remE
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hfanE_card]; omega
  have heul := face_count_euler D
  have hF_rem_card : (Finset.univ \ lf.faces : Finset D.Face).card = 37 := by
    have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, lf.hCard]
    omega
  set p0 := scaledCenter D (D.boundary.owner lf.k0)
  set pG := scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))
  set r0 := scaledNormRadius D (D.boundary.owner lf.k0)
  set r3 := scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0))
  set dCap := chainPolarSpan D 3 lf.k0
  have hr0 := lemma_B1_radial_band D hT.1 lf.k0
  have hr3 := lemma_B1_radial_band D hT.1 (ownerStep D 3 lf.k0)
  have hr0M : Q0 - 1 < r0 := by dsimp only [r0]; have := hr0.1; unfold M0 at this; linarith only [this]
  have hr3M : Q0 - 1 < r3 := by dsimp only [r3]; have := hr3.1; unfold M0 at this; linarith only [this]
  have hgeom_cap : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
      (cross p0 pG / 2 - DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG / 2) / upperRadius ^ 2 ≤
      33 * A0 + 4 := by
    have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
      ext z; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
    have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ lf.faces) ∪ lf.faces := by
      ext z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
    have hsec_fan : (∑ j ∈ fanE, scaledSectorArea D j) =
        ∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val lf.k0) := by
      unfold fanE; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
    have hdiff_eq : (∑ j ∈ remE, scaledSectorArea D j) +
        (cross p0 pG / 2 - DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG / 2) =
        ∑ f ∈ Finset.univ \ lf.faces, scaledFaceArea D f := by
      have hB5 := lemma_B5_area_telescoping D
      rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hsec_fan] at hB5
      rw [hpartF, Finset.sum_union disjoint_sdiff_self_left] at hB5
      linarith only [hB5, htel]
    rw [← add_div, hdiff_eq, Finset.sum_div]
    have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
    have h1 : (∑ f ∈ Finset.univ \ lf.faces, scaledFaceArea D f / upperRadius ^ 2) ≤
        ∑ f ∈ Finset.univ \ lf.faces, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho ^ 2) :=
      Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt D hT.1 f).le
    have hdef_eq : ∀ f : D.Face,
        A0 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho ^ 2 =
        (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) / D.rho ^ 2 :=
      fun f => by rw [sub_div, mul_div_cancel_right₀ A0 hρ2.ne']
    have h2 : 4 * A0 - 4 ≤
        ∑ f ∈ Finset.univ \ lf.faces, (A0 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho ^ 2) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun f => A0 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho ^ 2)
        hS4_sub fun f _ _ => by
          rw [hdef_eq f]
          exact div_nonneg (face_deficit_nonneg D.normalizedCover f) hρ2.le
      have hS4_eq : (∑ f ∈ S4, (A0 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho ^ 2)) =
          (∑ f ∈ S4, (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)) / D.rho ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => hdef_eq f
      rw [hS4_eq] at hsub
      exact (show 4 * A0 - 4 ≤ _ by rw [le_div_iff₀ hρ2]; exact hS4_def).trans hsub
    have hsum37 : (∑ f ∈ Finset.univ \ lf.faces,
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho ^ 2)) +
        (∑ f ∈ Finset.univ \ lf.faces,
          (A0 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho ^ 2)) = 37 * A0 := by
      rw [← Finset.sum_add_distrib]
      have : (∑ _f ∈ Finset.univ \ lf.faces, A0) = 37 * A0 := by
        rw [Finset.sum_const, nsmul_eq_mul, hF_rem_card]; norm_num
      convert this using 1; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [h1, h2, hsum37]
  have hrem_sum : (∑ j ∈ remE, scaledPolarGap D j) = 2 * Real.pi - dCap := by
    have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
      ext z; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
    have hfan_sum : (∑ j ∈ fanE, scaledPolarGap D j) = dCap := by
      unfold fanE dCap chainPolarSpan; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hfan_sum] at h2pi; linarith
  have hgap_mem : ∀ j : Fin D.B, scaledPolarGap D j ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) :=
    fun j => ⟨((lemma_B4_ccw_order D hT.1).2.2.1 j).le, by
      have hb3 := (lemma_B3_scaled D hT.1 j).2
      have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
      have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
      rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]⟩
  have hdCap_lt_pi : dCap < Real.pi := by
    have h1 : dCap ≤ 6 * Real.arcsin upperRadius := by
      calc dCap = ∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0) := rfl
        _ ≤ ∑ _j : Fin 3, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => (hgap_mem _).2
        _ = 6 * Real.arcsin upperRadius := by simp; ring
    have hlt : (FixedIv.scaleInt 6 alpha30Iv).hi < FixedIv.pi.lo := by decide +kernel
    exact lt_of_le_of_lt h1 (fixedIv_lt_b16
      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 6 alpha30Iv_contains)
      FixedIv.pi_contains hlt)
  have hid := chainPolarSpan_angle_identity D hT.1 lf.k0 (r := 3) (by omega)
  have hang_eq : angle p0 pG = dCap := by
    have h := hid.2.2.2.2; dsimp only [p0, pG, dCap] at h ⊢
    rw [min_eq_left (by linarith [hdCap_lt_pi])] at h; exact h
  have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r0 * r3 * Real.sin dCap := by
    rw [hid.2.2.2.1]; dsimp only [r0, r3, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
  have hheron := heron_two_edge_cap_bound upperRadius_pos
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 ha_adj).le
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 hb_adj).le
  set z := ((r0 - r3) ^ 2 + 2 * r0 * r3 * (1 - Real.cos dCap)) / 4
  have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) = z := by
    have h := sqDist_div_U_sq_eq_chordSq p0 pG
    rw [hang_eq, chordSq_eq_cos] at h
    have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by ring
    rw [h4, h]; dsimp only [z, r0, r3, p0, pG, scaledNormRadius]; ring
  have hz_lt4 : z < 4 := by
    have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
    rw [← hz_eq, div_lt_iff₀ hu4]
    linarith [scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj]
  have hcap_ge_raw : (1 / 2) * r0 * r3 * Real.sin dCap - Real.sqrt (z * (4 - z)) ≤
      (cross p0 pG / 2 - DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG / 2) / upperRadius ^ 2 := by
    rw [sub_div, hcr_eq, ← hz_eq]
    have habs := le_abs_self (DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG)
    have hdiv : DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG / 2 / upperRadius ^ 2 ≤
        |DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG| / (2 * upperRadius ^ 2) := by
      rw [show DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG / 2 / upperRadius ^ 2 =
        DiskCovering.Geometry.Rod.orient (scaledCenter D lf.p) p0 pG / (2 * upperRadius ^ 2) by ring]
      exact div_le_div_of_nonneg_right habs (by positivity)
    linarith [hheron]
  have hdCap_lt_max : dCap < (1184 : ℝ) / 1000 := by
    by_contra hge; push Not at hge
    have hcos_le : Real.cos dCap ≤ Real.cos ((1184 : ℝ) / 1000) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hdCap_lt_pi.le hge
    have hQ1 : 0 ≤ Q0 - 1 := by linarith [Q0_gt_four]
    have hprod : (Q0 - 1) ^ 2 ≤ r0 * r3 := by
      rw [sq]; exact mul_le_mul hr0M.le hr3M.le hQ1 (by linarith only [hr0M, hQ1])
    have h1mc : 0 ≤ 1 - Real.cos ((1184 : ℝ) / 1000) := by linarith [Real.cos_le_one ((1184 : ℝ) / 1000)]
    have hz_lb : 2 * (Q0 - 1) ^ 2 * (1 - Real.cos ((1184 : ℝ) / 1000)) ≤ 4 * z := by
      dsimp only [z]; nlinarith [sq_nonneg (r0 - r3), hcos_le, hprod, h1mc]
    have hchk := d5f4TauMax_ok; unfold checkD5F4TauMax at hchk; simp only [decide_eq_true_eq] at hchk
    have hlhsC : (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq (FixedIv.sub q30Iv FixedIv.one))
        (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 1184 1000))))).Contains
        (2 * (Q0 - 1) ^ 2 * (1 - Real.cos ((1184 : ℝ) / 1000))) := by
      have h := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains
        (FixedIv.sq_contains (FixedIv.sub_contains q30Iv_contains FixedIv.one_contains))
        (FixedIv.sub_contains FixedIv.one_contains
          (FixedIv.cos_contains (FixedIv.ofFrac_contains (num := 1184) (den := 1000) (by decide)))))
      convert h using 1; norm_num; ring
    have h16 : (16 : ℝ) < 2 * (Q0 - 1) ^ 2 * (1 - Real.cos ((1184 : ℝ) / 1000)) := by
      have hdiv : ((16 * S : Int) : ℝ) / (S : ℝ) <
          ((FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq (FixedIv.sub q30Iv FixedIv.one))
            (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 1184 1000))))).lo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr hchk) S_pos_real
      have hL : ((16 * S : Int) : ℝ) / (S : ℝ) = 16 := by
        push_cast; exact mul_div_cancel_right₀ 16 S_ne_zero_real
      rw [hL] at hdiv; exact lt_of_lt_of_le hdiv hlhsC.1
    linarith
  by_cases hd_le1 : dCap ≤ 1
  · -- Case 1: `88/100 < dCap ≤ 1`, single tangent row at `τ = 1`
    have htau_lt_2a2M : (1 : ℝ) < 2 * Real.arcsin (2 / M0) := by
      have hchk := d5f4LowRow_ok; unfold checkD5F4LowRow at hchk; dsimp only at hchk
      cases hown : ownerFnIv q30Iv (FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi (FixedIv.ofFrac 100 100)) 13) with
      | none => rw [hown] at hchk; cases hchk
      | some q4 =>
        rcases q4 with ⟨_, _, _, _⟩
        cases hell : ellMValDerIv (FixedIv.ofFrac 100 100) with
        | none => rw [hown, hell] at hchk; cases hchk
        | some evp =>
          rcases evp with ⟨_, _⟩; rw [hown, hell] at hchk; simp only [decide_eq_true_eq] at hchk
          exact fixedIv_lt_b16
            (by have h := FixedIv.ofFrac_contains (num := 100) (den := 100) (by decide)
                simpa only [Int.cast_ofNat, show (100 : ℝ) / 100 = 1 by norm_num] using h)
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 asin2MIv_contains) hchk.2.2.2.2.1
    have hell_ge := (radial_descent_ellM hr0.1.le hr0.2.le hr3.1.le hr3.2.le
      (by linarith only [hdCap_gt] : (71 / 125 : ℝ) ≤ dCap) (lt_of_le_of_lt hd_le1 htau_lt_2a2M) hz_lt4).trans hcap_ge_raw
    have hchk := d5f4LowRow_ok; unfold checkD5F4LowRow at hchk; dsimp only at hchk
    set tauIv := FixedIv.ofFrac 100 100
    set dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) 13
    cases hown : ownerFnIv q30Iv dlIv with
    | none => rw [hown] at hchk; cases hchk
    | some q4 =>
      rcases q4 with ⟨_, _, hvIv, hpIv⟩
      cases hell : ellMValDerIv tauIv with
      | none => rw [hown, hell] at hchk; cases hchk
      | some evp =>
        rcases evp with ⟨evIv, epIv⟩; rw [hown, hell] at hchk; simp only [decide_eq_true_eq] at hchk
        set dlV : ℝ := (2 * Real.pi - 1) / 13
        have htauC : tauIv.Contains (1 : ℝ) := by
          have h := FixedIv.ofFrac_contains (num := 100) (den := 100) (by decide)
          simpa only [Int.cast_ofNat, show (100 : ℝ) / 100 = 1 by norm_num] using h
        have hdlC : dlIv.Contains dlV := by
          have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 13)
            (FixedIv.sub_contains FixedIv.twoPi_contains htauC)
          simpa only [Int.cast_ofNat] using h
        have hdl_pos : 0 < dlV := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hchk.1) S_pos_real) hdlC.1
        have hdl_lt : dlV < 2 * Real.arcsin upperRadius :=
          fixedIv_lt_b16 hdlC (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains) hchk.2.1
        obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
        obtain ⟨hevC, hepC⟩ := ellMValDerIv_sound hell htauC
        set dAvg : ℝ := (2 * Real.pi - dCap) / 13
        have hdAvg_mem : dAvg ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) := by
          refine ⟨div_nonneg (by linarith [hdCap_lt_pi]) (by norm_num), ?_⟩
          have : (∑ j ∈ remE, scaledPolarGap D j) ≤ 13 * (2 * Real.arcsin upperRadius) := by
            calc _ ≤ ∑ _j ∈ remE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => (hgap_mem j).2
              _ = 13 * (2 * Real.arcsin upperRadius) := by rw [Finset.sum_const, nsmul_eq_mul, hremE_card]; norm_num
          rw [hrem_sum] at this; dsimp only [dAvg]; linarith
        have hjensen : 13 * threeEdgeH upperRadius dAvg ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
          have hj := threeEdgeH_convexOn.map_sum_le (t := remE) (w := fun _ => (1 : ℝ) / 13)
            (p := scaledPolarGap D) (fun _ _ => by norm_num)
            (by rw [Finset.sum_const, nsmul_eq_mul, hremE_card]; norm_num)
            (fun j _ => hgap_mem j)
          have harg : (∑ j ∈ remE, (1 / 13 : ℝ) • scaledPolarGap D j) = dAvg := by
            simp_rw [smul_eq_mul, ← Finset.mul_sum, hrem_sum]; dsimp only [dAvg]; ring
          rw [harg] at hj; simp_rw [smul_eq_mul, ← Finset.mul_sum] at hj
          have hj2 : 13 * threeEdgeH upperRadius dAvg ≤ ∑ j ∈ remE, threeEdgeH upperRadius (scaledPolarGap D j) := by
            linarith
          rw [Finset.sum_div]; exact hj2.trans (Finset.sum_le_sum fun j _ => threeEdgeH_le_scaledSectorArea D hT.1 j)
        have htanH := threeEdgeH_tangent_le_b16 hdl_pos hdl_lt hdAvg_mem
        have hep_le_hp : ellMDeriv 1 ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) := by
          have hdiv : (epIv.hi : ℝ) / (S : ℝ) ≤ (hpIv.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr hchk.2.2.2.1) S_pos_real.le
          have hcomm : radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV =
              Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2) := by ring
          linarith only [hepC.2, hdiv, hhpC.1, hcomm]
        have htanE := ellMFn_tangent_le ⟨by norm_num, htau_lt_2a2M⟩
          ⟨by linarith, lt_of_le_of_lt hd_le1 htau_lt_2a2M⟩
        have hndiff : 13 * (dAvg - dlV) = 1 - dCap := by dsimp only [dAvg, dlV]; ring
        have hcomb : 13 * threeEdgeH upperRadius dlV + ellMFn 1 ≤ 33 * A0 + 4 := by
          have h1 := mul_le_mul_of_nonneg_right hep_le_hp (show 0 ≤ dAvg - dlV by dsimp only [dAvg, dlV]; linarith)
          have h2 : 13 * (threeEdgeH upperRadius dlV + ellMDeriv 1 * (dAvg - dlV)) ≤ 13 * threeEdgeH upperRadius dAvg := by
            linarith only [htanH, h1]
          have hexp : 13 * (threeEdgeH upperRadius dlV + ellMDeriv 1 * (dAvg - dlV)) =
              13 * threeEdgeH upperRadius dlV + ellMDeriv 1 * (1 - dCap) := by
            rw [← hndiff]; ring
          linarith only [h2, hexp, htanE, hjensen, hell_ge, hgeom_cap]
        have hstrict := fixedIv_lt_b16
          (FixedIv.add_contains (scaleNat_contains_b16 33 a0Iv_contains) (FixedIv.ofInt_contains 4))
          (FixedIv.add_contains (scaleNat_contains_b16 13 hhvC) hevC) hchk.2.2.2.2.2
        norm_num at hstrict; linarith only [hcomb, hstrict]
  · -- Case 2: `1 < dCap < 1184/1000`, adaptive quadtree `(τ, s)` cover with linear `β(r)` upper bound
    push Not at hd_le1
    exact b16_d5_f4_case2_grid D hT hB16 lf remE fanE rfl rfl hremE_card hrem_sum hgap_mem
      hgeom_cap hd_le1 hdCap_lt_max hdCap_lt_pi hr0M hr3M hz_lt4 hcap_ge_raw

/-! ## Section 3: `B = 16, a = 1, e1 = 0, e2 = 0, cm4Deg5` Fan Bounds & `B16Cm4` Closure -/

private theorem excisedComplex_startIdx_inj_b16 {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Function.Injective fun b : Fin B0 => (E.blocks b).startIdx := by
  intro b1 b2 heq; dsimp only at heq; by_contra hne
  have h1 : (E.blocks b1).startIdx ∈ (E.blocks b1).excisedBndEdges := by
    cases E.blocks b1 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  have h2 : (E.blocks b2).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    cases E.blocks b2 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  rw [← heq] at h2
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ b1) (Finset.mem_univ b2) hne) h1 h2

/-- Exact `a = 1, e1 = 0, e2 = 0` fan bounds at `B = 16` (`B_full = 16`, `B_slice = 15`):
- non-leaf fan: `fan.fanBnds.length ≤ max 3 (fanDegree D s)` (`≤ 3 ≤ 4 = gMax = s1gMax`);
- `.leaf4Cm4` fan: `fan.fanBnds.length ≤ 1` (`gL + gR = 0 = gLpMax`), via `short_sep` row `(12, 38)`. -/
theorem a1_excised_fan_bounds_b16
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB16 : D.B = 16)
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (hWF : K4ExcisedWellFormed D cert ec.E) (ha1 : cert.a = 1) (he2 : cert.e2 = 0)
    (hE10 : singleEarCount D = 0) (hQ0 : quadCapCount D = 0)
    (hConn : DeepGraphConnected D) (hCoreE : ExcisedCoreBlockCover D ec.E)
    (idx : Fin (extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE).size) :
    let P := extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    ((∀ b ∈ fan.fanBnds, isLeafBlock (ec.E.blocks b) = false) →
      fan.fanBnds.length ≤ max 3 (fanDegree D (P.vertex idx))) ∧
    ((∃ b ∈ fan.fanBnds, match ec.E.blocks b with | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => True | _ => False) →
      fan.fanBnds.length ≤ 1) := by
  intro P fan
  set s := P.vertex idx
  have hsSh : s ∈ ShellSites D := by
    have hm : s ∈ excisedInteriorSites ec.E ∩
        DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := P.vertex_mem idx
    rw [excisedInteriorSites_inter_shell ec.E] at hm
    exact (Finset.mem_sdiff.mp hm).1
  have hNQ : ∀ b : Fin cert.B0, isQuadBlock (ec.E.blocks b) = false := fun b => by
    cases h : isQuadBlock (ec.E.blocks b) with
    | false => rfl
    | true =>
      have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (ec.E.blocks i) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
      rw [hWF.quad2_count, he2] at hp; omega
  have hNoEar : ∀ b : Fin cert.B0,
      isLeafBlock (ec.E.blocks b) = false → ec.E.blocks b = .ordinary (ec.E.blocks b).startIdx := by
    intro b hNL
    have hq := hNQ b
    cases hb : ec.E.blocks b with
    | ordinary _ => rfl
    | singleEar kEar hEar =>
      exfalso
      have hSE : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D kEar :=
        ⟨hEar, fun hq' => by
          have hp : 0 < quadCapCount D :=
            Finset.card_pos.mpr ⟨kEar, Finset.mem_filter.mpr ⟨Finset.mem_univ kEar, hq'⟩⟩
          omega⟩
      have hp : 0 < singleEarCount D :=
        Finset.card_pos.mpr ⟨kEar, Finset.mem_filter.mpr ⟨Finset.mem_univ kEar, hSE⟩⟩
      omega
    | forwardQuad _ _ => simp [isQuadBlock, hb] at hq
    | backwardQuad _ _ => simp [isQuadBlock, hb] at hq
    | leaf4 _ _ => simp [isLeafBlock, hb] at hNL
    | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hb] at hNL
  have hLeafUniq : ∀ b1 b2 : Fin cert.B0,
      isLeafBlock (ec.E.blocks b1) = true → isLeafBlock (ec.E.blocks b2) = true → b1 = b2 := by
    intro b1 b2 h1 h2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hWF.leaf_count.trans ha1)
    have m1 : b1 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have m2 : b2 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    exact (Finset.mem_singleton.mp m1).trans (Finset.mem_singleton.mp m2).symm
  have hSubArc : ∀ {g : ℕ} (_hgPos : 0 < g) (bSpec : Fin cert.B0),
      g ≤ fan.fanBnds.length → bSpec ∈ fan.fanBnds →
      ∃ (bStart : Fin cert.B0) (idxSpec : Fin g),
        (finRotate cert.B0)^[idxSpec.val] bStart = bSpec ∧
        (∀ t < g, (finRotate cert.B0)^[t] bStart ∈ fan.fanBnds) ∧
        (∀ t < g,
          (∃ hNL : isLeafBlock (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = false,
            blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf ((finRotate cert.B0)^[t] bStart) hNL = s) ∨
          blockLeafParent (ec.E.blocks ((finRotate cert.B0)^[t] bStart)) = some s) := by
    intro g _ bSpec hgLen hbSpec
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
  refine ⟨?_, ?_⟩
  · intro hAllNL
    have hSub : fan.fanBnds.toFinset.image (fun b => (ec.E.blocks b).startIdx) ⊆
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D s := by
      intro k hk; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      have hb' := List.mem_toFinset.mp hb
      have hNL := hAllNL b hb'
      have hsp := blockBackingFace_spec ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL
      have hnext : (ec.E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next (ec.E.blocks b).startIdx := by
        have hc := ec.E.chained b; rw [hNoEar b hNL] at hc; exact hc.symm
      have hEqF := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (ec.E.blocks b).startIdx
        (by rw [hsp.2.2.1]; simp) (by rw [hsp.2.2.1, hnext]; simp)
      have hval := hsp.2.2.1
      rw [hEqF, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D (ec.E.blocks b).startIdx, hnext] at hval
      have hnotB : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL ∉ BoundarySites D :=
        Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsp.2.1).1
      have hm : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL ∈
          ({D.boundary.owner (ec.E.blocks b).startIdx,
            D.boundary.owner (D.boundary.next (ec.E.blocks b).startIdx),
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ec.E.blocks b).startIdx} : Finset (Fin D.m)) := by
        rw [hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hapEq : blockBackingApex ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL =
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ec.E.blocks b).startIdx := by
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
            (Finset.card_image_of_injective _ (excisedComplex_startIdx_inj_b16 ec.E)).symm
        _ ≤ (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D s).card := Finset.card_le_card hSub
        _ = fanDegree D s := rfl
    exact hLe.trans (le_max_right _ _)
  · rintro ⟨bLeaf, hbLeafMem, hbLeafKind⟩
    by_contra hgt; push Not at hgt
    obtain ⟨bStart, idxL, hAtL, _, hAp⟩ := hSubArc (g := 2) (by decide) bLeaf hgt hbLeafMem
    let blkAt (t : Nat) := (finRotate cert.B0)^[t] bStart
    have hbLeafIs : isLeafBlock (ec.E.blocks bLeaf) = true := by
      cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
    have hbLeaf3 : (ec.E.blocks bLeaf).stepLen = 3 := by
      cases hb : ec.E.blocks bLeaf <;> simp [hb] at hbLeafKind; rfl
    have hrotNe : blkAt 0 ≠ blkAt 1 := by
      intro heq
      have hB0ge2 : 2 ≤ cert.B0 := by
        have h := fan.bnds_nodup.length_le_card; simp only [Fintype.card_fin] at h; omega
      have hv := congrArg Fin.val heq
      simp only [blkAt, Function.iterate_zero_apply, Function.iterate_one,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
      have hs := bStart.isLt
      by_cases hlt : bStart.val + 1 < cert.B0
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show bStart.val + 1 = cert.B0 by omega, Nat.mod_self] at hv; omega
    let otherT : Nat := if idxL.val = 0 then 1 else 0
    have hOtherNe : blkAt otherT ≠ bLeaf := by
      rw [← hAtL]; dsimp only [otherT]; split_ifs with h0
      · rw [h0]; exact hrotNe.symm
      · rw [show idxL.val = 1 by omega]; exact hrotNe
    have hOtherNL : isLeafBlock (ec.E.blocks (blkAt otherT)) = false := by
      cases hLb : isLeafBlock (ec.E.blocks (blkAt otherT)) with
      | false => rfl
      | true => exact absurd (hLeafUniq _ _ hLb hbLeafIs) hOtherNe
    have ho : ec.E.blocks (blkAt otherT) = .ordinary (ec.E.blocks (blkAt otherT)).startIdx :=
      hNoEar _ hOtherNL
    have hL4 : ((List.range 2).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum = 4 := by
      simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, zero_add]
      have hstL : (ec.E.blocks (blkAt idxL.val)).stepLen = 3 := by dsimp only [blkAt]; rw [hAtL, hbLeaf3]
      have hstO : (ec.E.blocks (blkAt otherT)).stepLen = 1 := by rw [ho]; rfl
      change (ec.E.blocks (blkAt 0)).stepLen + (ec.E.blocks (blkAt 1)).stepLen = 4
      fin_cases idxL
      · have hL0 : (ec.E.blocks (blkAt 0)).stepLen = 3 := by simpa using hstL
        have hO1 : (ec.E.blocks (blkAt 1)).stepLen = 1 := by simpa [otherT] using hstO
        omega
      · have hL1 : (ec.E.blocks (blkAt 1)).stepLen = 3 := by simpa using hstL
        have hO0 : (ec.E.blocks (blkAt 0)).stepLen = 1 := by simpa [otherT] using hstO
        omega
    have hL_lt : ((List.range 2).map fun u => (ec.E.blocks (blkAt u)).stepLen).sum < D.B := by
      rw [hL4, hB16]; decide
    obtain ⟨fanF, hCard, hA0, hAG, htel⟩ :=
      excised_arc_sector_face_telescope_a1 D hT ec hWF he2 hsSh bStart (by decide) hAp hL_lt
    -- Bound `chainPolarSpan D 4 a < 2 * arcsin (2 / M0)` directly from `hA0`, `hAG`, and `scaled_two_step_sqDist_lt`.
    have hsh : chainPolarSpan D 4 (ec.E.blocks bStart).startIdx < 2 * Real.arcsin (2 / M0) := by
      have ha_adj := hA0; have hb_adj := hAG
      rw [hL4] at hb_adj
      have h4_le : chainPolarSpan D 4 (ec.E.blocks bStart).startIdx < 2 * Real.arcsin (2 / M0) := by
        have hstep4 : chainPolarSpan D 4 (ec.E.blocks bStart).startIdx ≤ 8 * Real.arcsin upperRadius := by
          calc chainPolarSpan D 4 (ec.E.blocks bStart).startIdx
              ≤ ∑ _j : Fin 4, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => by
                have hb3 := (lemma_B3_scaled D hT.1 (ownerStep D j.val (ec.E.blocks bStart).startIdx)).2
                have h1 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D j.val (ec.E.blocks bStart).startIdx)).2
                have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next (ownerStep D j.val (ec.E.blocks bStart).startIdx))).2
                rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
            _ = 8 * Real.arcsin upperRadius := by simp; ring
        have hltPi : (FixedIv.scaleInt 8 alpha30Iv).hi < FixedIv.pi.lo := by decide +kernel
        have hlt_pi : chainPolarSpan D 4 (ec.E.blocks bStart).startIdx < Real.pi :=
          lt_of_le_of_lt hstep4 (fixedIv_lt_b16
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 8 alpha30Iv_contains)
            FixedIv.pi_contains hltPi)
        have hid := chainPolarSpan_angle_identity D hT.1 (ec.E.blocks bStart).startIdx (r := 4) (by omega)
        have hang_eq : angle (scaledCenter D (D.boundary.owner (ec.E.blocks bStart).startIdx))
            (scaledCenter D (D.boundary.owner (ownerStep D 4 (ec.E.blocks bStart).startIdx))) =
            chainPolarSpan D 4 (ec.E.blocks bStart).startIdx := by
          have h := hid.2.2.2.2; rw [min_eq_left (by linarith only [hlt_pi])] at h; exact h
        have hdist := scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj
        have hchord := sqDist_div_U_sq_eq_chordSq
          (scaledCenter D (D.boundary.owner (ec.E.blocks bStart).startIdx))
          (scaledCenter D (D.boundary.owner (ownerStep D 4 (ec.E.blocks bStart).startIdx)))
        rw [hang_eq] at hchord
        have hr1 := lemma_B1_radial_band D hT.1 (ec.E.blocks bStart).startIdx
        have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D 4 (ec.E.blocks bStart).startIdx)
        have hM0_pos : 0 < M0 := by unfold M0; linarith only [Q0_gt_four]
        have hsin_lt : 4 * M0 ^ 2 * Real.sin (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2) ^ 2 < 16 := by
          have h1 : chordSq (scaledNormRadius D (D.boundary.owner (ec.E.blocks bStart).startIdx))
              (scaledNormRadius D (D.boundary.owner (ownerStep D 4 (ec.E.blocks bStart).startIdx)))
              (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx) < 16 := by
            unfold scaledNormRadius; rw [← hchord]; rw [div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith only [hdist]
          rw [chordSq_eq_cos] at h1
          have hcos : Real.cos (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx) =
              1 - 2 * Real.sin (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2) ^ 2 := by
            have h2 := Real.cos_two_mul (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2)
            have hpyth := Real.sin_sq_add_cos_sq (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2)
            rw [show 2 * (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2) =
              chainPolarSpan D 4 (ec.E.blocks bStart).startIdx by ring] at h2
            linarith only [h2, hpyth]
          rw [hcos] at h1
          have hprod : M0 ^ 2 ≤ scaledNormRadius D (D.boundary.owner (ec.E.blocks bStart).startIdx) *
              scaledNormRadius D (D.boundary.owner (ownerStep D 4 (ec.E.blocks bStart).startIdx)) := by
            rw [sq]; exact mul_le_mul hr1.1.le hr2.1.le hM0_pos.le (by linarith only [hr1.1, hM0_pos])
          nlinarith only [h1, hprod,
            sq_nonneg (Real.sin (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2)),
            sq_nonneg (scaledNormRadius D (D.boundary.owner (ec.E.blocks bStart).startIdx) -
              scaledNormRadius D (D.boundary.owner (ownerStep D 4 (ec.E.blocks bStart).startIdx)))]
        have hsin_ub : Real.sin (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2) < 2 / M0 := by
          have hsp_nn : 0 ≤ chainPolarSpan D 4 (ec.E.blocks bStart).startIdx :=
            Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
          have hnn : 0 ≤ Real.sin (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hsp_nn])
              (by linarith only [hlt_pi, Real.pi_pos])
          have hsq : Real.sin (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2) ^ 2 < (2 / M0) ^ 2 := by
            rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hM0_pos)]; linarith only [hsin_lt]
          nlinarith only [hnn, hsq, div_pos (by norm_num : (0 : ℝ) < 2) hM0_pos]
        have hlt_a := Real.arcsin_lt_arcsin (by linarith [Real.neg_one_le_sin (chainPolarSpan D 4 (ec.E.blocks bStart).startIdx / 2)])
          hsin_ub (by
            rw [div_le_one hM0_pos]; unfold M0; linarith only [Q0_gt_four])
        rw [Real.arcsin_sin (by
            have : 0 ≤ chainPolarSpan D 4 (ec.E.blocks bStart).startIdx :=
              Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
            linarith [Real.pi_pos]) (by linarith [hlt_pi])] at hlt_a
        linarith
      exact h4_le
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
      change (match ec.E.blocks (blkAt 0) with
          | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) +
        (match ec.E.blocks (blkAt 1) with
          | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 6
      fin_cases idxL
      · have hL0 : (match ec.E.blocks (blkAt 0) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 5 := by
          simpa using hfl
        have hO1 : (match ec.E.blocks (blkAt 1) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 1 := by
          simpa [otherT] using hfo
        omega
      · have hL1 : (match ec.E.blocks (blkAt 1) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 5 := by
          simpa using hfl
        have hO0 : (match ec.E.blocks (blkAt 0) with
            | .ordinary _ => 1 | .singleEar _ _ => 2 | .leaf4 _ _ => 4 | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 5 | _ => 0) = 1 := by
          simpa [otherT] using hfo
        omega
    exact short_sep_cap_excluded_of_telescope_kF D hT (kF := 6) (n := 12) (fRem := 38)
      (tauN := 1169837685) (gN := 1) (gD := 2)
      (by omega) hL_lt (by omega) (by omega) hA0 hAG (by rw [hL4]; exact hsh) fanF hkF6 htel (by simp)

private theorem leaf3Step_x_mem_attachedLeaf {D : RadialStrictVoronoiCover 30 radius}
    (lf : PhysicalLeaf3Step D) (hfan3 : fanDegree D lf.x = 3) :
    lf.x ∈ attachedLeafSites D := by
  refine Finset.mem_filter.mpr ⟨lf.x_shell, ?_, by omega⟩
  have hsub : neighbors D.center lf.x ∩ D.interiorSites ⊆ {lf.p} := by
    intro y hy
    obtain ⟨hyN, hyI⟩ := Finset.mem_inter.mp hy
    have hxy := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hyN
    have hcard : (Finset.univ.filter fun f : D.Face => lf.x ∈ f.val ∧ y ∈ f.val).card = 2 :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
        D.normalizedCover ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp
          (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)) hxy
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (hcard.symm ▸ (by decide : 0 < 2))
    have ⟨hxF, hyF⟩ := (Finset.mem_filter.mp hf).2
    have hfL : f ∈ lf.faces := lf.hIncX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩)
    have hyIn := lf.hSub f hfL hyF
    have hnb : ∀ k : Fin D.B, y ≠ D.boundary.owner k := fun k h =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D y).mp hyI (h ▸ D.boundary.owner_boundary k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyIn ⊢
    rcases hyIn with hp | hx | h0 | h1 | h2 | h3
    · exact hp
    · exact (hxy.1 hx.symm).elim
    · exact (hnb _ h0).elim
    · exact (hnb _ h1).elim
    · exact (hnb _ h2).elim
    · exact (hnb _ h3).elim
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem leaf4_fanDegree_eq_two_b16 (D : RadialStrictVoronoiCover 30 radius)
    (hB4 : 4 ≤ D.B) (lf : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.PhysicalLeaf4 D) :
    fanDegree D lf.x = 2 := by
  have heq : ∀ a b, a < D.B → b < D.B → ownerStep D a lf.k0 = ownerStep D b lf.k0 → a = b := by
    intro a b ha hb h
    rw [ownerStep_eq_boundaryShift_b16, ownerStep_eq_boundaryShift_b16] at h
    exact (boundaryShift_eq_iff D lf.k0 ha hb).mp h
  have hne01 : lf.k0 ≠ D.boundary.next lf.k0 := fun h => by have := heq 0 1 (by omega) (by omega) h; omega
  have hne02 : lf.k0 ≠ ownerStep D 2 lf.k0 := fun h => by have := heq 0 2 (by omega) (by omega) h; omega
  have hne13 : D.boundary.next lf.k0 ≠ ownerStep D 3 lf.k0 := fun h => by have := heq 1 3 (by omega) (by omega) h; omega
  have hne_next : ∀ k : Fin D.B, k ≠ D.boundary.next k := fun k h => by
    have h01 : boundaryShift D k 0 = boundaryShift D k 1 := by
      rw [boundaryShift_zero, boundaryShift_one]; exact h
    have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp h01; omega
  have hsub : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D lf.x = {lf.k0, D.boundary.next lf.k0} := by
    ext k; simp only [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hap
      have hxF : lf.x ∈ (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace D k).val :=
        hap ▸ (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D k).1
      have hInc : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace D k ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D lf.x :=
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
        have hm := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k; rw [h1, lf.hf1_val] at hm
        have hm' := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k; rw [h1, lf.hf1_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h <;> rcases hm' with h' | h' | h' <;>
          first | exact hnb _ h.symm | exact hnb _ h'.symm | exact hxl _ h.symm | exact hxl _ h'.symm |
            exact hne_next k (D.owner_injective (h.trans h'.symm))
      · left
        have hm := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k; rw [h2, lf.hf2_val] at hm
        have hm' := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k; rw [h2, lf.hf2_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h
        · exact (hxl _ h.symm).elim
        · exact D.owner_injective h
        · rcases hm' with h' | h' | h'
          · exact (hxl _ h'.symm).elim
          · exact (hne02 (by
              have h2' : D.boundary.next (D.boundary.next lf.k0) = lf.k0 :=
                (D.owner_injective h) ▸ (D.owner_injective h')
              simpa [ownerStep, Function.iterate_succ_apply'] using h2'.symm)).elim
          · exact (hne_next k (D.owner_injective (h.trans h'.symm))).elim
      · right
        have hm := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k; rw [h3, lf.hf3_val] at hm
        have hm' := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k; rw [h3, lf.hf3_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h
        · exact (hxl _ h.symm).elim
        · exact D.owner_injective h
        · rcases hm' with h' | h' | h'
          · exact (hxl _ h'.symm).elim
          · exact (hne13 (by
              have h3' : D.boundary.next (ownerStep D 2 lf.k0) = D.boundary.next lf.k0 :=
                (D.owner_injective h) ▸ (D.owner_injective h')
              simpa [ownerStep, Function.iterate_succ_apply'] using h3'.symm)).elim
          · exact (hne_next k (D.owner_injective (h.trans h'.symm))).elim
      · exfalso
        have hm := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k; rw [h4, lf.hf4_val] at hm
        have hm' := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k; rw [h4, lf.hf4_val] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
        rcases hm with h | h | h <;> rcases hm' with h' | h' | h' <;>
          first | exact hnb _ h.symm | exact hnb _ h'.symm | exact hxl _ h.symm | exact hxl _ h'.symm |
            exact hne_next k (D.owner_injective (h.trans h'.symm))
    · rintro (rfl | rfl)
      · have hEq : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace D lf.k0 = lf.f2 :=
          (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp)
            (by rw [lf.hf2_val]; simp)).symm
        have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D lf.k0; rw [hEq, lf.hf2_val] at hsp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp.1 with h | h | h; exact h; exact (hsp.2.1 h).elim; exact (hsp.2.2 h).elim
      · have hEq : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace D (D.boundary.next lf.k0) = lf.f3 :=
          (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (D.boundary.next lf.k0) (by rw [lf.hf3_val]; simp)
            (by rw [lf.hf3_val]; simp [ownerStep])).symm
        have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (D.boundary.next lf.k0); rw [hEq, lf.hf3_val] at hsp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp.1 with h | h | h; exact h; exact (hsp.2.1 h).elim
        exact (hsp.2.2 (by simpa [ownerStep] using h)).elim
  unfold fanDegree; rw [hsub, Finset.card_pair hne01]

/-- Refutation of `B = 16, a = 1, c2 = 0, cm4Deg5` via `FlowDuality.B16Cm4` (`d ∈ {2..5}`)
and `b16_cm4Deg5_d5_f4_excluded` (`d = 5, f_DDD = 4`): depends **ONLY** on `hParityB16Cm4`
(zero `hMatchesC2Patch` needed!). -/
private theorem b16_cm4_survivingDoublePocketCount_zero
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (hLeafEq : E.excisedLeafSites = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.attachedLeafSites D)
    {x : Fin D.m} (hx : x ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.attachedLeafSites D) :
    DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketCount D E = 0 := by
  have hemp : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges D E = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heV, u, v, huS, hvS, huv, rfl, hnuS, hnvS⟩ := Finset.mem_filter.mp he
    have huP : u ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pureShellSites D :=
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E huS
    have hvP : v ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pureShellSites D :=
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E hvS
    have hvu : v ∈ neighbors D.center u ∩ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pureShellSites D :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hnuS.symm ▸ Finset.mem_singleton_self v)).1, hvP⟩
    have huv' : u ∈ neighbors D.center v ∩ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pureShellSites D :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hnvS.symm ▸ Finset.mem_singleton_self u)).1, huP⟩
    have hnuP : neighbors D.center u ∩ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pureShellSites D = {v} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvu)
        (by rw [Finset.card_singleton]; exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.noP3_pureShell_of_cover D hT hm30 u huP).1)).symm
    have hnvP : neighbors D.center v ∩ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pureShellSites D = {u} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr huv')
        (by rw [Finset.card_singleton]; exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.noP3_pureShell_of_cover D hT hm30 v hvP).1)).symm
    have heDP : ({u, v} : Finset (Fin D.m)) ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.doublePocketEdges D :=
      Finset.mem_filter.mpr ⟨heV, u, v, huP, hvP, huv, rfl, hnuP, hnvP⟩
    have hNotIn : x ∉ ({u, v} : Finset (Fin D.m)) := by
      intro hxin
      have hsurv : x ∈ DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell D E := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxin
        rcases hxin with rfl | rfl <;> assumption
      have hnotLeaf := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsurv).2).2
      exact hnotLeaf (hLeafEq.symm ▸ hx)
    exact DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.disjoint_attachedLeaf_doublePocket_excluded_of_m30
      D hT hm30 hx heDP hNotIn
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketCount; rw [hemp]; rfl

set_option maxHeartbeats 600000 in
theorem b16_cm4Deg5_refuted_of_c2_zero
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB16 : D.B = 16) (ha1 : attachedLeafCount D = 1)
    (lf : PhysicalLeaf3Step D) (hfan3 : fanDegree D lf.x = 3) :
    False := by
  have he10 : singleEarCount D = 0 := by
    by_contra hne
    have h0 := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB16 (by omega); omega
  have he20 : quadCapCount D = 0 := by
    by_contra hne
    have h18 := (quadCap_implies_b18_e1_zero D hT (by omega)).2.1; omega
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hK9 : 9 ≤ shellCount D := a1_shellCount_ge_nine_of_m30 D hT hm30 (by omega)
  have hd_ge2 : 2 ≤ deepCount D := by
    have hd_pos := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.hdPos_of_cover D hT
    by_contra hlt
    exact ob2_one_deep_b15_b16_excluded_of_cover D hT hm30 (by omega) (Or.inr hB16)
  have hd_le5 : deepCount D ≤ 5 := by omega
  have hlfX : lf.x ∈ attachedLeafSites D := leaf3Step_x_mem_attachedLeaf lf hfan3
  have hdeg3_all : ∀ x ∈ attachedLeafSites D, fanDegree D x = 3 := by
    intro x hx
    obtain ⟨x0, hx0Eq⟩ := Finset.card_eq_one.mp ha1
    have h1 : x = x0 := Finset.mem_singleton.mp (hx0Eq ▸ hx)
    have h2 : lf.x = x0 := Finset.mem_singleton.mp (hx0Eq ▸ hlfX)
    rw [h1, ← h2]; exact hfan3
  have hddd_eq : (dddFaces D).card = dddFaceCount D := by
    unfold dddFaceCount; congr 1; ext f
    simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_dddFaces_iff,
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces]
  have hf_le_d2 : dddFaceCount D ≤ deepCount D - 2 := by
    by_cases hd2 : deepCount D = 2
    · rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]; exact Nat.zero_le _
    · by_cases hd3 : deepCount D = 3
      · rw [hd3]; exact dddFaceCount_le_one_of_deepCount_eq_three D hd3
      · by_cases hd4 : deepCount D = 4
        · have := dddFaceCount_le_fMaxPlanarNonOuterplanar D
          simpa [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar, hd4] using this
        · have hd5 : deepCount D = 5 := by omega
          have h4 : dddFaceCount D ≤ 4 := by
            have := dddFaceCount_le_fMaxPlanarNonOuterplanar D
            simpa [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar, hd5] using this
          by_cases hf4 : dddFaceCount D = 4
          · exfalso
            have hLong : (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0 := by
              by_contra hle; push Not at hle
              have := hNoCm4B16_of_long_deg5 D hT hm30 hB16 ha1
                (fun lf' h3' hgt' => b16_cm4Deg5_d5_f4_excluded D hT hm30 hB16 hd5 (hddd_eq.trans hf4) lf' h3' hgt')
                lf.x hlfX
              rw [this] at hfan3; cases hfan3
            exact b16_cm4Deg5_d5_f4_excluded D hT hm30 hB16 hd5 (hddd_eq.trans hf4) lf hfan3 hLong
          · omega
  -- Step 2: run `B16Cm4` slice `si = deepCount D - 2`
  have hShOk := hParityB16Cm4 b16Cm4_flowShardVerified
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
      B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 hShOk
  obtain ⟨rawBun, rawPot, bun, pots, hdB, hdP, hBun, hPots, hSz4, hPot4, hHdrs⟩ := b16Cm4_unpack
  let si : Nat := deepCount D - 2
  have hsi4 : si < 4 := by dsimp only [si]; omega
  have hHdr := hHdrs si hsi4
  unfold checkB16Cm4SliceHeader at hHdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hHdr
  have hsi : si < bun.slices.size := by omega
  have hB0ok := hBunOk 0 (by decide) (by decide)
  have hGuard := checkK4BundlePayloadAllGuards_of_shard
    (by unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
        exact ⟨⟨b16Cm4_witnessGuards_ok, b16Cm4_fanSpanGuard_ok⟩, b16Cm4_no00Guard_ok⟩) (by decide : 0 < B16Cm4.bundlePayloads.size)
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4BundlePayloadAllGuards at hGuard; simp only [Bool.and_eq_true] at hGuard
  obtain ⟨_, hCm4, hNd⟩ := checkRawSliceWitnessGuards_of_bundlePayload hGuard.1.1 hdB hBun hsi
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundlePayload at hB0ok
  rw [hdB, hdP] at hB0ok; dsimp only at hB0ok; rw [hBun, hPots] at hB0ok; dsimp only at hB0ok
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool at hB0ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB0ok
  have hSlOk := (allIdx_iff _ _).mp hB0ok.2 si hsi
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
    have hG := checkK4Slice_full_guards hchk
    -- Unpack all exact header fields for `sl:= bun.slices.getD si default`
    set sl := bun.slices.getD si default
    rcases hHdr with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hKnd103⟩, hNt30⟩,
        hB15Sl⟩, hKSl⟩, hdSl⟩, he1Sl⟩, he2Sl⟩, ha1Sl⟩, hfLoSl⟩, hfHiSl⟩,
        hAlSl⟩, hSMinSl⟩, hExSl⟩, hMc2Sl⟩, hGMaxSl⟩, hGLpSl⟩, hS1gSl⟩,
        hCapSl⟩, hDMinSl⟩, hDMaxSl⟩, hIcSl⟩, hRegSl⟩, hNo00Sl⟩,
        hMTauSl⟩, hOOSepSl⟩, _⟩, hGThrSl⟩, _⟩, _⟩, _⟩, _⟩, hTauCov⟩
    have hKndCm4 : cert.kind = .v4fCm4 := by
      have h := hwf.kind_eq; rw [hKndN, hKnd103] at h; change env.knd = .v4fCm4
      simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
    have ha1C : cert.a = 1 := haEq.trans ha1Sl
    have he1C0 : cert.e1 = 0 := he1Eq.trans he1Sl
    have he2C0 : cert.e2 = 0 := he2Eq.trans he2Sl
    have hMaxC2 : cert.maxC2 = false := by change env.c.maxC2 = false; rw [hMaxC2Eq, hMc2Sl]; rfl
    have hExactS : cert.exactS = false := by change env.c.exactS = false; rw [hExactSEq, hExSl]; rfl
    have hAllowS1 : env.c.allowS1 = true := by rw [hAllowS1Eq, hAlSl]; rfl
    have hNo00F : cert.no00 = false := by change env.c.no00 = false; rw [initSliceEnv_no00_eq hinit, hNo00Sl]; rfl
    have hMTauF : cert.mTau = false := by
      change env.c.mTau = false; rw [(initSliceEnv_mTau_useIc_b16 hinit).1, hMTauSl]; decide
    have hUseIcF : cert.useIntCore = false := by
      change env.c.useIc = false; rw [(initSliceEnv_mTau_useIc_b16 hinit).2, hIcSl]; decide
    have hOOSep0 : env.p.ooCutSep = 0 := by rw [hpEq]; exact hOOSepSl
    have hRegNe0 : env.p.reg ≠ 0 := by rw [hpEq]; change sl.reg ≠ 0; omega
    have hCap4 : 4 ≤ env.p.degCap := by rw [hpEq]; change 4 ≤ sl.degCap; omega
    have hBFull_eq : D.B = cert.BFull := by
      have hbf := (hG.kind_leafCut hKndCm4).2.2.2.2.1
      rw [hB16, ← hbf]; change 16 = env.c.B + 1; rw [hBEqEnv, hB15Sl]
    let hMatch : MatchesK4Family D cert := {
      m_eq := hm30.trans (by change 30 = env.c.nTarget; rw [hNtEq, hNt30])
      BFull_eq := hBFull_eq
      B_eq := by simp only [hKndCm4, ↓reduceIte]; change env.c.B + 1 = D.B; rw [hBEqEnv, hB15Sl, hB16]
      d_eq := by change deepCount D = env.c.d; rw [hdEq, hdSl]; dsimp only [si]; omega
      e1_eq := by simp only [hKndCm4, ↓reduceIte]; exact Or.inl (he10.trans he1C0.symm)
      e2_eq := he20.trans he2C0.symm
      a_eq := ha1.trans ha1C.symm
      K_eq := by change shellCount D = env.c.K + env.c.a; rw [hKEqEnv, haEq, hKSl, ha1Sl]; dsimp only [si]; omega
      f_ge := by change env.c.fLo ≤ _; rw [hfLoEq, hfLoSl]; exact Nat.zero_le _
      f_le := by change _ ≤ env.c.fHi; rw [hfHiEq, hfHiSl, hddd_eq]; dsimp only [si]; exact hf_le_d2
      c2_zero := fun _ ha0 => by omega
      c2_le_one := fun h => by rw [hMaxC2] at h; cases h
    }
    have lk : K4LeafKindMatchesCert D cert :=
      k4LeafKindMatchesCert_of_a1_classify D hT hMatch ha1C fun x hx =>
        ⟨fun hne => absurd hKndCm4 hne, fun _ =>
          ⟨by rw [hdeg3_all x hx]; decide, fun _ => he10.trans he1C0.symm, fun h => by rw [hdeg3_all x hx] at h; cases h⟩⟩
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
    have hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    have hGThrCases : cert.gThrPrice = 0 ∨ cert.gThrPrice = 4 :=
      Or.inl (by change env.c.gThr = 0; rw [hGThrEq, hGThrSl])
    have hSurvC2 : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketCount D ec.E = 0 :=
      b16_cm4_survivingDoublePocketCount_zero D hT hm30 ec.E ec.leafEq hlfX
    have hStab : K4LeafExcisionStable D cert ec.E := {
      no_double := fun _ _ p _ hpMem => by
        have hemp : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges D ec.E = ∅ :=
          Finset.card_eq_zero.mp hSurvC2
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketSites at hpMem
        rw [hemp] at hpMem; simp at hpMem
      gThr_surv := fun _ hge2 => by
        change 2 ≤ env.c.gThr at hge2; rw [hGThrEq, hGThrSl] at hge2; omega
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
      fun h => by change 0 < env.c.gThr at h; rw [hGThrEq, hGThrSl] at h; cases h
    let CDsub := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
      hGThrFn hConn hCoreE hWF hNoP3 hNo00
    have hFaceLens := CDsub.property.1
    have hNoLeafInNonLp := CDsub.property.2.2.1
    have hSigInv := CDsub.property.2.2.2
    obtain ⟨hGeom, hSigLp⟩ := canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr D hT hchk hMatch ec.E
      hGThrFn hConn hCoreE hWF hNoP3 hNo00 hm30 ha1C hSurvC2
    have hSubCounts := canonicalizeCorridorDecomp_sameCert_counts_gThr D hT hchk hMatch ec.E
      hGThrFn hConn hCoreE hWF hNoP3 hNo00
    have hGuardsAt : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedPocketGuards D ec.E cert := {
      sMin_le := by change env.c.sMin ≤ _; rw [hsMinEq, hSMinSl]; exact Nat.zero_le _
      exactS_eq := fun h => by rw [hExactS] at h; cases h
      allowS1_false := fun h => by change env.c.allowS1 = false at h; rw [hAllowS1] at h; cases h
      c2_zero := fun _ => hSurvC2
      c2_le_one := fun h => by rw [hMaxC2] at h; cases h
      gThr_witness := hGThrFn
      c2_price_guard := fun h _ => by rw [hMaxC2] at h; cases h
    }
    have hGuardsCast := hGuardsAt.castCounts hSubCounts.1 hSubCounts.2
    have hC2Zero : CDsub.val.c2Count = 0 := hGuardsCast.c2_zero hMaxC2
    have hB0Eq : cert.B0 = 14 := by
      unfold DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0; change env.c.B - env.c.a - env.c.e1 - 2 * env.c.e2 = 14
      rw [hBEqEnv, haEq, he1Eq, he2Eq, hB15Sl, ha1Sl, he1Sl, he2Sl]
    have hGMaxEq : env.p.gMax = 4 := by rw [hpEq]; exact hGMaxSl
    have hGLpEq : env.p.gLpMax = 0 := by rw [hpEq]; exact hGLpSl
    have hS1gEq : env.p.s1gMax = 4 := by rw [hpEq]; exact hS1gSl
    have hCapEq : env.p.degCap = 8 := by rw [hpEq]; exact hCapSl
    have hDMinEq : env.p.degDMin = 4 := by rw [hpEq]; exact hDMinSl
    have hDMaxEq : env.p.degDMax = 8 := by rw [hpEq]; exact hDMaxSl
    let P := extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE
    let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
    let st := extractExcisedCoreStep D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
      hWF.leaf_per_site_le_one hNoP3 (fun i p hp => hWF.a_pos_no_double_leaf (by omega) i p hp) P CR
    have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
    have hgReq3 : gReqByB D.B ≤ 3 := by simp [hB16, gReqByB]
    have hLeafCm4 : ∀ b : Fin cert.B0, isLeafBlock (ec.E.blocks b) = true →
        match ec.E.blocks b with | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => True | _ => False := by
      intro b hb
      cases hbk : ec.E.blocks b with
      | ordinary _ => simp [isLeafBlock, hbk] at hb
      | singleEar _ _ => simp [isLeafBlock, hbk] at hb
      | forwardQuad _ _ => simp [isLeafBlock, hbk] at hb
      | backwardQuad _ _ => simp [isLeafBlock, hbk] at hb
      | leaf4 lf' _ =>
        exfalso
        have hxM : lf'.x ∈ attachedLeafSites D := by
          rw [← ec.leafEq]
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by rw [hbk]; simp [K4ExcisionBlock.excisedLeaves]⟩
        exact ((lk lf'.x hxM).2 hKndCm4).1 (leaf4_fanDegree_eq_two_b16 D (by omega) lf')
      | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => trivial
    have hG3 :
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = false → (CDsub.val.core_sig j).g ≤ env.p.gMax) ∧
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = true →
          (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ env.p.gLpMax) ∧
        (∀ j : Fin CDsub.val.R, match CDsub.val.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ =>
              (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
              (tipSig.isLp = true →
                tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
                (cert.e1 = 0 → cert.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
          | _ => True) := by
      refine ⟨fun j hNL => ?_, fun j hLp => ?_, fun j => ?_⟩
      · have hEq : CDsub.val.coreFanBnds j = (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P (st j).idxCore).fanBnds := rfl
        have hlen := CDsub.val.coreFanBnds_len j; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNL] at hlen
        have hfb := (a1_excised_fan_bounds_b16 D hT hm30 hB16 ec hWF ha1C he2C0 he10 he20 hConn hCoreE (st j).idxCore).1
          (hEq ▸ hNoLeafInNonLp.1 j hNL)
        change (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P (st j).idxCore).fanBnds.length ≤
          max 3 (fanDegree D (P.vertex (st j).idxCore)) at hfb
        have hlen' : (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P (st j).idxCore).fanBnds.length =
            (CDsub.val.core_sig j).g := hlen
        have hfLe3 : fanDegree D (P.vertex (st j).idxCore) ≤ 3 :=
          (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D (by
            have hm := P.vertex_mem (st j).idxCore
            rw [excisedInteriorSites_inter_shell ec.E] at hm; exact (Finset.mem_sdiff.mp hm).1)).trans
            (hg.1.trans hgReq3)
        rw [hGMaxEq]; omega
      · have hlen := CDsub.val.coreFanBnds_len j; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hLp] at hlen
        have hLb := (hSigLp.1 j hLp).2
        have hgl : (CDsub.val.core_sig j).gL < (CDsub.val.coreFanBnds j).length := by omega
        set b := (CDsub.val.coreFanBnds j)[(CDsub.val.core_sig j).gL]'hgl
        rw [List.getD_eq_getElem _ _ hgl] at hLb
        have hfb := (a1_excised_fan_bounds_b16 D hT hm30 hB16 ec hWF ha1C he2C0 he10 he20 hConn hCoreE (st j).idxCore).2
          ⟨b, List.getElem_mem hgl, hLeafCm4 b hLb⟩
        change (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P (st j).idxCore).fanBnds.length ≤ 1 at hfb
        have hlen' : (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P (st j).idxCore).fanBnds.length =
            1 + (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR := hlen
        rw [hGLpEq]; omega
      · have hSL := CDsub.val.step_len_ok j; have hNLj := hNoLeafInNonLp.2 j; have hLpj := hSigLp.2 j
        cases hst : CDsub.val.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
          rw [hst] at hSL hNLj hLpj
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
          have hFanBEq : fanB = (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
              (finRotate P.size (st j).idxCore)).fanBnds := List.append_cancel_left hB1
          have hShP := (st j).shellSites_perm
          have hTipVert : P.vertex (finRotate P.size (st j).idxCore) = tip := by
            rw [hStEq, hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hShP
            simp only [K4CorridorStep.shellSites, List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ,
              Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one] at hShP
            rw [(st j).idxCore_eq] at hShP
            exact List.mem_singleton.mp ((List.Perm.cons_inv hShP).symm.mem_iff.mp List.mem_cons_self)
          refine ⟨fun hNL => ?_, fun hLp => ?_⟩
          · have hfb := (a1_excised_fan_bounds_b16 D hT hm30 hB16 ec hWF ha1C he2C0 he10 he20 hConn hCoreE
              (finRotate P.size (st j).idxCore)).1 (hFanBEq ▸ hNLj hNL)
            change (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
              (finRotate P.size (st j).idxCore)).fanBnds.length ≤
              max 3 (fanDegree D (P.vertex (finRotate P.size (st j).idxCore))) at hfb
            rw [hTipVert] at hfb
            have hfLe3 : fanDegree D tip ≤ 3 :=
              (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
                (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hss.2.1).1).1).1).trans
                (hg.1.trans hgReq3)
            have hsigG : fanB.length = tipSig.g := by
              have := hSL.1; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNL] at this; exact this
            rw [hGMaxEq, hS1gEq, ← hsigG, hFanBEq]; omega
          · rw [hGLpEq, hS1gEq]
            have hgl : tipSig.gL < fanB.length := by rw [hSL.1]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hLp]; omega
            have hLb := (hLpj hLp).2; rw [List.getD_eq_getElem _ _ hgl] at hLb
            have hfb := (a1_excised_fan_bounds_b16 D hT hm30 hB16 ec hWF ha1C he2C0 he10 he20 hConn hCoreE
              (finRotate P.size (st j).idxCore)).2 ⟨fanB[tipSig.gL]'hgl, hFanBEq ▸ List.getElem_mem hgl, hLeafCm4 _ hLb⟩
            rw [← hFanBEq, hSL.1] at hfb; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hLp] at hfb; omega
    have hPB : K4SliceParamBoundsA1 D cert ec.E env entries CDsub.val := {
      gLp_span := by rw [hGLpEq, hB0Eq]; decide
      core_g_le := hG3.1
      core_gLp_le := hG3.2.1
      reg_ok := fun hr => (hRegNe0 hr).elim
      singlePocket_bounds := fun j => by have hj := hG3.2.2 j; revert hj; cases CDsub.val.step j <;> exact id
      deep_deg_bounds := fun v hv => by
        have hd4 := interior_degree_ge_four D (DeepSites_subset_interior D hv)
        refine ⟨by rw [hDMinEq]; exact hd4, hCap4, fun _ => by rw [hDMinEq, hCapEq]; decide,
          fun _ => by rw [hCapEq, hDMaxEq]; exact Nat.min_le_right _ _,
          fun h1 => by change env.c.d = 1 at h1; rw [hdEq, hdSl] at h1; omega,
          fun h1 _ => by change env.c.d = 1 at h1; rw [hdEq, hdSl] at h1; omega,
          fun hd2 hb0 => by
            have hDPos' : ∀ w ∈ DeepSites D, 1 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D w := fun w hw => by
              rcases CDsub.val.deep_euler with h1 | ⟨_, hPos⟩
              · change env.c.d = 1 at h1; change 2 ≤ env.c.d at hd2; omega
              · exact hPos w hw
            exact deepBranchCount_zero_tauAll_and_idx_of_cover hcache hinit D hMatch hd2 hDPos'
              (Or.inr (by rw [hpEq]; exact hTauCov)) hv hb0⟩
      intCore_domain := fun hIc => by rw [hUseIcF] at hIc; cases hIc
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
      intro j; refine ⟨?_, ?_⟩
      · unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
        cases hLp : (CDsub.val.core_sig j).isLp
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hG3.1 j hLp; rw [hGMaxEq] at this; omega
        · simp only [↓reduceIte]; have := hG3.2.1 j hLp; rw [hGLpEq] at this; omega
      · have hSL := CDsub.val.step_len_ok j; have hS1 := hG3.2.2 j
        cases hst : CDsub.val.step j with
        | directSSO _ => dsimp only [K4CorridorStep.fanBnds, List.length_nil]; omega
        | singlePocket _ tipSig _ _ _ _ fanB _ =>
          rw [hst] at hSL hS1; dsimp only [K4CorridorStep.fanBnds]; rw [hSL.1]
          unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
          cases hLp : tipSig.isLp
          · simp only [Bool.false_eq_true, ↓reduceIte]; have := hS1.1 hLp; rw [hGMaxEq, hS1gEq] at this; omega
          · simp only [↓reduceIte]; have := (hS1.2 hLp).1; rw [hGLpEq] at this; omega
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
      hAutoDom hGeom ha1C hAllowS1 hMaxC2 hOOSep0 hFanLt
      (fun hIc => by rw [hUseIcF] at hIc; cases hIc)
      (fun hf _ => (b16Cm4_ddEdgesZeroPrice hcache hdB hBun hsi hinit ha1C hf).2)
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

/-! ## Section 4: End-to-End Exports Plugging Straight into `FlowDuality.OneCapEdgeBounds` -/

/-- `hNoCm4B16` closed under `doublePocketCount D = 0` (**only** `hParityB16Cm4`, zero Patch #6!). -/
theorem hNoCm4B16_of_c2_zero
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB16 : D.B = 16) (ha1 : attachedLeafCount D = 1)
    (_hc2 : doublePocketCount D = 0) :
    ∀ x ∈ attachedLeafSites D, fanDegree D x = 2 :=
  hNoCm4B16_of_long_deg5 D hT hm30 hB16 ha1 fun lf h3 _ =>
    b16_cm4Deg5_refuted_of_c2_zero hParityB16Cm4 D hT hm30 hB16 ha1 lf h3

theorem b16_cm4Deg5_refuted
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB16 : D.B = 16) (ha1 : attachedLeafCount D = 1)
    (lf : PhysicalLeaf3Step D) (hfan3 : fanDegree D lf.x = 3) :
    False :=
  b16_cm4Deg5_refuted_of_c2_zero hParityB16Cm4 D hT hm30 hB16 ha1 lf hfan3

/-- Exact match to `FlowDuality.OneCapEdgeBounds`'s `hCm4B16Long` parameter. -/
theorem hCm4B16Long_closed
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → attachedLeafCount D = 1 →
      ∀ lf : PhysicalLeaf3Step D, fanDegree D lf.x = 3 →
        (88 : ℝ) / 100 < chainPolarSpan D 3 lf.k0 → False :=
  fun D hT hm30 hB16 ha1 lf hfan3 _ =>
    b16_cm4Deg5_refuted hParityB16Cm4 D hT hm30 hB16 ha1 lf hfan3

theorem hNoCm4B16_closed
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → attachedLeafCount D = 1 →
      ∀ x ∈ attachedLeafSites D, fanDegree D x = 2 :=
  fun D hT hm30 hB16 ha1 =>
    hNoCm4B16_of_long_deg5 D hT hm30 hB16 ha1
      (hCm4B16Long_closed hParityB16Cm4 D hT hm30 hB16 ha1)

/-- **`#3 k4A1SliceClosed` completely closed** (zero geometric/math gaps remain;
depends only on Patch #7 `hParity`/`hParityB16Cm4`, Patch #6 `hMatchesC2Patch` for the
`c2 = 1` `B = 16` branch, and `hB17D1OpenChain` from `OneDeep.NoncleanExclusion`). -/
theorem k4A1SliceClosed_all_closed
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true)
    (hB17D1OpenChain : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D →
      D.m = 30 → D.B = 17 → deepCount D = 1 →
      quadCapCount D = 0 → attachedLeafCount D = 1 → doublePocketCount D = 0 →
      ((singleEarCount D = 1 ∧ ∀ v ∈ DeepSites D, siteDegree D v = 8) ∨
       singleEarCount D = 2) → False) :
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
      False :=
  k4A1SliceClosed_edge_final hParity hB17D1OpenChain
    (hCm4B16Long_closed hParityB16Cm4)

/-- **`#5 a1ExcisedClose` completely closed** (zero geometric/math gaps remain;
depends only on `hParity`/`hParityB16Cm4`). -/
theorem a1ExcisedClose_all_closed
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true) :
    ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D →
      ∀ (x : Fin D.m) (E : K4ExcisedComplex D (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeafActiveB0 D x)),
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
            excisedDomainPoint D ∈ e.box → False :=
  a1ExcisedClose_edge_final hParity
    (hCm4B16Long_closed hParityB16Cm4)

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapShortCut
