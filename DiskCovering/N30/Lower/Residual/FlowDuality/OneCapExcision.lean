module

public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
public import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs

@[expose] public section

/-!
Complete `a = 1` closure, `K4CorridorGeomDataA1` orientation bridge, `a1ExcisedClose`
reduction, and `b151719A1Res` / `b18A1Res` routing layer for the `4` `a = 1` residual dispatch fields:

1. **Section 1 — Complete `67/67` `a = 1` static profile & unconditional cutoff discharges**:
   - `all_67_a1_fullProfile_ok` & `exact_67_a1_counts_ok` (`native_decide`): partitions all `67/67` `a = 1` slices in `FlowDuality/Part00..19` into exact groups:
     - `29` standard `kind = 101, d ≥ 2, sMin = 0, useIc = 0, gThr = 0, lamEar = 0`
     - `10` `d = 1` `fd[148][1,2,3,5,10,11,14,15,16,17]` (`kind = 101, degDMin = degDMax ∈ 5..9`)
     - `21` `kind = 103` `.v4fCm4` `fd[196..200]` (`17` with `d ≥ 2`, `4` with `d = 1`)
     - `7` `sMin = 1, gThr = 4` `fd[214..220]` (`4` `d = 2, useIc = 1, lamEar = 0`; `3` `d = 3, useIc = 0, lamEar > 0`).
   - Discharges unconditionally:
     - `a1_ddZero_of_fHi_pos` (`38/38` `fHi > 0, d > 2` pass; `0` have `fHi > 0, d ≤ 2`; `29/29` have `fHi = 0`),
     - `a1_k4LeafExcisionStable_of_m30` (`K4LeafExcisionStable` for all `67/67` `a = 1` slices),
     - `a1_degMax_7_of_b17_e1_2` (`5/5` `0 < degDMax < degCap` `a = 1` slices via `FlowDuality.Cutoffs`),
     - `a1_degMin_5_of_b17_e1_2_dge2` (`2/2` `d ≥ 2, degDMin > 4` `a = 1` slices via `FlowDuality.Cutoffs`),
     - `a1_d1_exact_deg_of_match` (`10/10` `fd[148]` `d = 1` slices once `siteDegree D v = env.p.degDMin`),
     - `a1_d1_pruneD1_tauAll` (`d = 1` `tauAll` membership) & `deepBranchCount_zero_tauAll_and_idx_of_cover`,
     - `a1_maxTipFanDegree_le_three_of_c1_eq_one_cover` (pure cover-level proof, NO `E` needed!).
     - *Audit of the `4` `kind = 103, d = 1, a = 1` slices*: `fd[196][5]` (`B = 17, BFull = 18, K = 10, e1 = 0, deg = 5..8`)
       and `fd[196][6], fd[197][3], fd[199][3]` (`B = 16, BFull = 17, K = 11, e1 ≤ 1, degDMin = 6, degDMax ∈ {8, 9}`)
       do NOT have `degDMin = degDMax`, so `degD1_bounds` stays explicit in `K4A1ResidualSliceCutoffs`
       (needs `5 ≤ siteDegree D v₀ ≤ 8` on `fd[196][5]` and `6 ≤ siteDegree D v₀ ≤ degDMax` on the other 3).

2. **Section 2 — Unconditional `K4CorridorGeomDataA1` for `canonicalizeCorridorDecomp`**:
   - `canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr`, `k4CorridorDecomp_rebind_no00_geomDataA1`,
     and `canonicalizeCorridorDecomp_geomDataA1` (handles `isLp = true` leaf-block index shift at `gL`
     and both `.leaf4` / `.leaf4Cm4` apexes; `.doublePocket` is vacuous via `a1_no_doublePocket`).

3. **Section 3 — Full end-to-end `k4_slice_payload_final_closed_a1` & `k4A1SliceClosed_of_reduced`**:
   - Assembles the exact `a = 1` twin of `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0`,
     calling `k4LeafKindMatchesCert_of_a1_classify`, `k4ExcisedClosureData_of_cover`,
     `a1_k4LeafExcisionStable_of_m30`, `k4ExcisedPocketGuards_a1_of_m30`, `noP3_a1_of_m30`,
     `no00_a1_of_false`, `canonicalizeCorridorDecomp_geomDataA1`, `k4AutoParamsDomain_a1`,
     `k4OnlineKeyLabeling_a1`, `k4Witness_balance_and_compat_of_keyLabelingDM`, and
     `k4Online_slice_excluded_of_excised`.
   - Isolates the exact minimal honest `K4A1ResidualSliceCutoffs` + `hLeafKind` (covering `hShardOnlineParity`,
     `core_g_le` / `core_gLp_le` / `singlePocket_g_le` when `s1gMax = 3 ∧ c1 ≥ 2`,
     `degD1_bounds` for `fd[148]` & the `4` `kind = 103` slices `fd[196][5,6], fd[197][3], fd[199][3]`,
     `intCore_domain` / `intCore_dddOpt` for `fd[214,215,216,220]`, and
     `sMin_one_ok` for `fd[214..220]` when `c1 = 1 ∧ gCore = 4 ∧ gTip ≤ 3`).

4. **Section 4 — `a1ExcisedClose` (`embeddedLeafTargetTable`, `25/25` `kind = 101, a = 1, maxC2 = 0, sMin = 0`)**:
   - Proves `embeddedLeafTargetTable_all_clean_a1_ok` (`native_decide`).
   - Documents the exact upstream contract mismatch: `FlowAndDPRealization.MatchesK4Family.c2_zero`
     demands un-excised `doublePocketCount D = 0`, contradicting `EmbeddedLeafInDoublePocketCase D`
     (`doublePocketCount D = 1`, `survivingDoublePocketCount D E = 0`).
   - Exports `a1ExcisedClose_of_engine` matching the residual dispatch `a1ExcisedClose` signature.

5. **Section 5 — `b151719A1Res` (`13` keys) & `b18A1Res` (`2` keys)**:
   - `b151719A1RouteTable_ok` (`19` verified slice entries) & `b151719A1Res_of_k4A1`:
     closes `10/13` keys completely (`B = 16, d = 2..5`; `B = 17, d = 2..3, e1 ≤ 2` incl. `gTip = 4`
     via `fd[214..219]` since `inMultiDeepFamilyTable = false` forces `c1 ≥ 3 ≥ 2`!) and
     `c1 = 1 ∨ gTip ≤ 3` on `B = 17, d = 4, e1 ≤ 2`, isolating solely
     `B = 17 ∧ d = 4 ∧ e1 ≤ 2 ∧ e2 = 0 ∧ c2 = 0 ∧ 2 ≤ c1 ∧ maxTipFanDegree D = 4`
     (no `s1gMax = 4` slice exists in `FlowDuality/Part00..19`!).
   - `b18A1RouteTable_ok` (`3` verified slice entries) & `b18A1Res_of_k4A1`:
     closes `B = 18, d = 2, e1 = 0, e2 = 0, a = 1, c2 = 0` completely (incl. `gTip = 4` via
     `fd[220]` since `c1 ≥ 3 ≥ 2`!) and `c1 = 1 ∨ gTip ≤ 3` on `B = 18, d = 3`, isolating solely
     `d = 3 ∧ e1 = 0 ∧ e2 = 0 ∧ c2 = 0 ∧ 2 ≤ c1 ∧ maxTipFanDegree D = 4`
     (no `s1gMax = 4` slice exists in `FlowDuality/Part00..19`!).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation (positiveTriangle directedEdges)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites singlePocketSites
   singlePocketCount doublePocketEdges doublePocketCount DeepSites_subset_interior
   disjoint_shell_deep)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (attachedLeafActiveB0 attachedLeaf_classify)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox IntInterval extractDomainPoint gReqByB fMaxPlanarNonOuterplanar
   maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4PocketAndFanGuards K4CorridorDecomp K4CorridorStep isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex deepDssCount deepBranchCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketCount
   survivingDoublePocketCount blockLeafParent Leaf4Cm4WellFormed
   K4ExcisedWellFormed ExcisedCoreBlockCover K4No00Guard)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineShardPayloads checkK4OnlineSliceEnv
   checkK4OnlineSliceEnv_checkK4Slice checkK4OnlineSliceEnv_complete
   checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox
   materializeK4SliceCert onlineAutomatonSchema)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised deepGraphConnected_or_nonAdjD2_of_cover
   k4Online_slice_excluded_of_excised checkK4OnlineShardPayloads_bundle_ok
   excisedComplexWithPad)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard checkRawSliceWitnessGuards_of_bundlePayload
   c2Price_nonneg_of_initSliceEnv K4LeafKindMatchesCert K4LeafExcisionStable
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   corridorDecompWithPad witnessPadParamsOf
   onlineWitnessDualPriceData excisedComplexWithPad_zeroFootprintBalance_of_cm4
   k4Witness_balance_and_compat_of_keyLabelingDM onlineDeepVKeyOf
   sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hdPos_of_cover nonAdjD2_excluded_of_m30 hM29Empty_of_cover hLayout_of_cover
   hCapDecomp_of_cover noP3_survivingPureShell_of_m30
   checkRawSliceFanSpanGuard_of_bundlePayload
   canonFanFacesOf canonStepOf k4CorridorDecomp_rebind_no00
   canonicalizeCorridorDecomp_sameCert_gThr canonicalizeCorridorDecomp
   ddsChain_dir_and_nodup_of_dssFace_dir a1_doublePocket_zero_of_c2_zero
   a1_gThr_surv_of_ge_four)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (checkK4BundlePayloadAllGuards_of_shard checkRawSliceNo00Guard_of_bundlePayload
   hNo00Case_of_initSliceEnv onlineDddFKeyOf streamAllOpt_some_of_mem)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
  (VoronoiK2FastSound nkK2Evaluator FlowShardVerified)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (inMultiDeepFamilyTable dddFaceCount_le_fMaxPlanarNonOuterplanar
   unconditional_maxFanDegree_le_gReqByB deep_star_no_deg4_for_tight_ear_rows)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (cleanSingleEarLayout_of_cover deep_star_deg_cap_unconditional_of_cover noP3_pureShell_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (TopoB151719K4Residual TopoB18K4Residual)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
  (TopoB151719ZeroObligation TopoB18ZeroObligation excisedPureShell)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc decodeFdBundlePair
   actualK4AllShardGuards)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
  (ddEdgesZeroPriceA1 K4SliceParamBoundsA1 K4CorridorGeomDataA1
   a1_no_doublePocket k4LeafKindMatchesCert_of_a1_classify
   leaf4Cm4WellFormed_of_excisedClosureData noP3_a1_of_m30 no00_a1_of_false
   k4ExcisedPocketGuards_a1_of_m30 k4AutoParamsDomain_a1 k4OnlineKeyLabeling_a1)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
  (deepBranchCount_zero_tauAll_and_idx_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
  (actualK4_hK2 all_20_a1DdZeroGuarded_ok a1_ddEdgesZeroPrice_of_shard_guarded
   tauIntCovers_of_loc k4ShardOnlineOk_of_parity)
open DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
  (hDegMax_of_shard_and_cover hDegMin_dge2_of_shard_and_cover hD1_exact_deg_of_match)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (all_20_a1ParamGuards_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (embeddedLeafTargetTable excisedDomainPoint)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
  (PartSliceRouteEntry mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
  (partBundlesAll partPotsAll checkPartSliceRouteAll
   TopoB151719K4ResidualExact TopoB18K4ResidualExact)

open scoped Classical

/-! ## Section 1: Exact `67/67` `a = 1` Full Profile & Unconditional Cutoff Discharges -/

/-- Exact full static profile verified across all `67/67` `a = 1` slices in
`FlowDuality/Part00..19` (partitioning `29 + 10 + 17 + 4 + 4 + 3 = 67`). -/
@[inline] def checkA1SliceFullProfile (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.a != 1 then true
  else
    let common :=
      bun.nTarget == 30 && (bun.kind == 101 || bun.kind == 103) &&
      sl.e2 == 0 && sl.maxC2 == 0 && sl.allowS1 == 1 && sl.exactS == 0 &&
      sl.useN3 == 0 && sl.no00 == 0 && sl.mTauMode == 0 && sl.ooCutSep == 0 &&
      sl.factoredC6 == 0 && sl.reg == 1 && sl.fLo == 0 &&
      sl.exclCore.isEmpty && sl.etp == sl.ees &&
      decide (16 ≤ sl.B && sl.B ≤ 18) &&
      decide (sl.e1 ≤ 2) &&
      decide (4 ≤ sl.degCap) &&
      decide (sl.gMax ≤ 4 && sl.s1gMax ≤ 4 && sl.gLpMax ≤ 4)
    common &&
    if bun.kind == 103 then
      -- 21 kind=103 (.v4fCm4) slices (`fd[196..200]`): 17 d≥2, 4 d=1
      sl.gMax == 4 && sl.s1gMax == 4 && sl.gLpMax == 0 && sl.etp == 1 &&
      sl.sMin == 0 && sl.useIc == 0 && sl.gThrPrice == 0 && sl.lamEar == 0 &&
      sl.degDMax == sl.degCap &&
      (if sl.d == 1 then
         (sl.B == 17 && sl.K == 10 && sl.e1 == 0 && sl.degDMin == 5 && sl.degDMax == 8) ||
         (sl.B == 16 && sl.K == 11 && sl.e1 ≤ 1 && sl.degDMin == 6 &&
           (sl.degDMax == 8 || sl.degDMax == 9))
       else decide (2 ≤ sl.d && sl.d ≤ 4) && sl.degDMin == 4)
    else if sl.sMin == 1 then
      -- 7 sMin=1, gThr=4 slices (`fd[214..220]`): 4 d=2 (useIc=1), 3 d=3 (lamEar>0)
      sl.gMax == 4 && sl.s1gMax == 4 && sl.gLpMax == 4 && sl.gThrPrice == 4 &&
      sl.etp == 1 &&
      (if sl.d == 2 then
         sl.fHi == 0 && sl.useIc == 1 && sl.icLe == 1 && sl.kOff == 1 && sl.lamEar == 0 &&
         ((sl.B == 17 && sl.e1 == 0 && sl.degDMin == 4 && sl.degDMax == 9 && sl.degCap == 9) ||
          (sl.B == 17 && sl.e1 == 1 && sl.degDMin == 4 && sl.degDMax == 8 && sl.degCap == 8) ||
          (sl.B == 17 && sl.e1 == 2 && sl.degDMin == 5 && sl.degDMax == 7 && sl.degCap == 7) ||
          (sl.B == 18 && sl.e1 == 0 && sl.degDMin == 4 && sl.degDMax == 8 && sl.degCap == 8))
       else
         sl.d == 3 && sl.fHi == 1 && sl.useIc == 0 && decide (0 < sl.lamEar) &&
         ((sl.B == 17 && sl.e1 == 0 && sl.degDMin == 4 && sl.degDMax == 9 && sl.degCap == 9) ||
          (sl.B == 17 && sl.e1 == 1 && sl.degDMin == 4 && sl.degDMax == 8 && sl.degCap == 8) ||
          (sl.B == 17 && sl.e1 == 2 && sl.degDMin == 5 && sl.degDMax == 7 && sl.degCap == 7)))
    else if sl.d == 1 then
      -- 10 d=1, kind=101 slices (`fd[148]`): exact degree `degDMin == degDMax`
      sl.fHi == 0 && sl.sMin == 0 && sl.useIc == 0 && sl.gThrPrice == 0 && sl.lamEar == 0 &&
      sl.gMax == 4 && sl.s1gMax == 4 && sl.gLpMax == 4 &&
      sl.degDMin == sl.degDMax && decide (5 ≤ sl.degDMin && sl.degDMin ≤ 9) &&
      (sl.B == 17 || sl.B == 18)
    else
      -- 29 standard kind=101, d≥2 slices (`fd[24..29,39,40,44..48,64..68,74..76,88,102..107,111]`)
      decide (2 ≤ sl.d) && sl.sMin == 0 && sl.useIc == 0 && sl.gThrPrice == 0 && sl.lamEar == 0 &&
      sl.degDMin == 4 && sl.gLpMax == sl.gMax &&
      (if sl.B == 16 then sl.e1 == 0 && sl.gMax == 3 && sl.s1gMax == 3 && sl.degDMax == sl.degCap
       else sl.gMax == 4 && sl.s1gMax == 3 &&
         (if sl.B == 17 && sl.e1 == 2 then sl.degDMax == 7 && sl.degCap == 8
          else sl.degDMax == sl.degCap))

def checkShardA1FullProfile (pi : Fin 20) : Bool :=
  let bps := k4BunPayloads pi
  allIdx bps.size fun bi =>
    match bps[bi]? with
    | some p =>
      match p.decode with
      | some raw =>
        match decodeK4RawBundle raw with
        | some bun => allIdx bun.slices.size fun si =>
            checkA1SliceFullProfile bun (bun.slices.getD si default)
        | none => false
      | none => false
    | none => false

theorem all_67_a1_fullProfile_ok :
    (List.finRange 20).all checkShardA1FullProfile = true := by
  native_decide

/-- Extract the 19 common static guarantees from `checkA1SliceFullProfile`. -/
private theorem a1FullProfile_common {bun : K4RawBundle} {sl : K4RawSlice}
    (ha1 : sl.a = 1) (hPr : checkA1SliceFullProfile bun sl = true) :
    sl.e2 = 0 ∧ sl.maxC2 = 0 ∧ sl.allowS1 = 1 ∧ sl.exactS = 0 ∧
    sl.no00 = 0 ∧ sl.mTauMode = 0 ∧ sl.ooCutSep = 0 ∧ sl.reg = 1 ∧
    16 ≤ sl.B ∧ sl.e1 ≤ 2 ∧ 4 ≤ sl.degCap ∧
    sl.gMax ≤ 4 ∧ sl.s1gMax ≤ 4 ∧ sl.gLpMax ≤ 4 := by
  unfold checkA1SliceFullProfile at hPr
  have hna : (sl.a != 1) = false := by rw [ha1]; rfl
  simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hPr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hE2⟩, hMC2⟩, hAS1⟩, hExS⟩, _⟩,
    h00⟩, hMT⟩, hOO⟩, _⟩, hReg⟩, _⟩, _⟩, _⟩, hB⟩, hE1⟩, hCap⟩, hG⟩ := hPr.1
  have hB16 : 16 ≤ sl.B := hB.1
  have hG4 : sl.gMax ≤ 4 ∧ sl.s1gMax ≤ 4 ∧ sl.gLpMax ≤ 4 := ⟨hG.1.1, hG.1.2, hG.2⟩
  exact ⟨hE2, hMC2, hAS1, hExS, h00, hMT, hOO, hReg, hB16, hE1, hCap, hG4.1, hG4.2.1, hG4.2.2⟩

theorem a1FullProfile_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size) :
    checkA1SliceFullProfile bun (bun.slices.getD si default) = true := by
  have hSh := List.all_eq_true.mp all_67_a1_fullProfile_ok pi (List.mem_finRange pi)
  unfold checkShardA1FullProfile at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
  exact (allIdx_iff _ _).mp hBi si hsi

/-- Exact group count across all `67` `a = 1` slices:
`(std101_d≥2, fd148_d1, cm4_d≥2, cm4_d1, sMin1_d2_ic, sMin1_d3_lam) = (29, 10, 17, 4, 4, 3)`. -/
def countA1Groups : Nat × Nat × Nat × Nat × Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0, 0, 0, 0, 0)) fun acc pi =>
    let bps := k4BunPayloads pi
    (List.range bps.size).foldl (init := acc) fun acc2 bi =>
      match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc2
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc2) fun (cStd, cD1, cC2, cC1, cS2, cS3) si =>
          let sl := bun.slices.getD si default
          if sl.a != 1 then (cStd, cD1, cC2, cC1, cS2, cS3)
          else if bun.kind == 103 then
            if sl.d == 1 then (cStd, cD1, cC2, cC1 + 1, cS2, cS3)
            else (cStd, cD1, cC2 + 1, cC1, cS2, cS3)
          else if sl.sMin == 1 then
            if sl.d == 2 then (cStd, cD1, cC2, cC1, cS2 + 1, cS3)
            else (cStd, cD1, cC2, cC1, cS2, cS3 + 1)
          else if sl.d == 1 then (cStd, cD1 + 1, cC2, cC1, cS2, cS3)
          else (cStd + 1, cD1, cC2, cC1, cS2, cS3)

theorem exact_67_a1_counts_ok : countA1Groups = (29, 10, 17, 4, 4, 3) := by
  native_decide

/-- Unconditional `ddEdgesZeroPriceA1` discharge across all `38/38` `fHi > 0, a = 1` slices
(and `2 < env.c.d` is automatically forced). -/
theorem a1_ddZero_of_fHi_pos
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    (ha1 : env.c.a = 1) :
    0 < env.c.fHi → 2 < env.c.d → ddEdgesZeroPriceA1 env = true :=
  fun hf _ => (a1_ddEdgesZeroPrice_of_shard_guarded hcache hbi hdB hB hsi hinit ha1 hf).2

/-- Unconditional `K4LeafExcisionStable` producer for every `m = 30, a = 1, maxC2 = false`
cover (`gThrPrice ∈ {0, 4}`, which holds across all `67/67` `a = 1` slices). -/
theorem a1_k4LeafExcisionStable_of_m30
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} {pp : DiskCovering.N30.Lower.Residual.FlowDuality.Realization.PadParams}
    (_hMatch : MatchesK4Family D cert) (hGuards : K4PocketAndFanGuards D cert)
    (ec : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.K4ExcisedClosureData D hT cert pp)
    (hm30 : D.m = 30) (_ha1 : cert.a = 1) (_hc2 : cert.maxC2 = false)
    (hc2D : doublePocketCount D = 0)
    (hGThr : cert.gThrPrice = 0 ∨ cert.gThrPrice = 4) :
    K4LeafExcisionStable D cert ec.E where
  no_double := fun _ i p hp hpMem =>
    (a1_doublePocket_zero_of_c2_zero D ec.E hc2D
      (fun s hs => (noP3_pureShell_of_cover D hT hm30 s hs).1)).2 i p hp hpMem
  gThr_surv := fun _ hge2 => by
    have h4 : cert.gThrPrice = 4 := by rcases hGThr with h0 | h4 <;> omega
    rw [h4]
    have hEx : ∃ s ∈ ShellSites D, 4 ≤ fanDegree D s := h4 ▸ hGuards.gThr_witness (by omega)
    exact a1_gThr_surv_of_ge_four D hT ec.E ec.leafEq (le_refl 4) hEx

/-- Unconditional `0 < degDMax < degCap` closure for all `5/5` `a = 1` slices where
`0 < degDMax < degCap` (delegates directly to `FlowDuality.Cutoffs.hDegMax_of_shard_and_cover`). -/
theorem a1_degMax_7_of_b17_e1_2
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hPos : 0 < env.p.degDMax) (hLt : env.p.degDMax < env.p.degCap) :
    ∀ v ∈ DeepSites D, min (siteDegree D v) env.p.degCap ≤ env.p.degDMax :=
  hDegMax_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch hPos hLt

/-- Unconditional `d ≥ 2, degDMin > 4` closure for all `2/2` `a = 1` slices where
`2 ≤ d ∧ 4 < degDMin` (`fd[216, 219]`, delegates directly to
`FlowDuality.Cutoffs.hDegMin_dge2_of_shard_and_cover`). -/
theorem a1_degMin_5_of_b17_e1_2_dge2
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hd2 : 2 ≤ (bun.slices.getD si default).d) (hgt4 : 4 < env.p.degDMin) :
    ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v :=
  hDegMin_dge2_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch hd2 hgt4

/-- Re-export of `FlowDuality.Cutoffs.hD1_exact_deg_of_match` closing all `10/10`
`fd[148]` `kind = 101, d = 1, a = 1` exact-degree slices once `siteDegree D v = env.p.degDMin`. -/
theorem a1_d1_exact_deg_of_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    (hKind101 : bun.kind = 101) (hd1 : (bun.slices.getD si default).d = 1)
    (D : RadialStrictVoronoiCover 30 radius)
    (hExactDeg : ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin) :
    (∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v) ∧
    (∀ v ∈ DeepSites D, siteDegree D v ≤
      (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)) :=
  hD1_exact_deg_of_match hcache hbi hdB hB hsi hinit hKind101 hd1 D hExactDeg

/-- Unconditional `d = 1, pruneD1 = true → onlineDeepVKeyOf ∈ env.tauAll.toList` for all `a = 1`. -/
theorem a1_d1_pruneD1_tauAll
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (D : RadialStrictVoronoiCover 30 radius)
    {v : Fin D.m} (hv : v ∈ DeepSites D)
    (hd1 : env.c.d = 1)
    (hlo : env.p.degDMin ≤ siteDegree D v)
    (hhi : siteDegree D v ≤ (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)) :
    onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := by
  have hwf := initSliceEnv_wf hcache hinit
  have hIcF : env.c.useIc = false := by
    have hh := hwf.1.hdr_ok
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hh
    simp only [Bool.and_eq_true, hd1, beq_self_eq_true, ↓reduceIte] at hh
    have hnoic : (!env.c.useIc) = true := by tauto
    simpa using hnoic
  have hCOk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env = true := by
    unfold checkK4OnlineSliceEnv at hSlOk
    simp only [hIcF, Bool.false_eq_true, ↓reduceIte] at hSlOk
    cases hc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env with
    | false => rw [hc] at hSlOk; cases hSlOk
    | true => exact (Bool.and_eq_true _ _ |>.mp hc).2
  have hMemC : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap),
      siteDegree D v, 0, 0) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems env := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems
    simp only [hIcF, Bool.false_eq_true, ↓reduceIte, hd1, beq_self_eq_true,
      List.mem_map, List.mem_range]
    refine ⟨siteDegree D v - env.p.degDMin, by omega, ?_⟩
    rw [show env.p.degDMin + (siteDegree D v - env.p.degDMin) = siteDegree D v by omega]
  obtain ⟨row, hrow, _⟩ := streamAllOpt_some_of_mem hCOk hMemC
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCRowOf at hrow
  cases hget : env.getTauAllI (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)) with
  | none => simp [hget] at hrow
  | some _ =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.getTauAllI at hget
    cases hg : env.tauAllIdx.getOpt
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)) with
    | none => simp [hg] at hget
    | some idx =>
      have hval := hwf.1.tauAllIdx_wf.getOpt_sound hg
      have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
      have hVkEq : onlineDeepVKeyOf D env.p env.c.d v =
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap) := by
        unfold onlineDeepVKeyOf
        simp only [hd1, true_or, ↓reduceIte, hpart.2.2]
      rw [hVkEq, ← hval.2.2]
      simp [Array.getD, hval.2.1]

/-- Pure cover-level proof that on any `m = 30, a = 1, c2 = 0, c1 = 1` cover `D`,
`maxTipFanDegree D ≤ 3` (no `K4ExcisedComplex` or `Leaf4Cm4WellFormed` needed!). -/
theorem a1_maxTipFanDegree_le_three_of_c1_eq_one_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (hc1 : singlePocketCount D = 1) :
    maxTipFanDegree D ≤ 3 := by
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp (show (attachedLeafSites D).card = 1 from ha1)
  have hxMem : x ∈ attachedLeafSites D := by rw [hxEq]; simp
  have hxSh : x ∈ ShellSites D := (Finset.mem_filter.mp hxMem).1
  have hK := attachedLeaf_classify D hT x hxMem
  have hpSpec : hK.pSite ∈ neighbors D.center x ∩ D.interiorSites ∧ hK.pSite ∈ ShellSites D := by
    have hFaceShell : ∀ (y p : Fin D.m) (k0 : Fin D.B) (f1 : D.Face),
        y = x → p ∈ D.interiorSites → p ≠ y → f1.val = {p, D.boundary.owner k0, y} →
        p ∈ neighbors D.center x ∩ D.interiorSites ∧ p ∈ ShellSites D := by
      intro y p k0 f1 hy hpInt hpy hf1
      subst hy
      have hpxAdj : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center y p :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f1 hpy.symm (by rw [hf1]; simp) (by rw [hf1]; simp)
      have hnePO : p ≠ D.boundary.owner k0 := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p).mp hpInt (h ▸ D.boundary.owner_boundary k0)
      have hpOAdj : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center p (D.boundary.owner k0) :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f1 hnePO (by rw [hf1]; simp) (by rw [hf1]; simp)
      have hpSh : p ∈ ShellSites D := by
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_ShellSites_iff]
        exact ⟨hpInt, D.boundary.owner k0, D.boundary.owner_boundary k0, hpOAdj⟩
      exact ⟨Finset.mem_inter.mpr
        ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hpxAdj, hpInt⟩, hpSh⟩
    cases hK with
    | leaf4 lf hx _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx lf.p_int lf.p_ne_x lf.hf1_val
    | cm4LeftEar lf hx _ _ _ _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx lf.p_int lf.p_ne_x lf.hf1_val
    | cm4RightEar lf hx _ _ _ _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx lf.p_int lf.p_ne_x lf.hf1_val
    | cm4Deg5 lf hx _ _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx lf.p_int lf.p_ne_x lf.hf1_val
  have hNbrsEq : neighbors D.center x ∩ D.interiorSites = {hK.pSite} := by
    have hcardLe : (neighbors D.center x ∩ D.interiorSites).card ≤ 1 :=
      (Finset.mem_filter.mp hxMem).2.1
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpSpec.1)
      (by rw [Finset.card_singleton]; exact hcardLe)).symm
  have hxPure : x ∈ pureShellSites D := by
    refine Finset.mem_filter.mpr ⟨hxSh, fun v hvD hxv => ?_⟩
    have hvInt : v ∈ D.interiorSites := DeepSites_subset_interior D hvD
    have hpMem : v ∈ neighbors D.center x ∩ D.interiorSites :=
      Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxv, hvInt⟩
    rw [hNbrsEq] at hpMem
    have hEqP : v = hK.pSite := Finset.mem_singleton.mp hpMem
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hEqP ▸ hpSpec.2) hvD
  have hxSingle : x ∈ singlePocketSites D := by
    refine Finset.mem_filter.mpr ⟨hxPure, fun y hyPure hxy => ?_⟩
    have hyInt : y ∈ D.interiorSites :=
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyPure).1
    have hyN : y ∈ neighbors D.center x ∩ D.interiorSites :=
      Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxy, hyInt⟩
    have hxyPure : neighbors D.center x ∩ pureShellSites D = {y} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzN, hzP⟩
        have hzI := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hzP).1
        have h1 : z = hK.pSite :=
          Finset.mem_singleton.mp (hNbrsEq ▸ Finset.mem_inter.mpr ⟨hzN, hzI⟩)
        have h2 : y = hK.pSite := Finset.mem_singleton.mp (hNbrsEq ▸ hyN)
        exact h1.trans h2.symm
      · rintro rfl; exact ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxy, hyPure⟩
    have hyCard := (noP3_pureShell_of_cover D hT hm30 y hyPure).1
    have hxInY : x ∈ neighbors D.center y ∩ pureShellSites D :=
      Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxy.symm, hxPure⟩
    have hyEqX : neighbors D.center y ∩ pureShellSites D = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hxInY, fun z hz => by
        by_contra hzx
        have h2 : 1 < (neighbors D.center y ∩ pureShellSites D).card :=
          Finset.one_lt_card_iff.mpr ⟨x, z, hxInY, hz, Ne.symm hzx⟩
        omega⟩
    have hEdgeMem : ({x, y} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
      Finset.mem_filter.mpr
        ⟨(DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center x y).mpr hxy,
         x, y, hxPure, hyPure, hxy.1, rfl, hxyPure, hyEqX⟩
    have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{x, y}, hEdgeMem⟩
    omega
  have hSingleEq : singlePocketSites D = {x} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxSingle)
      (by rw [Finset.card_singleton]; exact le_of_eq hc1)).symm
  unfold maxTipFanDegree
  rw [hSingleEq, Finset.sup_singleton]
  cases hK <;> simp_all

/-! ## Section 2: Unconditional `K4CorridorGeomDataA1` for `canonicalizeCorridorDecomp` -/

/-- Exact index correspondence for `canonFanFacesOf` when a fan contains at most one
leaf block (at index `gL` when `isLp = true`, or none when `isLp = false`). -/
private theorem canonFanFacesOf_getElem_atMostOneLeaf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (bs : List (Fin B0)) (isLp : Bool) (gL : Nat)
    (hNL_none : isLp = false → ∀ b ∈ bs, isLeafBlock (E.blocks b) = false)
    (hLp_spec : isLp = true → ∃ hgl : gL < bs.length,
      isLeafBlock (E.blocks (bs[gL]'hgl)) = true ∧
      ∀ (k : Nat) (hk : k < bs.length), k ≠ gL → isLeafBlock (E.blocks (bs[k]'hk)) = false)
    (t : Nat) (hf : t < (canonFanFacesOf E hNoOOO hCm4 bs).length) :
    let bIdx := if isLp && gL ≤ t then t + 1 else t
    ∃ hb : bIdx < bs.length, ∃ hNL : isLeafBlock (E.blocks (bs[bIdx]'hb)) = false,
      (canonFanFacesOf E hNoOOO hCm4 bs)[t]'hf =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hNoOOO hCm4 (bs[bIdx]'hb) hNL := by
  have hMapAll : ∀ (l : List (Fin B0)), (∀ b ∈ l, isLeafBlock (E.blocks b) = false) →
      (canonFanFacesOf E hNoOOO hCm4 l).length = l.length ∧
      ∀ (k : Nat) (hk1 : k < l.length) (hk2 : k < (canonFanFacesOf E hNoOOO hCm4 l).length),
        ∃ hNL : isLeafBlock (E.blocks (l[k]'hk1)) = false,
          (canonFanFacesOf E hNoOOO hCm4 l)[k]'hk2 =
            DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hNoOOO hCm4 (l[k]'hk1) hNL := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, fun _ hk _ => absurd hk (by simp)⟩
    | cons a rest ih =>
      intro hAll
      have ha : isLeafBlock (E.blocks a) = false := hAll a List.mem_cons_self
      have hR := ih fun b hb => hAll b (List.mem_cons_of_mem _ hb)
      have hCons : canonFanFacesOf E hNoOOO hCm4 (a :: rest) =
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hNoOOO hCm4 a ha ::
            canonFanFacesOf E hNoOOO hCm4 rest := by
        simp [canonFanFacesOf, ha]
      refine ⟨by rw [hCons, List.length_cons, hR.1, List.length_cons], fun k hk1 hk2 => ?_⟩
      cases k with
      | zero => exact ⟨ha, by simp [hCons]⟩
      | succ m =>
        obtain ⟨hNL, hEq⟩ := hR.2 m (by simpa using hk1) (by rw [hCons] at hk2; simpa using hk2)
        exact ⟨hNL, by simpa [hCons] using hEq⟩
  cases isLp
  · have hM := hMapAll bs (hNL_none rfl)
    obtain ⟨hNL, hEq⟩ := hM.2 t (hM.1 ▸ hf) hf
    exact ⟨hM.1 ▸ hf, hNL, hEq⟩
  · obtain ⟨hgl, hLeaf, hOther⟩ := hLp_spec rfl
    have hSplit : bs = bs.take gL ++ bs[gL]'hgl :: bs.drop (gL + 1) := by
      have h1 := List.take_append_drop gL bs
      have h2 : bs.drop gL = bs[gL]'hgl :: bs.drop (gL + 1) := List.drop_eq_getElem_cons hgl
      rw [h2] at h1; exact h1.symm
    have hLAll : ∀ b ∈ bs.take gL, isLeafBlock (E.blocks b) = false := by
      intro b hb
      obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hb
      rw [List.length_take] at hk
      rw [← hEq, List.getElem_take]
      exact hOther k (by omega) (by omega)
    have hRAll : ∀ b ∈ bs.drop (gL + 1), isLeafBlock (E.blocks b) = false := by
      intro b hb
      obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hb
      rw [List.length_drop] at hk
      rw [← hEq, List.getElem_drop]
      exact hOther (gL + 1 + k) (by omega) (by omega)
    have hCF : canonFanFacesOf E hNoOOO hCm4 bs =
        canonFanFacesOf E hNoOOO hCm4 (bs.take gL) ++
          canonFanFacesOf E hNoOOO hCm4 (bs.drop (gL + 1)) := by
      have h := congrArg (canonFanFacesOf E hNoOOO hCm4) hSplit
      dsimp only [canonFanFacesOf] at h ⊢
      rw [List.filterMap_append, List.filterMap_cons] at h
      have hnone : (if hL : isLeafBlock (E.blocks (bs[gL]'hgl)) = false then
          some (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hNoOOO hCm4 (bs[gL]'hgl) hL) else none) = none := by
        simp [hLeaf]
      rw [hnone] at h
      simpa using h
    have hLM := hMapAll (bs.take gL) hLAll
    have hRM := hMapAll (bs.drop (gL + 1)) hRAll
    have hLenL : (bs.take gL).length = gL := List.length_take_of_le (le_of_lt hgl)
    by_cases hlt : t < gL
    · have ht1 : t < (bs.take gL).length := by omega
      have ht2 : t < (canonFanFacesOf E hNoOOO hCm4 (bs.take gL)).length := by rw [hLM.1]; exact ht1
      obtain ⟨hNL, hEq⟩ := hLM.2 t ht1 ht2
      have hElem : (bs.take gL)[t]'ht1 = bs[t]'(by omega) := List.getElem_take
      have hNL' : isLeafBlock (E.blocks (bs[t]'(by omega))) = false := hElem ▸ hNL
      have hCond : (true && decide (gL ≤ t)) = false := by simp [show ¬ gL ≤ t by omega]
      dsimp only; simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, hNL', ?_⟩
      have hEq1 : (canonFanFacesOf E hNoOOO hCm4 bs)[t]'hf =
          (canonFanFacesOf E hNoOOO hCm4 (bs.take gL))[t]'ht2 := by
        simp only [hCF]; exact List.getElem_append_left ht2
      rw [hEq1, hEq]; congr 1
    · have hge : gL ≤ t := by omega
      have hCond : (true && decide (gL ≤ t)) = true := by simp [hge]
      have hSubLt : t - gL < (canonFanFacesOf E hNoOOO hCm4 (bs.drop (gL + 1))).length := by
        rw [hCF, List.length_append, hLM.1, hLenL] at hf; omega
      have hSubLtB : t - gL < (bs.drop (gL + 1)).length := by rw [← hRM.1]; exact hSubLt
      have hBIdx : t + 1 < bs.length := by rw [List.length_drop] at hSubLtB; omega
      obtain ⟨hNL, hEq⟩ := hRM.2 (t - gL) hSubLtB hSubLt
      have hElem : (bs.drop (gL + 1))[t - gL]'hSubLtB = bs[t + 1]'hBIdx := by
        rw [List.getElem_drop]; congr 1; omega
      have hNL' : isLeafBlock (E.blocks (bs[t + 1]'hBIdx)) = false := hElem ▸ hNL
      dsimp only; simp only [hCond, ↓reduceIte]
      refine ⟨hBIdx, hNL', ?_⟩
      have hEq1 : (canonFanFacesOf E hNoOOO hCm4 bs)[t]'hf =
          (canonFanFacesOf E hNoOOO hCm4 (bs.drop (gL + 1)))[t - gL]'hSubLt := by
        simp only [hCF]
        rw [List.getElem_append_right (by rw [hLM.1, hLenL]; exact hge)]
        congr 1; rw [hLM.1, hLenL]
      rw [hEq1, hEq]; congr 1

/-- Helper: extract leaf apex equality from `blockLeafParent (E.blocks b) = some apex`. -/
private theorem leaf_apex_eq_of_parent {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (b : Fin B0) (apex : Fin D.m)
    (hp : blockLeafParent (E.blocks b) = some apex) :
    match E.blocks b with
    | .leaf4 lf _ => lf.p = apex
    | .leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ => padV.1 = apex
    | _ => True := by
  cases hb : E.blocks b <;> simp only [blockLeafParent, hb, Option.some.injEq] at hp ⊢
  · exact hp
  · exact hp

/-- **Unconditional `K4CorridorGeomDataA1` for `canonicalizeCorridorDecomp_sameCert_gThr`**
whenever `cert.a = 1` and `cert.maxC2 = false` (`.doublePocket` is vacuous by
`a1_no_doublePocket`, and `isLp = true` leaf blocks at `gL` are handled directly!). -/
theorem canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert)
    (_hm30 : D.m = 30) (ha1 : cert.a = 1) (hSurvC2 : survivingDoublePocketCount D E = 0) :
    K4CorridorGeomDataA1 D cert E
      (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val ∧
    ((∀ j : Fin (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.R,
        ((canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.core_sig j).isLp = true →
          ((canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.core_sig j).g = 0 ∧
          isLeafBlock (E.blocks (((canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.coreFanBnds j).getD
            ((canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.core_sig j).gL
            ((canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.coreStartPos j))) = true) ∧
     (∀ j : Fin (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.R,
        match (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = true → tipSig.g = 0 ∧
              isLeafBlock (E.blocks (fanB.getD tipSig.gL
                ((canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.stepStartPos j))) = true
        | _ => True)) := by
  let res := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00
  let CD := res.val
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  let P := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
  let fan (idx : Fin P.size) :=
    DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
  have hLeafUniq : ∀ b1 b2 : Fin cert.B0,
      isLeafBlock (E.blocks b1) = true → isLeafBlock (E.blocks b2) = true → b1 = b2 := by
    intro b1 b2 h1 h2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hWF.leaf_count.trans ha1)
    have m1 : b1 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have m2 : b2 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    exact (Finset.mem_singleton.mp m1).trans (Finset.mem_singleton.mp m2).symm
  have hFindSpec : ∀ (xb : ℕ) (bs : List (Fin cert.B0)), bs.Nodup →
      let sig := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan E xb bs
      (sig.isLp = false → ∀ b ∈ bs, isLeafBlock (E.blocks b) = false) ∧
      (sig.isLp = true → ∃ hgl : sig.gL < bs.length,
        isLeafBlock (E.blocks (bs[sig.gL]'hgl)) = true ∧
        ∀ (k : Nat) (hk : k < bs.length), k ≠ sig.gL → isLeafBlock (E.blocks (bs[k]'hk)) = false) := by
    intro xb bs hnd
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan
    cases hf : bs.findIdx? (fun b => isLeafBlock (E.blocks b)) with
    | none =>
      refine ⟨fun _ b hb => ?_, fun h => by simp at h⟩
      by_contra hne
      have ht : isLeafBlock (E.blocks b) = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hb
      have := List.findIdx?_eq_none_iff.mp hf b hb
      rw [ht] at this; cases this
    | some gL =>
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      have hgl : gL < bs.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      have hL : isLeafBlock (E.blocks (bs[gL]'hgl)) = true :=
        (List.findIdx?_eq_some_iff_getElem.mp hf).2.1
      refine ⟨hgl, hL, fun k hk hne => ?_⟩
      by_contra hnt
      have ht : isLeafBlock (E.blocks (bs[k]'hk)) = true := Bool.eq_true_of_not_eq_false hnt
      have hEqB := hLeafUniq _ _ ht hL
      have hEqIdx := (List.Nodup.getElem_inj_iff hnd).mp hEqB
      exact hne hEqIdx
  let st := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep D hT hConn E hWF.no_surviving_ooo
    hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3 (hWF.a_pos_no_double_leaf (by omega)) P CR
  have hR4 : 4 ≤ CD.R := CR.hR4
  have hB0_ge3 : 3 ≤ cert.B0 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedComplex_three_le_B0 E
  have hC2Zero : CD.c2Count = 0 := by
    have hSubCounts := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_counts_gThr
      D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00
    rw [hSubCounts.2]
    exact hSurvC2
  have hStepBnds (j : Fin CR.R) :
      CD.coreFanBnds j = (fan (st j).idxCore).fanBnds ∧
      (CD.step j).fanBnds = (st j).step.fanBnds := by
    refine ⟨rfl, ?_⟩
    change (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step).fanBnds = (st j).step.fanBnds
    cases (st j).step <;> rfl
  have hStepBnds_end (j : Fin CR.R) :
      (finRotate cert.B0)^[((st j).step.fanBnds).length]
        (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P (st j).idxCore) =
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P
        ((finRotate P.size).symm (st (finRotate CR.R j)).idxCore) := by
    have hIdxNext : (st (finRotate CR.R j)).idxCore =
        (finRotate P.size)^[(st j).stepAdv] (st j).idxCore :=
      P.vertex.injective ((st (finRotate CR.R j)).idxCore_eq.trans (st j).idxNext_eq.symm)
    have hAdv := (st j).stepAdv_eq
    have hFB := (st j).fanBnds_eq
    cases hst : (st j).step with
    | directSSO _ =>
      rw [hst] at hAdv hFB
      have ha1s : (st j).stepAdv = 1 := hAdv
      have hsymm : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore = (st j).idxCore := by
        rw [hIdxNext, ha1s, Function.iterate_one, (finRotate P.size).symm_apply_apply]
      rw [hsymm]; rfl
    | singlePocket tip tipSig fSss fL fR fF fB fP =>
      rw [hst] at hAdv hFB
      have ha2 : (st j).stepAdv = 2 := hAdv
      rw [ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hFB
      have hEqB : fB = (fan (finRotate P.size (st j).idxCore)).fanBnds := by
        simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
          Function.iterate_zero_apply] at hFB
        norm_num at hFB; exact hFB
      have hsymm : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore =
          finRotate P.size (st j).idxCore := by
        rw [hIdxNext, ha2, Function.iterate_succ_apply', Function.iterate_one,
          (finRotate P.size).symm_apply_apply]
      rw [K4CorridorStep.fanBnds, hEqB, hsymm]
      simpa only [(finRotate P.size).symm_apply_apply] using
        (fan (finRotate P.size (st j).idxCore)).bnds_end
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2Zero j
      have hstC : CD.step j = canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step := rfl
      rw [hstC, hst] at hno; simp [canonStepOf, K4CorridorStep.isDoublePocket] at hno
  have hStartPos : ∀ (n : ℕ) (hn : n < CD.R),
      CD.coreStartPos ⟨n, hn⟩ =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st ⟨n, hn⟩).idxCore) ∧
      CD.stepStartPos ⟨n, hn⟩ =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P (st ⟨n, hn⟩).idxCore := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hcore0 : CD.coreStartPos ⟨0, hn⟩ =
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st ⟨0, hn⟩).idxCore) := by
        dsimp only [K4CorridorDecomp.coreStartPos, K4CorridorDecomp.coreBndOffset]
        simp only [List.take_zero, List.map_nil, List.sum_nil, Function.iterate_zero_apply]; rfl
      refine ⟨hcore0, ?_⟩
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.stepStartPos_eq_iterate CD ⟨0, hn⟩, hcore0,
        show CD.coreFanBnds ⟨0, hn⟩ = (fan (st ⟨0, hn⟩).idxCore).fanBnds from rfl]
      exact (fan (st ⟨0, hn⟩).idxCore).bnds_end
    | succ m ih =>
      intro hn
      obtain ⟨_, hstepM⟩ := ih (by omega)
      have hrotM : finRotate CD.R ⟨m, by omega⟩ = ⟨m + 1, hn⟩ := by
        apply Fin.ext
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_eq_of_lt hn]
      have hcoreNext : CD.coreStartPos ⟨m + 1, hn⟩ =
          (finRotate cert.B0)^[((CD.step ⟨m, by omega⟩).fanBnds).length] (CD.stepStartPos ⟨m, by omega⟩) := by
        dsimp only [K4CorridorDecomp.coreStartPos, K4CorridorDecomp.stepStartPos,
          K4CorridorDecomp.coreBndOffset]
        rw [← Function.iterate_add_apply, Nat.add_comm ((CD.step ⟨m, by omega⟩).fanBnds).length, Nat.add_assoc]
        congr 1
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
          List.map_append, List.sum_append]
        simp [List.getElem_finRange]
      have hcoreS : CD.coreStartPos ⟨m + 1, hn⟩ =
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st ⟨m + 1, hn⟩).idxCore) := by
        let jm : Fin CD.R := ⟨m, by omega⟩
        rw [hcoreNext, hstepM,
          show (CD.step jm).fanBnds = (st jm).step.fanBnds from (hStepBnds jm).2]
        have hjm1 : (⟨m + 1, hn⟩ : Fin CR.R) = finRotate CR.R jm := hrotM.symm
        change (finRotate cert.B0)^[(st jm).step.fanBnds.length]
            (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P (st jm).idxCore) =
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P
            ((finRotate P.size).symm (st (⟨m + 1, hn⟩ : Fin CR.R)).idxCore)
        rw [hjm1]; exact hStepBnds_end jm
      refine ⟨hcoreS, ?_⟩
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.stepStartPos_eq_iterate CD ⟨m + 1, hn⟩, hcoreS,
        show CD.coreFanBnds ⟨m + 1, hn⟩ = (fan (st ⟨m + 1, hn⟩).idxCore).fanBnds from rfl]
      exact (fan (st ⟨m + 1, hn⟩).idxCore).bnds_end
  have hCorePos (j : Fin CD.R) := (hStartPos j.val j.isLt).1
  have hStepPos (j : Fin CD.R) := (hStartPos j.val j.isLt).2
  have hdssDir : ∀ j : Fin CD.R,
      directedEdges (positiveTriangle (CD.dssFace j)) =
        {(CD.core j, CD.core (finRotate CD.R j)),
         (CD.core (finRotate CD.R j), CD.deepRight j),
         (CD.deepRight j, CD.core j)} := fun j => by
    change directedEdges (positiveTriangle (CR.dssFace j)) =
      {(CR.core j, CR.core (finRotate CR.R j)),
       (CR.core (finRotate CR.R j), CR.deepRight j),
       (CR.deepRight j, CR.core j)}
    have hne1 : CR.deepRight j ≠ CR.core j := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell j) (h ▸ CR.deepRight_mem j)
    have hne2 : CR.deepRight j ≠ CR.core (finRotate CR.R j) := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) (h ▸ CR.deepRight_mem j)
    exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hne1 hne2
      ((CR.dssFace_verts j).trans (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finset_triple_rotL _ _ _))
      (CR.dssFace_dir j)
  have hDds := fun j => ddsChain_dir_and_nodup_of_dssFace_dir D CD hdssDir j
  have hBackingDir : ∀ (idx : Fin P.size) (b : Fin cert.B0) (hNL : isLeafBlock (E.blocks b) = false),
      b ∈ (fan idx).fanBnds →
      directedEdges (positiveTriangle (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL)) =
        {(D.boundary.owner (E.blocks b).startIdx, D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx),
         (D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx, P.vertex idx),
         (P.vertex idx, D.boundary.owner (E.blocks b).startIdx)} := by
    intro idx b hNL hb
    have hsp := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL
    have hap : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL = P.vertex idx := by
      rcases ((fan idx).mem_bnds_iff b).mp hb with ⟨_, h⟩ | hpar
      · exact h
      · cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
    rw [hap] at hsp; exact hsp.2.2.2
  have hParentOfLeaf : ∀ (idx : Fin P.size) (b : Fin cert.B0),
      b ∈ (fan idx).fanBnds → isLeafBlock (E.blocks b) = true →
      blockLeafParent (E.blocks b) = some (P.vertex idx) := by
    intro idx b hb hL
    rcases ((fan idx).mem_bnds_iff b).mp hb with ⟨hNL, _⟩ | hpar
    · rw [hL] at hNL; cases hNL
    · exact hpar
  have hCoreSigEq : ∀ j : Fin CD.R,
      CD.core_sig j = DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan E (CD.core_sig j).xb (CD.coreFanBnds j) := by
    intro j
    let xb0 := min (CR.ddsChain j).length 2
    have h1 : CD.core_sig j = DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan E xb0 (CD.coreFanBnds j) := rfl
    have h2 : (CD.core_sig j).xb = xb0 := by
      rw [h1]; exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan_xb E xb0 (CD.coreFanBnds j)
    rw [h2]; exact h1
  have hStepSigEq : ∀ (j : Fin CR.R) (tip tipSig fSss fSsoL fSsoR fanF fanB fanP),
      (st j).step = .singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP →
      tipSig = DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan E 0 fanB := by
    intro j tip tipSig fSss fSsoL fSsoR fanF fanB fanP hst
    by_cases hBnd : CR.outerCoreApex j ∈ BoundarySites D
    · have hst' : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO D hT hConn E
          hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P CR j hBnd).step := by
        simp [st, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep, hBnd]
      rw [hst'] at hst; simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO] at hst
    · by_cases hSingle : CR.outerCoreApex j ∈ DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingSinglePocketSites D E
      · have hst' : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket D hT hConn E
            hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one P CR j hSingle).step := by
          simp [st, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep, hBnd, hSingle]
        rw [hst'] at hst
        dsimp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket] at hst
        injection hst with _ hsig _ _ _ _ hfanB _
        rw [← hsig, ← hfanB]
      · exfalso
        have hNotS1 : (st j).step.isSinglePocket = false :=
          Bool.eq_false_iff.mpr fun hm => hSingle ((st j).isSingle_iff.mp hm)
        rw [hst] at hNotS1; simp [K4CorridorStep.isSinglePocket] at hNotS1
  refine ⟨{
    hR4 := hR4
    hB0_ge3 := hB0_ge3
    coreFanFaces_ordered := fun j t hf => by
      have hCoreEq : CD.core j = CR.core j := rfl
      have hNd : (CD.coreFanBnds j).Nodup := (fan (st j).idxCore).bnds_nodup
      have hFS := hFindSpec (CD.core_sig j).xb (CD.coreFanBnds j) hNd
      have hSigEq := hCoreSigEq j
      have hFS1 : (CD.core_sig j).isLp = false → ∀ b ∈ CD.coreFanBnds j, isLeafBlock (E.blocks b) = false := by
        rw [hSigEq]; exact hFS.1
      have hFS2 : (CD.core_sig j).isLp = true → ∃ hgl : (CD.core_sig j).gL < (CD.coreFanBnds j).length,
          isLeafBlock (E.blocks ((CD.coreFanBnds j)[(CD.core_sig j).gL]'hgl)) = true ∧
          ∀ (k : Nat) (hk : k < (CD.coreFanBnds j).length), k ≠ (CD.core_sig j).gL →
            isLeafBlock (E.blocks ((CD.coreFanBnds j)[k]'hk)) = false := by
        rw [hSigEq]; exact hFS.2
      obtain ⟨hb, hNL, hEq⟩ := canonFanFacesOf_getElem_atMostOneLeaf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf
        (CD.coreFanBnds j) (CD.core_sig j).isLp (CD.core_sig j).gL hFS1 hFS2 t hf
      refine ⟨hb, ?_⟩
      change directedEdges (positiveTriangle ((canonFanFacesOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD.coreFanBnds j))[t]'hf)) = _
      rw [hEq, hCoreEq, ← (st j).idxCore_eq]
      exact hBackingDir (st j).idxCore _ hNL (List.getElem_mem hb)
    core_leaf_apex := fun j hLp => by
      have hNd : (CD.coreFanBnds j).Nodup := (fan (st j).idxCore).bnds_nodup
      have hFS := hFindSpec (CD.core_sig j).xb (CD.coreFanBnds j) hNd
      rw [← hCoreSigEq j] at hFS
      obtain ⟨hgl, hL, _⟩ := hFS.2 hLp
      have hGetD : (CD.coreFanBnds j).getD (CD.core_sig j).gL (CD.coreStartPos j) =
          (CD.coreFanBnds j)[(CD.core_sig j).gL]'hgl := List.getD_eq_getElem _ _ hgl
      rw [hGetD]
      have hpar := hParentOfLeaf (st j).idxCore _ (List.getElem_mem hgl) hL
      rw [(st j).idxCore_eq] at hpar
      exact leaf_apex_eq_of_parent E _ _ hpar
    ddsVerts_nodup := fun j => (hDds j).1
    ddsChain_dir := fun j => (hDds j).2
    dssFace_dir := hdssDir
    step_geom := fun j => by
      have hIdxCore : P.vertex (st j).idxCore = CD.core j := (st j).idxCore_eq
      have hSupCore : P.support (st j).idxCore = D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx := by
        rw [show CD.stepStartPos j = CD.stepStartPos ⟨j.val, j.isLt⟩ from rfl, hStepPos j,
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx]
        exact congrArg (fun k => P.support (st k).idxCore) (Fin.eta j j.isLt).symm
      have hSupNext : P.support ((finRotate P.size).symm (st (finRotate CR.R j)).idxCore) =
          D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx := by
        let j' : Fin CR.R := finRotate CR.R j
        have hEq1 : (⟨j'.val, j'.isLt⟩ : Fin CD.R) = finRotate CD.R j := Fin.eta j' j'.isLt
        have hCP : CD.coreStartPos (finRotate CD.R j) =
            DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st j').idxCore) := by
          rw [← hEq1]; exact (hStartPos j'.val j'.isLt).1
        rw [hCP, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx]
      have hIdxNext : P.vertex ((finRotate P.size)^[(st j).stepAdv] (st j).idxCore) =
          CD.core (finRotate CD.R j) := (st j).idxNext_eq
      change match canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step with
        | .directSSO _ => _
        | .singlePocket _ _ _ _ _ _ _ _ => _
        | .doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => True
      cases hst : (st j).step with
      | directSSO fSso =>
        dsimp only [canonStepOf]
        have ha1s : (st j).stepAdv = 1 := by have := (st j).stepAdv_eq; rw [hst] at this; exact this
        have hSsoEq : fSso = P.outsideFace (st j).idxCore := by
          have h1 := (st j).nonDss_eq
          have h2 := (st j).direct_sss_empty (by rw [hst]; rfl)
          have h3 := (st j).ssoFaces_eq
          rw [ha1s, List.finRange_succ, List.finRange_zero] at h3
          simp only [List.map_cons, List.map_nil, Fin.val_zero, Function.iterate_zero_apply] at h3
          rw [hst, h2, h3] at h1
          simp only [K4CorridorStep.nonDssFaces, List.nil_append, List.cons_append] at h1
          exact (List.cons.inj h1).1
        rw [hSsoEq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hIdxCore, hSupCore]
        rw [ha1s, Function.iterate_one] at hIdxNext; rw [hIdxNext]
      | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        dsimp only [canonStepOf]
        obtain ⟨htipEq, _, _, _, _, _, hSssEq⟩ := (st j).single_shell_spec _ _ _ _ _ _ _ _ hst
        have ha2 : (st j).stepAdv = 2 := by have := (st j).stepAdv_eq; rw [hst] at this; exact this
        have hSsoEq := (st j).ssoFaces_eq
        rw [ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hSsoEq
        simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ, Function.iterate_zero_apply] at hSsoEq
        have hNd := (st j).nonDss_eq
        rw [hst, hSssEq, hSsoEq] at hNd
        simp only [K4CorridorStep.nonDssFaces, List.cons_append, List.nil_append, List.cons.injEq] at hNd
        obtain ⟨hfSssEq, hfSsoLEq, hfSsoREq, _⟩ := hNd
        have hShP := (st j).shellSites_perm
        rw [hst, ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hShP
        simp only [K4CorridorStep.shellSites, List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ,
          Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one, hIdxCore] at hShP
        have hTipVert : P.vertex (finRotate P.size (st j).idxCore) = tip :=
          List.mem_singleton.mp ((List.Perm.cons_inv hShP).symm.mem_iff.mp List.mem_cons_self)
        have hNextVert : P.vertex (finRotate P.size (finRotate P.size (st j).idxCore)) = CD.core (finRotate CD.R j) := by
          simpa only [ha2, Function.iterate_succ_apply', Function.iterate_zero_apply] using hIdxNext
        have hSymmEq : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore = finRotate P.size (st j).idxCore := by
          have := P.vertex.injective ((st (finRotate CR.R j)).idxCore_eq.trans hNextVert.symm)
          rw [this, (finRotate P.size).symm_apply_apply]
        have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds := by
          have hFB := (st j).fanBnds_eq
          rw [hst, ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hFB
          simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
            Function.iterate_zero_apply] at hFB
          norm_num at hFB; exact hFB
        have hSigEq := hStepSigEq j tip tipSig fSss fSsoL fSsoR fanF fanB fanP hst
        have hFanBNd : fanB.Nodup := hFanBEq ▸ (fan (finRotate P.size (st j).idxCore)).bnds_nodup
        have hFS := hFindSpec 0 fanB hFanBNd
        rw [← hSigEq] at hFS
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hsp := CR.outerCoreApex_spec j
          have hfsp := CR.outerCoreFace_spec j
          rw [hfSssEq, htipEq]
          exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hsp.2.2.1 hsp.2.1
            (hsp.2.2.2.trans (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finset_triple_rotL _ _ _)) hfsp.2.2.2
        · rw [hfSsoLEq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hIdxCore, hTipVert, hSupCore]
        · rw [hfSsoREq]; simp only [Nat.zero_add, Function.iterate_one]
          rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hTipVert, hNextVert, ← hSymmEq, hSupNext]
        · intro t hf
          obtain ⟨hb, hNL, hEq⟩ := canonFanFacesOf_getElem_atMostOneLeaf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf
            fanB tipSig.isLp tipSig.gL hFS.1 hFS.2 t hf
          refine ⟨hb, ?_⟩
          rw [hEq, ← hTipVert]
          exact hBackingDir (finRotate P.size (st j).idxCore) _ hNL (hFanBEq ▸ List.getElem_mem hb)
        · intro hLp
          obtain ⟨hgl, hL, _⟩ := hFS.2 hLp
          rw [List.getD_eq_getElem _ _ hgl]
          have hpar := hParentOfLeaf (finRotate P.size (st j).idxCore) _ (hFanBEq ▸ List.getElem_mem hgl) hL
          rw [hTipVert] at hpar
          exact leaf_apex_eq_of_parent E _ _ hpar
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  }, ⟨fun j hLp => by
      have hSigEq := hCoreSigEq j
      have hNd : (CD.coreFanBnds j).Nodup := (fan (st j).idxCore).bnds_nodup
      have hFS := hFindSpec (CD.core_sig j).xb (CD.coreFanBnds j) hNd
      rw [← hSigEq] at hFS
      obtain ⟨hgl, hL, _⟩ := hFS.2 hLp
      refine ⟨?_, ?_⟩
      · rw [hSigEq]; unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan
        rw [hSigEq] at hLp; unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan at hLp
        cases hf : (CD.coreFanBnds j).findIdx? (fun b => isLeafBlock (E.blocks b)) with
        | none => rw [hf] at hLp; cases hLp
        | some _ => rfl
      · rw [List.getD_eq_getElem _ _ hgl]; exact hL,
    fun j => by
      change match canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = true → tipSig.g = 0 ∧
              isLeafBlock (E.blocks (fanB.getD tipSig.gL (CD.stepStartPos j))) = true
        | _ => True
      cases hst : (st j).step with
      | directSSO _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        dsimp only [canonStepOf]
        intro hLp
        have hSigEq := hStepSigEq j tip tipSig fSss fSsoL fSsoR fanF fanB fanP hst
        have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds := by
          have ha2 : (st j).stepAdv = 2 := by have := (st j).stepAdv_eq; rw [hst] at this; exact this
          have hFB := (st j).fanBnds_eq
          rw [hst, ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hFB
          simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
            Function.iterate_zero_apply] at hFB
          norm_num at hFB; exact hFB
        have hFS := hFindSpec 0 fanB (hFanBEq ▸ (fan (finRotate P.size (st j).idxCore)).bnds_nodup)
        rw [← hSigEq] at hFS
        obtain ⟨hgl, hL, _⟩ := hFS.2 hLp
        refine ⟨?_, ?_⟩
        · rw [hSigEq]; unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan
          rw [hSigEq] at hLp; unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan at hLp
          cases hf : fanB.findIdx? (fun b => isLeafBlock (E.blocks b)) with
          | none => rw [hf] at hLp; cases hLp
          | some _ => rfl
        · rw [List.getD_eq_getElem _ _ hgl]; exact hL⟩⟩

/-- Transfer `K4CorridorGeomDataA1` across `k4CorridorDecomp_rebind_no00`. -/
theorem k4CorridorDecomp_rebind_no00_geomDataA1
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD0 : K4CorridorDecomp D { cert with no00 := false } E)
    (hNo00 : cert.no00 = true → ∀ j : Fin CD0.R, (CD0.step j).isDirectSSO = true →
      ¬((CD0.core_sig j).isLp = false ∧ (CD0.core_sig (finRotate CD0.R j)).isLp = false ∧
        (CD0.core_sig j).xb = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).xb = 0 ∧
        (CD0.core_sig j).g = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).g = 0))
    (hG : K4CorridorGeomDataA1 D { cert with no00 := false } E CD0) :
    K4CorridorGeomDataA1 D cert E (k4CorridorDecomp_rebind_no00 CD0 hNo00) := {
  hR4 := hG.hR4
  hB0_ge3 := hG.hB0_ge3
  coreFanFaces_ordered := hG.coreFanFaces_ordered
  core_leaf_apex := hG.core_leaf_apex
  ddsVerts_nodup := hG.ddsVerts_nodup
  ddsChain_dir := hG.ddsChain_dir
  dssFace_dir := hG.dssFace_dir
  step_geom := fun j => by
    have hs := hG.step_geom j
    dsimp only [k4CorridorDecomp_rebind_no00]
    cases hst : CD0.step j <;> rw [hst] at hs <;> exact hs
}

/-- Transfer `isLp = true` leaf-index invariants across `k4CorridorDecomp_rebind_no00`. -/
private theorem k4CorridorDecomp_rebind_no00_sigLp
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD0 : K4CorridorDecomp D { cert with no00 := false } E)
    (hNo00 : cert.no00 = true → ∀ j : Fin CD0.R, (CD0.step j).isDirectSSO = true →
      ¬((CD0.core_sig j).isLp = false ∧ (CD0.core_sig (finRotate CD0.R j)).isLp = false ∧
        (CD0.core_sig j).xb = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).xb = 0 ∧
        (CD0.core_sig j).g = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).g = 0))
    (hG : K4CorridorGeomDataA1 D { cert with no00 := false } E CD0)
    (hLp : (∀ j : Fin CD0.R,
        (CD0.core_sig j).isLp = true → (CD0.core_sig j).g = 0 ∧
          isLeafBlock (E.blocks ((CD0.coreFanBnds j).getD (CD0.core_sig j).gL (CD0.coreStartPos j))) = true) ∧
      (∀ j : Fin CD0.R,
        match CD0.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = true → tipSig.g = 0 ∧
              isLeafBlock (E.blocks (fanB.getD tipSig.gL (CD0.stepStartPos j))) = true
        | _ => True)) :
    K4CorridorGeomDataA1 D cert E (k4CorridorDecomp_rebind_no00 CD0 hNo00) ∧
    ((∀ j : Fin (k4CorridorDecomp_rebind_no00 CD0 hNo00).R,
        let CD := k4CorridorDecomp_rebind_no00 CD0 hNo00
        (CD.core_sig j).isLp = true → (CD.core_sig j).g = 0 ∧
          isLeafBlock (E.blocks ((CD.coreFanBnds j).getD (CD.core_sig j).gL (CD.coreStartPos j))) = true) ∧
     (∀ j : Fin (k4CorridorDecomp_rebind_no00 CD0 hNo00).R,
        let CD := k4CorridorDecomp_rebind_no00 CD0 hNo00
        match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = true → tipSig.g = 0 ∧
              isLeafBlock (E.blocks (fanB.getD tipSig.gL (CD.stepStartPos j))) = true
        | _ => True)) := by
  refine ⟨k4CorridorDecomp_rebind_no00_geomDataA1 CD0 hNo00 hG, ⟨hLp.1, fun j => ?_⟩⟩
  have h := hLp.2 j
  dsimp only [k4CorridorDecomp_rebind_no00] at h ⊢
  cases hst : CD0.step j <;> rw [hst] at h <;> exact h

/-- **Unconditional `K4CorridorGeomDataA1` AND `isLp = true` leaf-index invariants for
`canonicalizeCorridorDecomp`** (`a = 1, maxC2 = false`). -/
theorem canonicalizeCorridorDecomp_geomDataA1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (hm30 : D.m = 30) (ha1 : cert.a = 1) (hc2D : doublePocketCount D = 0) :
    K4CorridorGeomDataA1 D cert E
      (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val ∧
    ((∀ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.R,
        ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.core_sig j).isLp = true →
          ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.core_sig j).g = 0 ∧
          isLeafBlock (E.blocks (((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.coreFanBnds j).getD
            ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.core_sig j).gL
            ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.coreStartPos j))) = true) ∧
     (∀ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.R,
        match (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = true → tipSig.g = 0 ∧
              isLeafBlock (E.blocks (fanB.getD tipSig.gL
                ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.stepStartPos j))) = true
        | _ => True)) := by
  have hRes := canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr D hT
    (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkK4Slice_no00_false hchk)
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
    E (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
    hNoP3 (K4No00Guard.of_false rfl) hm30 ha1
    (a1_doublePocket_zero_of_c2_zero D E hc2D
      (fun s hs => (noP3_pureShell_of_cover D hT hm30 s hs).1)).1
  unfold canonicalizeCorridorDecomp DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert
  exact k4CorridorDecomp_rebind_no00_sigLp _ _ hRes.1 ⟨hRes.2.1, fun j => by
    have h := hRes.2.2 j
    cases hst : (canonicalizeCorridorDecomp_sameCert_gThr D hT
        (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkK4Slice_no00_false hchk)
        ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
         hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
        E (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE
        ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
         hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
        hNoP3 (K4No00Guard.of_false rfl)).val.step j <;>
      rw [hst] at h <;> exact h⟩

/-! ## Section 3: Full End-to-End `k4_slice_payload_final_closed_a1` & `k4A1SliceClosed_of_reduced` -/

/-- Minimal genuine per-slice `a = 1` cutoff obligations after ALL static parameter guards,
`38/38` `ddEdgesZeroPriceA1`, `K4LeafExcisionStable`, `K4ExcisedPocketGuards`,
`K4CorridorGeomDataA1`, `d = 1` `pruneD1`, `d ≥ 2` `branch = 0` `tauAll`,
`7/7` `0 < degDMax < degCap`, and `2/2` `d ≥ 2, degDMin > 4` are discharged automatically. -/
structure K4A1ResidualSliceCutoffs
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E) : Prop where
  core_g_le : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ env.p.gMax
  core_gLp_le : ∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
    (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax
  singlePocket_g_le : ∀ j : Fin CD.R, match CD.step j with
    | .singlePocket _ tipSig _ _ _ _ _ _ =>
        (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
        (tipSig.isLp = true →
          tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
          (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
    | _ => True
  degD1_bounds : cert.d = 1 → ∀ v ∈ DeepSites D,
    env.p.degDMin ≤ siteDegree D v ∧
    siteDegree D v ≤ (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)
  intCore_domain : cert.useIntCore = true →
    ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin cert.d ≃ DeepSites D),
      r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
      r.fv = (dddFaces D).card ∧
      r.toIntCoreTuple ∉ cert.exclCoreTuples ∧
      (∀ i : Fin cert.d,
        r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
        r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
        r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
      List.Perm (r.dddFs.toList.map env.faceSlotOf)
        ((dddFaces D).toList.map (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDddSlotOf D env))
  intCore_dddOpt : cert.useIntCore = true →
    ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)
  sMin_one_ok : cert.sMin = 1 →
    2 ≤ singlePocketCount D ∨ ∃ s ∈ singlePocketSites D, 4 ≤ fanDegree D s

/-- Recover `env.c.mTau = decide (sl.mTauMode > 0)` directly from `initSliceEnv = some env`. -/
private theorem initSliceEnv_mTau_eq {cache : K2VerifiedCache}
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
      set psiSigs : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap svKeys = optSK at hinit
        generalize Array.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
            (fun t => do
              let v ← tb.tauAllIdx.getOpt t
              if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
            (fun f => do
              let v ← tb.faceIdxMap.getOpt f
              if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
            psiSigs svKeys) (List.range svKeys.size).toArray = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some skMap =>
          cases optPsi with
          | none => cases hinit
          | some psiBlks =>
            simp only [Option.some.injEq] at hinit; subst hinit
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
            by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
            · simp only [h1, ↓reduceIte] at hpr; cases hpr
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
              by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
              · simp only [h2, ↓reduceIte] at hpr; cases hpr
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
                cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => rw [hk] at hpr; cases hpr
                | some _ =>
                  cases hd : bun.donors[sl.pid]? with
                  | none => rw [hk, hd] at hpr; cases hpr
                  | some ds =>
                    rw [hk, hd] at hpr; dsimp only at hpr
                    cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                    | none => rw [hdm] at hpr; cases hpr
                    | some dm =>
                      rw [hdm] at hpr; dsimp only at hpr
                      set p0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams bun sl
                      set pairs0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs sl.e1 sl.e2 sl.a
                      set tauBnd0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd p0
                      set isD10 := sl.d == 1 && p0.pruneD1
                      set activeTaus0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf p0
                      set keptQBs0 : Array (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey × Nat) :=
                        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas p0).foldl (init := #[]) fun a1 s =>
                          if isD10 && s.xb != 0 then a1
                          else tauBnd0.foldl (init := a1) fun a2 t =>
                            if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau p0 activeTaus0 t then a2
                            else (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs p0).foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
                      set nQ0 := keptQBs0.size * pairs0.size
                      set nPB0 := if sl.useN3 == 1 then 2 else 1
                      set nT0 := if isD10 then (tauBnd0.filter (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau p0 activeTaus0)).size else tauBnd0.size
                      set c0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx bun sl dm bFullOverride nQ0 nPB0 nT0
                      by_cases hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards c0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget c0) = true
                      · rw [ite_eq_left hg1] at hpr; cases hpr
                      · rw [ite_eq_right hg1] at hpr
                        by_cases hg2 : (pot.nPB != nPB0 || pot.nQ != nQ0 || pot.nT != nT0) = true
                        · rw [ite_eq_left hg2] at hpr; cases hpr
                        · rw [ite_eq_right hg2] at hpr
                          simp only [Option.some.injEq] at hpr; subst hpr; rfl

/-- **Full End-to-End `a = 1` Single-Slice `CompactStream.Payload` Exclusion Theorem**
(exact `a = 1` counterpart of `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0`,
wiring `FlowDuality.OneCapFrontend` + `FlowDuality.SliceParams` + `FlowDuality.Dispatch` + `K4CorridorGeomDataA1`!). -/
theorem k4_slice_payload_final_closed_a1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (hcache : K2CacheVerified eval cache)
    (hok : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundlePayload cache
      (k4BunPayloads pi)[bi] (k4PotPayloads pi)[bi] = true)
    (hGuard : DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4BundlePayloadAllGuards (k4BunPayloads pi)[bi] = true)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDecB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hDecP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hPots : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hLeafKind : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env →
      MatchesK4Family D (materializeK4SliceCert env pi1 entries) →
      ∀ x ∈ attachedLeafSites D,
        ((materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 → fanDegree D x = 2) ∧
        ((materializeK4SliceCert env pi1 entries).kind = .v4fCm4 → fanDegree D x ≠ 2 ∧
          (fanDegree D x = 3 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1) ∧
          (fanDegree D x = 1 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1 + 1)))
    (hCutoffs :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
        (_hSlOk : checkK4OnlineSliceEnv env = true)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
        (hConn : DeepGraphConnected D)
        (lk : K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries)),
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
        let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
          (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
        ∀ (hStab : K4LeafExcisionStable D (materializeK4SliceCert env pi1 entries) ec.E),
          let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
            (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT) hStab).2
          let hNoP3 := noP3_a1_of_m30 D hT hm30 ec.E
          let hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
              D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4) :=
            fun h => by
              have hPr := a1FullProfile_of_loc hbi hDecB hBun hsi
              have hno00Sl := (a1FullProfile_common ha1Sl hPr).2.2.2.2.1
              have hno00F : (materializeK4SliceCert env pi1 entries).no00 = false := by
                change env.c.no00 = false
                rw [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.initSliceEnv_no00_eq _hinit, hno00Sl]; rfl
              rw [hno00F] at h; cases h
          let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
          K4A1ResidualSliceCutoffs D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val) :
    False := by
  have hdPos := hdPos_of_cover D hT
  have hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D :=
    DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.m30_multiDeep_deepGraphConnected_of_cover D hT hm30
  have hNonAdjD2 : DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.NonAdjacentTwoDeep D → False :=
    nonAdjD2_excluded_of_m30 D hT hm30
  rcases deepGraphConnected_or_nonAdjD2_of_cover D hdPos hMultiDeep with hConn | hNonAdj
  · unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4BundlePayloadAllGuards at hGuard
    simp only [Bool.and_eq_true] at hGuard
    obtain ⟨hDenF, hCm4, hNd⟩ :=
      checkRawSliceWitnessGuards_of_bundlePayload hGuard.1.1 hDecB hBun hsi
    have hSpan := checkRawSliceFanSpanGuard_of_bundlePayload hGuard.1.2 hDecB hBun hsi
    have _hNo00Sl := checkRawSliceNo00Guard_of_bundlePayload hGuard.2 hDecB hBun hsi
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundlePayload at hok
    rw [hDecB, hDecP] at hok; dsimp only at hok
    rw [hBun, hPots] at hok; dsimp only at hok
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hSlOk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool cache bun
        (bun.slices.getD si default) (pots.getD si default) = true :=
      (allIdx_iff _ _).mp hok.2 si hsi
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool at hSlOk
    cases hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none with
    | none => rw [hinit] at hSlOk; cases hSlOk
    | some env =>
      rw [hinit] at hSlOk
      obtain ⟨hwf, _, _, _, hpEq, _, hBEqEnv, _, hdEq, he1Eq, haEq, he2Eq, _, _, hsMinEq, hExactSEq, hAllowS1Eq, hMaxC2Eq, hGThrEq, _⟩ :=
        initSliceEnv_wf hcache hinit
      have hPrRaw := a1FullProfile_of_loc hbi hDecB hBun hsi
      obtain ⟨hE2Zero, hMaxC2Sl, hAllowS1Sl, hExactSSl, hNo00Sl, hMTauSl, hOOSepSl,
        hRegSl, hB16', hE1Le2, hCap4Sl, hGMax4, hS1GMax4, hGLpMax4⟩ :=
        a1FullProfile_common ha1Sl hPrRaw
      have hPr := hPrRaw
      unfold checkA1SliceFullProfile at hPr
      have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
      simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPr
      obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
        checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
      have ha1C : (materializeK4SliceCert env pi1 entries).a = 1 := haEq.trans ha1Sl
      have hOnline := checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
      have hBoxCert : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.checkK4SliceMatchesBox (materializeK4SliceCert env pi1 entries) box = true := by
        rw [checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox hcache hinit box]; exact hBox
      have hMatch := (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.matchesK4Family_of_domainBox D hT hchk hBoxCert hMem).1
      have hC2Price : (materializeK4SliceCert env pi1 entries).maxC2 = true →
          doublePocketCount D = 0 → 0 ≤ (materializeK4SliceCert env pi1 entries).M2 :=
        c2Price_nonneg_of_initSliceEnv D box hMem hcache hinit hDenF hC2Box pi1 entries
      have hGuards := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.k4PocketAndFanGuards_of_domainBox D hT hchk hBoxCert hMem hC2Price
      have hA1P := all_20_a1ParamGuards_ok pi
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkA1ShardParamGuard at hA1P
      have hBi := (allIdx_iff _ _).mp hA1P bi hbi
      simp only [Array.getElem?_eq_getElem hbi, hDecB, hBun] at hBi
      have hSlP := (allIdx_iff _ _).mp hBi si hsi
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkA1SliceParamGuard at hSlP
      simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hSlP
      have hD2MinSl := hSlP.1.1.1.1.1.2
      have hGThrSl := hSlP.1.1.2
      have hAllowS1 : env.c.allowS1 = true := by rw [hAllowS1Eq, hAllowS1Sl]; rfl
      have hExactS : (materializeK4SliceCert env pi1 entries).exactS = false := by
        change env.c.exactS = false; rw [hExactSEq, hExactSSl]; rfl
      have hMaxC2 : (materializeK4SliceCert env pi1 entries).maxC2 = false := by
        change env.c.maxC2 = false; rw [hMaxC2Eq, hMaxC2Sl]; rfl
      have hNo00F : (materializeK4SliceCert env pi1 entries).no00 = false := by
        change env.c.no00 = false
        rw [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.initSliceEnv_no00_eq hinit, hNo00Sl]; rfl
      have hOOSep0 : env.p.ooCutSep = 0 := by rw [hpEq]; exact hOOSepSl
      have hRegNe0 : env.p.reg ≠ 0 := by rw [hpEq]; change (bun.slices.getD si default).reg ≠ 0; omega
      have hMTauF : (materializeK4SliceCert env pi1 entries).mTau = false := by
        change env.c.mTau = false
        rw [initSliceEnv_mTau_eq hinit, hMTauSl]; decide
      have hCap4 : 4 ≤ env.p.degCap := by rw [hpEq]; exact hCap4Sl
      have hD2Min : 2 ≤ (materializeK4SliceCert env pi1 entries).d → env.p.degDMin ≤ env.p.degCap := by
        intro h2
        have h2' : 2 ≤ (bun.slices.getD si default).d := hdEq ▸ h2
        rcases hD2MinSl with hn | hle
        · exact absurd (by rwa [Array.getD_eq_getD_getElem?] at h2') (by simpa using hn)
        · rw [hpEq]; exact hle
      have hGThrCases : (materializeK4SliceCert env pi1 entries).gThrPrice = 0 ∨
          (materializeK4SliceCert env pi1 entries).gThrPrice = 4 := by
        change env.c.gThr = 0 ∨ env.c.gThr = 4
        rw [hGThrEq]; exact hGThrSl
      have hB0Ge13 : 13 ≤ (materializeK4SliceCert env pi1 entries).B0 := by
        unfold DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0
        change 13 ≤ env.c.B - env.c.a - env.c.e1 - 2 * env.c.e2
        rw [hBEqEnv, haEq, he1Eq, he2Eq, ha1Sl, hE2Zero]; omega
      have hGLpSpan : env.p.gLpMax + 2 ≤ (materializeK4SliceCert env pi1 entries).B0 := by
        have hgLpEq : env.p.gLpMax = (bun.slices.getD si default).gLpMax := congrArg (·.gLpMax) hpEq
        omega
      let lk := k4LeafKindMatchesCert_of_a1_classify D hT hMatch ha1C (hLeafKind env pi1 entries hinit hMatch)
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      have hc2D : doublePocketCount D = 0 :=
        DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.c2_zero_of_domainBox hBoxCert hMem hMaxC2
      let hStab := a1_k4LeafExcisionStable_of_m30 D hT hMatch hGuards ec hm30 ha1C hMaxC2 hc2D hGThrCases
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT) hStab).2
      let hNoP3 := noP3_a1_of_m30 D hT hm30 ec.E
      let hNo00 := no00_a1_of_false D hNo00F
      let hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
          D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4) :=
        fun h => by rw [hNo00F] at h; cases h
      let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
      have hFaceLens := CDsub.property.1
      have hNoLeafInNonLp := CDsub.property.2.2.1
      have hSigInv := CDsub.property.2.2.2
      obtain ⟨hGeom, hSigLp⟩ := canonicalizeCorridorDecomp_geomDataA1 D hT hchk hMatch ec.E
        hGuards hConn hCoreE hWF hNoP3 hNo00Case hm30 ha1C hc2D
      have hCut := hCutoffs env pi1 entries hwf hinit hSlOk hchk hMatch hGuards hConn lk hStab
      have hGuardsAt := k4ExcisedPocketGuards_a1_of_m30 D hT hMatch hGuards ec hm30 ha1C hMaxC2 hc2D hExactS hAllowS1
        (by by_cases hs1 : (materializeK4SliceCert env pi1 entries).sMin = 1
            · exact Or.inr ⟨hs1, hCut.sMin_one_ok hs1⟩
            · left
              have hs0 : (bun.slices.getD si default).sMin = 0 := by
                have hBody := hPr.2
                by_contra hne
                by_cases hk : bun.kind = 103
                · rw [ite_eq_left hk] at hBody
                  simp only [Bool.and_eq_true, beq_iff_eq] at hBody
                  exact hne hBody.1.1.1.1.1.2
                · rw [ite_eq_right hk] at hBody
                  by_cases hs1' : (bun.slices.getD si default).sMin = 1
                  · exact hs1 (by change env.c.sMin = 1; rw [hsMinEq, hs1'])
                  · rw [ite_eq_right hs1'] at hBody
                    by_cases hd1' : (bun.slices.getD si default).d = 1
                    · rw [ite_eq_left hd1'] at hBody
                      simp only [Bool.and_eq_true, beq_iff_eq] at hBody
                      exact hne hBody.1.1.1.1.1.1.1.1.1.2
                    · rw [ite_eq_right hd1'] at hBody
                      simp only [Bool.and_eq_true, beq_iff_eq] at hBody
                      exact hne hBody.1.1.1.1.1.1.2
              change env.c.sMin = 0; rw [hsMinEq, hs0])
      have hSubCounts := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E
        hGuards hConn hCoreE hWF hNoP3 hNo00Case
      have hGuardsCast := hGuardsAt.castCounts hSubCounts.1 hSubCounts.2
      have hC2Zero : CDsub.val.c2Count = 0 := hGuardsCast.c2_zero hMaxC2
      have hLeafCard : ec.E.excisedLeafSites.card = (materializeK4SliceCert env pi1 entries).a := by
        rw [ec.leafEq]; exact hMatch.a_eq
      have hTauCov := tauIntCovers_of_loc hbi hDecB hBun hsi
      have hPB : K4SliceParamBoundsA1 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val := {
        gLp_span := hGLpSpan
        core_g_le := hCut.core_g_le
        core_gLp_le := hCut.core_gLp_le
        reg_ok := fun hr => (hRegNe0 hr).elim
        singlePocket_bounds := hCut.singlePocket_g_le
        deep_deg_bounds := fun v hv => by
          have hd4 := interior_degree_ge_four D (DeepSites_subset_interior D hv)
          refine ⟨?_, hCap4, hD2Min, ?_, ?_, ?_, ?_⟩
          · by_cases hd1 : (materializeK4SliceCert env pi1 entries).d = 1
            · exact (hCut.degD1_bounds hd1 v hv).1
            · by_cases hgt : 4 < env.p.degDMin
              · exact a1_degMin_5_of_b17_e1_2_dge2 hcache hbi hDecB hBun hsi hinit D hT hm30 hMatch
                  (by have hdPos1 : 1 ≤ (materializeK4SliceCert env pi1 entries).d := by
                        rw [← hMatch.d_eq, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card]
                        exact Finset.card_pos.mpr ⟨v, hv⟩
                      have hd2C : 2 ≤ env.c.d := by
                        change env.c.d ≠ 1 at hd1; change 1 ≤ env.c.d at hdPos1; omega
                      rw [hdEq] at hd2C; exact hd2C) hgt v hv
              · exact le_trans (Nat.le_of_not_lt hgt) hd4
          · intro hpos
            by_cases hd1 : (materializeK4SliceCert env pi1 entries).d = 1
            · have hhi := (hCut.degD1_bounds hd1 v hv).2
              rw [ite_eq_left hpos] at hhi
              exact (Nat.min_le_left _ _).trans hhi
            · by_cases hlt : env.p.degDMax < env.p.degCap
              · exact a1_degMax_7_of_b17_e1_2 hcache hbi hDecB hBun hsi hinit D hT hm30 hMatch hpos hlt v hv
              · exact (Nat.min_le_right _ _).trans (Nat.le_of_not_lt hlt)
          · intro hd1; exact (hCut.degD1_bounds hd1 v hv).2
          · intro hd1 _
            exact a1_d1_pruneD1_tauAll hcache hinit hSlOk D hv hd1
              (hCut.degD1_bounds hd1 v hv).1 (hCut.degD1_bounds hd1 v hv).2
          · intro hd2 hb0
            have hDPos' : ∀ w ∈ DeepSites D, 1 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D w := fun w hw => by
              rcases CDsub.val.deep_euler with h1 | ⟨_, hPos⟩
              · have := hMatch.d_eq; omega
              · exact hPos w hw
            exact deepBranchCount_zero_tauAll_and_idx_of_cover hcache hinit D hMatch hd2 hDPos'
              (Or.inr (by rw [hpEq]; exact hTauCov)) hv hb0
        intCore_domain := fun hIc => by
          obtain ⟨r, e, hmem, hfv, hne, hv, hddd⟩ := hCut.intCore_domain hIc
          exact ⟨r, e, hmem, hfv, hne, hv, hddd, fun hm => by rw [hMTauF] at hm; cases hm⟩
      }
      have hAutoDom := k4AutoParamsDomain_a1 hcache hinit D ec.E CDsub.val hMatch ha1C hC2Zero hGeom.hR4
        hGeom.ddsVerts_nodup (leaf4Cm4WellFormed_of_excisedClosureData ec) hLeafCard
        ⟨fun j => ⟨fun h => hSigInv.1 j h, fun hLp =>
           let h := hSigLp.1 j hLp
           ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩⟩,
         fun j => by
           have h1 := hSigInv.2 j
           have h2 := hSigLp.2 j
           cases hst : CDsub.val.step j with
           | directSSO _ => trivial
           | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
           | singlePocket _ _ _ _ _ _ _ _ =>
             rw [hst] at h1 h2
             exact ⟨h1.1, h1.2, fun hLp =>
               let hh := h2 hLp
               ⟨hh.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩⟩⟩⟩ hPB
      have hFanLt : ∀ j : Fin CDsub.val.R,
          (CDsub.val.core_sig j).fanBlocks < (materializeK4SliceCert env pi1 entries).B0 ∧
          (CDsub.val.step j).fanBnds.length < (materializeK4SliceCert env pi1 entries).B0 := by
        intro j
        have hgMaxEq : env.p.gMax = (bun.slices.getD si default).gMax := congrArg (·.gMax) hpEq
        have hgLpEq : env.p.gLpMax = (bun.slices.getD si default).gLpMax := congrArg (·.gLpMax) hpEq
        have hs1gEq : env.p.s1gMax = (bun.slices.getD si default).s1gMax := congrArg (·.s1gMax) hpEq
        refine ⟨?_, ?_⟩
        · unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
          cases hLp : (CDsub.val.core_sig j).isLp
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 := hCut.core_g_le j hLp
            exact lt_of_le_of_lt (h1.trans (by omega : env.p.gMax ≤ 4)) (by omega)
          · simp only [↓reduceIte]
            have h1 : (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ env.p.gLpMax :=
              hCut.core_gLp_le j hLp
            have h2 : env.p.gLpMax ≤ 4 := by
              have : env.p.gLpMax = (bun.slices.getD si default).gLpMax := congrArg (·.gLpMax) hpEq; omega
            omega
        · have hSL := CDsub.val.step_len_ok j
          have hS1 := hCut.singlePocket_g_le j
          cases hst : CDsub.val.step j with
          | directSSO _ => dsimp only [K4CorridorStep.fanBnds, List.length_nil]; omega
          | singlePocket _ tipSig _ _ _ _ fanB _ =>
            rw [hst] at hSL hS1
            dsimp only [K4CorridorStep.fanBnds]
            rw [hSL.1]; unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
            cases hLp : tipSig.isLp
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 := hS1.1 hLp
              have h2 : min env.p.gMax env.p.s1gMax ≤ 4 := (Nat.min_le_left _ _).trans (by omega)
              omega
            · simp only [↓reduceIte]
              have h1 := (hS1.2 hLp).1
              omega
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            exfalso
            have hc0 : ((List.finRange CDsub.val.R).filter fun k => (CDsub.val.step k).isDoublePocket).length = 0 :=
              CDsub.val.doublePocket_count_eq.trans hC2Zero
            have hmem : j ∈ (List.finRange CDsub.val.R).filter fun k => (CDsub.val.step k).isDoublePocket :=
              List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩
            have hpos := List.length_pos_of_mem hmem
            omega
      let L := k4OnlineKeyLabeling_a1 hcache hinit hSlOk hNd hpi1 D ec.E CDsub.val hMatch
        hGuardsCast hFaceLens
        ⟨hNoLeafInNonLp.1, fun j => by
          have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
        hAutoDom hGeom ha1C hAllowS1 hMaxC2 hOOSep0
        hFanLt hCut.intCore_dddOpt (a1_ddZero_of_fHi_pos hcache hbi hDecB hBun hsi hinit ha1C)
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
  · exact hNonAdj.elim hNonAdjD2

/-- Wrapper matching the exact residual dispatch `k4A1SliceClosed` signature:
unpacks `k4ShardOnlineParity` via `FlowDuality.SliceParams.k4ShardOnlineOk_of_parity`,
`FlowDuality.ExclusionBridge.checkK4OnlineShardPayloads_bundle_ok`, and
`FlowDuality.DispatchTable.actualK4AllShardGuards`, delegating to `k4_slice_payload_final_closed_a1`.
(Note: `k4A1SliceClosed` omits `D.m = 30`, passed here as `hm30`.) -/
theorem k4A1SliceClosed_of_reduced
    (hm30 : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D → D.m = 30)
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hSliceHyp : ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      {cache : K2VerifiedCache} (_hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
      {pi : Fin 20} {bi si : Nat}
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (hDecB : (k4BunPayloads pi)[bi].decode = some rawBun)
      (_hDecP : (k4PotPayloads pi)[bi].decode = some rawPot)
      (hBun : decodeK4RawBundle rawBun = some bun)
      (_hPots : decodeK4Pot rawPot = some pots)
      (hsi : si < bun.slices.size)
      (ha1Sl : (bun.slices.getD si default).a = 1),
      (∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
        initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env →
        MatchesK4Family D (materializeK4SliceCert env pi1 entries) →
        ∀ x ∈ attachedLeafSites D,
          ((materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 → fanDegree D x = 2) ∧
          ((materializeK4SliceCert env pi1 entries).kind = .v4fCm4 → fanDegree D x ≠ 2 ∧
            (fanDegree D x = 3 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1) ∧
            (fanDegree D x = 1 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1 + 1))) ∧
      (∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
        (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
        (_hSlOk : checkK4OnlineSliceEnv env = true)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
        (hConn : DeepGraphConnected D)
        (lk : K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries)),
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
        let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
          (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
        ∀ (hStab : K4LeafExcisionStable D (materializeK4SliceCert env pi1 entries) ec.E),
          let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
            (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT) hStab).2
          let hNoP3 := noP3_a1_of_m30 D hT (hm30 D hT) ec.E
          let hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
              D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4) :=
            fun h => by
              have hPr := a1FullProfile_of_loc hbi hDecB hBun hsi
              have hno00Sl := (a1FullProfile_common ha1Sl hPr).2.2.2.2.1
              have hno00F : (materializeK4SliceCert env pi1 entries).no00 = false := by
                change env.c.no00 = false
                rw [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.initSliceEnv_no00_eq _hinit, hno00Sl]; rfl
              rw [hno00F] at h; cases h
          let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
          K4A1ResidualSliceCutoffs D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val)) :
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
  intro D hT pi bi si rawBun rawPot bun pots hbi hpi hdB hdP hB hP hsi box hBox hC2Box hMem ha1Sl
  have hShOk := k4ShardOnlineOk_of_parity hParity pi
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) hShOk
  have hGuard := checkK4BundlePayloadAllGuards_of_shard
    (by unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4ShardPayloadsAllGuards
        simp only [Bool.and_eq_true]
        exact ⟨⟨actualK4AllShardGuards.witnessGuards pi, actualK4AllShardGuards.fanSpanGuard pi⟩,
          actualK4AllShardGuards.no00Guard pi⟩) hbi
  obtain ⟨hLK, hCut⟩ := hSliceHyp D hT hcache hbi hpi hdB hdP hB hP hsi ha1Sl
  exact k4_slice_payload_final_closed_a1 D hT (hm30 D hT) hbi hpi hcache
    (hBunOk bi hbi hpi) hGuard hdB hdP hB hP hsi box hBox hC2Box hMem ha1Sl hLK hCut

/-! ## Section 4: `a1ExcisedClose` (`embeddedLeafTargetTable`, `25/25` `a = 1, maxC2 = 0, sMin = 0`) -/

/-- Verify all `25/25` entries in `FlowDuality.RouteTable.embeddedLeafTargetTable` are clean
`kind = 101, nTarget = 30, a = 1, e2 = 0, maxC2 = 0, sMin = 0, useIc = 0, gThr = 0, lamEar = 0,
degDMin = 4, fLo = 0, reg = 1` slices (no `sMin = 1`, no `useIc = 1`, no `lamEar > 0`,
no `kind = 103`!). -/
theorem embeddedLeafTargetTable_all_clean_a1_ok :
    embeddedLeafTargetTable.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, pots) =>
        decide (e.si < bun.slices.size ∧ bun.slices.size = pots.size) &&
        let sl := bun.slices.getD e.si default
        bun.nTarget == 30 && bun.kind == 101 &&
        sl.a == 1 && sl.e2 == 0 && sl.maxC2 == 0 &&
        sl.sMin == 0 && sl.useIc == 0 && sl.gThrPrice == 0 && sl.lamEar == 0 &&
        sl.degDMin == 4 && sl.fLo == 0 && sl.reg == 1 && sl.exclCore.isEmpty
      | none => false) = true := by
  native_decide

/-- Reduction matching the exact residual dispatch `a1ExcisedClose` signature.
*Honest upstream contract note*: `FlowAndDPRealization.MatchesK4Family.c2_zero` requires
un-excised `doublePocketCount D = 0`, whereas `EmbeddedLeafInDoublePocketCase D` has
`doublePocketCount D = 1` and `survivingDoublePocketCount D E = 0` (`maxC2 = false` on all
`25/25` `embeddedLeafTargetTable` bundles). Closing `hExcisedEngine` unconditionally requires
an excised-pocket variant `MatchesK4FamilyExcised` (replacing `doublePocketCount D = 0` with
`survivingDoublePocketCount D E = 0`) plus `maxTipFanDegree ≤ 3` on `B ∈ {17, 18}`
(`fd[44..48, 64..67, 107, 102..106, 74..76, 111]` all carry `s1gMax = 3`). -/
theorem a1ExcisedClose_of_engine
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hExcisedEngine : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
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
            (bun.slices.getD e.si default).a = 1 →
            (bun.slices.getD e.si default).maxC2 = 0 →
            (bun.slices.getD e.si default).sMin = 0 →
            (bun.slices.getD e.si default).useIc = 0 →
            (bun.slices.getD e.si default).gThrPrice = 0 →
            checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
              (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) = true →
            checkRawSliceMatchesBox bun (bun.slices.getD e.si default) e.box none = true →
            checkRawSliceC2PriceBoxGuard (bun.slices.getD e.si default) e.box = true →
            excisedDomainPoint D ∈ e.box → False) :
    ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D →
      ∀ (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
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
  intro D hT x E hPure hSng hDp e he pi bi rawBun rawPot bun pots hbi hpi hLoc hdB hdP hB hP hsi hBox hC2 hMem
  have hClean := List.all_eq_true.mp embeddedLeafTargetTable_all_clean_a1_ok e he
  have hDec : decodeFdBundlePair e.fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
    unfold decodeFdBundlePair
    rw [hLoc]; dsimp only
    rw [Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi]
    dsimp only; rw [hdB, hdP]; dsimp only; rw [hB, hP]
  rw [hDec] at hClean
  simp only [Bool.and_eq_true, beq_iff_eq] at hClean
  have ha1 : (bun.slices.getD e.si default).a = 1 := by tauto
  have hc2 : (bun.slices.getD e.si default).maxC2 = 0 := by tauto
  have hs0 : (bun.slices.getD e.si default).sMin = 0 := by tauto
  have hic0 : (bun.slices.getD e.si default).useIc = 0 := by tauto
  have hg0 : (bun.slices.getD e.si default).gThrPrice = 0 := by tauto
  exact hExcisedEngine D hT x E hPure hSng hDp e he pi bi rawBun rawPot bun pots hbi hpi
    hLoc hdB hdP hB hP hsi ha1 hc2 hs0 hic0 hg0 (k4ShardOnlineOk_of_parity hParity pi) hBox hC2 hMem

/-! ## Section 5: `b151719A1Res` (`13` keys) & `b18A1Res` (`2` keys) Routing Tables & Closures -/

private theorem mem_mkK4RouteBoxG_a1 (D : RadialStrictVoronoiCover 30 radius)
    {m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat}
    (hm : D.m = m) (hB : D.B = B) (hK : shellCount D = K)
    (hd : deepCount D = d) (he1 : singleEarCount D = e1) (he2 : quadCapCount D = e2)
    (ha : attachedLeafCount D = a)
    (hc1Lo : c1Lo ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ c1Hi)
    (hc2Lo : c2Lo ≤ doublePocketCount D) (hc2Hi : doublePocketCount D ≤ c2Hi)
    (hfLo : fLo ≤ dddFaceCount D) (hfHi : dddFaceCount D ≤ fHi)
    (hgCLo : gCLo ≤ maxCoreFanDegree D) (hgCHi : maxCoreFanDegree D ≤ gCHi)
    (hgTLo : gTLo ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ gTHi) :
    extractDomainPoint D ∈
      mkK4RouteBoxG m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi := by
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hK]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he1]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha]
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · cases (extractDomainPoint D).regime <;> rfl

private theorem fam_false_c1_gt_a1 {B d e1 e2 a c2 c1 m : Nat}
    (hF : inMultiDeepFamilyTable B d e1 e2 a c2 c1 = false)
    (hAll : (List.range (m + 1)).all (fun c => inMultiDeepFamilyTable B d e1 e2 a c2 c) = true) :
    m + 1 ≤ c1 := by
  by_contra hlt; push Not at hlt
  have hT := List.all_eq_true.mp hAll c1 (List.mem_range.mpr hlt)
  rw [hT] at hF; cases hF

private theorem partBundlesAll_eq_k4_a1 {p : Nat} {bps pps : Array Payload}
    (hB : partBundlesAll p = some bps) (hP : partPotsAll p = some pps) :
    ∃ (pi : Fin 20), bps = k4BunPayloads pi ∧ pps = k4PotPayloads pi := by
  match p with
  | 2 => simp [partBundlesAll] at hB; simp [partPotsAll] at hP; exact ⟨⟨2, by decide⟩, hB.symm, hP.symm⟩
  | 3 => simp [partBundlesAll] at hB; simp [partPotsAll] at hP; exact ⟨⟨3, by decide⟩, hB.symm, hP.symm⟩
  | 4 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨4, by decide⟩, hB.symm, hP.symm⟩
  | 5 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨5, by decide⟩, hB.symm, hP.symm⟩
  | 6 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨6, by decide⟩, hB.symm, hP.symm⟩
  | 7 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨7, by decide⟩, hB.symm, hP.symm⟩
  | 8 => simp [partBundlesAll] at hB; simp [partPotsAll] at hP; exact ⟨⟨8, by decide⟩, hB.symm, hP.symm⟩
  | 9 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨9, by decide⟩, hB.symm, hP.symm⟩
  | 10 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨10, by decide⟩, hB.symm, hP.symm⟩
  | 11 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨11, by decide⟩, hB.symm, hP.symm⟩
  | 12 => simp [partBundlesAll] at hB; simp [partPotsAll] at hP; exact ⟨⟨12, by decide⟩, hB.symm, hP.symm⟩
  | 13 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨13, by decide⟩, hB.symm, hP.symm⟩
  | 14 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨14, by decide⟩, hB.symm, hP.symm⟩
  | 15 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨15, by decide⟩, hB.symm, hP.symm⟩
  | 16 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨16, by decide⟩, hB.symm, hP.symm⟩
  | 17 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨17, by decide⟩, hB.symm, hP.symm⟩
  | 18 => simp [partBundlesAll] at hB; simp [partPotsAll] at hP; exact ⟨⟨18, by decide⟩, hB.symm, hP.symm⟩
  | 0 | 1 | 19 | _ + 20 => simp [partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB

private theorem close_of_a1_route
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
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
      False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {e : PartSliceRouteEntry}
    (hOk : checkPartSliceRouteAll e = true)
    (ha1Box : e.box.a = IntInterval.point 1)
    (hMem : extractDomainPoint D ∈ e.box) : False := by
  unfold checkPartSliceRouteAll at hOk
  cases hBP : partBundlesAll e.pi with
  | none => simp [hBP] at hOk
  | some bps =>
    cases hPP : partPotsAll e.pi with
    | none => simp [hBP, hPP] at hOk
    | some pps =>
      simp only [hBP, hPP] at hOk
      cases hBOpt : bps[e.bi]? with
      | none => simp [hBOpt] at hOk
      | some bPay =>
        cases hPOpt : pps[e.bi]? with
        | none => simp [hBOpt, hPOpt] at hOk
        | some pPay =>
          simp only [hBOpt, hPOpt, Option.bind_some] at hOk
          cases hdB : bPay.decode with
          | none => simp [hdB] at hOk
          | some rawBun =>
            cases hdP : pPay.decode with
            | none => simp [hdB, hdP] at hOk
            | some rawPot =>
              simp only [hdB, hdP, Option.bind_some] at hOk
              cases hBun : decodeK4RawBundle rawBun with
              | none => simp [hBun] at hOk
              | some bun =>
                cases hPot : decodeK4Pot rawPot with
                | none => simp [hBun, hPot] at hOk
                | some pots =>
                  simp only [hBun, hPot, Bool.and_eq_true, decide_eq_true_eq] at hOk
                  obtain ⟨pi, rfl, rfl⟩ := partBundlesAll_eq_k4_a1 hBP hPP
                  obtain ⟨hbi, hBEq⟩ := Array.getElem?_eq_some_iff.mp hBOpt
                  obtain ⟨hpi, hPEq⟩ := Array.getElem?_eq_some_iff.mp hPOpt
                  have hsi : e.si < bun.slices.size := hOk.1.1.1.1.1
                  have hBox : checkRawSliceMatchesBox bun (bun.slices.getD e.si default) e.box none = true :=
                    hOk.1.1.1.2
                  have hC2 : checkRawSliceC2PriceBoxGuard (bun.slices.getD e.si default) e.box = true :=
                    hOk.1.1.2
                  have ha1 : (bun.slices.getD e.si default).a = 1 := by
                    unfold checkRawSliceMatchesBox at hBox
                    cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                    | none => simp [hk] at hBox
                    | some _ =>
                      simp only [hk, Bool.and_eq_true, beq_iff_eq] at hBox
                      have hpt := hBox.1.1.1.1.1.1.1.2.symm.trans ha1Box
                      have hlo := congrArg IntInterval.lo hpt
                      dsimp [IntInterval.point] at hlo
                      exact_mod_cast hlo
                  exact hK4A1 D hT hbi hpi (by rwa [hBEq]) (by rwa [hPEq]) hBun hPot hsi e.box hBox hC2 hMem ha1

/-- Exact `19`-entry verified route table for `b151719A1Res` (`a = 1, e2 = 0, c2 = 0`):
checks `checkRawSliceMatchesBox`, `checkRawSliceC2PriceBoxGuard`, `gCore.hi ≤ sl.gMax`,
AND `1 ≤ c1.lo → gTip.hi ≤ sl.s1gMax` on every single entry.
- all `4/4` `B = 16, d = 2..5, e1 = 0` (`fd[24..27]`, `0` gaps)
- all `3/3` `B = 17, d = 2, e1 ≤ 2` (`fd[44/64/102]` for `gTip ≤ 3`, `fd[214/215/216]` for `gTip = 4`, `0` gaps)
- all `3/3` `B = 17, d = 3, e1 ≤ 2` (`fd[45/65/103]` for `gTip ≤ 3`, `fd[217/218/219]` for `gTip = 4`, `0` gaps)
- `B = 17, d = 4, e1 ≤ 2` (`fd[46/66/104]` for `c1 = 1 ∨ gTip ≤ 3`; isolates `2 ≤ c1 ∧ gTip = 4`). -/
def b151719A1RouteTable : List PartSliceRouteEntry := [
  -- B = 16, e1 = 0, d = 2..5 (`fd[24..27]`: gMax = s1gMax = 3; `box.K = sl.K + 1 = 30 - B - d`)
  ⟨ 7,  3, 0, mkK4RouteBoxG 30 16 12 2 0 0 1 6  8 0 0 0 0 0 3 0 3⟩,
  ⟨ 7,  4, 0, mkK4RouteBoxG 30 16 11 3 0 0 1 6  7 0 0 0 1 0 3 0 3⟩,
  ⟨ 7,  5, 0, mkK4RouteBoxG 30 16 10 4 0 0 1 3  6 0 0 0 2 0 3 0 3⟩,
  ⟨14,  3, 0, mkK4RouteBoxG 30 16  9 5 0 0 1 1  5 0 0 0 4 0 3 0 3⟩,
  -- B = 17, d = 2, e1 ∈ {0, 1, 2} (`c1 ∈ [6, 7]`: fd[44/64/102] + fd[214/215/216])
  ⟨15,  1, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 6  7 0 0 0 0 0 4 0 3⟩,
  ⟨ 7, 23, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 6  7 0 0 0 0 0 4 4 4⟩,
  ⟨14,  7, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 6  7 0 0 0 0 0 4 0 3⟩,
  ⟨ 7, 24, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 6  7 0 0 0 0 0 4 4 4⟩,
  ⟨ 6,  8, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 6  7 0 0 0 0 0 4 0 3⟩,
  ⟨ 6, 22, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 6  7 0 0 0 0 0 4 4 4⟩,
  -- B = 17, d = 3, e1 ∈ {0, 1, 2} (`c1 ∈ [3, 6]`: fd[45/65/103] + fd[217/218/219])
  ⟨15,  2, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 3  6 0 0 0 1 0 4 0 3⟩,
  ⟨ 7, 25, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 3  6 0 0 0 1 0 4 4 4⟩,
  ⟨14,  8, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 3  6 0 0 0 1 0 4 0 3⟩,
  ⟨ 7, 26, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 3  6 0 0 0 1 0 4 4 4⟩,
  ⟨ 6,  9, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 3  6 0 0 0 1 0 4 0 3⟩,
  ⟨ 6, 23, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 3  6 0 0 0 1 0 4 4 4⟩,
  -- B = 17, d = 4, e1 ∈ {0, 1, 2} (`c1 ∈ [1, 5], gTip ≤ 3`: fd[46/66/104])
  ⟨13,  3, 0, mkK4RouteBoxG 30 17  9 4 0 0 1 1  5 0 0 0 2 0 4 0 3⟩,
  ⟨ 5,  2, 0, mkK4RouteBoxG 30 17  9 4 1 0 1 1  5 0 0 0 2 0 4 0 3⟩,
  ⟨ 6, 10, 0, mkK4RouteBoxG 30 17  9 4 2 0 1 1  5 0 0 0 2 0 4 0 3⟩
]

theorem b151719A1RouteTable_ok :
    b151719A1RouteTable.all checkPartSliceRouteAll = true := by
  native_decide

/-- Exact `3`-entry verified route table for `b18A1Res` (`B = 18, a = 1, e1 = 0, e2 = 0, c2 = 0`):
- ALL `B = 18, d = 2` (`c1 ∈ [3, 6]`: `fd[74]` for `gTip ≤ 3`, `fd[220]` for `gTip = 4`, `0` gaps)
- `B = 18, d = 3` (`c1 ∈ [1, 5]`: `fd[75]` for `c1 = 1 ∨ gTip ≤ 3`; isolates `2 ≤ c1 ∧ gTip = 4`). -/
def b18A1RouteTable : List PartSliceRouteEntry := [
  ⟨ 7, 12, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 3  6 0 0 0 0 0 4 0 3⟩,
  ⟨ 7, 27, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 3  6 0 0 0 0 0 4 4 4⟩,
  ⟨ 9,  2, 0, mkK4RouteBoxG 30 18  9 3 0 0 1 1  5 0 0 0 1 0 4 0 3⟩
]

theorem b18A1RouteTable_ok :
    b18A1RouteTable.all checkPartSliceRouteAll = true := by
  native_decide

/-- Closure matching the exact residual dispatch `b151719A1Res` signature:
closes `10/13` `(B, d, e1)` keys completely (`B=16, d=2..5`; `B=17, d=2..3, e1≤2` incl. `gTip=4`)
and `c1 = 1 ∨ gTip ≤ 3` on `B=17, d=4, e1≤2`, isolating solely
`B = 17 ∧ d = 4 ∧ e1 ≤ 2 ∧ e2 = 0 ∧ c2 = 0 ∧ 2 ≤ c1 ∧ maxTipFanDegree D = 4`
(no `s1gMax = 4` slice exists for `(17, 4, e1 ≤ 2, 0, 1, 0)` in `FlowDuality/Part00..19`!). -/
theorem b151719A1Res_of_k4A1
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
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
      False)
    (hB17D4Tip4 : ∀ D, TopoB151719ZeroObligation D → attachedLeafCount D = 1 →
      D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D ≤ 2 ∧ quadCapCount D = 0 ∧
      doublePocketCount D = 0 ∧ 2 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 5 ∧
      maxTipFanDegree D = 4 → False)
    (hT : ∀ D, TopoB151719ZeroObligation D → ResidualTarget D) :
    ∀ D, TopoB151719ZeroObligation D → attachedLeafCount D = 1 →
      TopoB151719K4Residual D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        1 (doublePocketCount D) (singlePocketCount D) → False := by
  intro D hOb ha1 hRes
  have hTD := hT D hOb
  have hm30 : D.m = 30 := hOb.1
  have hC1Ub := hOb.2.2.2.2.1
  have hNotFam := hOb.2.2.2.2.2.2.1
  have hsum := (residual_graph_conservation D hTD).1
  have hg := unconditional_maxFanDegree_le_gReqByB D hTD hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hRes' : TopoB151719K4ResidualExact D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      1 (doublePocketCount D) (singlePocketCount D) := hRes
  have hPick : ∀ e ∈ b151719A1RouteTable, e.box.a = IntInterval.point 1 →
      extractDomainPoint D ∈ e.box → False := fun e he ha1B hMem =>
    close_of_a1_route hK4A1 D hTD (List.all_eq_true.mp b151719A1RouteTable_ok e he) ha1B hMem
  rcases hRes' with ⟨he2, hCases⟩
  rcases hCases with
    ⟨_, _, h0, _, _, _⟩ | ⟨_, _, h0, _, _⟩ | ⟨_, _, h0, _, _⟩ |
    ⟨hB16, he1, _, hc2, hdLo, hdHi⟩ |
    ⟨_, _, h0, _, _⟩ | ⟨_, _, h0, _, _, _⟩ | ⟨_, _, h0, _, _⟩ |
    ⟨hB17, he1Le, _, hc2, hdLo, hdHi⟩ | ⟨_, _, h0, _, _, _⟩
  · omega
  · omega
  · omega
  · -- B = 16, e1 = 0, a = 1, c2 = 0, 2 ≤ d ≤ 5
    have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
    rw [hB16, he1, he2, ha1, hc2] at hNotFam
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨ deepCount D = 5 by omega)
      with hd | hd | hd | hd
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 5) (by decide)
      exact hPick ⟨7, 3, 0, mkK4RouteBoxG 30 16 12 2 0 0 1 6 8 0 0 0 0 0 3 0 3⟩
        (by simp [b151719A1RouteTable]) rfl
        (mem_mkK4RouteBoxG_a1 D hm30 hB16 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 5) (by decide)
      exact hPick ⟨7, 4, 0, mkK4RouteBoxG 30 16 11 3 0 0 1 6 7 0 0 0 1 0 3 0 3⟩
        (by simp [b151719A1RouteTable]) rfl
        (mem_mkK4RouteBoxG_a1 D hm30 hB16 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 2) (by decide)
      exact hPick ⟨7, 5, 0, mkK4RouteBoxG 30 16 10 4 0 0 1 3 6 0 0 0 2 0 3 0 3⟩
        (by simp [b151719A1RouteTable]) rfl
        (mem_mkK4RouteBoxG_a1 D hm30 hB16 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 0) (by decide)
      exact hPick ⟨14, 3, 0, mkK4RouteBoxG 30 16 9 5 0 0 1 1 5 0 0 0 4 0 3 0 3⟩
        (by simp [b151719A1RouteTable]) rfl
        (mem_mkK4RouteBoxG_a1 D hm30 hB16 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
  · omega
  · omega
  · omega
  · -- B = 17, e1 ≤ 2, a = 1, c2 = 0, 2 ≤ d ≤ 4
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    rw [hB17, he2, ha1, hc2] at hNotFam
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega)
      with he1 | he1 | he1
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 5) (by decide)
      have hf0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
      by_cases hg4 : maxTipFanDegree D = 4
      · exact hPick ⟨7, 23, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 6 7 0 0 0 0 0 4 4 4⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact hPick ⟨15, 1, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 6 7 0 0 0 0 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 5) (by decide)
      have hf0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
      by_cases hg4 : maxTipFanDegree D = 4
      · exact hPick ⟨7, 24, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 6 7 0 0 0 0 0 4 4 4⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact hPick ⟨14, 7, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 6 7 0 0 0 0 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 5) (by decide)
      have hf0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
      by_cases hg4 : maxTipFanDegree D = 4
      · exact hPick ⟨6, 22, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 6 7 0 0 0 0 0 4 4 4⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact hPick ⟨6, 8, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 6 7 0 0 0 0 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 2) (by decide)
      have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd
      by_cases hg4 : maxTipFanDegree D = 4
      · exact hPick ⟨7, 25, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 3 6 0 0 0 1 0 4 4 4⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact hPick ⟨15, 2, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 3 6 0 0 0 1 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 2) (by decide)
      have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd
      by_cases hg4 : maxTipFanDegree D = 4
      · exact hPick ⟨7, 26, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 3 6 0 0 0 1 0 4 4 4⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact hPick ⟨14, 8, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 3 6 0 0 0 1 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 2) (by decide)
      have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd
      by_cases hg4 : maxTipFanDegree D = 4
      · exact hPick ⟨6, 23, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 3 6 0 0 0 1 0 4 4 4⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact hPick ⟨6, 9, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 3 6 0 0 0 1 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 0) (by decide)
      have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hg4 : maxTipFanDegree D = 4
      · have hge2 : 2 ≤ singlePocketCount D := by
          by_contra hlt; have h1 : singlePocketCount D = 1 := by omega
          have := a1_maxTipFanDegree_le_three_of_c1_eq_one_cover D hTD hm30 ha1 hc2 h1; omega
        exact hB17D4Tip4 D hOb ha1 ⟨hB17, hd, he1Le, he2, hc2, hge2, by omega, hg4⟩
      · exact hPick ⟨13, 3, 0, mkK4RouteBoxG 30 17 9 4 0 0 1 1 5 0 0 0 2 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 0) (by decide)
      have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hg4 : maxTipFanDegree D = 4
      · have hge2 : 2 ≤ singlePocketCount D := by
          by_contra hlt; have h1 : singlePocketCount D = 1 := by omega
          have := a1_maxTipFanDegree_le_three_of_c1_eq_one_cover D hTD hm30 ha1 hc2 h1; omega
        exact hB17D4Tip4 D hOb ha1 ⟨hB17, hd, he1Le, he2, hc2, hge2, by omega, hg4⟩
      · exact hPick ⟨5, 2, 0, mkK4RouteBoxG 30 17 9 4 1 0 1 1 5 0 0 0 2 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 0) (by decide)
      have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hg4 : maxTipFanDegree D = 4
      · have hge2 : 2 ≤ singlePocketCount D := by
          by_contra hlt; have h1 : singlePocketCount D = 1 := by omega
          have := a1_maxTipFanDegree_le_three_of_c1_eq_one_cover D hTD hm30 ha1 hc2 h1; omega
        exact hB17D4Tip4 D hOb ha1 ⟨hB17, hd, he1Le, he2, hc2, hge2, by omega, hg4⟩
      · exact hPick ⟨6, 10, 0, mkK4RouteBoxG 30 17 9 4 2 0 1 1 5 0 0 0 2 0 4 0 3⟩
          (by simp [b151719A1RouteTable]) rfl
          (mem_mkK4RouteBoxG_a1 D hm30 hB17 (by omega) hd he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · omega

/-- Closure matching the exact residual dispatch `b18A1Res` signature:
closes `B = 18, d = 2, e1 = 0, e2 = 0, a = 1, c2 = 0` completely (incl. `gTip = 4` via `fd[220]`)
and `c1 = 1 ∨ gTip ≤ 3` on `B = 18, d = 3`, isolating solely
`d = 3 ∧ e1 = 0 ∧ e2 = 0 ∧ c2 = 0 ∧ 2 ≤ c1 ∧ maxTipFanDegree D = 4`
(no `s1gMax = 4` slice exists for `(18, 3, 0, 0, 1, 0)` in `FlowDuality/Part00..19`!). -/
theorem b18A1Res_of_k4A1
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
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
      False)
    (hB18D3Tip4 : ∀ D, TopoB18ZeroObligation D → attachedLeafCount D = 1 →
      deepCount D = 3 ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 ∧
      doublePocketCount D = 0 ∧ 2 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 5 ∧
      maxTipFanDegree D = 4 → False)
    (hT : ∀ D, TopoB18ZeroObligation D → ResidualTarget D) :
    ∀ D, TopoB18ZeroObligation D → attachedLeafCount D = 1 →
      TopoB18K4Residual (deepCount D) (singleEarCount D) (quadCapCount D)
        1 (doublePocketCount D) (singlePocketCount D) → False := by
  intro D hOb ha1 hRes
  have hTD := hT D hOb
  have hm30 : D.m = 30 := hOb.1
  have hB18 : D.B = 18 := hOb.2.1
  have hC1Ub := hOb.2.2.2.2.1
  have hNotFam := hOb.2.2.2.2.2.2.1
  have hsum := (residual_graph_conservation D hTD).1
  have hg := unconditional_maxFanDegree_le_gReqByB D hTD hm30
  have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
  have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB18, gReqByB] using this
  have hRes' : TopoB18K4ResidualExact (deepCount D) (singleEarCount D) (quadCapCount D)
      1 (doublePocketCount D) (singlePocketCount D) := hRes
  have hPick : ∀ e ∈ b18A1RouteTable, e.box.a = IntInterval.point 1 →
      extractDomainPoint D ∈ e.box → False := fun e he ha1B hMem =>
    close_of_a1_route hK4A1 D hTD (List.all_eq_true.mp b18A1RouteTable_ok e he) ha1B hMem
  rcases hRes' with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ | ⟨_, _, h0, _, _⟩ |
    ⟨hd2, he2, _, he1, hc2⟩ | ⟨hd3, he2, _, he1, hc2⟩
  · omega
  · omega
  · omega
  · rw [hd2, he1, he2, ha1, hc2] at hNotFam
    have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 2) (by decide)
    have hf0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
    by_cases hg4 : maxTipFanDegree D = 4
    · exact hPick ⟨7, 27, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 3 6 0 0 0 0 0 4 4 4⟩
        (by simp [b18A1RouteTable]) rfl
        (mem_mkK4RouteBoxG_a1 D hm30 hB18 (by omega) hd2 he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hPick ⟨7, 12, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 3 6 0 0 0 0 0 4 0 3⟩
        (by simp [b18A1RouteTable]) rfl
        (mem_mkK4RouteBoxG_a1 D hm30 hB18 (by omega) hd2 he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · rw [hd3, he1, he2, ha1, hc2] at hNotFam
    have hc1Lo := fam_false_c1_gt_a1 hNotFam (m := 0) (by decide)
    have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd3
    by_cases hg4 : maxTipFanDegree D = 4
    · have hge2 : 2 ≤ singlePocketCount D := by
        by_contra hlt; have h1 : singlePocketCount D = 1 := by omega
        have := a1_maxTipFanDegree_le_three_of_c1_eq_one_cover D hTD hm30 ha1 hc2 h1; omega
      exact hB18D3Tip4 D hOb ha1 ⟨hd3, he1, he2, hc2, hge2, by omega, hg4⟩
    · exact hPick ⟨9, 2, 0, mkK4RouteBoxG 30 18 9 3 0 0 1 1 5 0 0 0 1 0 4 0 3⟩
        (by simp [b18A1RouteTable]) rfl
        (mem_mkK4RouteBoxG_a1 D hm30 hB18 (by omega) hd3 he1 he2 ha1 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
