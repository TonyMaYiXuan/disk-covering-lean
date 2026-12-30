module

public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter

@[expose] public section

/-!
Final `a = 1` closure module for both `a = 1` residual dispatch fields of
`Complete` (`k4A1SliceClosed` and `a1ExcisedClose`):

1. **Section 1 — Unconditional `a = 1` reductions (`m = 30`, `K ≥ 9`, `K = 9 ⇒ gTip ≤ 3`,
   dominance reroutes for `fd[196, 198, 148]`, `sMin = 0 ↔ 1` reroute, `kind = 101 ↔ 103` reroute)**:
   - `a1_m_eq_30_of_box`: eliminates `hm30: ∀ D, ResidualTarget D → D.m = 30` completely.
   - `a1_shellCount_ge_nine_of_m30`: proves `9 ≤ shellCount D` unconditionally on every
     `m = 30, a = 1` cover (eliminating all `14/29` dead `K ≤ 8` standard `kind = 101` slices:
     `fd[28,29,39,40,47,48,67,68,76,88,105,106,107,111]`).
   - `a1_maxTipFanDegree_le_three_of_K_eq_nine`: proves `maxTipFanDegree D ≤ 3` unconditionally
     on every `m = 30, K = 9, a = 1, c2 = 0` cover (`fd[27,46,66,75,104]`).
   - `a1_fd196_198_dominance_ok` & `a1_cm4_dom_reroute`: proves `fd[196][0,2,4,6]` (`cap = 8`)
     are strictly dominated by `fd[197][0,1,2,3]` (`cap = 9`), and `fd[198][0,1,2]` (`cap = 7`)
     are strictly dominated by `fd[199][0,1,2]` (`cap = 8`), eliminating `hCap8IfE0`
     (`fd[196][6]`) and all `fd[196,198]` degree-cap mismatches unconditionally.
   - `fd148A1SlotMap_ok` & `fd148_all_a1_in_map_ok`: verifies all `10/10` `a = 1` slices in
     `fd[148]` (`Part09[5]`, `K = 28 - B`).
   - `a1_sMin0_g4_reroute_pairs_ok` & `a1_kind101_dge2_s0_partition_ok`: pairs all `7`
     `K ∈ {10, 11}` `sMin = 0, s1gMax = 3` slices (`fd[44,64,102,74,45,65,103]`) with
     `fd[214..220]` (`sMin = 1, gThr = 4, s1gMax = 4`).
   - `a1_kind_reroute_table_ok` & `a1_dge2_kind_matched_slice`: swaps cleanly between
     `kind = 101` (`fanDegree D x = 2`) and `kind = 103` (`fanDegree D x ∈ {1, 3}`) across
     all live `B ∈ {17, 18}, K ≥ 9` slices (`B = 18, e1 ≥ 1` excluded unconditionally).

2. **Section 2 — Unconditional `e1 = 0, e2 = 0` `K4A1ResidualSliceCutoffs` discharge**:
   - `a1_e0_sig_le_fanDegree_auto`: discharges all hypotheses of
     `FlowDuality.OneCapAdapter.a1_e0_core_and_tip_sig_le_fanDegree` directly from
     `K4CorridorFaceLengths`, `hNoLeafInNonLp`, `hSigLp`, and `hLeafCount`.

3. **Section 3 — `#3 k4A1SliceClosed` (`k4A1SliceClosed_final`)**:
   - Bundles the exact irreducible upstream gaps into `K4A1FinalGaps`:
     - `hParity` (Patch #7),
     - `hNoCm4B16` (`B = 16, a = 1 ⇒ fanDegree D x = 2`; no `kind = 103` slice for `BFull = 16`),
     - `hB17D1OpenChain` (`B = 17, d = 1, e2 = 0, a = 1, c2 = 0` with `(e1 = 1 ∧ deg = 8) ∨ e1 = 2`;
       in `ActivePartitionTable.d1NoncleanOpenChain17`, pending `OneDeep.NoncleanExclusion`),
     - `hE1OrCm4Cutoffs` (excised `.singleEar` / `.leaf4Cm4` `gLpMax = 0` block-count cutoffs).
   - Discharges `hm30`, `K ≤ 8`, `K = 9 ⇒ gTip ≤ 3`, `sMin = 1 ↔ 0`, `intCore` (`4/4`
     `fd[214,215,216,220]`), `hCap8IfE0` (`fd[196][6]` → `fd[197][3]`), `fd[148]` `e1 = 0` (`8/10`),
     `hLeafKind` (`B ∈ {17, 18}`), and all `e1 = 0, kind = 101` `core_g_le` / `core_gLp_le` /
     `singlePocket_g_le` cutoffs unconditionally.

4. **Section 4 — `#5 a1ExcisedClose` (`k4_excised_live_or_g4_closed` & `a1ExcisedClose_final`)**:
   - Eliminates `hm30` and all `15/25` dead `K ≤ 9` entries via `OB3`, recovers
     `EmbeddedLeafInDoublePocketCase D` directly from `hSng` (`s' = s + 1`), `hDp` (`c2' = 0`),
     `hBox`, and `hMem`, and routes via `embeddedLeaf_routes_live_or_g4_excised` across
     `embeddedLeafLive10Table` (`10`) + `embeddedLeafG4Table` (`7`, `sMin = 1, gThr = 4, s1gMax = 4`).
   - Calls `canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr` directly (bypassing un-excised
     `K4PocketAndFanGuards.sMin_le`), discharges `K4LeafExcisionStable` from `hDp` + `hWit4`,
     discharges `intCore` unconditionally (`4/4`), and discharges `core_g_le` / `core_gLp_le` /
     `singlePocket_g_le` unconditionally on all `9/17` `e1 = 0` entries.
   - Isolates **Patch #6** (`hMatchesC2Patch`) solely to populate the unpatched
     `FlowAndDPRealization.MatchesK4Family.c2_zero` struct field (zero math reads it!),
     plus `hParity` (Patch #7), `hLeafKind101`, and `hE1ExcisedG` (`8/17` `e1 > 0` entries).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites singlePocketSites
   singlePocketCount doublePocketEdges doublePocketCount DeepSites_subset_interior)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (attachedLeafActiveB0 attachedLeaf_classify)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainPoint DomainBox extractDomainPoint gReqByB
   maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4CorridorStep isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex checkK4Slice_full_guards)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketSites
   survivingSinglePocketCount survivingDoublePocketEdges survivingDoublePocketCount
   survivingDoublePocketSites K4CorridorFaceLengths)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2VerifiedCache K2CacheVerified SliceEnv K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineShardPayloads checkK4OnlineSliceEnv
   checkK4OnlineSliceEnv_checkK4Slice checkK4OnlineSliceEnv_complete
   materializeK4SliceCert onlineAutomatonSchema)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised k4Online_slice_excluded_of_excised
   checkK4OnlineShardPayloads_bundle_ok excisedComplexWithPad)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard checkRawSliceWitnessGuards_of_bundlePayload
   K4LeafKindMatchesCert K4LeafExcisionStable
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   corridorDecompWithPad witnessPadParamsOf
   onlineWitnessDualPriceData excisedComplexWithPad_zeroFootprintBalance_of_cm4
   k4Witness_balance_and_compat_of_keyLabelingDM sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hdPos_of_cover hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   checkRawSliceFanSpanGuard_of_bundlePayload
   canonicalizeCorridorDecomp_sameCert_counts_gThr)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (checkK4BundlePayloadAllGuards_of_shard initSliceEnv_no00_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator FlowShardVerified)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (unconditional_maxFanDegree_le_gReqByB dddFaceCount_le_fMaxPlanarNonOuterplanar)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover noP3_pureShell_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (doublePocketCount_le_one_of_m30 b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover)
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
   excisedDomainPointWithTip embeddedLeaf_routes_live_or_g4_excised)

open scoped Classical

/-! ## Section 1: Unconditional `a = 1` Reductions & Dominance / Reroute Tables -/

/-- Common static fields extracted from `checkA1SliceFullProfile`. -/
theorem a1FullProfile_common_pub {bun : K4RawBundle} {sl : K4RawSlice}
    (ha1 : sl.a = 1) (hPr : checkA1SliceFullProfile bun sl = true) :
    bun.nTarget = 30 ∧ (bun.kind = 101 ∨ bun.kind = 103) ∧
    sl.e2 = 0 ∧ sl.maxC2 = 0 ∧ sl.allowS1 = 1 ∧ sl.exactS = 0 ∧
    sl.no00 = 0 ∧ sl.mTauMode = 0 ∧ sl.ooCutSep = 0 ∧ sl.reg = 1 ∧
    sl.fLo = 0 ∧ 16 ≤ sl.B ∧ sl.B ≤ 18 ∧ sl.e1 ≤ 2 ∧ 4 ≤ sl.degCap ∧
    sl.gMax ≤ 4 ∧ sl.s1gMax ≤ 4 ∧ sl.gLpMax ≤ 4 := by
  unfold checkA1SliceFullProfile at hPr
  have hna : (sl.a != 1) = false := by rw [ha1]; rfl
  simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hPr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnt, hk⟩, hE2⟩, hMC2⟩, hAS1⟩, hExS⟩, _⟩,
    h00⟩, hMT⟩, hOO⟩, _⟩, hReg⟩, hfLo⟩, _⟩, _⟩, hB⟩, hE1⟩, hCap⟩, hG⟩ := hPr.1
  exact ⟨hnt, hk, hE2, hMC2, hAS1, hExS, h00, hMT, hOO, hReg, hfLo,
    hB.1, hB.2, hE1, hCap, hG.1.1, hG.1.2, hG.2⟩

/-- Recover `D.m = 30` unconditionally from any `a = 1` slice match (eliminates
`hm30: ∀ D, ResidualTarget D → D.m = 30` completely!). -/
theorem a1_m_eq_30_of_box
    (D : RadialStrictVoronoiCover 30 radius)
    {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {box : DomainBox}
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha1Sl : (bun.slices.getD si default).a = 1) :
    D.m = 30 := by
  obtain ⟨hn30, hk13, _⟩ := a1FullProfile_common_pub ha1Sl (a1FullProfile_of_loc hbi hdB hB hsi)
  have hm := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem |>.1
  unfold checkRawSliceMatchesBox at hBox
  rcases hk13 with hk | hk <;> rw [hk, hn30] at hBox <;>
    simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat,
      show (101 == 103) = false by decide, show (103 == 103) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBox
  · rw [hBox.1.1.1.1.1.1.1.1.1.1.1.1.1] at hm
    simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at hm; omega
  · rw [hBox.1.1.1.1.1.1.1.1.1.1.1.1.1] at hm
    simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at hm; omega

/-- Recover `(env.c.mTau, env.c.useIc)` directly from `initSliceEnv = some env`. -/
private theorem initSliceEnv_mTau_useIc {cache : K2VerifiedCache}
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
                          cases hpr
                          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx]
                        · simp only [↓reduceIte] at hpr; cases hpr
                      · simp only [↓reduceIte] at hpr; cases hpr
      · simp only [↓reduceIte] at hinit; cases hinit

/-- **Unconditional `9 ≤ shellCount D` for every `m = 30, a = 1` cover**
(eliminates all `14/29` dead `K ≤ 8` standard `kind = 101` slices:
`fd[28,29,39,40,47,48,67,68,76,88,105,106,107,111]`). -/
theorem a1_shellCount_ge_nine_of_m30
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (ha1 : 1 ≤ attachedLeafCount D) :
    9 ≤ shellCount D := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  obtain ⟨x, hx⟩ := Finset.card_pos.mp ha1
  have hxP : x ∈ pureShellSites D := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.attachedLeaf_mem_pureShell D hT hx
  have hPosP : 1 ≤ (pureShellSites D).card := Finset.card_pos.mpr ⟨x, hxP⟩
  have hsum := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_add_pureShell_card D CR
  have hOB := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.ob3_pureShell_card_sub_one_ge_of_attachedLeaf D hT hConn CR hx
  by_contra hlt; push Not at hlt
  by_cases h5 : CR.R = 5
  · have := hOB.2.1 h5; omega
  · by_cases h6 : CR.R = 6
    · have := hOB.2.2.1 h6; omega
    · by_cases h7 : CR.R = 7
      · have := hOB.2.2.2 h7; omega
      · have := hOB.1; omega

/-- **Unconditional `maxTipFanDegree D ≤ 3` for every `m = 30, K = 9, a = 1, c2 = 0` cover**
(covers `fd[27, 46, 66, 75, 104]`). -/
theorem a1_maxTipFanDegree_le_three_of_K_eq_nine
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hK9 : shellCount D = 9) (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0) :
    maxTipFanDegree D ≤ 3 := by
  have hle1 := (a1_shellCount_eq_nine_singlePocket_le_one D hT hm30 hK9 (by omega)).2
  rcases (show singlePocketCount D = 0 ∨ singlePocketCount D = 1 by omega) with h0 | h1
  · have hemp : singlePocketSites D = ∅ := Finset.card_eq_zero.mp h0
    simp [maxTipFanDegree, hemp]
  · exact a1_maxTipFanDegree_le_three_of_c1_eq_one_cover D hT hm30 ha1 hc2 h1

/-- Extract `D`'s basic counts from `checkRawSliceMatchesBox` + `hMem`. -/
theorem a1_match_counts_of_box
    (D : RadialStrictVoronoiCover 30 radius)
    {bun : K4RawBundle} {sl : K4RawSlice} {box : DomainBox}
    (hk13 : bun.kind = 101 ∨ bun.kind = 103)
    (ha1 : sl.a = 1) (hmc2 : sl.maxC2 = 0)
    (hBox : checkRawSliceMatchesBox bun sl box none = true)
    (hMem : extractDomainPoint D ∈ box) :
    (if bun.kind = 103 then sl.B + 1 = D.B else sl.B = D.B) ∧
    shellCount D = sl.K + 1 ∧
    deepCount D = sl.d ∧
    (if bun.kind = 103 then singleEarCount D = sl.e1 ∨ singleEarCount D = sl.e1 + 1
     else singleEarCount D = sl.e1) ∧
    quadCapCount D = sl.e2 ∧
    attachedLeafCount D = 1 ∧
    sl.sMin ≤ singlePocketCount D ∧
    doublePocketCount D = 0 ∧
    sl.fLo ≤ dddFaceCount D ∧ dddFaceCount D ≤ sl.fHi := by
  have hm := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
  unfold checkRawSliceMatchesBox at hBox
  rcases hk13 with hk | hk
  · rw [hk] at hBox
    simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Option.getD_none, add_zero, ha1, hmc2,
      show ((0 : Nat) == 1) = false by decide,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox
    rcases hBox with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hB⟩, hK⟩, hd⟩, he1⟩, he2⟩, ha⟩, hfL⟩, hfH⟩, hc2⟩, hs1⟩, _⟩, _⟩, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hk, show ¬(101 = 103) by decide, ↓reduceIte]
      have m := hm.2.1; rw [hB] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.1; rw [hK] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.1; rw [hd] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · simp only [hk, show ¬(101 = 103) by decide, ↓reduceIte]
      have m := hm.2.2.2.2.1; rw [he1] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.1; rw [he2] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.1; rw [ha] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m
      have hle : (doublePocketCount D : Int) ≤ 0 := le_trans m.2 hc2
      omega
    · have m := hm.2.2.2.2.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m; omega
  · rw [hk] at hBox
    simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (103 == 103) = true by decide,
      ↓reduceIte, Option.getD_none, ha1, hmc2,
      show ((0 : Nat) == 1) = false by decide,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox
    rcases hBox with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hB⟩, hK⟩, hd⟩, ⟨he1L, he1H⟩⟩, he2⟩, ha⟩, hfL⟩, hfH⟩, hc2⟩, hs1⟩, _⟩, _⟩, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hk, ↓reduceIte]
      have m := hm.2.1; rw [hB] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.1; rw [hK] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.1; rw [hd] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · simp only [hk, ↓reduceIte]
      have m := hm.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.1; rw [he2] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.1; rw [ha] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc2
      have hle : (doublePocketCount D : Int) ≤ 0 := le_trans m.2 hc2
      omega
    · have m := hm.2.2.2.2.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m; omega
    · have m := hm.2.2.2.2.2.2.2.2.2.2.2.1; simp only [IntInterval.mem_iff, extractDomainPoint] at m; omega

/-- Helper: compare all header fields inspected by `checkRawSliceMatchesBox`. -/
def sameBoxHeaders (b1 : K4RawBundle) (s1 : K4RawSlice)
    (b2 : K4RawBundle) (s2 : K4RawSlice) : Bool :=
  b1.kind == b2.kind && b1.nTarget == b2.nTarget &&
  s1.B == s2.B && s1.K == s2.K && s1.d == s2.d && s1.e1 == s2.e1 &&
  s1.e2 == s2.e2 && s1.a == s2.a && s1.fLo == s2.fLo && s1.fHi == s2.fHi &&
  s1.maxC2 == s2.maxC2 && s1.sMin == s2.sMin && s1.exactS == s2.exactS &&
  s1.allowS1 == s2.allowS1 && s1.gThrPrice == s2.gThrPrice

private theorem matchBox_of_sameBoxHeaders
    {b1 : K4RawBundle} {s1 : K4RawSlice} {b2 : K4RawBundle} {s2 : K4RawSlice}
    {box : DomainBox}
    (hs : sameBoxHeaders b1 s1 b2 s2 = true)
    (hBox : checkRawSliceMatchesBox b1 s1 box none = true) :
    checkRawSliceMatchesBox b2 s2 box none = true := by
  unfold sameBoxHeaders at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hnt⟩, hB⟩, hK⟩, hd⟩, he1⟩, he2⟩, ha⟩, hfL⟩, hfH⟩, hmc⟩, hs1⟩, hex⟩, ha1⟩, hg⟩
  unfold checkRawSliceMatchesBox at hBox ⊢
  rw [hk, hnt, hB, hK, hd, he1, he2, ha, hfL, hfH, hmc, hs1, hex, ha1, hg] at hBox
  exact hBox

private theorem decodeFdBundlePair_unpack {fd : Nat}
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

/-! ### 1A. `fd[196][0,2,4,6] → fd[197][0,1,2,3]` and `fd[198][0,1,2] → fd[199][0,1,2]` dominance -/

/-- Exact `7` dominated `(fd1, s1) ↦ (fd2, s2)` pairs (eliminates `hCap8IfE0` on `fd[196][6]`
and all `fd[196, 198]` degree-cap shortfalls unconditionally!). -/
def a1Cm4DomPairs : List (Nat × Nat × Nat × Nat) := [
  (196, 0, 197, 0), (196, 2, 197, 1), (196, 4, 197, 2), (196, 6, 197, 3),
  (198, 0, 199, 0), (198, 1, 199, 1), (198, 2, 199, 2)
]

def checkA1Cm4DomPairs : Bool :=
  a1Cm4DomPairs.all fun (fd1, s1, fd2, s2) =>
    match decodeFdBundlePair fd1, decodeFdBundlePair fd2 with
    | some (_, _, _, _, b1, p1), some (_, _, _, _, b2, p2) =>
      decide (s1 < b1.slices.size ∧ s1 < p1.size ∧ s2 < b2.slices.size ∧ s2 < p2.size) &&
      sameBoxHeaders b1 (b1.slices.getD s1 default) b2 (b2.slices.getD s2 default) &&
      (b2.slices.getD s2 default).maxC2 == 0 &&
      (b2.slices.getD s2 default).a == 1 &&
      (b2.slices.getD s2 default).degCap == (b1.slices.getD s1 default).degCap + 1 &&
      (b2.slices.getD s2 default).degDMax == (b2.slices.getD s2 default).degCap
    | _, _ => false

theorem a1_fd196_198_dominance_ok : checkA1Cm4DomPairs = true := by
  native_decide

/-- Maximal-cap `kind = 103, a = 1` locations (`196[5,3,1], 197[0..3], 199[0..3], 200[0..2]`). -/
def isA1Cm4MaxCapLoc (pi : Fin 20) (bi si : Nat) : Bool :=
  (k4BundleLoc 196 == some (pi, bi) && (si == 1 || si == 3 || si == 5)) ||
  (k4BundleLoc 197 == some (pi, bi) && decide (si ≤ 3)) ||
  (k4BundleLoc 199 == some (pi, bi) && decide (si ≤ 3)) ||
  (k4BundleLoc 200 == some (pi, bi) && decide (si ≤ 2))

theorem a1_cm4_dom_or_maxCap_ok :
    (List.finRange 20).all (fun pi =>
      allIdx (k4BunPayloads pi).size fun bi =>
        match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => false
        | some bun =>
          allIdx bun.slices.size fun si =>
            let sl := bun.slices.getD si default
            if sl.a == 1 && bun.kind == 103 then
              isA1Cm4MaxCapLoc pi bi si ||
              a1Cm4DomPairs.any fun (fd1, s1, _, _) =>
                k4BundleLoc fd1 == some (pi, bi) && si == s1
            else true) = true := by
  native_decide

/-! ### 1B. `fd[148]` exact-degree map (`10/10` `d = 1, kind = 101` slices, `K = 28 - B`) -/

/-- Exact `(B, e1, deg, si)` map for all `10` `a = 1` slices in `fd[148]` (`Part09[5]`). -/
def fd148A1SlotMap : List (Nat × Nat × Nat × Nat) := [
  (17, 0, 6, 5), (17, 0, 7, 1), (17, 0, 8, 2), (17, 0, 9, 3),
  (17, 1, 6, 10), (17, 1, 7, 11),
  (18, 0, 5, 14), (18, 0, 6, 15), (18, 0, 7, 16), (18, 0, 8, 17)
]

def checkFd148A1SlotMap : Bool :=
  match decodeFdBundlePair 148 with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    bun.kind == 101 && bun.nTarget == 30 &&
    fd148A1SlotMap.all fun (B, e1, deg, si) =>
      decide (si < bun.slices.size ∧ si < pots.size) &&
      let sl := bun.slices.getD si default
      sl.a == 1 && sl.e2 == 0 && sl.maxC2 == 0 && sl.d == 1 &&
      sl.B == B && sl.K == 28 - B && sl.e1 == e1 &&
      sl.degDMin == deg && sl.degDMax == deg && sl.fLo == 0 && sl.fHi == 0 &&
      sl.sMin == 0 && sl.exactS == 0 && sl.allowS1 == 1 && sl.gThrPrice == 0 && sl.lamEar == 0

theorem fd148A1SlotMap_ok : checkFd148A1SlotMap = true := by
  native_decide

def checkFd148AllA1InMap : Bool :=
  match decodeFdBundlePair 148 with
  | none => false
  | some (_, _, _, _, bun, _) =>
    allIdx bun.slices.size fun si =>
      let sl := bun.slices.getD si default
      if sl.a == 1 then
        fd148A1SlotMap.any fun (B, e1, deg, s) =>
          s == si && sl.B == B && sl.e1 == e1 && sl.degDMin == deg && sl.degDMax == deg
      else true

theorem fd148_all_a1_in_map_ok : checkFd148AllA1InMap = true := by
  native_decide

theorem a1_d1_kind101_is_fd148_ok :
    (List.finRange 20).all (fun pi =>
      allIdx (k4BunPayloads pi).size fun bi =>
        match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => false
        | some bun =>
          allIdx bun.slices.size fun si =>
            let sl := bun.slices.getD si default
            if sl.a == 1 && bun.kind == 101 && sl.d == 1 then
              k4BundleLoc 148 == some (pi, bi)
            else true) = true := by
  native_decide

/-! ### 1C. `sMin = 0, gTip = 4` reroute into `fd[214..220]` (`7/7` `K ∈ {10, 11}` pairs) -/

def checkSMinZeroToG4Pairs : Bool :=
  sMinOneA1Pairs.all fun (fdHi, fdLo) =>
    match decodeFdBundlePair fdHi, decodeFdBundlePair fdLo with
    | some (_, _, _, _, bH, pH), some (_, _, _, _, bL, pL) =>
      decide (bH.slices.size = 1 ∧ pH.size = 1 ∧ bL.slices.size = 1 ∧ pL.size = 1) &&
      let sH := bH.slices.getD 0 default
      let sL := bL.slices.getD 0 default
      bH.kind == 101 && bL.kind == 101 && bH.nTarget == 30 && bL.nTarget == 30 &&
      sH.a == 1 && sL.a == 1 && sH.e2 == 0 && sL.e2 == 0 &&
      sH.maxC2 == 0 && sL.maxC2 == 0 &&
      sH.B == sL.B && sH.K == sL.K && sH.d == sL.d && sH.e1 == sL.e1 &&
      sH.fLo == sL.fLo && sH.fHi == sL.fHi &&
      sH.sMin == 1 && sH.gThrPrice == 4 && sH.gMax == 4 && sH.s1gMax == 4 && sH.gLpMax == 4 &&
      sL.sMin == 0 && sL.gThrPrice == 0 && sL.gMax == 4 && sL.s1gMax == 3
    | _, _ => false

theorem a1_sMin0_g4_reroute_pairs_ok : checkSMinZeroToG4Pairs = true := by
  native_decide

def isLive101Dge2S0 (pi : Fin 20) (bi si : Nat) : Bool :=
  ([24, 25, 26, 27, 46, 66, 104, 75] : List Nat).any (fun fd =>
    k4BundleLoc fd == some (pi, bi) && si == 0) ||
  sMinOneA1Pairs.any (fun (_, fdLo) => k4BundleLoc fdLo == some (pi, bi) && si == 0)

theorem a1_kind101_dge2_s0_partition_ok :
    (List.finRange 20).all (fun pi =>
      allIdx (k4BunPayloads pi).size fun bi =>
        match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => false
        | some bun =>
          allIdx bun.slices.size fun si =>
            let sl := bun.slices.getD si default
            if sl.a == 1 && bun.kind == 101 && sl.sMin == 0 && decide (2 ≤ sl.d) then
              decide (sl.K + 1 ≤ 8) || isLive101Dge2S0 pi bi si
            else true) = true := by
  native_decide

/-! ### 1D. `kind = 101 ↔ kind = 103` exact reroute table (`B ∈ {17, 18}, K ≥ 9`) -/

/-- Exact `(B_full, d, e1_orig, f101, s101, f5, s5, fe, se)` table (`sl.K = 29 - Bf - d`). -/
def a1KindRerouteTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (17, 2, 0,  44, 0, 197, 2, 999, 0),
  (17, 3, 0,  45, 0, 197, 1, 999, 0),
  (17, 4, 0,  46, 0, 197, 0, 999, 0),
  (17, 2, 1,  64, 0, 199, 2, 197, 2),
  (17, 3, 1,  65, 0, 199, 1, 197, 1),
  (17, 4, 1,  66, 0, 199, 0, 197, 0),
  (17, 2, 2, 102, 0, 200, 2, 199, 2),
  (17, 3, 2, 103, 0, 200, 1, 199, 1),
  (17, 4, 2, 104, 0, 200, 0, 199, 0),
  (18, 2, 0,  74, 0, 196, 3, 999, 0),
  (18, 3, 0,  75, 0, 196, 1, 999, 0)
]

def checkA1KindSlot (fd si knd B K d e1 : Nat) : Bool :=
  match decodeFdBundlePair fd with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    decide (si < bun.slices.size ∧ si < pots.size) &&
    let sl := bun.slices.getD si default
    bun.kind == knd && bun.nTarget == 30 &&
    sl.B == B && sl.K == K && sl.d == d && sl.e1 == e1 &&
    sl.e2 == 0 && sl.a == 1 && sl.maxC2 == 0 && sl.sMin == 0 && sl.fLo == 0 &&
    sl.exactS == 0 && sl.allowS1 == 1 && sl.gThrPrice == 0

def a1FHiOf (fd si : Nat) : Nat :=
  match decodeFdBundlePair fd with
  | some (_, _, _, _, bun, _) => (bun.slices.getD si default).fHi
  | none => 0

def a1DegMinOf (fd si : Nat) : Nat :=
  match decodeFdBundlePair fd with
  | some (_, _, _, _, bun, _) => (bun.slices.getD si default).degDMin
  | none => 0

theorem a1_kind_reroute_table_ok :
    a1KindRerouteTable.all (fun (Bf, d, e1, f101, s101, f5, s5, fe, se) =>
      let K := 29 - Bf - d
      checkA1KindSlot f101 s101 101 Bf K d e1 &&
      checkA1KindSlot f5 s5 103 (Bf - 1) K d e1 &&
      (if e1 == 0 then fe == 999 else checkA1KindSlot fe se 103 (Bf - 1) K d (e1 - 1))) = true := by
  native_decide

def a1D1SlotList : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (148, 5,  101, 17, 11, 1, 0, 6),
  (148, 1,  101, 17, 11, 1, 0, 7),
  (148, 2,  101, 17, 11, 1, 0, 8),
  (148, 3,  101, 17, 11, 1, 0, 9),
  (148, 10, 101, 17, 11, 1, 1, 6),
  (148, 11, 101, 17, 11, 1, 1, 7),
  (148, 14, 101, 18, 10, 1, 0, 5),
  (148, 15, 101, 18, 10, 1, 0, 6),
  (148, 16, 101, 18, 10, 1, 0, 7),
  (148, 17, 101, 18, 10, 1, 0, 8),
  (197, 3,  103, 16, 11, 1, 0, 6),
  (199, 3,  103, 16, 11, 1, 1, 6),
  (196, 5,  103, 17, 10, 1, 0, 5)
]

theorem a1_d1_slots_ok :
    a1D1SlotList.all (fun (fd, si, knd, B, K, d, e1, dMin) =>
      checkA1KindSlot fd si knd B K d e1 && (a1FHiOf fd si == 0) &&
      (a1DegMinOf fd si == dMin)) = true := by
  native_decide

private theorem a1_d1_slot_of_mem {fd si knd B K d e1 dMin : Nat}
    (hm : (fd, si, knd, B, K, d, e1, dMin) ∈ a1D1SlotList) :
    checkA1KindSlot fd si knd B K d e1 = true ∧ a1FHiOf fd si = 0 ∧ a1DegMinOf fd si = dMin := by
  have h := List.all_eq_true.mp a1_d1_slots_ok _ hm
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem a1_kind_reroute_fhi_ok :
    a1KindRerouteTable.all (fun (_, d, e1, f101, s101, f5, s5, fe, se) =>
      decide ((if d = 2 then 0 else if d = 3 then 1 else 2) ≤ a1FHiOf f101 s101) &&
      (a1FHiOf f101 s101 == a1FHiOf f5 s5) &&
      (if e1 == 0 then true else a1FHiOf f101 s101 == a1FHiOf fe se)) = true := by
  native_decide

/-- Build the exact `DomainBox` matching any `(bun, sl)` with `fLo = 0, sMin = 0, maxC2 = 0, a = 1, e2 = 0`. -/
def a1DefaultMatchBox (Bfull Kfull d e1 fHi : Nat) : DomainBox :=
  mkK4RouteBoxG 30 Bfull Kfull d e1 0 1 0 Kfull 0 0 0 fHi 0 4 0 4

def a1MatchBoxFor (knd Bfull Kfull d esl fHi : Nat) : DomainBox :=
  if knd = 103 then { a1DefaultMatchBox Bfull Kfull d esl fHi with e1 := ⟨(esl : Int), ((esl + 1 : Nat) : Int)⟩ }
  else a1DefaultMatchBox Bfull Kfull d esl fHi

theorem mem_a1MatchBoxFor {D : RadialStrictVoronoiCover 30 radius}
    {knd Bfull Kfull d esl fHi : Nat}
    (hMem : extractDomainPoint D ∈ a1DefaultMatchBox Bfull Kfull d (singleEarCount D) fHi)
    (hEsl : if knd = 103 then esl ≤ singleEarCount D ∧ singleEarCount D ≤ esl + 1 else singleEarCount D = esl) :
    extractDomainPoint D ∈ a1MatchBoxFor knd Bfull Kfull d esl fHi := by
  unfold a1MatchBoxFor
  by_cases hk3 : knd = 103
  · simp only [hk3, ↓reduceIte] at hEsl ⊢
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem ⊢
    refine ⟨hMem.1, hMem.2.1, hMem.2.2.1, hMem.2.2.2.1, ?_, hMem.2.2.2.2.2⟩
    simp only [IntInterval.mem_iff, extractDomainPoint]; omega
  · simp only [hk3, ↓reduceIte] at hEsl ⊢
    rwa [← hEsl]

theorem mem_a1DefaultMatchBox (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    {Bfull d e1 fHi : Nat}
    (hB : D.B = Bfull) (hd : deepCount D = d) (he1 : singleEarCount D = e1)
    (he2 : quadCapCount D = 0) (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (hfHi : dddFaceCount D ≤ fHi) :
    extractDomainPoint D ∈ a1DefaultMatchBox Bfull (30 - Bfull - d) d e1 fHi := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hgReq4 : gReqByB D.B ≤ 4 := by unfold gReqByB; split_ifs <;> omega
  have hc1Le : singlePocketCount D ≤ shellCount D :=
    Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm30]
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB]
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd]
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he1]
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2]
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha1]
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint, hc2]
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]
    exact hg.2.1.trans hgReq4
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]
    exact hg.2.2.trans hgReq4
  · simp [a1DefaultMatchBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · cases (extractDomainPoint D).regime <;> rfl

/-- Helper: verify `checkRawSliceMatchesBox` for any verified `checkA1KindSlot` entry. -/
private theorem a1_slot_match_box
    {fd si knd Bsl Bf K d esl e1 fHi : Nat}
    (hSlot : checkA1KindSlot fd si knd Bsl (29 - Bf - d) d esl = true)
    (hKeq : 29 - Bf - d + 1 = K)
    (hBsl : if knd = 103 then Bsl + 1 = Bf else Bsl = Bf)
    (hEsl : if knd = 103 then esl ≤ e1 ∧ e1 ≤ esl + 1 else e1 = esl)
    (hfHiEq : a1FHiOf fd si = fHi) :
    ∃ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc fd = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
      si < bun.slices.size ∧ bun.kind = knd ∧
      (bun.slices.getD si default).a = 1 ∧
      (bun.slices.getD si default).sMin = 0 ∧
      (bun.slices.getD si default).e1 = esl ∧
      checkRawSliceMatchesBox bun (bun.slices.getD si default)
        (a1MatchBoxFor knd Bf K d esl fHi) none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD si default)
        (a1MatchBoxFor knd Bf K d esl fHi) = true := by
  unfold checkA1KindSlot at hSlot
  unfold a1FHiOf at hfHiEq
  cases hD : decodeFdBundlePair fd with
  | none => rw [hD] at hSlot; cases hSlot
  | some v =>
    rcases v with ⟨pi, bi, rB, rP, bn, pt⟩
    rw [hD] at hSlot hfHiEq
    dsimp only at hfHiEq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSlot
    obtain ⟨hbi, hpi, hLoc, hdB, hdP, hBn, hPt⟩ := decodeFdBundlePair_unpack hD
    obtain ⟨⟨hSiLt, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKnd, hNt⟩, hBs⟩, hKs⟩, hds⟩, hEs⟩, hE2⟩, hAs⟩, hMc⟩, hS0⟩, hfL⟩, hEx⟩, hAl⟩, hGT⟩⟩ := hSlot
    have hBox : checkRawSliceMatchesBox bn (bn.slices.getD si default)
        (a1MatchBoxFor knd Bf K d esl fHi) none = true := by
      unfold checkRawSliceMatchesBox a1MatchBoxFor a1DefaultMatchBox mkK4RouteBoxG
      rw [hKnd, hNt, hBs, hKs, hds, hEs, hE2, hAs, hMc, hS0, hfL, hfHiEq, hEx, hAl, hGT]
      by_cases hk3 : knd = 103
      · subst hk3
        simp only [↓reduceIte] at hBsl hEsl ⊢
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (103 == 103) = true by decide,
          show ((0 : Nat) == 1) = false by decide, show ((1 : Nat) == 1) = true by decide,
          ↓reduceIte, Bool.false_eq_true, Bool.not_true, Option.getD_none, hBsl, hKeq,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_refl, true_and, and_true,
          Nat.cast_one, Nat.cast_zero]
        repeat' first | constructor | rfl
      · simp only [hk3, ↓reduceIte] at hBsl ⊢
        have hk101 : knd = 101 := by
          have hPr := a1FullProfile_common_pub hAs (a1FullProfile_of_loc hbi hdB hBn hSiLt)
          rw [hKnd] at hPr; rcases hPr.2.1 with h | h; exact h; exact absurd h hk3
        subst hk101
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
          show ((0 : Nat) == 1) = false by decide, show ((1 : Nat) == 1) = true by decide,
          Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.getD_none, add_zero, hBsl, hKeq,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_refl, true_and, and_true,
          Nat.cast_zero]
        repeat' constructor
    have hC2 : checkRawSliceC2PriceBoxGuard (bn.slices.getD si default)
        (a1MatchBoxFor knd Bf K d esl fHi) = true := by
      unfold checkRawSliceC2PriceBoxGuard; rw [hMc]; rfl
    exact ⟨pi, bi, rB, rP, bn, pt, hbi, hpi, hLoc, hdB, hdP, hBn, hPt, hSiLt,
      hKnd, hAs, hS0, hEs, hBox, hC2⟩

/-- Exact `kind = 101 ↔ kind = 103` bundle lookup for any `m = 30, a = 1, e2 = 0, c2 = 0,
B ∈ {17, 18}, K ≥ 9, d ≥ 2` cover (returns a slice matching `D`'s exact `attachedLeaf_classify`
leaf kind!). -/
theorem a1_dge2_kind_matched_slice
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB1718 : D.B = 17 ∨ D.B = 18) (hK9 : 9 ≤ shellCount D) (hd2 : 2 ≤ deepCount D)
    (he1Le : (D.B = 17 → singleEarCount D ≤ 2) ∧ (D.B = 18 → singleEarCount D = 0))
    (he2 : quadCapCount D = 0) (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0) :
    ∃ (fd si : Nat) (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int)
      (bun : K4RawBundle) (pots : Array K4PotSlice) (box : DomainBox),
      ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc fd = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
      si < bun.slices.size ∧
      (bun.slices.getD si default).a = 1 ∧
      (bun.slices.getD si default).sMin = 0 ∧
      checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
      extractDomainPoint D ∈ box ∧
      (∀ x ∈ attachedLeafSites D,
        (bun.kind = 101 → fanDegree D x = 2) ∧
        (bun.kind = 103 → fanDegree D x ≠ 2 ∧
          (fanDegree D x = 3 → singleEarCount D = (bun.slices.getD si default).e1) ∧
          (fanDegree D x = 1 → singleEarCount D = (bun.slices.getD si default).e1 + 1))) := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  obtain ⟨x0, hx0Eq⟩ := Finset.card_eq_one.mp (show (attachedLeafSites D).card = 1 from ha1)
  have hx0 : x0 ∈ attachedLeafSites D := by rw [hx0Eq]; simp
  have hUniq : ∀ x ∈ attachedLeafSites D, x = x0 := fun x hx => by rw [hx0Eq] at hx; exact Finset.mem_singleton.mp hx
  have hfLe : ∀ d : Nat, deepCount D = d →
      dddFaceCount D ≤ (if d = 2 then 0 else if d = 3 then 1 else 2) := by
    intro d hd; split_ifs with h2 h3
    · rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]
    · exact dddFaceCount_le_one_of_deepCount_eq_three D (by omega)
    · have := dddFaceCount_le_fMaxPlanarNonOuterplanar D
      have hd4 : d = 4 := by rcases hB1718 with h | h <;> omega
      rw [hd4] at hd; simpa [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar, hd] using this
  have hRowOk : ∀ {Bf d e1 f101 s101 f5 s5 fe se : Nat},
      (Bf, d, e1, f101, s101, f5, s5, fe, se) ∈ a1KindRerouteTable →
      D.B = Bf → deepCount D = d → singleEarCount D = e1 →
      ∃ (fd si : Nat) (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int)
        (bun : K4RawBundle) (pots : Array K4PotSlice) (box : DomainBox),
        ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        (bun.slices.getD si default).a = 1 ∧
        (bun.slices.getD si default).sMin = 0 ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box ∧
        (∀ x ∈ attachedLeafSites D,
          (bun.kind = 101 → fanDegree D x = 2) ∧
          (bun.kind = 103 → fanDegree D x ≠ 2 ∧
            (fanDegree D x = 3 → singleEarCount D = (bun.slices.getD si default).e1) ∧
            (fanDegree D x = 1 → singleEarCount D = (bun.slices.getD si default).e1 + 1))) := by
    intro Bf d e1 f101 s101 f5 s5 fe se hMemT hB hd he1
    have hCk := List.all_eq_true.mp a1_kind_reroute_table_ok _ hMemT
    simp only [Bool.and_eq_true] at hCk
    have hF := List.all_eq_true.mp a1_kind_reroute_fhi_ok _ hMemT
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hF
    have hfOk : (if d = 2 then 0 else if d = 3 then 1 else 2) ≤ a1FHiOf f101 s101 := hF.1.1
    have hf5Eq : a1FHiOf f101 s101 = a1FHiOf f5 s5 := hF.1.2
    have hfeEq : e1 ≠ 0 → a1FHiOf f101 s101 = a1FHiOf fe se := fun hne => by
      have h := hF.2; simp only [hne, ↓reduceIte] at h
      exact beq_iff_eq.mp h
    have hKeq : 29 - Bf - d + 1 = 30 - Bf - d := by rcases hB1718 with h | h <;> omega
    have hMemB := mem_a1DefaultMatchBox D hT hm30 hB hd he1 he2 ha1 hc2 ((hfLe d hd).trans hfOk)
    have hfd_cases : fanDegree D x0 = 2 ∨ fanDegree D x0 = 3 ∨ fanDegree D x0 = 1 := by
      cases attachedLeaf_classify D hT x0 hx0 with
      | leaf4 _ _ h2 => exact Or.inl h2
      | cm4Deg5 _ _ h3 _ => exact Or.inr (Or.inl h3)
      | cm4LeftEar _ _ _ h1 _ _ => exact Or.inr (Or.inr h1)
      | cm4RightEar _ _ _ h1 _ _ => exact Or.inr (Or.inr h1)
    rcases hfd_cases with h2 | h3 | h1
    · obtain ⟨pi, bi, rB, rP, bn, pt, hbi, hpi, hLoc, hdB, hdP, hBn, hPt, hSiLt, hKnd, hAs, hS0, _, hBox, hC2⟩ :=
        a1_slot_match_box (Bf := Bf) (K := 30 - Bf - d) (d := d) (esl := e1) (e1 := e1)
          hCk.1.1 hKeq (by simp) (by simp) rfl
      exact ⟨f101, s101, pi, bi, rB, rP, bn, pt, _, hbi, hpi, hLoc, hdB, hdP, hBn, hPt,
        hSiLt, hAs, hS0, hBox, hC2, mem_a1MatchBoxFor (he1 ▸ hMemB) (by simp [he1]),
        fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by rw [hKnd] at h; cases h)⟩⟩
    · obtain ⟨pi, bi, rB, rP, bn, pt, hbi, hpi, hLoc, hdB, hdP, hBn, hPt, hSiLt, hKnd, hAs, hS0, hEs, hBox, hC2⟩ :=
        a1_slot_match_box (Bf := Bf) (K := 30 - Bf - d) (d := d) (esl := e1) (e1 := e1)
          hCk.1.2 hKeq (by simp only [↓reduceIte]; rcases hB1718 with h | h <;> omega) (by simp) hf5Eq.symm
      refine ⟨f5, s5, pi, bi, rB, rP, bn, pt, _, hbi, hpi, hLoc, hdB, hdP, hBn, hPt,
        hSiLt, hAs, hS0, hBox, hC2, mem_a1MatchBoxFor (he1 ▸ hMemB) (by simp [he1]),
        fun x hx => ⟨fun h => (by rw [hKnd] at h; cases h), fun _ =>
          ⟨(by rw [hUniq x hx, h3]; decide), fun _ => he1.trans hEs.symm,
           fun h => (by rw [hUniq x hx, h3] at h; cases h)⟩⟩⟩
    · have he1Pos : 1 ≤ e1 := he1 ▸ attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx0 h1
      have hSlotE : checkA1KindSlot fe se 103 (Bf - 1) (29 - Bf - d) d (e1 - 1) = true := by
        have h := hCk.2; simp only [beq_false_of_ne (by omega : e1 ≠ 0), Bool.false_eq_true, ↓reduceIte] at h
        exact h
      obtain ⟨pi, bi, rB, rP, bn, pt, hbi, hpi, hLoc, hdB, hdP, hBn, hPt, hSiLt, hKnd, hAs, hS0, hEs, hBox, hC2⟩ :=
        a1_slot_match_box (Bf := Bf) (K := 30 - Bf - d) (d := d) (esl := e1 - 1) (e1 := e1)
          hSlotE hKeq (by simp only [↓reduceIte]; rcases hB1718 with h | h <;> omega) (by simp only [↓reduceIte]; omega) (hfeEq (by omega)).symm
      refine ⟨fe, se, pi, bi, rB, rP, bn, pt, _, hbi, hpi, hLoc, hdB, hdP, hBn, hPt,
        hSiLt, hAs, hS0, hBox, hC2, mem_a1MatchBoxFor (he1 ▸ hMemB) (by simp [he1]; omega),
        fun x hx => ⟨fun h => (by rw [hKnd] at h; cases h), fun _ =>
          ⟨(by rw [hUniq x hx, h1]; decide), fun h => (by rw [hUniq x hx, h1] at h; cases h),
           fun _ => (by rw [he1, hEs]; omega)⟩⟩⟩
  rcases hB1718 with hB17 | hB18
  · have hE1 := he1Le.1 hB17
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
    · exact hRowOk (f101 := 44)  (s101 := 0) (f5 := 197) (s5 := 2) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 64)  (s101 := 0) (f5 := 199) (s5 := 2) (fe := 197) (se := 2) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 102) (s101 := 0) (f5 := 200) (s5 := 2) (fe := 199) (se := 2) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 45)  (s101 := 0) (f5 := 197) (s5 := 1) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 65)  (s101 := 0) (f5 := 199) (s5 := 1) (fe := 197) (se := 1) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 103) (s101 := 0) (f5 := 200) (s5 := 1) (fe := 199) (se := 1) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 46)  (s101 := 0) (f5 := 197) (s5 := 0) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 66)  (s101 := 0) (f5 := 199) (s5 := 0) (fe := 197) (se := 0) (by simp [a1KindRerouteTable]) hB17 hd he1
    · exact hRowOk (f101 := 104) (s101 := 0) (f5 := 200) (s5 := 0) (fe := 199) (se := 0) (by simp [a1KindRerouteTable]) hB17 hd he1
  · have he1 := he1Le.2 hB18
    rcases (show deepCount D = 2 ∨ deepCount D = 3 by omega) with hd | hd
    · exact hRowOk (f101 := 74) (s101 := 0) (f5 := 196) (s5 := 3) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB18 hd he1
    · exact hRowOk (f101 := 75) (s101 := 0) (f5 := 196) (s5 := 1) (fe := 999) (se := 0) (by simp [a1KindRerouteTable]) hB18 hd he1

/-! ## Section 2: Unconditional `a = 1, e1 = 0, e2 = 0` Signature-to-`fanDegree` Bridge -/

/-- Unconditional `a = 1, e1 = 0, e2 = 0` signature-to-`fanDegree` bridge: discharges
ALL hypotheses of `FlowDuality.OneCapAdapter.a1_e0_core_and_tip_sig_le_fanDegree` directly from
`K4CorridorFaceLengths`, `hNoLeafInNonLp`, `hSigLp`, and `hLeafCount`. -/
theorem a1_e0_sig_le_fanDegree_auto
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hLeafCount : (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = 1)
    (hGeom : K4CorridorGeomDataA1 D cert E CD)
    (hFaceLens : K4CorridorFaceLengths D cert E CD)
    (hNoLeafInNonLp :
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True))
    (hSigLp :
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
        (CD.core_sig j).g = 0 ∧
        isLeafBlock (E.blocks ((CD.coreFanBnds j).getD (CD.core_sig j).gL (CD.coreStartPos j))) = true) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = true → tipSig.g = 0 ∧
              isLeafBlock (E.blocks (fanB.getD tipSig.gL (CD.stepStartPos j))) = true
        | _ => True))
    (he1 : cert.e1 = 0) (he2 : cert.e2 = 0) :
    (∀ j : Fin CD.R,
      ((CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ fanDegree D (CD.core j)) ∧
      ((CD.core_sig j).isLp = true → (CD.core_sig j).gL + (CD.core_sig j).gR ≤ fanDegree D (CD.core j))) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          (tipSig.isLp = false → tipSig.g ≤ fanDegree D tip) ∧
          (tipSig.isLp = true → tipSig.gL + tipSig.gR ≤ fanDegree D tip)
      | _ => True) := by
  have hLeafUniq : ∀ b1 b2 : Fin cert.B0,
      isLeafBlock (E.blocks b1) = true → isLeafBlock (E.blocks b2) = true → b1 = b2 := by
    intro b1 b2 h1 h2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hLeafCount
    have m1 : b1 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have m2 : b2 ∈ ({x} : Finset (Fin cert.B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    exact (Finset.mem_singleton.mp m1).trans (Finset.mem_singleton.mp m2).symm
  have hFlatNd : ((List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds).Nodup := by
    rw [CD.bnds_cyclic]
    have hrotInj : Function.Injective (fun t : Fin cert.B0 => (finRotate cert.B0)^[t.val] CD.bnds_start) := by
      intro a b hab
      have hval : ∀ (n : Nat) (x : Fin cert.B0), ((finRotate cert.B0)^[n] x).val = (x.val + n) % cert.B0 := by
        intro n; induction n with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
        | succ m ih =>
          intro x; rw [Function.iterate_succ_apply',
            DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih,
            Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hv := congrArg Fin.val hab; rw [hval, hval] at hv
      have hs := CD.bnds_start.isLt; have ha := a.isLt; have hb := b.isLt
      have hmod : ∀ k < cert.B0, (CD.bnds_start.val + k) % cert.B0 =
          if CD.bnds_start.val + k < cert.B0 then CD.bnds_start.val + k else CD.bnds_start.val + k - cert.B0 := by
        intro k hk; split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · calc (CD.bnds_start.val + k) % cert.B0
              = ((CD.bnds_start.val + k - cert.B0) + cert.B0) % cert.B0 := by congr 1; omega
            _ = (CD.bnds_start.val + k - cert.B0) % cert.B0 := Nat.add_mod_right _ _
            _ = CD.bnds_start.val + k - cert.B0 := Nat.mod_eq_of_lt (by omega)
      rw [hmod a.val ha, hmod b.val hb] at hv; apply Fin.ext; split_ifs at hv <;> omega
    exact (List.nodup_finRange cert.B0).map hrotInj
  have hSubNd (j : Fin CD.R) : (CD.coreFanBnds j).Nodup ∧ ((CD.step j).fanBnds).Nodup := by
    have hpair := (List.nodup_flatMap.mp hFlatNd).1 j (List.mem_finRange j)
    rw [List.nodup_append] at hpair; exact ⟨hpair.1, hpair.2.1⟩
  have hLeafOther : ∀ (bs : List (Fin cert.B0)) (gL : Nat) (dflt : Fin cert.B0),
      bs.Nodup → gL < bs.length → isLeafBlock (E.blocks (bs.getD gL dflt)) = true →
      ∀ (k : Nat) (hk : k < bs.length), k ≠ gL → isLeafBlock (E.blocks (bs[k]'hk)) = false := by
    intro bs gL dflt hnd hgl hL k hk hne
    rw [List.getD_eq_getElem bs dflt hgl] at hL
    by_contra hnt
    have ht : isLeafBlock (E.blocks (bs[k]'hk)) = true := Bool.eq_true_of_not_eq_false hnt
    exact hne ((List.Nodup.getElem_inj_iff hnd).mp (hLeafUniq _ _ ht hL))
  refine a1_e0_core_and_tip_sig_le_fanDegree CD hGeom he1 he2 ?_ ?_ hNoLeafInNonLp.1 ?_
  · intro j
    rw [hFaceLens.core_faces_len j]
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount
    cases (CD.core_sig j).isLp <;> simp; omega
  · intro j hLp
    have hLenB := CD.coreFanBnds_len j; unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks at hLenB
    have hgl : (CD.core_sig j).gL < (CD.coreFanBnds j).length := by simp only [hLp, ↓reduceIte] at hLenB; omega
    have hL := (hSigLp.1 j hLp).2
    exact ⟨hgl, hL, hLeafOther _ _ _ (hSubNd j).1 hgl hL⟩
  · intro j
    have hFL := hFaceLens.step_faces_len j
    have hNL := hNoLeafInNonLp.2 j
    have hLpS := hSigLp.2 j
    have hSL := CD.step_len_ok j
    have hNd := (hSubNd j).2
    cases hst : CD.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      rw [hst] at hFL hNL hLpS hSL hNd
      dsimp only [K4CorridorStep.fanBnds] at hNd
      have htipMemList : tip ∈ (List.finRange CD.R).flatMap (fun k => CD.core k :: (CD.step k).shellSites) :=
        List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_cons_of_mem _ (by simp [hst, K4CorridorStep.shellSites])⟩
      have htipSurv : tip ∈ E.survivingShell :=
        Finset.mem_toList.mp (CD.shell_perm.mem_iff.mp htipMemList)
      have htipSh : tip ∈ ShellSites D := (Finset.mem_sdiff.mp htipSurv).1
      have hLenB := hSL.1; unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks at hLenB
      have hFLen : fanF.length = if tipSig.isLp then tipSig.gL + tipSig.gR else tipSig.g := by
        rw [hFL]; unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount
        cases tipSig.isLp <;> simp; omega
      refine ⟨htipSh, hFLen, hNL, fun hLp => ?_⟩
      have hgl : tipSig.gL < fanB.length := by simp only [hLp, ↓reduceIte] at hLenB; omega
      have hL := (hLpS hLp).2
      exact ⟨hgl, hL, hLeafOther _ _ _ hNd hgl hL⟩

private def isSinglePocketTipIn {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (S : Finset (Fin D.m)) : K4CorridorStep D B0 → Prop
  | .singlePocket tip _ _ _ _ _ _ _ => tip ∈ S
  | _ => True

private theorem canonCorridor_sameCert_gThr_step_pocket_mem
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D)
    (hCoreE : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.ExcisedCoreBlockCover D E)
    (hWF : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4No00Guard D cert) :
    let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
      D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val
    ∀ j : Fin CD.R, isSinglePocketTipIn (survivingSinglePocketSites D E) (CD.step j) := by
  intro CD j
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  let P := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
  let st := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep D hT hConn E
    hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3
    (fun i p hp => by
      by_cases ha : cert.a = 0
      · have h0 : (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card = 0 :=
          hWF.leaf_count.trans ha
        have hiF : isLeafBlock (E.blocks i) = false := by
          cases hL : isLeafBlock (E.blocks i) with
          | false => rfl
          | true =>
            have hm : i ∈ Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩
            rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty i hm).elim
        cases hblk : E.blocks i <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockLeafParent, isLeafBlock, hblk] at hp hiF
      · exact hWF.a_pos_no_double_leaf ha i p hp) P CR
  change isSinglePocketTipIn (survivingSinglePocketSites D E)
    (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step)
  by_cases hBnd : CR.outerCoreApex j ∈ BoundarySites D
  · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO D hT hConn E
        hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P CR j hBnd).step := by
      simp [st, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep, hBnd]
    rw [hst]; trivial
  · by_cases hSingle : CR.outerCoreApex j ∈ survivingSinglePocketSites D E
    · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket D hT hConn E
          hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one P CR j hSingle).step := by
        simp [st, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep, hBnd, hSingle]
      rw [hst]
      dsimp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket, DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf]
      exact hSingle
    · have hNotS1 : (st j).step.isSinglePocket = false :=
        Bool.eq_false_iff.mpr (fun h => hSingle ((st j).isSingle_iff.mp h))
      cases hst : (st j).step with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hNotS1; cases hNotS1
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

private theorem canonCorridor_step_pocket_mem
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.ExcisedCoreBlockCover D E)
    (hWF : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4)) :
    let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp
      D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    ∀ j : Fin CD.R, isSinglePocketTipIn (survivingSinglePocketSites D E) (CD.step j) := by
  intro CD j
  let c' : K4SliceCert := { cert with no00 := false }
  let hchk' := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkK4Slice_no00_false hchk
  let hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  let hGuards' : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4PocketAndFanGuards D c' :=
    ⟨hGuards.sMin_le, hGuards.exactS_eq, hGuards.allowS1_false, hGuards.gThr_witness, hGuards.c2_price_guard⟩
  let hWF' : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedWellFormed D c' E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  exact canonCorridor_sameCert_gThr_step_pocket_mem D hT hchk' hMatch' E
    (fun h => Or.inl (hGuards'.gThr_witness h)) hConn hCoreE hWF' hNoP3
    (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4No00Guard.of_false rfl) j

/-! ## Section 3: `#3 k4A1SliceClosed` (`k4A1SliceClosed_final`) -/

/-- Exact minimal irreducible upstream obligations remaining for `#3 k4A1SliceClosed`. -/
structure K4A1FinalGaps : Prop where
  /-- **Patch #7**: `verifyShardK2Hints`/`initSliceEnv` boolean parity. -/
  hParity : ∀ i : Fin 20,
    FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
    checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true
  /-- No `kind = 103` slice exists in `FlowDuality/Part00..19` for `BFull = 16`. -/
  hNoCm4B16 : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D →
    D.m = 30 → D.B = 16 → attachedLeafCount D = 1 →
    ∀ x ∈ attachedLeafSites D, fanDegree D x = 2
  /-- Lies in `ActivePartitionTable.d1NoncleanOpenChain17` (closed in `OneDeep.NoncleanExclusion`):
exact keys `⟨17,1,0,1,8,3,3,0⟩` and `⟨17,2,0,1,*,*,*,0⟩`. -/
  hB17D1OpenChain : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D →
    D.m = 30 → D.B = 17 → deepCount D = 1 →
    quadCapCount D = 0 → attachedLeafCount D = 1 → doublePocketCount D = 0 →
    ((singleEarCount D = 1 ∧ ∀ v ∈ DeepSites D, siteDegree D v = 8) ∨
     singleEarCount D = 2) → False
  /-- Excised `.singleEar` / `.leaf4Cm4` (`gLpMax = 0`) block-count cutoffs for
  `0 < e1 ∨ kind = 103` slices (all `e1 = 0, kind = 101` slices are unconditional!). -/
  hE1OrCm4Cutoffs :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
      (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E),
      K2CacheVerified (nkK2Evaluator actualK4_hK2) cache →
      (hbi : bi < (k4BunPayloads pi).size) → (hpi : bi < (k4PotPayloads pi).size) →
      ((k4BunPayloads pi)[bi]'hbi).decode = some rawBun →
      ((k4PotPayloads pi)[bi]'hpi).decode = some rawPot →
      decodeK4RawBundle rawBun = some bun → decodeK4Pot rawPot = some pots →
      si < bun.slices.size →
      initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env →
      MatchesK4Family D (materializeK4SliceCert env pi1 entries) →
      (bun.slices.getD si default).a = 1 →
      (0 < (bun.slices.getD si default).e1 ∨ bun.kind = 103) →
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
        (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ =>
            (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
            (tipSig.isLp = true →
              tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
              (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
        | _ => True)

private theorem a1_profile_gReq_bounds {bun : K4RawBundle} {sl : K4RawSlice}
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
  have hg4 : gReqByB sl.B ≤ 4 := by
    rcases hB1618 with h | h | h <;> simp [gReqByB, h]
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
      split_ifs at hdB <;> simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hdB <;>
        omega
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
        have hgM : sl.gMax = 4 := hRest.1.1
        have hs1M : sl.s1gMax = 3 := hRest.1.2
        exact ⟨hgM ▸ hg4, hgLE ▸ hgM ▸ hg4, Or.inl hs1M, fun h => absurd h h16, fun h => absurd h h16⟩

private theorem k4A1_close_matched_slice
    (gaps : K4A1FinalGaps)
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
    (hTip3IfS1Max3 : bun.kind = 101 → (bun.slices.getD si default).e1 = 0 →
      (bun.slices.getD si default).s1gMax = 3 → maxTipFanDegree D ≤ 3) :
    False := by
  have hShOk := k4ShardOnlineOk_of_parity gaps.hParity pi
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
    · exact ⟨fun hc => absurd (hEQ hk) hc, fun _ => by
        have h := (hDegKind x hx).2 hk; rwa [he1Eq]⟩
  · intro env pi1 entries hwf hinit hSlOk hchk hMatch hGuards hConn lk ec hCoreE hStab
    have hwfAll := initSliceEnv_wf hcache hinit
    have hpEq := hwfAll.2.2.2.2.1
    have ha1C : (materializeK4SliceCert env pi1 entries).a = 1 :=
      hwfAll.2.2.2.2.2.2.2.2.2.2.1.trans ha1Sl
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
    have hStepPocket := canonCorridor_step_pocket_mem D hT hchk hMatch ec.E
      hGuards hConn hCoreE hWF hNoP3 hNo00Case
    have hG3 :
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = false → (CDsub.val.core_sig j).g ≤ env.p.gMax) ∧
        (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = true →
          (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ env.p.gLpMax) ∧
        (∀ j : Fin CDsub.val.R, match CDsub.val.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ =>
              (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
              (tipSig.isLp = true →
                tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
                (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
          | _ => True) := by
      by_cases hE1K : 0 < (bun.slices.getD si default).e1 ∨ bun.kind = 103
      · exact gaps.hE1OrCm4Cutoffs D hT env pi1 entries ec.E CDsub.val hcache hbi hpi
          hdB hdP hB hP hsi hinit hMatch ha1Sl hE1K
      · push Not at hE1K
        have he1Sl0 : (bun.slices.getD si default).e1 = 0 := by omega
        have hk101 : bun.kind = 101 := by rcases hk13 with h | h; exact h; exact (hE1K.2 h).elim
        have he1C0 : (materializeK4SliceCert env pi1 entries).e1 = 0 :=
          hwfAll.2.2.2.2.2.2.2.2.2.1.trans he1Sl0
        have he2C0 : (materializeK4SliceCert env pi1 entries).e2 = 0 :=
          hwfAll.2.2.2.2.2.2.2.2.2.2.2.1.trans hE2Zero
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
        have hGMaxEq : env.p.gMax = (bun.slices.getD si default).gMax := congrArg (·.gMax) hpEq
        have hGLpEq : env.p.gLpMax = (bun.slices.getD si default).gLpMax := congrArg (·.gLpMax) hpEq
        have hS1gEq : env.p.s1gMax = (bun.slices.getD si default).s1gMax := congrArg (·.s1gMax) hpEq
        have hGReqEq : gReqByB D.B ≤ env.p.gMax ∧ gReqByB D.B ≤ env.p.gLpMax ∧
            (env.p.s1gMax = 3 ∨ env.p.s1gMax = 4) := by
          have h := a1_profile_gReq_bounds ha1Sl hk101 hPrRaw
          rw [hGMaxEq, hGLpEq, hS1gEq, hB_eq]; exact ⟨h.1, h.2.1, h.2.2.1⟩
        have hTipBound : maxTipFanDegree D ≤ min env.p.gMax env.p.s1gMax := by
          rcases hGReqEq.2.2 with hs3 | hs4
          · have ht3 := hTip3IfS1Max3 hk101 he1Sl0 (hS1gEq.symm.trans hs3)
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
                have := (a1_profile_gReq_bounds ha1Sl hk101 hPrRaw).2.2.2.1 (hB_eq.symm.trans h16)
                rw [← hS1gEq] at this; omega
              have : 4 ≤ gReqByB D.B := by
                rcases (show D.B = 17 ∨ D.B = 18 by omega) with h | h <;> simp [gReqByB, h]
              exact this.trans hGReqEq.1
            omega
        have hSubS1 := a1_survivingSinglePocket_subset_singlePocket D hT ec.E ec.leafEq
          (hMatch.a_eq.trans ha1C) hc2D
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
            have hP := hStepPocket j; rw [hst] at hP
            exact hSubS1 hP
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
        have hj := hG3.2.2 j
        revert hj; cases CDsub.val.step j <;> exact id
      degD1_bounds := hD1
      intCore_domain := fun hIc => by
        obtain ⟨r, e, hmem, hfv, hne, hv, hddd⟩ := (hIC hIc).1
        exact ⟨r, e, hmem, hfv, hne, hv, List.Perm.of_eq hddd⟩
      intCore_dddOpt := fun hIc => (hIC hIc).2
      sMin_one_ok := fun hs1 => Or.inl (hSMinOk (hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hs1))
    }

/-- Final `k4A1SliceClosed` theorem matching the exact
residual dispatch `k4A1SliceClosed` signature (without `hm30`). -/
theorem k4A1SliceClosed_final (gaps : K4A1FinalGaps) :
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
  obtain ⟨_, hk13, hE2Zero, hMC2Zero, _, _, _, _, _, _, _, hB16, hB18, _, _, _, _, _⟩ :=
    a1FullProfile_common_pub ha1Sl hPrRaw
  obtain ⟨hBM, _, _, _, he2M, ha1D, _, hc2D, _, _⟩ :=
    a1_match_counts_of_box D hk13 ha1Sl hMC2Zero hBox hMem
  have hK9 : 9 ≤ shellCount D := a1_shellCount_ge_nine_of_m30 D hT hm30 (by omega)
  have he2D : quadCapCount D = 0 := he2M.trans hE2Zero
  have hBD_cases : D.B = 16 ∨ D.B = 17 ∨ D.B = 18 := by
    rcases hk13 with hk | hk
    · simp only [hk, show ¬(101 = 103) by decide, ↓reduceIte] at hBM; omega
    · simp only [hk, ↓reduceIte] at hBM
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
      simp only [ha1Sl, hk, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hs
      omega
  have hB1718_e1 : (D.B = 17 → singleEarCount D ≤ 2) ∧ (D.B = 18 → singleEarCount D = 0) := by
    refine ⟨fun h17 => ?_, fun h18 => ?_⟩
    · rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, _, hBs⟩ | ⟨h18, _, _⟩
      · rcases hBs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he1⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · omega
    · by_contra hne
      have h0 := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 (by omega)
      omega
  have hBD_split : D.B = 16 ∨ (D.B = 17 ∨ D.B = 18) := by
    rcases hBD_cases with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hBD_split with hB16 | hB1718
  · have hD16 : singleEarCount D ≤ 1 := by
      rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, _, hBs⟩ | ⟨h18, _, _⟩
      · rcases hBs with ⟨h, _⟩ | ⟨_, he1⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · omega
    have hk101 : bun.kind = 101 := by
      rcases hk13 with hk | hk; exact hk
      exfalso; simp only [hk, ↓reduceIte] at hBM
      have hAll : (List.finRange 20).all (fun p =>
          allIdx (k4BunPayloads p).size fun b =>
            match (k4BunPayloads p)[b]?.bind Payload.decode |>.bind decodeK4RawBundle with
            | none => false
            | some bn =>
              allIdx bn.slices.size fun s =>
                let sl := bn.slices.getD s default
                if sl.a == 1 && bn.kind == 103 then decide (16 ≤ sl.B) else true) = true := by
        native_decide
      have hh := (allIdx_iff _ _).mp (List.all_eq_true.mp hAll pi (List.mem_finRange pi)) bi hbi
      simp only [Array.getElem?_eq_getElem hbi, Option.bind_some, hdB, hB] at hh
      have hs := (allIdx_iff _ _).mp hh si hsi
      simp only [ha1Sl, hk, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hs
      omega
    have hB16Sl : (bun.slices.getD si default).B = 16 := by
      simp only [hk101, show ¬(101 = 103) by decide, ↓reduceIte] at hBM; exact hBM.trans hB16
    have hS0E0 : (bun.slices.getD si default).sMin = 0 ∧ (bun.slices.getD si default).e1 = 0 ∧
        (bun.slices.getD si default).d ≠ 1 :=
      (a1_profile_gReq_bounds ha1Sl hk101 hPrRaw).2.2.2.2 hB16Sl
    have hgT3 : maxTipFanDegree D ≤ 3 :=
      (unconditional_maxFanDegree_le_gReqByB D hT hm30).2.2.trans (by simp [hB16, gReqByB])
    exact k4A1_close_matched_slice gaps D hT hm30 hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem ha1Sl
      (fun x hx => ⟨fun _ => gaps.hNoCm4B16 D hT hm30 hB16 ha1D x hx, fun h => by rw [hk101] at h; cases h⟩)
      (fun h => by rw [hS0E0.1] at h; cases h)
      (fun _ hd1 => absurd hd1 hS0E0.2.2)
      (fun h => by rw [hk101] at h; cases h)
      (fun _ _ _ => hgT3)
  ·   have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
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
            fd ∈ ([148, 196, 197, 199] : List Nat) →
            (knd = 103 → ¬(fd = 196 ∧ si' = 6)) →
            (∀ x ∈ attachedLeafSites D,
              (knd = 101 → fanDegree D x = 2) ∧
              (knd = 103 → fanDegree D x ≠ 2 ∧
                (fanDegree D x = 3 → singleEarCount D = esl) ∧
                (fanDegree D x = 1 → singleEarCount D = esl + 1))) →
            False := by
          intro fd si' knd Bsl esl hSlot hBsl hEsl hf0 hD1Eq hFdIn hNot1966 hDK
          have hKeq : 29 - D.B - 1 + 1 = 30 - D.B - 1 := by rcases hB1718 with h | h <;> omega
          obtain ⟨p', b', rB', rP', bn', pt', hbi', hpi', hLoc', hdB', hdP', hBn', hPt',
            hSiLt', hKnd', hAs', hS0', hEs', hBox', hC2'⟩ :=
            a1_slot_match_box hSlot hKeq hBsl hEsl hf0
          have hMem' := mem_a1MatchBoxFor
            (mem_a1DefaultMatchBox D hT hm30 rfl hd1 rfl he2D ha1D hc2D
              (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])) hEsl
          refine k4A1_close_matched_slice gaps D hT hm30 hbi' hpi' hdB' hdP' hBn' hPt'
            hSiLt' _ hBox' hC2' hMem' hAs'
            (fun x hx => by rw [hKnd', hEs']; exact hDK x hx)
            (fun h => by rw [hS0'] at h; cases h)
            (fun hk _ => by
              rw [hKnd'] at hk; have hEq := hD1Eq hk
              unfold a1DegMinOf at hEq
              have hDEq : decodeFdBundlePair fd = some (p', b', rB', rP', bn', pt') := by
                unfold decodeFdBundlePair; rw [hLoc']; dsimp only
                rw [Array.getElem?_eq_getElem hbi', Array.getElem?_eq_getElem hpi']
                dsimp only; rw [hdB', hdP']; dsimp only; rw [hBn', hPt']
              rw [hDEq] at hEq; exact hEq)
            (fun hk _ hB' hE' hM' => by
              rw [hKnd'] at hk
              have hUn : ([148, 196, 197, 199] : List Nat).all (fun f =>
                  match decodeFdBundlePair f with
                  | some (_, _, _, _, b, _) =>
                    allIdx b.slices.size fun s =>
                      let sl := b.slices.getD s default
                      if b.kind == 103 && sl.a == 1 && sl.d == 1 && sl.B == 16 &&
                          sl.e1 == 0 && sl.degDMax == 8 then
                        decide (f = 196 ∧ s = 6)
                      else true
                  | none => false) = true := by native_decide
              have hDEq : decodeFdBundlePair fd = some (p', b', rB', rP', bn', pt') := by
                unfold decodeFdBundlePair; rw [hLoc']; dsimp only
                rw [Array.getElem?_eq_getElem hbi', Array.getElem?_eq_getElem hpi']
                dsimp only; rw [hdB', hdP']; dsimp only; rw [hBn', hPt']
              have hRow := List.all_eq_true.mp hUn fd hFdIn
              rw [hDEq] at hRow
              have hSl := (allIdx_iff _ _).mp hRow si' hSiLt'
              have hd1S : (bn'.slices.getD si' default).d = 1 := by
                have hPr' := a1FullProfile_of_loc hbi' hdB' hBn' hSiLt'
                have hMC := (a1FullProfile_common_pub hAs' hPr').2.2.2.1
                have := (a1_match_counts_of_box D (Or.inr (hKnd'.trans hk)) hAs' hMC hBox' hMem').2.2.1
                omega
              simp only [hKnd', hk, hAs', hd1S, hB', hE', hM', beq_self_eq_true,
                Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hSl
              exact (hNot1966 hk hSl).elim)
            (fun hk _ hs3 => by
              have hPr' := a1FullProfile_of_loc hbi' hdB' hBn' hSiLt'
              have hK101' : bn'.kind = 101 := hk
              have hd1S : (bn'.slices.getD si' default).d = 1 := by
                have := (a1_match_counts_of_box D (Or.inl hK101') hAs'
                  (a1FullProfile_common_pub hAs' hPr').2.2.2.1 hBox' hMem').2.2.1; omega
              have hs1Ne : (bn'.slices.getD si' default).sMin ≠ 1 := by omega
              have hB1618' : (bn'.slices.getD si' default).B = 17 ∨ (bn'.slices.getD si' default).B = 18 := by
                have h := a1_profile_gReq_bounds hAs' hK101' hPr'
                have hc := a1FullProfile_common_pub hAs' hPr'
                have h16 := hc.2.2.2.2.2.2.2.2.2.2.2.1
                have h18 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
                by_contra hnot
                exact (h.2.2.2.2 (by omega)).2.2 hd1S
              unfold checkA1SliceFullProfile at hPr'
              have hna : ((bn'.slices.getD si' default).a != 1) = false := by rw [hAs']; rfl
              simp only [hna, hK101', show (101 == 103) = false by decide, Bool.false_eq_true,
                ↓reduceIte, hd1S, beq_false_of_ne hs1Ne, Bool.and_eq_true, beq_iff_eq] at hPr'
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hs1M⟩, _⟩, _⟩, _⟩ := hPr'.2
              omega)
        have hcls := attachedLeaf_classify D hT x0 hx0
        have hK148 : ∀ (B' : Nat), B' = D.B → 29 - D.B - 1 = 28 - B' := fun B' h => by omega
        cases hcls with
        | leaf4 _ _ h2 =>
          rcases hB1718 with h17 | h18
          · have hE1 := hB1718_e1.1 h17
            rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega)
              with he1 | he1 | he1
            · have hb : ∀ v ∈ DeepSites D, 6 ≤ siteDegree D v ∧ siteDegree D v ≤ 9 := fun v hv =>
                ⟨a1_d1_b17_deg_ge_six_of_c2_zero D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inl (by omega)) v hv,
                 (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 h17 he1 v hv⟩
              have hdV := hb v0 hv0
              rcases (show siteDegree D v0 = 6 ∨ siteDegree D v0 = 7 ∨ siteDegree D v0 = 8 ∨ siteDegree D v0 = 9 by omega)
                with hd6 | hd7 | hd8 | hd9
              · have hs := a1_d1_slot_of_mem (fd := 148) (si := 5) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
                exact hD1Go 148 5 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                  (fun _ v hv => by rw [hvUniq v hv, hd6, hs.2.2]) (by decide) (fun h => by cases h)
                  (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
              · have hs := a1_d1_slot_of_mem (fd := 148) (si := 1) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 7) (by simp [a1D1SlotList])
                exact hD1Go 148 1 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                  (fun _ v hv => by rw [hvUniq v hv, hd7, hs.2.2]) (by decide) (fun h => by cases h)
                  (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
              · have hs := a1_d1_slot_of_mem (fd := 148) (si := 2) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 8) (by simp [a1D1SlotList])
                exact hD1Go 148 2 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                  (fun _ v hv => by rw [hvUniq v hv, hd8, hs.2.2]) (by decide) (fun h => by cases h)
                  (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
              · have hs := a1_d1_slot_of_mem (fd := 148) (si := 3) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 0) (dMin := 9) (by simp [a1D1SlotList])
                exact hD1Go 148 3 101 17 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                  (fun _ v hv => by rw [hvUniq v hv, hd9, hs.2.2]) (by decide) (fun h => by cases h)
                  (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
            · have hb : ∀ v ∈ DeepSites D, 6 ≤ siteDegree D v ∧ siteDegree D v ≤ 8 := fun v hv =>
                ⟨a1_d1_b17_deg_ge_six_of_c2_zero D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inl (by omega)) v hv,
                 (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 h17 he1 v hv⟩
              have hdV := hb v0 hv0
              rcases (show siteDegree D v0 = 6 ∨ siteDegree D v0 = 7 ∨ siteDegree D v0 = 8 by omega)
                with hd6 | hd7 | hd8
              · have hs := a1_d1_slot_of_mem (fd := 148) (si := 10) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
                exact hD1Go 148 10 101 17 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                  (fun _ v hv => by rw [hvUniq v hv, hd6, hs.2.2]) (by decide) (fun h => by cases h)
                  (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
              · have hs := a1_d1_slot_of_mem (fd := 148) (si := 11) (knd := 101) (B := 17) (K := 11) (d := 1) (e1 := 1) (dMin := 7) (by simp [a1D1SlotList])
                exact hD1Go 148 11 101 17 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                  (fun _ v hv => by rw [hvUniq v hv, hd7, hs.2.2]) (by decide) (fun h => by cases h)
                  (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
              · exact gaps.hB17D1OpenChain D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inl ⟨he1, fun v hv => by rw [hvUniq v hv, hd8]⟩)
            · exact gaps.hB17D1OpenChain D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inr he1)
          · have he1 := hB1718_e1.2 h18
            have hb := a1_d1_kind103_fd196_5_deg_bounds D hT hm30 h18 hd1 he2D (by omega)
            have hdV := hb v0 hv0
            rcases (show siteDegree D v0 = 5 ∨ siteDegree D v0 = 6 ∨ siteDegree D v0 = 7 ∨ siteDegree D v0 = 8 by omega)
              with hd5 | hd6 | hd7 | hd8
            · have hs := a1_d1_slot_of_mem (fd := 148) (si := 14) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 5) (by simp [a1D1SlotList])
              exact hD1Go 148 14 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd5, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
            · have hs := a1_d1_slot_of_mem (fd := 148) (si := 15) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 148 15 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd6, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
            · have hs := a1_d1_slot_of_mem (fd := 148) (si := 16) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 7) (by simp [a1D1SlotList])
              exact hD1Go 148 16 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd7, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
            · have hs := a1_d1_slot_of_mem (fd := 148) (si := 17) (knd := 101) (B := 18) (K := 10) (d := 1) (e1 := 0) (dMin := 8) (by simp [a1D1SlotList])
              exact hD1Go 148 17 101 18 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
                (fun _ v hv => by rw [hvUniq v hv, hd8, hs.2.2]) (by decide) (fun h => by cases h)
                (fun x hx => ⟨fun _ => by rw [hUniq x hx, h2], fun h => (by cases h)⟩)
        | cm4Deg5 _ _ h3 _ =>
          rcases hB1718 with h17 | h18
          · have hE1 := hB1718_e1.1 h17
            rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega)
              with he1 | he1 | he1
            · have hs := a1_d1_slot_of_mem (fd := 197) (si := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 197 3 103 16 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun h => by cases h) (by decide) (fun _ h => by omega)
                (fun x hx => ⟨fun h => (by cases h), fun _ => ⟨(by rw [hUniq x hx, h3]; decide), fun _ => he1, fun h => (by rw [hUniq x hx, h3] at h; cases h)⟩⟩)
            · have hs := a1_d1_slot_of_mem (fd := 199) (si := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 199 3 103 16 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun h => by cases h) (by decide) (fun _ h => by omega)
                (fun x hx => ⟨fun h => (by cases h), fun _ => ⟨(by rw [hUniq x hx, h3]; decide), fun _ => he1, fun h => (by rw [hUniq x hx, h3] at h; cases h)⟩⟩)
            · exact gaps.hB17D1OpenChain D hT hm30 h17 hd1 he2D ha1D hc2D (Or.inr he1)
          · have he1 := hB1718_e1.2 h18
            have hs := a1_d1_slot_of_mem (fd := 196) (si := 5) (knd := 103) (B := 17) (K := 10) (d := 1) (e1 := 0) (dMin := 5) (by simp [a1D1SlotList])
            exact hD1Go 196 5 103 17 0 (by rw [h18]; exact hs.1) (by simp [h18]) (by simp [he1]) hs.2.1
              (fun h => by cases h) (by decide) (fun _ h => by omega)
              (fun x hx => ⟨fun h => (by cases h), fun _ => ⟨(by rw [hUniq x hx, h3]; decide), fun _ => he1, fun h => (by rw [hUniq x hx, h3] at h; cases h)⟩⟩)
        | cm4LeftEar _ _ _ h1 _ _ =>
          have he1Pos : 1 ≤ singleEarCount D := attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx0 h1
          rcases hB1718 with h17 | h18
          · have hE1 := hB1718_e1.1 h17
            rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1
            · have hs := a1_d1_slot_of_mem (fd := 197) (si := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 197 3 103 16 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun h => by cases h) (by decide) (fun _ h => by omega)
                (fun x hx => ⟨fun h => (by cases h), fun _ => ⟨(by rw [hUniq x hx, h1]; decide), fun h => (by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
            · have hs := a1_d1_slot_of_mem (fd := 199) (si := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 199 3 103 16 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun h => by cases h) (by decide) (fun _ h => by omega)
                (fun x hx => ⟨fun h => (by cases h), fun _ => ⟨(by rw [hUniq x hx, h1]; decide), fun h => (by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
          · have := hB1718_e1.2 h18; omega
        | cm4RightEar _ _ _ h1 _ _ =>
          have he1Pos : 1 ≤ singleEarCount D := attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx0 h1
          rcases hB1718 with h17 | h18
          · have hE1 := hB1718_e1.1 h17
            rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1
            · have hs := a1_d1_slot_of_mem (fd := 197) (si := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 0) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 197 3 103 16 0 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun h => by cases h) (by decide) (fun _ h => by omega)
                (fun x hx => ⟨fun h => (by cases h), fun _ => ⟨(by rw [hUniq x hx, h1]; decide), fun h => (by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
            · have hs := a1_d1_slot_of_mem (fd := 199) (si := 3) (knd := 103) (B := 16) (K := 11) (d := 1) (e1 := 1) (dMin := 6) (by simp [a1D1SlotList])
              exact hD1Go 199 3 103 16 1 (by rw [h17]; exact hs.1) (by simp [h17]) (by simp [he1]) hs.2.1
                (fun h => by cases h) (by decide) (fun _ h => by omega)
                (fun x hx => ⟨fun h => (by cases h), fun _ => ⟨(by rw [hUniq x hx, h1]; decide), fun h => (by rw [hUniq x hx, h1] at h; cases h), fun _ => he1⟩⟩)
          · have := hB1718_e1.2 h18; omega
      · have hd2 : 2 ≤ deepCount D := by omega
        obtain ⟨_, si', pi', bi', rB', rP', bn', pt', box', hbi', hpi', _, hdB', hdP', hBn', hPt',
          hSiLt', ha1', hs0', hBox', hC2', hMem', hDK'⟩ :=
          a1_dge2_kind_matched_slice D hT hm30 hB1718 hK9 hd2 hB1718_e1 he2D ha1D hc2D
        by_cases hg4 : bn'.kind = 101 ∧ (bn'.slices.getD si' default).e1 = 0 ∧
            (bn'.slices.getD si' default).s1gMax = 3 ∧ maxTipFanDegree D = 4
        · have hc1Ge2 : 2 ≤ singlePocketCount D := by
            by_contra hlt
            rcases (show singlePocketCount D = 0 ∨ singlePocketCount D = 1 by omega) with h0 | h1
            · have hemp : singlePocketSites D = ∅ := Finset.card_eq_zero.mp h0
              have := hg4.2.2.2; simp [maxTipFanDegree, hemp] at this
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
          · have : shellCount D ≤ 8 := by rw [hMC'.2.1]; omega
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
                  obtain ⟨hbiH, hpiH, _, hdBH, hdPH, hBnH, hPtH⟩ := decodeFdBundlePair_unpack hDH
                  obtain ⟨_, _, hLocL, hdBL, _, hBnL, _⟩ := decodeFdBundlePair_unpack hDL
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
                    have hExact0 : sH.exactS = 0 :=
                      (a1FullProfile_common_pub hAH (a1FullProfile_of_loc hbiH hdBH hBnH h0Lt)).2.2.2.2.2.1
                    have hAllow1 : sH.allowS1 = 1 :=
                      (a1FullProfile_common_pub hAH (a1FullProfile_of_loc hbiH hdBH hBnH h0Lt)).2.2.2.2.1
                    rw [hExact0, hAllow1]
                    simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
                      show ((0 : Nat) == 1) = false by decide, show ((1 : Nat) == 1) = true by decide,
                      Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.getD_none, add_zero,
                      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      le_refl, true_and, and_true, Nat.cast_zero, Nat.cast_one]
                    repeat' constructor
                  have hC2H : checkRawSliceC2PriceBoxGuard sH boxH = true := by
                    unfold checkRawSliceC2PriceBoxGuard; rw [hMcH]; rfl
                  have hMemH : extractDomainPoint D ∈ boxH := by
                    have hg' := unconditional_maxFanDegree_le_gReqByB D hT hm30
                    have hg4' : gReqByB D.B ≤ 4 := by
                      rcases hB1718 with h | h <;> simp [gReqByB, h]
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
                  exact k4A1_close_matched_slice gaps D hT hm30 hbiH hpiH hdBH hdPH hBnH hPtH
                    h0Lt boxH hBoxH hC2H hMemH hAH
                    (fun x hx => ⟨fun _ => (hDK' x hx).1 hg4.1, fun h => by rw [hKndH] at h; cases h⟩)
                    (fun _ => hc1Ge2)
                    (fun _ hd1 => by
                      have hdEq' : deepCount D = sH.d := by
                        simp only [hg4.1, show ¬(101 = 103) by decide, ↓reduceIte] at hMC'
                        exact hMC'.2.2.1.trans hdH.symm
                      change sH.d = 1 at hd1; omega)
                    (fun h => by rw [hKndH] at h; cases h)
                    (fun _ _ hs3 => by
                      change sH.s1gMax = 3 at hs3
                      have : sH.s1gMax = 4 := hS1gH; omega)
        · exact k4A1_close_matched_slice gaps D hT hm30 hbi' hpi' hdB' hdP' hBn' hPt'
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
            (fun hk he0 hs3 => by
              have hle4 : maxTipFanDegree D ≤ 4 :=
                (unconditional_maxFanDegree_le_gReqByB D hT hm30).2.2.trans (by unfold gReqByB; split_ifs <;> omega)
              have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hg4 ⟨hk, he0, hs3, h4⟩
              omega)

/-! ## Section 4: `#5 a1ExcisedClose` (`k4_excised_live_or_g4_closed` & `a1ExcisedClose_final`) -/

/-- Exact minimal upstream obligations remaining for `#5 a1ExcisedClose`. -/
structure A1ExcisedFinalGaps : Prop where
  /-- **Patch #7**: `verifyShardK2Hints`/`initSliceEnv` boolean parity. -/
  hParity : ∀ i : Fin 20,
    FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
    checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true
  /-- `kind = 101` leaf-kind match (`fanDegree D x = 2`, `.leaf4`) on
  `EmbeddedLeafInDoublePocketCase D`. -/
  hLeafKind101 : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    EmbeddedLeafInDoublePocketCase D → ∀ x ∈ attachedLeafSites D, fanDegree D x = 2
  /-- Excised `.singleEar`-block fan-count bounds on the `8/17` `e1 > 0` entries
  (`fd[64, 65, 102, 103, 215, 216, 218, 219]`; all `9/17` `e1 = 0` entries are unconditional!). -/
  hE1ExcisedG :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
      (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E),
      EmbeddedLeafInDoublePocketCase D →
      env.c.a = 1 → env.c.e2 = 0 → 0 < env.c.e1 →
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
        (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ =>
            (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
            (tipSig.isLp = true → tipSig.gL + tipSig.gR ≤ env.p.gLpMax)
        | _ => True)

/-- Recover `EmbeddedLeafInDoublePocketCase D` from `hSng: s' = s + 1`, `hDp: c2' = 0`,
`hBox`, and `hMem` (and recovers `D.m = 30` unconditionally!). -/
theorem embeddedLeaf_of_excised_hyp
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {x : Fin D.m} {E : K4ExcisedComplex D (attachedLeafActiveB0 D x)}
    (hx : x ∈ attachedLeafSites D)
    (hPure : survivingPureShell D E = excisedPureShell D x)
    (hSng : survivingSinglePocketCount D E = singlePocketCount D + 1)
    (hDp : survivingDoublePocketCount D E = 0)
    {e : FdSliceRouteEntry} (he : e ∈ embeddedLeafTargetTable)
    {pi : Fin 20} {bi : Nat} {rawBun : Array Int} {bun : K4RawBundle}
    (hbi : bi < (k4BunPayloads pi).size)
    (hLoc : k4BundleLoc e.fdIdx = some (pi, bi))
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD e.si default) e.box none = true)
    (hMem : excisedDomainPoint D ∈ e.box) :
    D.m = 30 ∧ 2 ≤ deepCount D ∧ EmbeddedLeafInDoublePocketCase D := by
  have hm := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff e.box _).mp hMem
  have hClean := List.all_eq_true.mp DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision.embeddedLeafTargetTable_all_clean_a1_ok e he
  have hCk : embeddedLeafTargetTable.all (fun e' =>
      match decodeFdBundlePair e'.fdIdx with
      | some (_, _, _, _, bn, _) =>
        let sl := bn.slices.getD e'.si default
        bn.nTarget == 30 && bn.kind == 101 && sl.a == 1 && sl.e2 == 0 && sl.maxC2 == 0 &&
        decide (2 ≤ sl.d) &&
        decide ((sl.B = 16 ∧ sl.e1 = 0) ∨ (sl.B = 17 ∧ sl.e1 ≤ 2) ∨ (sl.B = 18 ∧ sl.e1 = 0))
      | none => false) = true := by native_decide
  have hf := List.all_eq_true.mp hCk e he
  have hDecOpt : (((k4PotPayloads pi)[bi]?.bind Payload.decode).bind decodeK4Pot).isSome = true := by
    unfold decodeFdBundlePair at hClean; rw [hLoc] at hClean; dsimp only at hClean
    rw [Array.getElem?_eq_getElem hbi] at hClean
    cases hPO : (k4PotPayloads pi)[bi]? with
    | none => simp [hPO] at hClean
    | some pPay =>
      rw [hPO] at hClean; dsimp only at hClean
      rw [hdB] at hClean
      cases hdP : pPay.decode with
      | none => simp [hdP] at hClean
      | some rawP =>
        rw [hdP] at hClean; dsimp only at hClean
        rw [hB] at hClean
        cases hP : decodeK4Pot rawP with
        | none => simp [hP] at hClean
        | some pots => simp [hdP, hP]
  obtain ⟨hnt30, hk101, ha1Sl, he2Sl, hBwlD, hd2D, hm30, he2D, ha1D⟩ :
      bun.nTarget = 30 ∧ bun.kind = 101 ∧
      (bun.slices.getD e.si default).a = 1 ∧ (bun.slices.getD e.si default).e2 = 0 ∧
      ((D.B = 16 ∧ singleEarCount D = 0) ∨ (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
       (D.B = 18 ∧ singleEarCount D = 0)) ∧
      2 ≤ deepCount D ∧ D.m = 30 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 1 := by
    cases hPO : (k4PotPayloads pi)[bi]? with
    | none => simp [hPO] at hDecOpt
    | some pPay =>
      cases hdP : pPay.decode with
      | none => simp [hPO, hdP] at hDecOpt
      | some rawP =>
        cases hP : decodeK4Pot rawP with
        | none => simp [hPO, hdP, hP] at hDecOpt
        | some pots =>
          have hDecEq : decodeFdBundlePair e.fdIdx = some (pi, bi, rawBun, rawP, bun, pots) := by
            unfold decodeFdBundlePair; rw [hLoc]; dsimp only
            rw [Array.getElem?_eq_getElem hbi, hPO]; dsimp only; rw [hdB, hdP]; dsimp only; rw [hB, hP]
          rw [hDecEq] at hf
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
          unfold checkRawSliceMatchesBox at hBox; rw [hf.1.1.1.1.1.2] at hBox
          simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
            Bool.false_eq_true, ↓reduceIte, Option.getD_none, add_zero,
            Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox
          rcases hBox with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmx, hBx⟩, _⟩, hdx⟩, he1x⟩, he2x⟩, hax⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          have hmD : D.m = 30 := by
            have m := hm.1; rw [hmx, hf.1.1.1.1.1.1] at m
            simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m; omega
          have hBD : D.B = (bun.slices.getD e.si default).B := by
            have m := hm.2.1; rw [hBx] at m
            simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m; omega
          have hdD : deepCount D = (bun.slices.getD e.si default).d := by
            have m := hm.2.2.2.1; rw [hdx] at m
            simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m; omega
          have he1D : singleEarCount D = (bun.slices.getD e.si default).e1 := by
            have m := hm.2.2.2.2.1; rw [he1x] at m
            simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m; omega
          have he2D : quadCapCount D = 0 := by
            have m := hm.2.2.2.2.2.1; rw [he2x, hf.1.1.1.2] at m
            simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m; omega
          have ha1D : attachedLeafCount D = 1 := by
            have m := hm.2.2.2.2.2.2.1; rw [hax, hf.1.1.1.1.2] at m
            simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m; omega
          exact ⟨hf.1.1.1.1.1.1, hf.1.1.1.1.1.2, hf.1.1.1.1.2, hf.1.1.1.2,
            by rw [hBD, he1D]; exact hf.2, by rw [hdD]; exact hf.1.2, hmD, he2D, ha1D⟩
  have hc2Le1 := doublePocketCount_le_one_of_m30 D hT hm30
  have hc2Pos : 1 ≤ doublePocketCount D := by
    by_contra h0; push Not at h0
    have hc20 : doublePocketCount D = 0 := by omega
    have hNoP3Pure : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1 :=
      fun s hs => (noP3_pureShell_of_cover D hT hm30 s hs).1
    have hS1Eq : singlePocketSites D = pureShellSites D := by
      ext u; simp only [singlePocketSites, Finset.mem_filter, and_iff_left_iff_imp]
      intro hu w hw hadj
      have hnu : neighbors D.center u ∩ pureShellSites D = {w} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro z hz; rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hw⟩
        · exact (hNoP3Pure u hu).trans (by simp)
      have hnw : neighbors D.center w ∩ pureShellSites D = {u} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro z hz; rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj.symm, hu⟩
        · exact (hNoP3Pure w hw).trans (by simp)
      have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{u, w}, Finset.mem_filter.mpr
        ⟨(DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center u w).mpr hadj,
         u, w, hu, hw, hadj.1, rfl, hnu, hnw⟩⟩
      omega
    have hSurvLe : survivingSinglePocketCount D E ≤ (pureShellSites D).card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans (by rw [hPure]; exact Finset.sdiff_subset))
    change survivingSinglePocketCount D E = (singlePocketSites D).card + 1 at hSng
    rw [hS1Eq] at hSng; omega
  have hc21 : doublePocketCount D = 1 := by omega
  obtain ⟨x', hx'Eq⟩ := Finset.card_eq_one.mp (show (attachedLeafSites D).card = 1 from ha1D)
  have hxEq' : x = x' := Finset.mem_singleton.mp (hx'Eq ▸ hx)
  subst hxEq'
  obtain ⟨ed, hedEq⟩ := Finset.card_eq_one.mp (show (doublePocketEdges D).card = 1 from hc21)
  have hedMem : ed ∈ doublePocketEdges D := by rw [hedEq]; simp
  obtain ⟨hedV, u, v, huP, hvP, huv, rfl, hnu, hnw⟩ := Finset.mem_filter.mp hedMem
  have hOneX : u = x ∨ v = x := by
    by_contra hnone; push Not at hnone
    have huS : u ∈ survivingPureShell D E := by rw [hPure]; exact Finset.mem_sdiff.mpr ⟨huP, by simp [hnone.1]⟩
    have hvS : v ∈ survivingPureShell D E := by rw [hPure]; exact Finset.mem_sdiff.mpr ⟨hvP, by simp [hnone.2]⟩
    have hnuS : neighbors D.center u ∩ survivingPureShell D E = {v} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun ⟨hzN, hzS⟩ => Finset.mem_singleton.mp (hnu ▸ Finset.mem_inter.mpr ⟨hzN, (Finset.mem_sdiff.mp (hPure ▸ hzS)).1⟩),
             fun hz => by rw [hz]; exact ⟨(Finset.mem_inter.mp (hnu.symm ▸ Finset.mem_singleton_self v)).1, hvS⟩⟩
    have hnwS : neighbors D.center v ∩ survivingPureShell D E = {u} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun ⟨hzN, hzS⟩ => Finset.mem_singleton.mp (hnw ▸ Finset.mem_inter.mpr ⟨hzN, (Finset.mem_sdiff.mp (hPure ▸ hzS)).1⟩),
             fun hz => by rw [hz]; exact ⟨(Finset.mem_inter.mp (hnw.symm ▸ Finset.mem_singleton_self u)).1, huS⟩⟩
    have hpos : 0 < survivingDoublePocketCount D E := Finset.card_pos.mpr ⟨{u, v},
      Finset.mem_filter.mpr ⟨hedV, u, v, huS, hvS, huv, rfl, hnuS, hnwS⟩⟩
    omega
  obtain ⟨y, hxy, hEdXY, hyP, hNy⟩ : ∃ y, x ≠ y ∧ ({u, v} : Finset (Fin D.m)) = {x, y} ∧
      y ∈ pureShellSites D ∧ neighbors D.center y ∩ pureShellSites D = {x} := by
    rcases hOneX with rfl | rfl
    · exact ⟨v, huv, rfl, hvP, hnw⟩
    · exact ⟨u, huv.symm, Finset.pair_comm _ _, huP, hnu⟩
  have hxyAdj : VoronoiAdjacent D.center x y :=
    (DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center x y).mp (hEdXY ▸ hedV)
  have hxNbr : neighbors D.center x ∩ D.interiorSites = {y} := by
    have hcard1 : (neighbors D.center x ∩ D.interiorSites).card ≤ 1 := (Finset.mem_filter.mp hx).2.1
    have hyIn : y ∈ neighbors D.center x ∩ D.interiorSites :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxyAdj,
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1⟩
    symm; exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyIn) hcard1
  have hFan1 : 1 ≤ fanDegree D x := by
    cases attachedLeaf_classify D hT x hx with
    | leaf4 _ _ h2 => omega
    | cm4Deg5 _ _ h3 _ => omega
    | cm4LeftEar _ _ _ h1 _ _ => omega
    | cm4RightEar _ _ _ h1 _ _ => omega
  have hDeg4 : 4 ≤ siteDegree D x :=
    interior_degree_ge_four D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1)
  have hBnd3 : 3 ≤ (neighbors D.center x ∩ BoundarySites D).card := by
    have hsub : neighbors D.center x \ {y} ⊆ neighbors D.center x ∩ BoundarySites D := by
      intro z hz
      obtain ⟨hzN, hzy⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_inter.mpr ⟨hzN, ?_⟩
      by_contra hnb
      have hzI : z ∈ D.interiorSites := by
        rw [DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff]
        intro hbd
        exact hnb (by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites_eq_unitBoundaryCells]; exact hbd)
      exact hzy (Finset.mem_singleton.mpr (by
        have := Finset.mem_inter.mpr ⟨hzN, hzI⟩; rw [hxNbr] at this
        exact Finset.mem_singleton.mp this))
    have h1 := Finset.card_le_card hsub
    have hyM : y ∈ neighbors D.center x := (Finset.mem_inter.mp (hxNbr.symm ▸ Finset.mem_singleton_self y)).1
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyM), Finset.card_singleton] at h1
    unfold siteDegree at hDeg4
    omega
  exact ⟨hm30, hd2D, hBwlD, he2D, ha1D, hc21, x, y, hx'Eq, hEdXY ▸ hedEq, hxy, hxNbr, hNy,
    hFan1, hDeg4, hBnd3⟩

/-- Pre-verified metadata across all `17` entries of `embeddedLeafLive10Table ++ embeddedLeafG4Table`. -/
def checkExcised17Meta : Bool :=
  (embeddedLeafLive10Table ++ embeddedLeafG4Table).all fun e =>
    match decodeFdBundlePair e.fdIdx with
    | some (_, _, _, _, bn, pt) =>
      let sl := bn.slices.getD e.si default
      decide (e.si < bn.slices.size ∧ e.si < pt.size ∧ 2 ≤ sl.d ∧ 13 ≤ sl.B - 1 - sl.e1 ∧
        sl.sMin ≤ 1 ∧ gReqByB sl.B ≤ sl.gMax ∧ gReqByB sl.B ≤ sl.gLpMax ∧
        e.box.gCore.hi ≤ (sl.gMax : Int) ∧
        e.box.gTip.hi ≤ (min sl.gMax sl.s1gMax : Int)) &&
      bn.nTarget == 30 && bn.kind == 101 && sl.a == 1 && sl.e2 == 0 && sl.maxC2 == 0 &&
      checkRawSliceMatchesBox bn sl e.box none &&
      checkRawSliceC2PriceBoxGuard sl e.box
    | none => false

theorem excised17_meta_ok : checkExcised17Meta = true := by
  native_decide

/-- Online excised K4 closure for all `10` live `K ≥ 10` entries + all `7` `gTip = 4`
companion entries of `embeddedLeafLive10Table ++ embeddedLeafG4Table`,
bypassing un-excised `K4PocketAndFanGuards.sMin_le` completely. -/
theorem k4_excised_live_or_g4_closed
    (gaps : A1ExcisedFinalGaps)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hEmb : EmbeddedLeafInDoublePocketCase D)
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D)
    (E : K4ExcisedComplex D (attachedLeafActiveB0 D x))
    (hPure : survivingPureShell D E = excisedPureShell D x)
    (hSngEq : survivingSinglePocketSites D E = excisedPureShell D x)
    (hSng : survivingSinglePocketCount D E = singlePocketCount D + 1)
    (hDp : survivingDoublePocketCount D E = 0)
    (heTipLe : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ gReqByB D.B)
    {e : FdSliceRouteEntry}
    (he : e ∈ (embeddedLeafLive10Table ++ embeddedLeafG4Table))
    (hMem : excisedDomainPointWithTip D x ∈ e.box)
    (hG4Wit : e ∈ embeddedLeafG4Table → ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4) :
    False := by
  have hMeta := List.all_eq_true.mp excised17_meta_ok e he
  change (match decodeFdBundlePair e.fdIdx with
    | some (_, _, _, _, bn, pt) =>
      let sl := bn.slices.getD e.si default
      decide (e.si < bn.slices.size ∧ e.si < pt.size ∧ 2 ≤ sl.d ∧ 13 ≤ sl.B - 1 - sl.e1 ∧
        sl.sMin ≤ 1 ∧ gReqByB sl.B ≤ sl.gMax ∧ gReqByB sl.B ≤ sl.gLpMax ∧
        e.box.gCore.hi ≤ (sl.gMax : Int) ∧
        e.box.gTip.hi ≤ (min sl.gMax sl.s1gMax : Int)) &&
      bn.nTarget == 30 && bn.kind == 101 && sl.a == 1 && sl.e2 == 0 && sl.maxC2 == 0 &&
      checkRawSliceMatchesBox bn sl e.box none &&
      checkRawSliceC2PriceBoxGuard sl e.box
    | none => false) = true at hMeta
  cases hDec : decodeFdBundlePair e.fdIdx with
  | none => rw [hDec] at hMeta; cases hMeta
  | some v =>
    rcases v with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    rw [hDec] at hMeta
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMeta
    obtain ⟨hbi, hpi, _, hdB, hdP, hB, hP⟩ := decodeFdBundlePair_unpack hDec
    rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨hNums, hnt30⟩, hk101⟩, ha1Sl⟩, he2Sl⟩, hmc2Sl⟩, hBox⟩, hC2Box⟩
    rcases hNums with ⟨hsi, _, hd2Sl0, hB013Sl, hsMinLe1, hgReqM, hgReqL, _, _⟩
    have hShOk := k4ShardOnlineOk_of_parity gaps.hParity pi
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
    have hSlOk := (allIdx_iff _ _).mp hok.2 e.si hsi
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool at hSlOk
    cases hinit : initSliceEnv cache bun (bun.slices.getD e.si default) (pots.getD e.si default) none with
    | none => rw [hinit] at hSlOk; cases hSlOk
    | some env =>
      rw [hinit] at hSlOk
      have hwfAll := initSliceEnv_wf hcache hinit
      have ⟨hwf, _, _, _, hpEq, _, hBEqEnv, _, hdEq, he1Eq, haEq, he2Eq, _, _, hsMinEq, hExactSEq, hAllowS1Eq, hMaxC2Eq, hGThrEq, _⟩ :=
        hwfAll
      obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
        checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
      let cert := materializeK4SliceCert env pi1 entries
      have hOnline := checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
      have hPrRaw := a1FullProfile_of_loc hbi hdB hB hsi
      obtain ⟨_, _, _, _, hAllowS1Sl, hExactSSl, hNo00Sl, hMTauSl, hOOSepSl, hRegSl, _, _, _, _, hCap4Sl, _, _, _⟩ :=
        a1FullProfile_common_pub ha1Sl hPrRaw
      have hG := checkK4Slice_full_guards hchk
      have hKindEq : cert.kind = .v4f := by
        have hk := hwf.kind_eq; rw [hwfAll.2.1, hk101] at hk
        change env.knd = .v4f; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk; exact hk.symm
      have hKindNe : cert.kind ≠ .v4fCm4 := by rw [hKindEq]; decide
      have ha1C : cert.a = 1 := haEq.trans ha1Sl
      have hMaxC2 : cert.maxC2 = false := by change env.c.maxC2 = false; rw [hMaxC2Eq, hmc2Sl]; rfl
      have hExactS : cert.exactS = false := by change env.c.exactS = false; rw [hExactSEq, hExactSSl]; rfl
      have hAllowS1 : env.c.allowS1 = true := by rw [hAllowS1Eq, hAllowS1Sl]; rfl
      have hNo00F : cert.no00 = false := by change env.c.no00 = false; rw [initSliceEnv_no00_eq hinit, hNo00Sl]; rfl
      have hOOSep0 : env.p.ooCutSep = 0 := by rw [hpEq]; exact hOOSepSl
      have hMTauF : cert.mTau = false := by
        change env.c.mTau = false; rw [(initSliceEnv_mTau_useIc hinit).1, hMTauSl]; decide
      have hRegNe0 : env.p.reg ≠ 0 := by rw [hpEq]; change (bun.slices.getD e.si default).reg ≠ 0; omega
      have hCap4 : 4 ≤ env.p.degCap := by rw [hpEq]; exact hCap4Sl
      have hBoxI := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff e.box _).mp hMem
      unfold checkRawSliceMatchesBox at hBox; rw [hk101] at hBox
      simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Option.getD_none, add_zero,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox
      rcases hBox with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hBx⟩, hKx⟩, hdx⟩, he1x⟩, he2x⟩, hax⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have hB_D : D.B = cert.B := by
        have m := hBoxI.2.1; rw [hBx] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m
        change D.B = env.c.B; rw [hBEqEnv]; omega
      have hK_D : shellCount D = cert.K + cert.a := by
        have m := hBoxI.2.2.1; rw [hKx] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m
        change shellCount D = env.c.K + env.c.a; rw [hwfAll.2.2.2.2.2.2.2.1, haEq]; omega
      have hd_D : deepCount D = cert.d := by
        have m := hBoxI.2.2.2.1; rw [hdx] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m
        change deepCount D = env.c.d; rw [hdEq]; omega
      have he1_D : singleEarCount D = cert.e1 := by
        have m := hBoxI.2.2.2.2.1; rw [he1x] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m
        change singleEarCount D = env.c.e1; rw [he1Eq]; omega
      have he2_D : quadCapCount D = cert.e2 := by
        have m := hBoxI.2.2.2.2.2.1; rw [he2x] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m
        change quadCapCount D = env.c.e2; rw [he2Eq]; omega
      have ha_D : attachedLeafCount D = cert.a := by
        have m := hBoxI.2.2.2.2.2.2.1; rw [hax] at m
        simp only [IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, Int.ofNat_le] at m
        change attachedLeafCount D = env.c.a; rw [haEq]; omega
      have hf_ge : cert.fLo ≤ (dddFaces D).card := by
        have m := hBoxI.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint] at m
        change env.c.fLo ≤ (dddFaces D).card; rw [hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hF : (dddFaceCount D : Int) = ((dddFaces D).card : Int) := by
          unfold dddFaceCount; congr 1; congr 1; ext f
          simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_dddFaces_iff,
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces]
        omega
      have hf_le : (dddFaces D).card ≤ cert.fHi := by
        have m := hBoxI.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint] at m
        change (dddFaces D).card ≤ env.c.fHi; rw [hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hF : (dddFaceCount D : Int) = ((dddFaces D).card : Int) := by
          unfold dddFaceCount; congr 1; congr 1; ext f
          simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_dddFaces_iff,
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces]
        omega
      -- **Patch #6**: ONLY place `gaps.hMatchesC2Patch` is invoked.
      let hMatch : MatchesK4Family D cert := {
        m_eq := hm30.trans (by change 30 = env.c.nTarget; rw [hwfAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hnt30])
        BFull_eq := hB_D.trans (hG.kind_standard hKindEq).2
        B_eq := by simp only [hKindNe, ↓reduceIte]; exact hB_D.symm
        d_eq := hd_D
        e1_eq := by simp only [hKindNe, ↓reduceIte]; exact he1_D
        e2_eq := he2_D
        a_eq := ha_D
        K_eq := hK_D
        f_ge := hf_ge
        f_le := hf_le
        c2_zero := fun _ ha0 => by omega
        c2_le_one := fun hmc => by rw [hMaxC2] at hmc; cases hmc
      }
      have lk : K4LeafKindMatchesCert D cert :=
        k4LeafKindMatchesCert_of_a1_classify D hT hMatch ha1C fun z hz =>
          ⟨fun _ => gaps.hLeafKind101 D hT hEmb z hz, fun h => absurd h hKindNe⟩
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
      have hEcSngEq : survivingSinglePocketSites D ec.E = excisedPureShell D x := by
        have hEq : survivingSinglePocketSites D ec.E = survivingSinglePocketSites D E := by
          ext w; simp only [survivingSinglePocketSites, Finset.mem_filter, hEcPure, hPure]
        rw [hEq, hSngEq]
      have hEcSngCard : survivingSinglePocketCount D ec.E = singlePocketCount D + 1 := by
        change (survivingSinglePocketSites D ec.E).card = _
        rw [hEcSngEq, ← hSngEq]; exact hSng
      have hGThrWit : 0 < cert.gThrPrice → ∃ s ∈ ec.E.survivingShell, cert.gThrPrice ≤ fanDegree D s := by
        intro hpos
        rcases List.mem_append.mp he with hL | hG4
        · exfalso
          have hCk : embeddedLeafLive10Table.all (fun e' =>
              match decodeFdBundlePair e'.fdIdx with
              | some (_, _, _, _, bn, _) => (bn.slices.getD e'.si default).gThrPrice == 0
              | none => false) = true := by native_decide
          have hf := List.all_eq_true.mp hCk e hL; rw [hDec] at hf
          have h0 : cert.gThrPrice = 0 := by
            change env.c.gThr = 0; rw [hGThrEq]; exact beq_iff_eq.mp hf
          omega
        · obtain ⟨s, hs, hfd4⟩ := hG4Wit hG4
          have hCk : embeddedLeafG4Table.all (fun e' =>
              match decodeFdBundlePair e'.fdIdx with
              | some (_, _, _, _, bn, _) => (bn.slices.getD e'.si default).gThrPrice == 4
              | none => false) = true := by native_decide
          have hf := List.all_eq_true.mp hCk e hG4; rw [hDec] at hf
          have h4 : cert.gThrPrice = 4 := by
            change env.c.gThr = 4; rw [hGThrEq]; exact beq_iff_eq.mp hf
          rw [h4]; rw [hSngEq, ← hEcSngEq] at hs
          exact ⟨s, (Finset.mem_inter.mp (Finset.mem_filter.mp hs).1).2, by omega⟩
      have hStab : K4LeafExcisionStable D cert ec.E := {
        no_double := fun _ _ p _ hpMem => by
          have hemp : survivingDoublePocketEdges D ec.E = ∅ := Finset.card_eq_zero.mp hEcDp0
          unfold survivingDoublePocketSites at hpMem; rw [hemp] at hpMem; simp at hpMem
        gThr_surv := fun _ hge2 => hGThrWit (by omega)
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
        fun h => let ⟨s, hs, hle⟩ := hGThrWit h; Or.inl ⟨s, (Finset.mem_sdiff.mp hs).1, hle⟩
      let CDsub := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
        hGThrFn hConn hCoreE hWF hNoP3 hNo00
      have hStepPocket := canonCorridor_sameCert_gThr_step_pocket_mem D hT hchk hMatch ec.E
        hGThrFn hConn hCoreE hWF hNoP3 hNo00
      have hFaceLens := CDsub.property.1
      have hNoLeafInNonLp := CDsub.property.2.2.1
      have hSigInv := CDsub.property.2.2.2
      obtain ⟨hGeom, hSigLp⟩ := canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr D hT hchk hMatch ec.E
        hGThrFn hConn hCoreE hWF hNoP3 hNo00 hm30 ha1C hEcDp0
      have hSubCounts := canonicalizeCorridorDecomp_sameCert_counts_gThr D hT hchk hMatch ec.E
        hGThrFn hConn hCoreE hWF hNoP3 hNo00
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
        rw [hBEqEnv, haEq, he1Eq, he2Eq, ha1Sl, he2Sl]; omega
      have hGLpSpan : env.p.gLpMax + 2 ≤ cert.B0 := by
        have : env.p.gLpMax = (bun.slices.getD e.si default).gLpMax := congrArg (·.gLpMax) hpEq
        have hGLp4 : (bun.slices.getD e.si default).gLpMax ≤ 4 :=
          (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        omega
      have hG3 :
          (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = false → (CDsub.val.core_sig j).g ≤ env.p.gMax) ∧
          (∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).isLp = true →
            (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ env.p.gLpMax) ∧
          (∀ j : Fin CDsub.val.R, match CDsub.val.step j with
            | .singlePocket _ tipSig _ _ _ _ _ _ =>
                (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
                (tipSig.isLp = true →
                  tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
                  (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
            | _ => True) := by
        by_cases he1Pos : 0 < env.c.e1
        · have h := gaps.hE1ExcisedG D hT env pi1 entries ec.E CDsub.val hEmb ha1C (he2Eq.trans he2Sl) he1Pos
          exact ⟨h.1, h.2.1, fun j => by
            have hj := h.2.2 j
            cases hst : CDsub.val.step j <;> rw [hst] at hj
            · trivial
            · exact ⟨hj.1, fun hLp => ⟨hj.2 hLp, fun h0 _ => by omega⟩⟩
            · trivial⟩
        · have he1C0 : cert.e1 = 0 := by change env.c.e1 = 0; omega
          have he2C0 : cert.e2 = 0 := by change env.c.e2 = 0; rw [he2Eq, he2Sl]
          have hSigLe := a1_e0_sig_le_fanDegree_auto CDsub.val (hWF.leaf_count.trans ha1C)
            hGeom hFaceLens
            ⟨hNoLeafInNonLp.1, fun j => by
              have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
            hSigLp he1C0 he2C0
          have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
          have hGMaxEq : env.p.gMax = (bun.slices.getD e.si default).gMax := congrArg (·.gMax) hpEq
          have hGLpEq : env.p.gLpMax = (bun.slices.getD e.si default).gLpMax := congrArg (·.gLpMax) hpEq
          have hS1gEq : env.p.s1gMax = (bun.slices.getD e.si default).s1gMax := congrArg (·.s1gMax) hpEq
          have hBsl : D.B = (bun.slices.getD e.si default).B := by rw [hB_D]; exact hBEqEnv
          have hGReq : gReqByB D.B ≤ env.p.gMax ∧ gReqByB D.B ≤ env.p.gLpMax := by
            rw [hGMaxEq, hGLpEq, hBsl]; exact ⟨hgReqM, hgReqL⟩
          have hTipHi : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ min env.p.gMax env.p.s1gMax := by
            have h := hBoxI.2.2.2.2.2.2.2.2.2.2.1
            unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
            have hle := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
            change (DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x : Int) ≤ e.box.gTip.hi at hle
            rw [hGMaxEq, hS1gEq]; omega
          refine ⟨fun j hNL => (hSigLe.1 j).1 hNL |>.trans
              ((Finset.le_sup (f := fanDegree D) (a1_core_not_singlePocket CDsub.val j)).trans
                (hg.2.1.trans hGReq.1)),
            fun j hLp => (hSigLe.1 j).2 hLp |>.trans
              ((Finset.le_sup (f := fanDegree D) (a1_core_not_singlePocket CDsub.val j)).trans
                (hg.2.1.trans hGReq.2)),
            fun j => ?_⟩
          have hS := hSigLe.2 j
          cases hst : CDsub.val.step j with
          | directSSO _ => trivial
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
          | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
            rw [hst] at hS
            have htipIn : tip ∈ excisedPureShell D x := by
              have hP := hStepPocket j; rw [hst] at hP
              rwa [hEcSngEq] at hP
            have htipLe : fanDegree D tip ≤ DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x :=
              Finset.le_sup (f := fanDegree D) htipIn
            exact ⟨fun hNL => (hS.1 hNL).trans (htipLe.trans hTipHi),
                   fun hLp => ⟨(hS.2 hLp).trans (htipLe.trans (heTipLe.trans hGReq.2)),
                   fun _ _ => by have := (hS.2 hLp).trans (htipLe.trans hTipHi); omega⟩⟩
      have hIC := fun hIc => a1_d2_intCore_domain_and_dddOpt_closed hcache hbi hdB hB hsi hinit hSlOk
        D hT hm30 ec.E CDsub.val hMatch hGuardsCast ec.leafEq ha1Sl hIc
      have hD2Sl : 2 ≤ env.c.d := by rw [hdEq]; exact hd2Sl0
      have hD2Min : 2 ≤ cert.d → env.p.degDMin ≤ env.p.degCap := by
        intro _
        have hA1P := all_20_a1ParamGuards_ok pi
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkA1ShardParamGuard at hA1P
        have hBi := (allIdx_iff _ _).mp hA1P bi hbi
        simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
        have hSlP := (allIdx_iff _ _).mp hBi e.si hsi
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkA1SliceParamGuard at hSlP
        have hna : ((bun.slices.getD e.si default).a != 1) = false := by rw [ha1Sl]; rfl
        simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hSlP
        rcases hSlP.1.1.1.1.1.2 with hn | hle
        · exact absurd (by rwa [Array.getD_eq_getD_getElem?] at hd2Sl0) (by simpa using hn)
        · rw [hpEq]; exact hle
      have hTauCov := tauIntCovers_of_loc hbi hdB hB hsi
      have hPB : K4SliceParamBoundsA1 D cert ec.E env entries CDsub.val := {
        gLp_span := hGLpSpan
        core_g_le := hG3.1
        core_gLp_le := hG3.2.1
        reg_ok := fun hr => (hRegNe0 hr).elim
        singlePocket_bounds := fun j => by
          have hj := hG3.2.2 j
          revert hj; cases CDsub.val.step j <;> exact id
        deep_deg_bounds := fun v hv => by
          have hd4 := interior_degree_ge_four D (DeepSites_subset_interior D hv)
          refine ⟨?_, hCap4, hD2Min, ?_, fun h1 => by change env.c.d = 1 at h1; omega,
            fun h1 _ => by change env.c.d = 1 at h1; omega, ?_⟩
          · by_cases hgt : 4 < env.p.degDMin
            · exact a1_degMin_5_of_b17_e1_2_dge2 hcache hbi hdB hB hsi hinit D hT hm30 hMatch
                hd2Sl0 hgt v hv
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
        have hgMaxEq : env.p.gMax = (bun.slices.getD e.si default).gMax := congrArg (·.gMax) hpEq
        have hgLpEq : env.p.gLpMax = (bun.slices.getD e.si default).gLpMax := congrArg (·.gLpMax) hpEq
        have hG4M := (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hG4L := (a1FullProfile_common_pub ha1Sl hPrRaw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨?_, ?_⟩
        · unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
          cases hLp : (CDsub.val.core_sig j).isLp
          · simp only [Bool.false_eq_true, ↓reduceIte]; have := hG3.1 j hLp; omega
          · simp only [↓reduceIte]; have := hG3.2.1 j hLp; omega
        · have hSL := CDsub.val.step_len_ok j; have hS1 := hG3.2.2 j
          cases hst : CDsub.val.step j with
          | directSSO _ => dsimp only [K4CorridorStep.fanBnds, List.length_nil]; omega
          | singlePocket _ tipSig _ _ _ _ fanB _ =>
            rw [hst] at hSL hS1; dsimp only [K4CorridorStep.fanBnds]
            rw [hSL.1]; unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
            cases hLp : tipSig.isLp
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 := hS1.1 hLp; have h2 : min env.p.gMax env.p.s1gMax ≤ 4 := (Nat.min_le_left _ _).trans (by omega)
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

/-- Route any given `(x, E)` witness of `EmbeddedLeafInDoublePocketCase D` (preserving `x`
and `hx: x ∈ attachedLeafSites D`!) into `embeddedLeafLive10Table ++ embeddedLeafG4Table`
(`embeddedLeaf_routes_live_or_g4_excised` omits `x ∈ attachedLeafSites D` in its existential). -/
private theorem embeddedLeaf_pick_route_for_x
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hdGe2 : 2 ≤ deepCount D)
    (hE : EmbeddedLeafInDoublePocketCase D)
    {x : Fin D.m} (E : K4ExcisedComplex D (attachedLeafActiveB0 D x))
    (hPure : survivingPureShell D E = excisedPureShell D x)
    (hSng : survivingSinglePocketCount D E = singlePocketCount D + 1)
    (hDp : survivingDoublePocketCount D E = 0) :
    survivingSinglePocketSites D E = excisedPureShell D x ∧
    DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ gReqByB D.B ∧
    ∃ e ∈ (embeddedLeafLive10Table ++ embeddedLeafG4Table),
      excisedDomainPointWithTip D x ∈ e.box ∧
      (e ∈ embeddedLeafG4Table → ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4) := by
  have hK10 := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.embeddedLeaf_shellCount_ge_ten D hT hm30 hE
  have hsum := (residual_graph_conservation D hT).1
  have he2 : quadCapCount D = 0 := hE.2.1
  have ha1 : attachedLeafCount D = 1 := hE.2.2.1
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hSurvSngEq : survivingSinglePocketSites D E = excisedPureShell D x := by
    have hsub : survivingSinglePocketSites D E ⊆ survivingPureShell D E := Finset.filter_subset _ _
    have hcard : (survivingPureShell D E).card ≤ (survivingSinglePocketSites D E).card := by
      change (survivingPureShell D E).card ≤ survivingSinglePocketCount D E
      have hNoP3 := noP3_a1_of_m30 D hT hm30 E
      have hEmp : survivingDoublePocketEdges D E = ∅ := Finset.card_eq_zero.mp hDp
      have hPart := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_partition_of_maxDeg_le_one E hNoP3
      have hD0 : survivingDoublePocketSites D E = ∅ := by unfold survivingDoublePocketSites; rw [hEmp]; simp
      rw [survivingSinglePocketCount, hPart.1, hD0, Finset.union_empty]
    rw [← hPure]; exact Finset.eq_of_subset_of_card_le hsub hcard
  have heTipLe : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ gReqByB D.B :=
    Finset.sup_le fun s hs =>
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1).trans hg.1
  have hc1p_le : singlePocketCount D + 1 ≤ shellCount D := by
    rw [← hSng]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans
      ((DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E).trans (Finset.filter_subset _ _)))
  have hWit4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x = 4 →
      ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4 := by
    intro h4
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
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPointWithTip, excisedDomainPoint, extractDomainPoint, hm30]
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
  have hPair : ∀ {B K d e1 fHi fdL fdG : Nat},
      D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      dddFaceCount D ≤ fHi → maxCoreFanDegree D ≤ 4 →
      DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 4 →
      (⟨fdL, 0, mkK4RouteBoxG 30 B K d e1 0 1 0 K 0 0 0 fHi 0 4 0 3⟩ : FdSliceRouteEntry) ∈ embeddedLeafLive10Table →
      (⟨fdG, 0, mkK4RouteBoxG 30 B K d e1 0 1 1 K 0 0 0 fHi 0 4 4 4⟩ : FdSliceRouteEntry) ∈ embeddedLeafG4Table →
      ∃ e ∈ (embeddedLeafLive10Table ++ embeddedLeafG4Table),
        excisedDomainPointWithTip D x ∈ e.box ∧
        (e ∈ embeddedLeafG4Table → ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4) := by
    intro B K d e1 fHi fdL fdG hB hK hd he1 hfHi hgC hgT hL hG
    by_cases h4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x = 4
    · exact ⟨⟨fdG, 0, mkK4RouteBoxG 30 B K d e1 0 1 1 K 0 0 0 fHi 0 4 4 4⟩, List.mem_append_right _ hG,
        hMemMk hB hK hd he1 (by omega) hfHi hgC (by omega) hgT, fun _ => hWit4 h4⟩
    · have hNotG : (⟨fdL, 0, mkK4RouteBoxG 30 B K d e1 0 1 0 K 0 0 0 fHi 0 4 0 3⟩ : FdSliceRouteEntry) ∉ embeddedLeafG4Table := by
        have hCk : embeddedLeafLive10Table.all (fun a => !embeddedLeafG4Table.contains a) = true := by decide
        have := List.all_eq_true.mp hCk _ hL
        simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this
      exact ⟨⟨fdL, 0, mkK4RouteBoxG 30 B K d e1 0 1 0 K 0 0 0 fHi 0 4 0 3⟩, List.mem_append_left _ hL,
        hMemMk hB hK hd he1 (Nat.zero_le _) hfHi hgC (Nat.zero_le _) (by omega), fun h => absurd h hNotG⟩
  refine ⟨hSurvSngEq, heTipLe, ?_⟩
  rcases hE.1 with ⟨hB16, he1⟩ | ⟨hB17, he1Le2⟩ | ⟨hB18, he1⟩
  · have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 3 := by simpa [hB16, gReqByB] using heTipLe
    have hNoG : ∀ e ∈ embeddedLeafLive10Table, e ∉ embeddedLeafG4Table := fun e hL => by
      have hCk : embeddedLeafLive10Table.all (fun a => !embeddedLeafG4Table.contains a) = true := by decide
      have := List.all_eq_true.mp hCk e hL
      simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
    · exact ⟨⟨24, 0, mkK4RouteBoxG 30 16 12 2 0 0 1 0 12 0 0 0 0 0 3 0 3⟩,
        List.mem_append_left _ (by simp [embeddedLeafLive10Table]),
        hMemMk hB16 (by omega) hd he1 (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC3 (Nat.zero_le _) hgT3,
        fun h => absurd h (hNoG _ (by simp [embeddedLeafLive10Table]))⟩
    · exact ⟨⟨25, 0, mkK4RouteBoxG 30 16 11 3 0 0 1 0 11 0 0 0 1 0 3 0 3⟩,
        List.mem_append_left _ (by simp [embeddedLeafLive10Table]),
        hMemMk hB16 (by omega) hd he1 (Nat.zero_le _)
          (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC3 (Nat.zero_le _) hgT3,
        fun h => absurd h (hNoG _ (by simp [embeddedLeafLive10Table]))⟩
    · exact ⟨⟨26, 0, mkK4RouteBoxG 30 16 10 4 0 0 1 0 10 0 0 0 2 0 3 0 3⟩,
        List.mem_append_left _ (by simp [embeddedLeafLive10Table]),
        hMemMk hB16 (by omega) hd he1 (Nat.zero_le _)
          (by simpa [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar, hd] using hfMax) hgC3 (Nat.zero_le _) hgT3,
        fun h => absurd h (hNoG _ (by simp [embeddedLeafLive10Table]))⟩
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 4 := by simpa [hB17, gReqByB] using heTipLe
    rcases (show deepCount D = 2 ∨ deepCount D = 3 by omega) with hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
    · exact hPair (K := 11) (fdL := 44) (fdG := 214) hB17 (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 11) (fdL := 64) (fdG := 215) hB17 (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 11) (fdL := 102) (fdG := 216) hB17 (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 10) (fdL := 45) (fdG := 217) hB17 (by omega) hd he1 (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 10) (fdL := 65) (fdG := 218) hB17 (by omega) hd he1 (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
    · exact hPair (K := 10) (fdL := 103) (fdG := 219) hB17 (by omega) hd he1 (dddFaceCount_le_one_of_deepCount_eq_three D hd) hgC4 hgT4
        (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
    have hgT4 : DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.excisedMaxTipFanDegree D x ≤ 4 := by simpa [hB18, gReqByB] using heTipLe
    have hd : deepCount D = 2 := by omega
    exact hPair (K := 10) (fdL := 74) (fdG := 220) hB18 (by omega) hd he1 (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC4 hgT4
      (by simp [embeddedLeafLive10Table]) (by simp [embeddedLeafG4Table])

/-- **Final `#5 a1ExcisedClose` theorem** (no `hm30` hypothesis!):
kills all `15/25` `K ≤ 9` entries unconditionally via `OB3`, recovers
`EmbeddedLeafInDoublePocketCase D` directly from `hSng` + `hDp` + `hBox` + `hMem`,
routes `(x, E)` into `embeddedLeafLive10Table` (`10`) + `embeddedLeafG4Table` (`7`),
and closes all `17` entries via `k4_excised_live_or_g4_closed`. -/
theorem a1ExcisedClose_final (gaps : A1ExcisedFinalGaps) :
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
  obtain ⟨hSurvSng, heTipLe, e', he', hMem', hG4Wit⟩ :=
    embeddedLeaf_pick_route_for_x D hT hm30D hd2D hEmb E hPure hSng hDp
  exact k4_excised_live_or_g4_closed gaps D hT hm30D hEmb hx E hPure hSurvSng hSng hDp heTipLe he' hMem' hG4Wit

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
