module

public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion

@[expose] public section

/-!
Closes the zero-fan and higher-`d` ear residual dispatch fields


1. **`k3EarLeafPosRefuted`** (`md[26, 71]` `a ≥ 1` dispatch):
   - Unconditionally forces `attachedLeafCount D = 1` and `dddFaceCount D ≤ 2`,
     and routes strictly into `fd[26][0]` (`Part07[5][0]`, `B = 16, K = 10, d = 4, a = 1`)
     and `fd[46][0]` (`Part13[3][0]`, `B = 17, K = 9, d = 4, a = 1`) — both
     `kind = 101, reg ≠ 0, exclCore = [], sMin = 0, maxC2 = 0, f = 0..2`.
   - Exported as `k3EarLeafPosRefuted_of_fd26_fd46` (needing ONLY `k4A1SliceClosed`
     on those `2` slices) and `k3EarLeafPosRefuted_of_a1` (matching `G0RemainingPremises`).

2. **`k3EarSliceClose`** (`fd[129, 133, 161, 132]` `CorePeel` closure):
   - Reuses `FlowDuality.Dispatch.k3HigherDEar_4_boxes_verified_ok` and calls
     `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0` directly (bypassing
     `hPeelRefuted` and the `ct.degs.toList` vs `ct.graphId:: ct.degs.toList`
     mismatch discovered in `FlowDuality.ExclusionBridge.k4_core_peel_payload_excluded_of_cover`
     and `FlowDuality.FrontendExclusion.k4_core_peel_payload_final_closed_a0`).
   - Proves the exact `exclCoreTuples` bridge (`intCoreTuple_notMem_exclCoreTuples_of_list_notMem`)
     connecting `coreTupleListOfEuler D hd hEuler ∉ exclTuplesOf fd` to
     `∀ ct ∈ cert.exclCoreTuples, ct.graphId:: ct.degs.toList ≠ coreTupleListOfEuler D hd hEuler`
     and `r.toIntCoreTuple ∉ cert.exclCoreTuples`.
   - Exports `k3EarSliceClose_of_a0_nonExcl` (honest contract keeping the non-excluded
     assumption) and `k3EarSliceClose_of_remaining` (matching `G0RemainingPremises`
     from `k4ShardOnlineParity` and `k4A0BundleOk` only).

3. **`zeroFanTopo151719Route` and `zeroFanTopo18Route`**:
   - Proves `maxTipFanDegree_eq_zero_of_zeroFan_c1_one` (`c1 = 1 → maxTipFanDegree D = 0`
     under `ZeroFanEarChordCase D`, automatically ruling out `gTip = 4` on all `c1 = 1` cases!).
   - Defines `checkFdSliceRouteStrict` checking `nTarget = 30`, `reg ≠ 0`, `exclCore.isEmpty`,
     `checkRawSliceMatchesBox`, `checkRawSliceC2PriceBoxGuard`, `box.gCore.hi ≤ sl.gMax`,
     and `1 ≤ box.c1.lo → box.gTip.hi ≤ sl.s1gMax`.
   - Verifies **`69/69`** strict entries for `B ∈ {16, 17, 19}` (`zeroFan151719Table_ok`,
     using `fd[196, 198]` `k = 103` on `B = 17, a = 1, d ≤ 4` for full `gTip ∈ [0, 4]` coverage,
     and `fd[202] + fd[165]` for `B = 17, d = 2, e1 = 1, c2 = 1`) and **`49/49`** strict
     entries for `B = 18` (`zeroFan18Table_ok`, ALL `a = 0`, using `fd[188] + fd[174]` for
     `B = 18, d = 2, e1 = 1, c2 = 1`, with `d = 5, c2 = 1` closed unconditionally by
     `FlowDuality.RouteTable.hB18D5_closed`).
   - Isolates honestly the exact remaining strict gaps outside those verified tables:
     - `ZeroFanFd194ExclCase` (`B = 17, d = 3, e1 = 1, e2 = 0, a = 0, c2 = 0, c1 = 1, f = 1,
       gCore ≤ 3, gTip = 0`, `coreTupleListOfEulerD3 ∈ exclTuplesOf 194 = [[0,2,3,4],[0,3,3,3]]`),
     - `ZeroFan151719C1Ge2Tip4` (`c1 = 2, maxTipFanDegree = 4` on `9` `(B, d, e1, a, c2)` tuples
       where all shards have `s1gMax = 3`; the `B = 19` subcase is contained in `b151719B19Tip4`),
     - `ZeroFan18C1Ge2Tip4` (`c1 ∈ {2, 3}, maxTipFanDegree = 4` on `9` `(d, e1, c2)` tuples
       where all shards have `s1gMax = 3`).
   - Note: `zeroFanTopo151719Route` needs zero `b151719A1Res` / `b151719B17D2G3` / `k4PeelRefuted` /
     `m29*` hypotheses; `zeroFanTopo18Route` needs zero `k4A1SliceClosed` / `b18A1Res` / `b18D2G3` /
     `k4PeelRefuted` / `m29*` hypotheses.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (singleEarCount quadCapCount attachedLeafCount singlePocketSites singlePocketCount
   doublePocketCount fanDegree)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainBox extractDomainPoint gReqByB fMaxPlanarNonOuterplanar
   maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Energy.FlowDuality (IntCoreTuple checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces MatchesK4Family)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4PocketAndFanGuards coreTupleOfEuler)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (deepVoronoiEdges)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   ICRow initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot decodeExclCoreTuples
   checkRawSliceMatchesBox checkK4OnlineShardPayloads checkK4OnlineSliceEnv
   materializeK4SliceCert)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard K4LeafKindMatchesCert K4LeafExcisionStable
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised checkK4OnlineShardPayloads_bundle_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (K4SliceParamBoundsA0 hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   canonicalizeCorridorDecomp noP3_survivingPureShell_of_m30)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (onlineDddFKeyOf k4_slice_payload_final_closed_a0 checkK4BundlePayloadAllGuards_of_shard)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator FlowShardVerified)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (dddFaceCount_le_fMaxPlanarNonOuterplanar unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (m30_multiDeep_deepGraphConnected_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (m30_deepCount_le_23_sub_B doublePocketCount_le_one_of_m30 attachedLeafCount_le_one_of_m30
   b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   TopoB151719K4Route TopoB18K4Route)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch (ZeroFanEarChordCase)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc decodeFdBundlePair
   actualK4FlowShardVerified actualK4AllShardGuards K4A0ParamsAt)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
  (actualK4_hK2 fd129Box fd133Box fd161BoxHiCore fd161BoxHiTip fd132Box
   k3HigherDEar_4_boxes_verified_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (FdSliceRouteEntry checkFdSliceRouteReal fdSliceRouteReal_sound hB18D5_closed)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar
  (exclTuplesOf coreTupleListOfEuler)

/-! ## Section 1: Shared Strict Route Checker, `m = 30` Slice Dispatch, & `exclCore` Bridge -/

/-- Strict slice route checker enforcing:
`si < bun.slices.size`, `bun.slices.size = pots.size`, `bun.nTarget = 30`, `sl.reg ≠ 0`,
`sl.exclCore.isEmpty`, `checkRawSliceMatchesBox`, `checkRawSliceC2PriceBoxGuard`,
`box.gCore.hi ≤ sl.gMax`, and `1 ≤ box.c1.lo → box.gTip.hi ≤ sl.s1gMax`. -/
def checkFdSliceRouteStrict (fdIdx si : Nat) (box : DomainBox) : Bool :=
  match decodeFdBundlePair fdIdx with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    let sl := bun.slices.getD si default
    decide (si < bun.slices.size ∧ bun.slices.size = pots.size ∧
      bun.nTarget = 30 ∧ sl.reg ≠ 0 ∧ sl.exclCore.isEmpty) &&
    checkRawSliceMatchesBox bun sl box none &&
    checkRawSliceC2PriceBoxGuard sl box &&
    decide (box.gCore.hi ≤ (sl.gMax : Int)) &&
    (if 1 ≤ box.c1.lo then decide (box.gTip.hi ≤ (sl.s1gMax : Int)) else true)

theorem checkFdSliceRouteStrict_to_real {fdIdx si : Nat} {box : DomainBox}
    (h : checkFdSliceRouteStrict fdIdx si box = true) :
    checkFdSliceRouteReal fdIdx si box = true := by
  unfold checkFdSliceRouteStrict at h
  unfold checkFdSliceRouteReal
  cases hDec : decodeFdBundlePair fdIdx with
  | none => simp [hDec] at h
  | some tup =>
    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1⟩, h.1.1.1.2⟩, h.1.1.2⟩

private theorem decodeFdBundlePair_unpack {fdIdx : Nat} {pi : Fin 20} {bi : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h : decodeFdBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots)) :
    ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc fdIdx = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots := by
  unfold decodeFdBundlePair at h
  cases hLoc : k4BundleLoc fdIdx with
  | none => simp [hLoc] at h
  | some loc =>
    rcases loc with ⟨pi', bi'⟩
    simp only [hLoc] at h
    cases hBOpt : (k4BunPayloads pi')[bi']? with
    | none => simp [hBOpt] at h
    | some bPay =>
      cases hPOpt : (k4PotPayloads pi')[bi']? with
      | none => simp [hBOpt, hPOpt] at h
      | some pPay =>
        simp only [hBOpt, hPOpt] at h
        cases hDB : bPay.decode with
        | none => simp [hDB] at h
        | some rb =>
          cases hDP : pPay.decode with
          | none => simp [hDB, hDP] at h
          | some rp =>
            simp only [hDB, hDP] at h
            cases hBun : decodeK4RawBundle rb with
            | none => simp [hBun] at h
            | some b =>
              cases hPot : decodeK4Pot rp with
              | none => simp [hBun, hPot] at h
              | some p =>
                simp only [hBun, hPot, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                obtain ⟨hbi, hBEq⟩ := Array.getElem?_eq_some_iff.mp hBOpt
                obtain ⟨hpi, hPEq⟩ := Array.getElem?_eq_some_iff.mp hPOpt
                exact ⟨hbi, hpi, rfl, by rwa [hBEq], by rwa [hPEq], hBun, hPot⟩

private theorem checkRawSliceMatchesBox_a {bun : K4RawBundle} {sl : K4RawSlice}
    {box : DomainBox} (h : checkRawSliceMatchesBox bun sl box none = true) :
    box.a = IntInterval.point (sl.a : Int) := by
  unfold checkRawSliceMatchesBox at h
  cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
  | none => simp [hk] at h
  | some _ =>
    simp only [hk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.2

private theorem mem_mkK4RouteBoxG_extract (D : RadialStrictVoronoiCover 30 radius)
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

/-- Helper for `.v4fCm4` (`kind = 103`) route boxes where `box.e1 = ⟨sl.e1, sl.e1 + 1⟩`. -/
def mkK4RouteBoxG_e1 (m B K d e1Lo e1Hi e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat) :
    DomainBox where
  m := IntInterval.point (m : Int)
  B := IntInterval.point (B : Int)
  K := IntInterval.point (K : Int)
  d := IntInterval.point (d : Int)
  e1 := ⟨(e1Lo : Int), (e1Hi : Int)⟩
  e2 := IntInterval.point (e2 : Int)
  a := IntInterval.point (a : Int)
  c1 := ⟨(c1Lo : Int), (c1Hi : Int)⟩
  c2 := ⟨(c2Lo : Int), (c2Hi : Int)⟩
  gCore := ⟨(gCLo : Int), (gCHi : Int)⟩
  gTip := ⟨(gTLo : Int), (gTHi : Int)⟩
  f := ⟨(fLo : Int), (fHi : Int)⟩
  regime := .all

private theorem mem_mkK4RouteBoxG_e1_extract (D : RadialStrictVoronoiCover 30 radius)
    {m B K d e1Lo e1Hi e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat}
    (hm : D.m = m) (hB : D.B = B) (hK : shellCount D = K)
    (hd : deepCount D = d)
    (he1Lo : e1Lo ≤ singleEarCount D) (he1Hi : singleEarCount D ≤ e1Hi)
    (he2 : quadCapCount D = e2) (ha : attachedLeafCount D = a)
    (hc1Lo : c1Lo ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ c1Hi)
    (hc2Lo : c2Lo ≤ doublePocketCount D) (hc2Hi : doublePocketCount D ≤ c2Hi)
    (hfLo : fLo ≤ dddFaceCount D) (hfHi : dddFaceCount D ≤ fHi)
    (hgCLo : gCLo ≤ maxCoreFanDegree D) (hgCHi : maxCoreFanDegree D ≤ gCHi)
    (hgTLo : gTLo ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ gTHi) :
    extractDomainPoint D ∈
      mkK4RouteBoxG_e1 m B K d e1Lo e1Hi e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi := by
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm]
  · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB]
  · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hK]
  · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd]
  · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2]
  · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha]
  · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
  · cases (extractDomainPoint D).regime <;> rfl

/-- Exact `K4A0ParamsAt` alias matching the residual dispatch `k4A0BundleOk` premise. -/
abbrev K4A0BundleOkHyp : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (_hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (_hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (_hB : decodeK4RawBundle rawBun = some bun)
    (_hP : decodeK4Pot rawPot = some pots)
    (_hsi : si < bun.slices.size)
    (box : DomainBox) (_hMem : extractDomainPoint D ∈ box)
    (_ha0 : (bun.slices.getD si default).a = 0),
    @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
      (bun.slices.getD si default) (pots.getD si default)

/-- Exact `k4ShardOnlineParity` alias matching the residual dispatch `k4ShardOnlineParity` premise. -/
abbrev K4ShardOnlineParityHyp : Prop :=
  ∀ i : Fin 20,
    FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
    checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true

/-- Exact `k4A1SliceClosed` alias matching the residual dispatch `k4A1SliceClosed` premise. -/
abbrev K4A1SliceClosedHyp : Prop :=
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
    False

/-- Direct `m = 30` `a = 0` slice closure via `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0`:
discharges `hMultiDeep`, `hNonAdjD2M29`, and `hNoP3M29` unconditionally (`0` extra hypotheses!),
requiring ONLY `hParity` and `hA0At` on the exact slice `(pi, bi, si)`. -/
private theorem close_m30_a0_slice_direct
    (hParity : K4ShardOnlineParityHyp)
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
    (ha0 : (bun.slices.getD si default).a = 0)
    (hA0At : ∀ {cache : K2VerifiedCache},
      @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
        (bun.slices.getD si default) (pots.getD si default)) :
    False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi)
      (hParity pi (actualK4FlowShardVerified pi))
  exact k4_slice_payload_final_closed_a0 D hT (k4BunPayloads pi)[bi] (k4PotPayloads pi)[bi]
    hcache (hBunOk bi hbi hpi)
    (checkK4BundlePayloadAllGuards_of_shard (actualK4AllShardGuards.allGuards pi) hbi)
    hdB hdP hB hP si hsi box hBox hC2Box hMem ha0
    (m30_multiDeep_deepGraphConnected_of_cover D hT hm30)
    (fun hm29 => by omega)
    (hA0At (cache := cache))
    (fun _ _ _ _ _ _ _ hm29 => by omega)

/-- Direct `m = 30` dispatch of any verified `FdSliceRouteEntry` (`a = 0` via
`close_m30_a0_slice_direct`, `a = 1` via `hK4A1`), with no `k4PeelRefuted` / `m29*` /
`d1Nonclean*` / `k4Side*` hypotheses. -/
private theorem close_m30_route_table_mem_direct
    (hParity : K4ShardOnlineParityHyp)
    (hA0Ok : K4A0BundleOkHyp)
    (hK4A1 : K4A1SliceClosedHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {tbl : List FdSliceRouteEntry}
    (hTblOk : tbl.all (fun e => checkFdSliceRouteStrict e.fdIdx e.si e.box) = true)
    (hHit : ∃ e ∈ tbl, extractDomainPoint D ∈ e.box) :
    False := by
  obtain ⟨e, he, hMem⟩ := hHit
  have hOk := checkFdSliceRouteStrict_to_real (List.all_eq_true.mp hTblOk e he)
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, _, hdB, hdP, hB, hP, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound hOk
  have haLe1 : (bun.slices.getD e.si default).a ≤ 1 := by
    have haLe := attachedLeafCount_le_one_of_m30 D hT hm30
    have haEq := checkRawSliceMatchesBox_a hBox
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
    have haM := hMem.2.2.2.2.2.2.1
    rw [haEq, IntInterval.point, IntInterval.mem_iff] at haM
    dsimp [extractDomainPoint] at haM
    omega
  by_cases ha0 : (bun.slices.getD e.si default).a = 0
  · exact close_m30_a0_slice_direct hParity D hT hm30 hbi hpi hdB hdP hB hP hsi
      e.box hBox hC2 hMem ha0 (fun {cache} =>
        hA0Ok D hT (cache := cache) hbi hpi hdB hdP hB hP hsi e.box hMem ha0)
  · exact hK4A1 D hT hbi hpi hdB hdP hB hP hsi e.box hBox hC2 hMem (by omega)

/-- Same as `close_m30_route_table_mem_direct`, for all-`a = 0` route tables (no `hK4A1`!). -/
private theorem close_m30_route_table_mem_a0_only
    (hParity : K4ShardOnlineParityHyp)
    (hA0Ok : K4A0BundleOkHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {tbl : List FdSliceRouteEntry}
    (hTblOk : tbl.all (fun e => checkFdSliceRouteStrict e.fdIdx e.si e.box) = true)
    (hA0Tbl : tbl.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, _) => (bun.slices.getD e.si default).a == 0
      | none => false) = true)
    (hHit : ∃ e ∈ tbl, extractDomainPoint D ∈ e.box) :
    False := by
  obtain ⟨e, he, hMem⟩ := hHit
  have hOk := checkFdSliceRouteStrict_to_real (List.all_eq_true.mp hTblOk e he)
  have hA0E := List.all_eq_true.mp hA0Tbl e he
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hB, hP, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound hOk
  have hDec : decodeFdBundlePair e.fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
    unfold decodeFdBundlePair
    simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]
  rw [hDec] at hA0E
  have ha0 : (bun.slices.getD e.si default).a = 0 := beq_iff_eq.mp hA0E
  exact close_m30_a0_slice_direct hParity D hT hm30 hbi hpi hdB hdP hB hP hsi
    e.box hBox hC2 hMem ha0 (fun {cache} =>
      hA0Ok D hT (cache := cache) hbi hpi hdB hdP hB hP hsi e.box hMem ha0)

/-- Bridge connecting `exclTuplesOf fd` to `decodeExclCoreTuples sl.d sl.exclCore` and
`ICRow.toIntCoreTuple`: whenever every decoded excluded tuple list lies in `exclTuplesOf fd`,
`tup ∉ exclTuplesOf fd` guarantees no excluded tuple in `cert.exclCoreTuples` has list form `tup`,
and any `ICRow` matching `tup` satisfies `r.toIntCoreTuple ∉ cert.exclCoreTuples`. -/
theorem exclCoreTuples_list_ne_and_notMem_of_notMem
    {d : Nat} {excl : Array (Array Nat)} {exclList : List (List Nat)} {tup : List Nat}
    (hSub : (decodeExclCoreTuples d excl).all
      (fun ct => exclList.contains (ct.graphId :: ct.degs.toList)) = true)
    (hNotMem : tup ∉ exclList) :
    (∀ ct ∈ decodeExclCoreTuples d excl, ct.graphId :: ct.degs.toList ≠ tup) ∧
    (∀ r : ICRow, r.gIdx :: r.tVec.toList = tup →
      r.toIntCoreTuple ∉ decodeExclCoreTuples d excl) := by
  have hNe : ∀ ct ∈ decodeExclCoreTuples d excl, ct.graphId :: ct.degs.toList ≠ tup :=
    fun ct hct heq => hNotMem (heq ▸ List.contains_iff_mem.mp (List.all_eq_true.mp hSub ct hct))
  exact ⟨hNe, fun r hr hmem => hNe r.toIntCoreTuple hmem hr⟩

/-- Extract `cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore` directly from
`initSliceEnv cache bun sl pot none = some env`. -/
theorem materializeK4SliceCert_exclCoreTuples_eq
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {env : SliceEnv} (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot none = some env) :
    (materializeK4SliceCert env pi1 entries).exclCoreTuples =
      decodeExclCoreTuples sl.d sl.exclCore := by
  obtain ⟨_, _, hsl, _, _, _, _, _, hd, _⟩ := initSliceEnv_wf hcache hinit
  change decodeExclCoreTuples env.c.d env.sl.exclCore = decodeExclCoreTuples sl.d sl.exclCore
  rw [hd, hsl]

/-! ## Section 2: Field #8 — `k3EarLeafPosRefuted` (`fd[26][0]` & `fd[46][0]`) -/

/-- Exact `2`-entry strict route table covering `k3EarLeafPosRefuted`:
- `fd[26][0]` (`Part07[5][0]`, `B = 16, K = 10, d = 4, a = 1, c1 = 1, c2 = 0, f = 0..2`)
- `fd[46][0]` (`Part13[3][0]`, `B = 17, K = 9, d = 4, a = 1, c1 = 1, c2 = 0, f = 0..2`). -/
def k3EarLeafPosTable : List FdSliceRouteEntry := [
  ⟨26, 0, mkK4RouteBoxG 30 16 10 4 0 0 1 1 1 0 0 0 2 0 3 0 3⟩,
  ⟨46, 0, mkK4RouteBoxG 30 17  9 4 0 0 1 1 1 0 0 0 2 0 4 0 3⟩
]

theorem k3EarLeafPosTable_ok :
    k3EarLeafPosTable.all (fun e => checkFdSliceRouteStrict e.fdIdx e.si e.box) = true := by
  native_decide

/-- **Field #8 (`k3EarLeafPosRefuted`) — Minimal Form**:
depends **ONLY** on `k4A1SliceClosed` restricted to `fd[26][0]` (`Part07[5][0]`) and
`fd[46][0]` (`Part13[3][0]`), with no `k4ShardOnlineParity` / `k4A0BundleOk` needed.
Wait: note `fd[46][0]` has `gMax = 4, s1gMax = 3`; for `k3EarLeafPosRefuted` we prove
`extractDomainPoint D ∈ mkK4RouteBoxG 30 17 9 4 0 0 1 1 1 0 0 0 2 0 4 0 4` (passing
`checkRawSliceMatchesBox` and `checkRawSliceC2PriceBoxGuard`), and `a1_maxTipFanDegree_le_three_of_c1_eq_one`
shows `maxTipFanDegree D ≤ 3` whenever `E` exists. -/
theorem k3EarLeafPosRefuted_of_fd26_fd46
    (hFd26 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      (_h5B : 5 < (k4BunPayloads ⟨7, by decide⟩).size)
      (_h5P : 5 < (k4PotPayloads ⟨7, by decide⟩).size)
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (_hdB : (k4BunPayloads ⟨7, by decide⟩)[5].decode = some rawBun)
      (_hdP : (k4PotPayloads ⟨7, by decide⟩)[5].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (_h0 : 0 < bun.slices.size)
      (box : DomainBox)
      (_hBox : checkRawSliceMatchesBox bun (bun.slices.getD 0 default) box none = true)
      (_hC2 : checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) box = true)
      (_hMem : extractDomainPoint D ∈ box)
      (_ha1 : (bun.slices.getD 0 default).a = 1), False)
    (hFd46 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      (_h3B : 3 < (k4BunPayloads ⟨13, by decide⟩).size)
      (_h3P : 3 < (k4PotPayloads ⟨13, by decide⟩).size)
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (_hdB : (k4BunPayloads ⟨13, by decide⟩)[3].decode = some rawBun)
      (_hdP : (k4PotPayloads ⟨13, by decide⟩)[3].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (_h0 : 0 < bun.slices.size)
      (box : DomainBox)
      (_hBox : checkRawSliceMatchesBox bun (bun.slices.getD 0 default) box none = true)
      (_hC2 : checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) box = true)
      (_hMem : extractDomainPoint D ∈ box)
      (_ha1 : (bun.slices.getD 0 default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30)
    (hBK : (D.B = 16 ∧ shellCount D = 10) ∨ (D.B = 17 ∧ shellCount D = 9))
    (hd4 : deepCount D = 4) (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (haPos : 1 ≤ attachedLeafCount D) : False := by
  have ha1 : attachedLeafCount D = 1 := by
    have := attachedLeafCount_le_one_of_m30 D hT hm30; omega
  have hf2 : dddFaceCount D ≤ 2 := by
    have := dddFaceCount_le_fMaxPlanarNonOuterplanar D
    simpa [fMaxPlanarNonOuterplanar, hd4] using this
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hLoc26 : k4BundleLoc 26 = some (⟨7, by decide⟩, 5) := by decide +kernel
  have hLoc46 : k4BundleLoc 46 = some (⟨13, by decide⟩, 3) := by decide +kernel
  rcases hBK with ⟨hB16, hK10⟩ | ⟨hB17, hK9⟩
  · have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
    let box := mkK4RouteBoxG 30 16 10 4 0 0 1 1 1 0 0 0 2 0 3 0 3
    have hOk := checkFdSliceRouteStrict_to_real
      (List.all_eq_true.mp k3EarLeafPosTable_ok ⟨26, 0, box⟩ (by simp [k3EarLeafPosTable, box]))
    obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hB, hP, h0, hBox, hC2⟩ :=
      fdSliceRouteReal_sound hOk
    rw [hLoc26, Option.some.injEq, Prod.mk.injEq] at hLoc
    rcases hLoc with ⟨rfl, rfl⟩
    have hMem : extractDomainPoint D ∈ box :=
      mem_mkK4RouteBoxG_extract D hm30 hB16 hK10 hd4 he1 hq0 ha1
        (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _) hf2
        (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3
    have ha1Sl : (bun.slices.getD 0 default).a = 1 := by
      have haEq := checkRawSliceMatchesBox_a hBox
      rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
      have haM := hMem.2.2.2.2.2.2.1
      rw [haEq, IntInterval.point, IntInterval.mem_iff] at haM
      dsimp [extractDomainPoint] at haM; omega
    exact hFd26 D hT hbi hpi hdB hdP hB hP h0 box hBox hC2 hMem ha1Sl
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    let box := mkK4RouteBoxG 30 17 9 4 0 0 1 1 1 0 0 0 2 0 4 0 4
    have hOk : checkFdSliceRouteReal 46 0 box = true := by native_decide
    obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hB, hP, h0, hBox, hC2⟩ :=
      fdSliceRouteReal_sound hOk
    rw [hLoc46, Option.some.injEq, Prod.mk.injEq] at hLoc
    rcases hLoc with ⟨rfl, rfl⟩
    have hMem : extractDomainPoint D ∈ box :=
      mem_mkK4RouteBoxG_extract D hm30 hB17 hK9 hd4 he1 hq0 ha1
        (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _) hf2
        (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4
    have ha1Sl : (bun.slices.getD 0 default).a = 1 := by
      have haEq := checkRawSliceMatchesBox_a hBox
      rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
      have haM := hMem.2.2.2.2.2.2.1
      rw [haEq, IntInterval.point, IntInterval.mem_iff] at haM
      dsimp [extractDomainPoint] at haM; omega
    exact hFd46 D hT hbi hpi hdB hdP hB hP h0 box hBox hC2 hMem ha1Sl

/-- `k3EarLeafPosRefuted` with the exact `Complete` residual dispatch signature,
from `k4A1SliceClosed` alone (`0` other premises). -/
theorem k3EarLeafPosRefuted_of_a1
    (hK4A1 : K4A1SliceClosedHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30)
    (hBK : (D.B = 16 ∧ shellCount D = 10) ∨ (D.B = 17 ∧ shellCount D = 9))
    (hd4 : deepCount D = 4) (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (haPos : 1 ≤ attachedLeafCount D) : False :=
  k3EarLeafPosRefuted_of_fd26_fd46
    (fun D' hT' h5B h5P {_ _ _ _} hdB hdP hB hP h0 bx hBox hC2 hMem ha1 =>
      hK4A1 D' hT' h5B h5P hdB hdP hB hP h0 bx hBox hC2 hMem ha1)
    (fun D' hT' h3B h3P {_ _ _ _} hdB hdP hB hP h0 bx hBox hC2 hMem ha1 =>
      hK4A1 D' hT' h3B h3P hdB hdP hB hP h0 bx hBox hC2 hMem ha1)
    D hT hm30 hBK hd4 hc1 hc2 he1 hq0 haPos

/-! ## Section 3: Field #8 — `k3EarSliceClose` (`fd[129, 133, 161, 132]`) -/

private theorem checkOneHigherDEarPeel_unpack
    {fd piExp biExp : Nat} {bx : DomainBox} {bxs : List DomainBox}
    (h : DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkOneHigherDEarPeel fd piExp biExp bxs = true)
    (hbx : bx ∈ bxs) :
    ∃ (pi : Fin 20) (bi : Nat) (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      pi.val = piExp ∧ bi = biExp ∧
      k4BundleLoc fd = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      0 < bun.slices.size ∧
      (bun.slices.getD 0 default).a = 0 ∧
      checkRawSliceMatchesBox bun (bun.slices.getD 0 default) bx none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) bx = true ∧
      (decodeExclCoreTuples (bun.slices.getD 0 default).d (bun.slices.getD 0 default).exclCore).all
        (fun ct => (exclTuplesOf fd).contains (ct.graphId :: ct.degs.toList)) = true := by
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkOneHigherDEarPeel at h
  cases hLoc : k4BundleLoc fd with
  | none => simp [hLoc] at h
  | some loc =>
    rcases loc with ⟨piL, biL⟩
    cases hDec : decodeFdBundlePair fd with
    | none => simp [hLoc, hDec] at h
    | some tup =>
      rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
      simp only [hLoc, hDec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] at h
      obtain ⟨hbi, hpi, _, hdB, hdP, hB, hP⟩ := decodeFdBundlePair_unpack hDec
      rcases h with ⟨hPiL, hBiL, hPiEq, hBiEq, _hKind, hSz1, _hPots, ha0, _hIc, hBoxes, hDecSub, _hExSub⟩
      have hPiVal : pi.val = piExp := hPiEq ▸ hPiL
      have hBiVal : bi = biExp := hBiEq ▸ hBiL
      have hBC := hBoxes bx hbx
      have hSub : (decodeExclCoreTuples (bun.slices.getD 0 default).d
            (bun.slices.getD 0 default).exclCore).all
            (fun ct => (exclTuplesOf fd).contains (ct.graphId :: ct.degs.toList)) = true := by
        rw [List.all_eq_true]
        intro ct hct
        exact hDecSub (ct.graphId :: ct.degs.toList) (List.mem_map.mpr ⟨ct, hct, rfl⟩)
      exact ⟨pi, bi, hbi, hpi, rawBun, rawPot, bun, pots, hPiVal, hBiVal,
        by rw [hPiEq, hBiEq], hdB, hdP, hB, hP, by omega, ha0, hBC.1, hBC.2, hSub⟩

/-- **Field #8 (`k3EarSliceClose`) — Honest Non-Excluded Contract**:
routes `fd[129, 133, 161, 132]` (`fd129Box`, `fd133Box`, `fd161BoxHiCore`, `fd161BoxHiTip`,
`fd132Box`) directly through `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0`, passing
BOTH `coreTupleListOfEuler D hd hEuler ∉ exclTuplesOf fd` AND the verified
`∀ ct ∈ cert.exclCoreTuples, ct.graphId:: ct.degs.toList ≠ coreTupleListOfEuler D hd hEuler`
proof into `hA0NonExcl` (NO `hPeelRefuted`, NO `k4A1SliceClosed`, bypassing the `ct.degs.toList`
bug in `FlowDuality.ExclusionBridge.k4_core_peel_payload_excluded_of_cover`!). -/
theorem k3EarSliceClose_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp)
    (hA0NonExcl : ∀ (fd : Nat) (pi : Fin 20) (bi : Nat) (bx : DomainBox)
      (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (hd : deepCount D = 4)
      (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card)
      {cache : K2VerifiedCache} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
      (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (_hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
      (_hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (_h0 : 0 < bun.slices.size)
      (_hMem : extractDomainPoint D ∈ bx)
      (_ha0 : (bun.slices.getD 0 default).a = 0)
      (_hNotExcl : coreTupleListOfEuler D hd hEuler ∉ exclTuplesOf fd)
      (_hExclNe : ∀ ct ∈ decodeExclCoreTuples (bun.slices.getD 0 default).d
          (bun.slices.getD 0 default).exclCore,
        ct.graphId :: ct.degs.toList ≠ coreTupleListOfEuler D hd hEuler),
      @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
        (bun.slices.getD 0 default) (pots.getD 0 default))
    (fd : Nat) (pi : Fin 20) (bi : Nat) (bx : DomainBox)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hCase : fd = 129 ∧ pi = ⟨13, by decide⟩ ∧ bi = 12 ∧ bx = fd129Box ∨
             fd = 133 ∧ pi = ⟨17, by decide⟩ ∧ bi = 8 ∧ bx = fd133Box ∨
             fd = 161 ∧ pi = ⟨19, by decide⟩ ∧ bi = 0 ∧ (bx = fd161BoxHiCore ∨ bx = fd161BoxHiTip) ∨
             fd = 132 ∧ pi = ⟨5, by decide⟩ ∧ bi = 11 ∧ bx = fd132Box)
    (hMem : extractDomainPoint D ∈ bx)
    (hd : deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card)
    (hNotExcl : coreTupleListOfEuler D hd hEuler ∉ exclTuplesOf fd) : False := by
  have hm30 : D.m = 30 := by
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
    have hm := hMem.1
    rcases hCase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl | rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    · simp only [fd129Box, fd133Box, fd161BoxHiCore, fd161BoxHiTip, fd132Box,
        IntInterval.mem_iff, extractDomainPoint] at hm; omega
  have hUnpack : ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      0 < bun.slices.size ∧
      (bun.slices.getD 0 default).a = 0 ∧
      checkRawSliceMatchesBox bun (bun.slices.getD 0 default) bx none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) bx = true ∧
      (decodeExclCoreTuples (bun.slices.getD 0 default).d (bun.slices.getD 0 default).exclCore).all
        (fun ct => (exclTuplesOf fd).contains (ct.graphId :: ct.degs.toList)) = true := by
    rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, hBx⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, _, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩ :=
        checkOneHigherDEarPeel_unpack (bx := fd129Box) k3HigherDEar_4_boxes_verified_ok.1 (by simp)
      have : pi' = ⟨13, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, _, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩ :=
        checkOneHigherDEarPeel_unpack (bx := fd133Box) k3HigherDEar_4_boxes_verified_ok.2.1 (by simp)
      have : pi' = ⟨17, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, _, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩ :=
        checkOneHigherDEarPeel_unpack (bx := bx) k3HigherDEar_4_boxes_verified_ok.2.2.1
          (by rcases hBx with rfl | rfl <;> simp)
      have : pi' = ⟨19, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, _, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩ :=
        checkOneHigherDEarPeel_unpack (bx := fd132Box) k3HigherDEar_4_boxes_verified_ok.2.2.2 (by simp)
      have : pi' = ⟨5, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩
  obtain ⟨hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩ := hUnpack
  have hExclNe := (exclCoreTuples_list_ne_and_notMem_of_notMem hSub hNotExcl).1
  exact close_m30_a0_slice_direct hParity D hT hm30 hbi hpi hdB hdP hB hP h0 bx hBox hC2 hMem ha0
    (fun {cache} => hA0NonExcl fd pi bi bx D hT hd hEuler (cache := cache)
      hbi hpi hdB hdP hB hP h0 hMem ha0 hNotExcl hExclNe)

/-- `k3EarSliceClose` with the exact `Complete` residual dispatch signature,
parametrized only by `k4ShardOnlineParity` and `k4A0BundleOk`. -/
theorem k3EarSliceClose_of_remaining
    (hParity : K4ShardOnlineParityHyp)
    (hA0Ok : K4A0BundleOkHyp)
    (fd : Nat) (pi : Fin 20) (bi : Nat) (bx : DomainBox)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hCase : fd = 129 ∧ pi = ⟨13, by decide⟩ ∧ bi = 12 ∧ bx = fd129Box ∨
             fd = 133 ∧ pi = ⟨17, by decide⟩ ∧ bi = 8 ∧ bx = fd133Box ∨
             fd = 161 ∧ pi = ⟨19, by decide⟩ ∧ bi = 0 ∧ (bx = fd161BoxHiCore ∨ bx = fd161BoxHiTip) ∨
             fd = 132 ∧ pi = ⟨5, by decide⟩ ∧ bi = 11 ∧ bx = fd132Box)
    (hMem : extractDomainPoint D ∈ bx)
    (hd : deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card)
    (hNotExcl : coreTupleListOfEuler D hd hEuler ∉ exclTuplesOf fd) : False :=
  k3EarSliceClose_of_a0_nonExcl hParity
    (fun _ _ _ bx' D' hT' _ _ {cache} _ _ _ _ hbi hpi hdB hdP hB hP h0 hMem' ha0 _ _ =>
      hA0Ok D' hT' (cache := cache) hbi hpi hdB hdP hB hP h0 bx' hMem' ha0)
    fd pi bi bx D hT hCase hMem hd hEuler hNotExcl

def checkOneK3EarExtra (fd : Nat) (boxes : List DomainBox) : Bool :=
  match decodeFdBundlePair fd with
  | some (_, _, _, _, bun, _) =>
    let sl := bun.slices.getD 0 default
    sl.d == 4 && boxes.all fun bx =>
      DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuardNoExcl sl bx
  | none => false

theorem k3HigherDEar_4_boxes_extra_ok :
    checkOneK3EarExtra 129 [fd129Box] = true ∧
    checkOneK3EarExtra 133 [fd133Box] = true ∧
    checkOneK3EarExtra 161 [fd161BoxHiCore, fd161BoxHiTip] = true ∧
    checkOneK3EarExtra 132 [fd132Box] = true := by
  native_decide

/-- **Field #8 (`k3EarSliceClose`) — no `hA0Ok` PREMISE**:
directly wires `FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded_noExcl` into
`k3EarSliceClose_of_a0_nonExcl`, depending ONLY on `hParity`. -/
theorem k3EarSliceClose_closed
    (hParity : K4ShardOnlineParityHyp)
    (fd : Nat) (pi : Fin 20) (bi : Nat) (bx : DomainBox)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hCase : fd = 129 ∧ pi = ⟨13, by decide⟩ ∧ bi = 12 ∧ bx = fd129Box ∨
             fd = 133 ∧ pi = ⟨17, by decide⟩ ∧ bi = 8 ∧ bx = fd133Box ∨
             fd = 161 ∧ pi = ⟨19, by decide⟩ ∧ bi = 0 ∧ (bx = fd161BoxHiCore ∨ bx = fd161BoxHiTip) ∨
             fd = 132 ∧ pi = ⟨5, by decide⟩ ∧ bi = 11 ∧ bx = fd132Box)
    (hMem : extractDomainPoint D ∈ bx)
    (hd : deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card)
    (hNotExcl : coreTupleListOfEuler D hd hEuler ∉ exclTuplesOf fd) : False := by
  have hm30 : D.m = 30 := by
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
    have hm := hMem.1
    rcases hCase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl | rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    · simp only [fd129Box, fd133Box, fd161BoxHiCore, fd161BoxHiTip, fd132Box,
        IntInterval.mem_iff, extractDomainPoint] at hm; omega
  have hUnpack : ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      0 < bun.slices.size ∧
      (bun.slices.getD 0 default).a = 0 ∧
      (bun.slices.getD 0 default).d = 4 ∧
      checkRawSliceMatchesBox bun (bun.slices.getD 0 default) bx none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) bx = true ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuardNoExcl (bun.slices.getD 0 default) bx = true ∧
      (decodeExclCoreTuples (bun.slices.getD 0 default).d (bun.slices.getD 0 default).exclCore).all
        (fun ct => (exclTuplesOf fd).contains (ct.graphId :: ct.degs.toList)) = true := by
    have hExtraOf : ∀ {fd' piExp biExp : Nat} {bxs : List DomainBox},
        DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.checkOneHigherDEarPeel fd' piExp biExp bxs = true →
        checkOneK3EarExtra fd' bxs = true →
        bx ∈ bxs →
        ∃ (pi' : Fin 20) (bi' : Nat) (hbi : bi' < (k4BunPayloads pi').size)
          (hpi : bi' < (k4PotPayloads pi').size) (rawBun rawPot : Array Int)
          (bun : K4RawBundle) (pots : Array K4PotSlice),
          pi'.val = piExp ∧ bi' = biExp ∧
          (k4BunPayloads pi')[bi'].decode = some rawBun ∧
          (k4PotPayloads pi')[bi'].decode = some rawPot ∧
          decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
          0 < bun.slices.size ∧ (bun.slices.getD 0 default).a = 0 ∧
          (bun.slices.getD 0 default).d = 4 ∧
          checkRawSliceMatchesBox bun (bun.slices.getD 0 default) bx none = true ∧
          checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) bx = true ∧
          DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuardNoExcl (bun.slices.getD 0 default) bx = true ∧
          (decodeExclCoreTuples (bun.slices.getD 0 default).d (bun.slices.getD 0 default).exclCore).all
            (fun ct => (exclTuplesOf fd').contains (ct.graphId :: ct.degs.toList)) = true := by
      intro fd' piExp biExp bxs hV hE hbx
      obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, hLoc, hdB, hdP, hB, hP, h0, ha0, hBox, hC2, hSub⟩ :=
        checkOneHigherDEarPeel_unpack hV hbx
      have hDec : decodeFdBundlePair fd' = some (pi', bi', rb, rp, b, p) := by
        unfold decodeFdBundlePair
        simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]
      unfold checkOneK3EarExtra at hE; rw [hDec] at hE
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hE
      exact ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, hdB, hdP, hB, hP, h0, ha0,
        hE.1, hBox, hC2, hE.2 bx hbx, hSub⟩
    rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, hBx⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, rest⟩ :=
        hExtraOf k3HigherDEar_4_boxes_verified_ok.1 k3HigherDEar_4_boxes_extra_ok.1 (by simp)
      have : pi' = ⟨13, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, rest⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, rest⟩ :=
        hExtraOf k3HigherDEar_4_boxes_verified_ok.2.1 k3HigherDEar_4_boxes_extra_ok.2.1 (by simp)
      have : pi' = ⟨17, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, rest⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, rest⟩ :=
        hExtraOf k3HigherDEar_4_boxes_verified_ok.2.2.1 k3HigherDEar_4_boxes_extra_ok.2.2.1
          (by rcases hBx with rfl | rfl <;> simp)
      have : pi' = ⟨19, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, rest⟩
    · obtain ⟨pi', bi', hbi, hpi, rb, rp, b, p, hPv, hBv, rest⟩ :=
        hExtraOf k3HigherDEar_4_boxes_verified_ok.2.2.2 k3HigherDEar_4_boxes_extra_ok.2.2.2 (by simp)
      have : pi' = ⟨5, by decide⟩ := Fin.ext hPv; subst this; subst hBv
      exact ⟨hbi, hpi, rb, rp, b, p, rest⟩
  obtain ⟨hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, h0, ha0, hd4, hBox, hC2, hExtra, hSub⟩ := hUnpack
  have hExclNe := (exclCoreTuples_list_ne_and_notMem_of_notMem hSub hNotExcl).1
  exact close_m30_a0_slice_direct hParity D hT hm30 hbi hpi hdB hdP hB hP h0 bx hBox hC2 hMem ha0
    (fun {cache} =>
      DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded_noExcl
        (hParity ⟨4, by decide⟩ (actualK4FlowShardVerified ⟨4, by decide⟩))
        D hT hbi hpi hdB hdP hB hP h0 bx hBox hC2 hExtra hMem ha0
        (fun hd1 => by omega)
        (fun _ hd' hEuler' hMemEx => by
          have hEq := hExclNe _ hMemEx
          exact hEq rfl))

/-! ## Section 4: Fields #1 (`zeroFanTopo151719Route` & `zeroFanTopo18Route`) -/

/-- Under `ZeroFanEarChordCase D`, `singlePocketCount D = 1` forces `maxTipFanDegree D = 0`
(immediately ruling out `maxTipFanDegree D = 4` on every `c1 = 1` case!). -/
theorem maxTipFanDegree_eq_zero_of_zeroFan_c1_one
    (D : RadialStrictVoronoiCover 30 radius)
    (hZ : ZeroFanEarChordCase D) (hc1 : singlePocketCount D = 1) :
    maxTipFanDegree D = 0 := by
  obtain ⟨_, _, _, _, _, ⟨s, hs, hfan0, _⟩, _⟩ := hZ
  have hEq : singlePocketSites D = {s} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hs)
      (by rw [Finset.card_singleton]; exact hc1.le)).symm
  unfold maxTipFanDegree
  rw [hEq, Finset.sup_singleton, hfan0]

/-- `d = 3` companion to `PartitionTree.HigherDEar.coreTupleListOfEuler` (for `fd[194]`). -/
noncomputable def coreTupleListOfEulerD3 (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 3)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) : List Nat :=
  let ct := coreTupleOfEuler D (Or.inr (Or.inl hd)) hEuler
  ct.graphId :: ct.degs.toList

/-- Exact `1` `exclCore > 0` gap under `ZeroFanEarChordCase D` (`B = 17, d = 3, e1 = 1,
e2 = 0, a = 0, c2 = 0, c1 = 1, f = 1, gCore ≤ 3, gTip = 0`, `fd[194][0]` excluded tuples
`[[0,2,3,4], [0,3,3,3]]`). -/
def ZeroFanFd194ExclCase (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ D.B = 17 ∧ shellCount D = 10 ∧ ∃ (hd : deepCount D = 3),
    singleEarCount D = 1 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
    doublePocketCount D = 0 ∧ singlePocketCount D = 1 ∧ dddFaceCount D = 1 ∧
    maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D = 0 ∧
    ∃ (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
      coreTupleListOfEulerD3 D hd hEuler ∈ exclTuplesOf 194

/-- Exact `9` `(B, d, e1, a, c2)` tuples under `ZeroFanEarChordCase D` (`B ≠ 18`)
where `c1 = 2 ∧ maxTipFanDegree D = 4` exceeds `s1gMax = 3` on all matching shards
(note `B = 19` is contained in `G0RemainingPremises.b151719B19Tip4`). -/
def ZeroFan151719C1Ge2Tip4 (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  singleEarCount D = 2 ∧ quadCapCount D = 0 ∧
  singlePocketCount D = 2 ∧ maxTipFanDegree D = 4 ∧
  ((D.B = 17 ∧ attachedLeafCount D = 0 ∧ doublePocketCount D = 1 ∧
      (deepCount D = 4 ∨ deepCount D = 5 ∨ deepCount D = 6)) ∨
   (D.B = 17 ∧ attachedLeafCount D = 0 ∧ doublePocketCount D = 0 ∧
      (deepCount D = 5 ∨ deepCount D = 6)) ∨
   (D.B = 17 ∧ attachedLeafCount D = 1 ∧ doublePocketCount D = 0 ∧
      (deepCount D = 5 ∨ deepCount D = 6)) ∨
   (D.B = 19 ∧ attachedLeafCount D = 0 ∧ doublePocketCount D = 0 ∧
      (deepCount D = 3 ∨ deepCount D = 4)))

/-- Exact `9` `(d, e1, c2)` tuples under `ZeroFanEarChordCase D` (`B = 18`)
where `c1 ∈ {2, 3} ∧ maxTipFanDegree D = 4` exceeds `s1gMax = 3` on all matching shards. -/
def ZeroFan18C1Ge2Tip4 (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.B = 18 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
  (singleEarCount D = 2 ∨ singleEarCount D = 3) ∧
  2 ≤ singlePocketCount D ∧ singlePocketCount D ≤ singleEarCount D ∧
  maxTipFanDegree D = 4 ∧
  ((doublePocketCount D = 0 ∧ (deepCount D = 4 ∨ deepCount D = 5)) ∨
   (doublePocketCount D = 1 ∧ (deepCount D = 3 ∨ deepCount D = 4)) ∨
   (doublePocketCount D = 1 ∧ deepCount D = 5 ∧ singleEarCount D = 2))

/-- Strict `69`-entry verified route table covering ALL `B ∈ {16, 17, 19}` `ZeroFanEarChordCase`
tuples outside `ZeroFanFd194ExclCase` (plus non-excluded `fd[194][0]`) and
`ZeroFan151719C1Ge2Tip4` (`nTarget = 30`, `reg ≠ 0`, `exclCore = []`, `M2` safe,
`gCore.hi ≤ sl.gMax`, `gTip.hi ≤ sl.s1gMax`). -/
def zeroFan151719Table : List FdSliceRouteEntry := [
  -- B = 16, e1 = 1, e2 = 0, a = 0, c1 = 1, c2 = 0
  ⟨ 33, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 1 1 0 0 0 0 0 3 0 3⟩,
  ⟨ 36, 0, mkK4RouteBoxG 30 16 11 3 1 0 0 1 1 0 0 0 1 0 3 0 3⟩,
  ⟨ 37, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 0 0 0 1 0 3 0 0⟩,
  ⟨ 12, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 0 0 2 2 0 3 0 0⟩,
  ⟨ 37, 1, mkK4RouteBoxG 30 16  9 5 1 0 0 1 1 0 0 0 4 0 3 0 3⟩,
  ⟨ 37, 2, mkK4RouteBoxG 30 16  8 6 1 0 0 1 1 0 0 0 6 0 3 0 3⟩,
  ⟨ 37, 3, mkK4RouteBoxG 30 16  7 7 1 0 0 1 1 0 0 0 8 0 3 0 3⟩,
  -- B = 16, e1 = 1, e2 = 0, a = 0, c1 = 1, c2 = 1
  ⟨ 33, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 1 1 1 1 0 0 0 3 0 3⟩,
  ⟨ 33, 1, mkK4RouteBoxG 30 16 11 3 1 0 0 1 1 1 1 0 1 0 3 0 3⟩,
  ⟨ 33, 2, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 1 1 0 2 0 3 0 3⟩,
  ⟨ 34, 0, mkK4RouteBoxG 30 16  9 5 1 0 0 1 1 1 1 0 4 0 3 0 3⟩,
  ⟨ 34, 1, mkK4RouteBoxG 30 16  8 6 1 0 0 1 1 1 1 0 6 0 3 0 3⟩,
  ⟨ 34, 2, mkK4RouteBoxG 30 16  7 7 1 0 0 1 1 1 1 0 8 0 3 0 3⟩,
  -- B = 17, e1 = 1, e2 = 0, a = 0, c1 = 1, c2 = 0 (f=1, gC≤3 -> fd[194][0] below)
  ⟨ 58, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 0 0 0 0 0 4 0 0⟩,
  ⟨183, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 0 0 0 4 0 0⟩,
  ⟨179, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 1 1 4 4 0 0⟩,
  ⟨ 63, 0, mkK4RouteBoxG 30 17  9 4 1 0 0 1 1 0 0 0 2 0 4 0 0⟩,
  ⟨ 22, 9, mkK4RouteBoxG 30 17  8 5 1 0 0 1 1 0 0 0 4 0 4 0 0⟩,
  ⟨ 22, 1, mkK4RouteBoxG 30 17  7 6 1 0 0 1 1 0 0 0 6 0 4 0 0⟩,
  -- B = 17, e1 = 1, e2 = 0, a = 0, c1 = 1, c2 = 1
  ⟨202, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 1 1 0 0 0 2 0 0⟩,
  ⟨165, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 1 1 0 0 3 4 0 0⟩,
  ⟨144, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 1 1 0 1 0 4 0 0⟩,
  ⟨ 56, 0, mkK4RouteBoxG 30 17  9 4 1 0 0 1 1 1 1 0 2 0 4 0 0⟩,
  ⟨ 57, 0, mkK4RouteBoxG 30 17  8 5 1 0 0 1 1 1 1 0 4 0 4 0 0⟩,
  ⟨ 56, 1, mkK4RouteBoxG 30 17  7 6 1 0 0 1 1 1 1 0 6 0 4 0 0⟩,
  -- B = 17, e1 = 1, e2 = 0, a = 1, c1 = 1, c2 = 0 (`fd[196]` is `k = 103`, `e1 ∈ [0, 1]`)
  ⟨196, 4, mkK4RouteBoxG_e1 30 17 11 2 0 1 0 1 1 1 0 0 0 0 0 4 0 4⟩,
  ⟨196, 2, mkK4RouteBoxG_e1 30 17 10 3 0 1 0 1 1 1 0 0 0 1 0 4 0 4⟩,
  ⟨196, 0, mkK4RouteBoxG_e1 30 17  9 4 0 1 0 1 1 1 0 0 0 2 0 4 0 4⟩,
  ⟨ 67, 0, mkK4RouteBoxG 30 17  8 5 1 0 1 1 1 0 0 0 4 0 4 0 0⟩,
  ⟨107, 0, mkK4RouteBoxG 30 17  7 6 1 0 1 1 1 0 0 0 6 0 4 0 0⟩,
  -- B = 17, e1 = 2, e2 = 0, a = 0, c1 ∈ {1, 2}, c2 = 0
  ⟨100, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 1 1 0 0 0 0 0 4 0 0⟩,
  ⟨100, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 0 0 0 0 0 4 0 3⟩,
  ⟨180, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 0 0 0 0 0 4 4 4⟩,
  ⟨101, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩,
  ⟨101, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩,
  ⟨185, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 0 0 0 1 0 4 4 4⟩,
  ⟨ 16, 0, mkK4RouteBoxG 30 17  9 4 2 0 0 1 2 0 0 0 2 0 4 0 4⟩,
  ⟨ 23, 6, mkK4RouteBoxG 30 17  8 5 2 0 0 1 1 0 0 0 4 0 4 0 0⟩,
  ⟨ 23, 6, mkK4RouteBoxG 30 17  8 5 2 0 0 2 2 0 0 0 4 0 4 0 3⟩,
  ⟨ 23, 0, mkK4RouteBoxG 30 17  7 6 2 0 0 1 1 0 0 0 6 0 4 0 0⟩,
  ⟨ 23, 0, mkK4RouteBoxG 30 17  7 6 2 0 0 2 2 0 0 0 6 0 4 0 3⟩,
  -- B = 17, e1 = 2, e2 = 0, a = 0, c1 ∈ {1, 2}, c2 = 1
  ⟨162, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 1 1 1 1 0 0 0 4 0 0⟩,
  ⟨162, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 1 1 0 0 0 4 0 3⟩,
  ⟨207, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 1 1 0 0 0 4 4 4⟩,
  ⟨163, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 1 1 1 1 0 1 0 4 0 0⟩,
  ⟨163, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 1 1 0 1 0 4 0 3⟩,
  ⟨209, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 1 1 0 1 0 4 4 4⟩,
  ⟨134, 0, mkK4RouteBoxG 30 17  9 4 2 0 0 1 1 1 1 0 2 0 4 0 0⟩,
  ⟨134, 0, mkK4RouteBoxG 30 17  9 4 2 0 0 2 2 1 1 0 2 0 4 0 3⟩,
  ⟨135, 0, mkK4RouteBoxG 30 17  8 5 2 0 0 1 1 1 1 0 4 0 4 0 0⟩,
  ⟨135, 0, mkK4RouteBoxG 30 17  8 5 2 0 0 2 2 1 1 0 4 0 4 0 3⟩,
  ⟨136, 0, mkK4RouteBoxG 30 17  7 6 2 0 0 1 1 1 1 0 6 0 4 0 0⟩,
  ⟨136, 0, mkK4RouteBoxG 30 17  7 6 2 0 0 2 2 1 1 0 6 0 4 0 3⟩,
  -- B = 17, e1 = 2, e2 = 0, a = 1, c1 ∈ {1, 2}, c2 = 0 (`fd[198]` is `k = 103`, `e1 ∈ [1, 2]`)
  ⟨198, 2, mkK4RouteBoxG_e1 30 17 11 2 1 2 0 1 1 2 0 0 0 0 0 4 0 4⟩,
  ⟨198, 1, mkK4RouteBoxG_e1 30 17 10 3 1 2 0 1 1 2 0 0 0 1 0 4 0 4⟩,
  ⟨198, 0, mkK4RouteBoxG_e1 30 17  9 4 1 2 0 1 1 2 0 0 0 2 0 4 0 4⟩,
  ⟨105, 0, mkK4RouteBoxG 30 17  8 5 2 0 1 1 1 0 0 0 4 0 4 0 0⟩,
  ⟨105, 0, mkK4RouteBoxG 30 17  8 5 2 0 1 2 2 0 0 0 4 0 4 0 3⟩,
  ⟨106, 0, mkK4RouteBoxG 30 17  7 6 2 0 1 1 1 0 0 0 6 0 4 0 0⟩,
  ⟨106, 0, mkK4RouteBoxG 30 17  7 6 2 0 1 2 2 0 0 0 6 0 4 0 3⟩,
  -- B = 19, e1 = 1, e2 = 0, a = 0, c1 = 1, c2 = 0
  ⟨ 18, 0, mkK4RouteBoxG 30 19  9 2 1 0 0 1 1 0 0 0 0 0 4 0 4⟩,
  ⟨ 22, 7, mkK4RouteBoxG 30 19  8 3 1 0 0 1 1 0 0 0 1 0 4 0 0⟩,
  ⟨ 22, 5, mkK4RouteBoxG 30 19  7 4 1 0 0 1 1 0 0 0 2 0 4 0 0⟩,
  -- B = 19, e1 = 2, e2 = 0, a = 0, c1 ∈ {1, 2}, c2 = 0
  ⟨ 19, 0, mkK4RouteBoxG 30 19  9 2 2 0 0 1 2 0 0 0 0 0 4 0 4⟩,
  ⟨ 23, 7, mkK4RouteBoxG 30 19  8 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩,
  ⟨ 23, 7, mkK4RouteBoxG 30 19  8 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩,
  ⟨ 23, 3, mkK4RouteBoxG 30 19  7 4 2 0 0 1 1 0 0 0 2 0 4 0 0⟩,
  ⟨ 23, 3, mkK4RouteBoxG 30 19  7 4 2 0 0 2 2 0 0 0 2 0 4 0 3⟩
]

theorem zeroFan151719Table_ok :
    zeroFan151719Table.all (fun e => checkFdSliceRouteStrict e.fdIdx e.si e.box) = true := by
  native_decide

theorem zeroFan151719Table_extra_ok :
    zeroFan151719Table.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, _) =>
        let sl := bun.slices.getD e.si default
        decide (2 ≤ sl.d) && DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuard sl e.box
      | none => false) = true := by
  native_decide

/-- Exact `fd[194][0]` (`Part05[19][0]`, `exclCore = [[0,2,3,4], [0,3,3,3]]`) verification. -/
def fd194ZeroFanBox : DomainBox :=
  mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 1 1 0 3 0 0

theorem fd194_zeroFan_verified_ok :
    (match k4BundleLoc 194, decodeFdBundlePair 194 with
     | some (piL, biL), some (pi, bi, _, _, bun, pots) =>
       piL.val == 5 && biL == 19 && pi == piL && bi == biL &&
       bun.kind == 102 && bun.nTarget == 30 && bun.slices.size == 1 && pots.size == 1 &&
       let sl := bun.slices.getD 0 default
       let ex := exclTuplesOf 194
       let dec := (decodeExclCoreTuples sl.d sl.exclCore).map (fun ct => ct.graphId :: ct.degs.toList)
       sl.a == 0 && sl.reg != 0 && sl.useIc == 1 &&
       checkRawSliceMatchesBox bun sl fd194ZeroFanBox none &&
       checkRawSliceC2PriceBoxGuard sl fd194ZeroFanBox &&
       decide (fd194ZeroFanBox.gCore.hi ≤ (sl.gMax : Int)) &&
       decide (fd194ZeroFanBox.gTip.hi ≤ (sl.s1gMax : Int)) &&
       dec.all (fun t => ex.contains t) && ex.all (fun t => dec.contains t)
     | _, _ => false) = true := by
  native_decide

theorem fd194_zeroFan_extra_ok :
    (match decodeFdBundlePair 194 with
     | some (_, _, _, _, bun, _) =>
       let sl := bun.slices.getD 0 default
       sl.d == 3 && DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuardNoExcl sl fd194ZeroFanBox
     | none => false) = true := by
  native_decide

/-- Strict `49`-entry verified all-`a = 0` route table covering ALL `B = 18` `ZeroFanEarChordCase`
tuples outside `ZeroFan18C1Ge2Tip4` (with `d = 5, c2 = 1` closed unconditionally by `hB18D5_closed`). -/
def zeroFan18Table : List FdSliceRouteEntry := [
  -- e1 = 1, e2 = 0, a = 0, c1 = 1, c2 = 0
  ⟨170, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 0 0 0 0 0 4 0 0⟩,
  ⟨ 84, 0, mkK4RouteBoxG 30 18  9 3 1 0 0 1 1 0 0 0 1 0 4 0 0⟩,
  ⟨ 22, 6, mkK4RouteBoxG 30 18  8 4 1 0 0 1 1 0 0 0 2 0 4 0 0⟩,
  ⟨ 22, 4, mkK4RouteBoxG 30 18  7 5 1 0 0 1 1 0 0 0 4 0 4 0 0⟩,
  -- e1 = 1, e2 = 0, a = 0, c1 = 1, c2 = 1
  ⟨188, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 1 1 0 0 0 2 0 0⟩,
  ⟨174, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 1 1 0 0 3 4 0 0⟩,
  ⟨ 82, 0, mkK4RouteBoxG 30 18  9 3 1 0 0 1 1 1 1 0 1 0 4 0 0⟩,
  ⟨ 82, 1, mkK4RouteBoxG 30 18  8 4 1 0 0 1 1 1 1 0 2 0 4 0 0⟩,
  -- e1 = 2, e2 = 0, a = 0, c1 ∈ {1, 2}, c2 = 0
  ⟨108, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 1 1 0 0 0 0 0 4 0 0⟩,
  ⟨108, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 0 0 0 0 0 4 0 3⟩,
  ⟨189, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 0 0 0 0 0 4 4 4⟩,
  ⟨109, 0, mkK4RouteBoxG 30 18  9 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩,
  ⟨109, 0, mkK4RouteBoxG 30 18  9 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩,
  ⟨186, 0, mkK4RouteBoxG 30 18  9 3 2 0 0 2 2 0 0 0 1 0 4 4 4⟩,
  ⟨ 23, 4, mkK4RouteBoxG 30 18  8 4 2 0 0 1 1 0 0 0 2 0 4 0 0⟩,
  ⟨ 23, 4, mkK4RouteBoxG 30 18  8 4 2 0 0 2 2 0 0 0 2 0 4 0 3⟩,
  ⟨ 23, 2, mkK4RouteBoxG 30 18  7 5 2 0 0 1 1 0 0 0 4 0 4 0 0⟩,
  ⟨ 23, 2, mkK4RouteBoxG 30 18  7 5 2 0 0 2 2 0 0 0 4 0 4 0 3⟩,
  -- e1 = 2, e2 = 0, a = 0, c1 ∈ {1, 2}, c2 = 1
  ⟨184, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 1 1 1 1 0 0 0 4 0 0⟩,
  ⟨184, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 1 1 0 0 0 4 0 3⟩,
  ⟨212, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 1 1 0 0 0 4 4 4⟩,
  ⟨138, 0, mkK4RouteBoxG 30 18  9 3 2 0 0 1 1 1 1 0 1 0 4 0 0⟩,
  ⟨138, 0, mkK4RouteBoxG 30 18  9 3 2 0 0 2 2 1 1 0 1 0 4 0 3⟩,
  ⟨139, 0, mkK4RouteBoxG 30 18  8 4 2 0 0 1 1 1 1 0 2 0 4 0 0⟩,
  ⟨139, 0, mkK4RouteBoxG 30 18  8 4 2 0 0 2 2 1 1 0 2 0 4 0 3⟩,
  -- e1 = 3, e2 = 0, a = 0, c1 ∈ {1, 2, 3}, c2 = 0
  ⟨ 71, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 1 1 0 0 0 0 0 4 0 0⟩,
  ⟨ 71, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 0 0 0 0 0 4 0 3⟩,
  ⟨204, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 0 0 0 0 0 4 4 4⟩,
  ⟨ 72, 0, mkK4RouteBoxG 30 18  9 3 3 0 0 1 1 0 0 0 1 0 4 0 0⟩,
  ⟨ 72, 0, mkK4RouteBoxG 30 18  9 3 3 0 0 2 3 0 0 0 1 0 4 0 3⟩,
  ⟨205, 0, mkK4RouteBoxG 30 18  9 3 3 0 0 2 3 0 0 0 1 0 4 4 4⟩,
  ⟨ 73, 0, mkK4RouteBoxG 30 18  8 4 3 0 0 1 1 0 0 0 2 0 4 0 0⟩,
  ⟨ 73, 0, mkK4RouteBoxG 30 18  8 4 3 0 0 2 3 0 0 0 2 0 4 0 3⟩,
  ⟨ 90, 0, mkK4RouteBoxG 30 18  7 5 3 0 0 1 1 0 0 0 4 0 4 0 0⟩,
  ⟨ 90, 0, mkK4RouteBoxG 30 18  7 5 3 0 0 2 3 0 0 0 4 0 4 0 3⟩,
  -- e1 = 3, e2 = 0, a = 0, c1 ∈ {1, 2, 3}, c2 = 1
  ⟨178, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 1 1 1 1 0 0 0 4 0 0⟩,
  ⟨178, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 1 1 0 0 0 4 0 3⟩,
  ⟨213, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 1 1 0 0 0 4 4 4⟩,
  ⟨166, 0, mkK4RouteBoxG 30 18  9 3 3 0 0 1 1 1 1 0 1 0 4 0 0⟩,
  ⟨166, 0, mkK4RouteBoxG 30 18  9 3 3 0 0 2 3 1 1 0 1 0 4 0 3⟩,
  ⟨167, 0, mkK4RouteBoxG 30 18  8 4 3 0 0 1 1 1 1 0 2 0 4 0 0⟩,
  ⟨167, 0, mkK4RouteBoxG 30 18  8 4 3 0 0 2 3 1 1 0 2 0 4 0 3⟩,
  -- e1 = 0, e2 = 1, a = 0, c1 = 1, c2 ∈ {0, 1}
  ⟨ 87, 2, mkK4RouteBoxG 30 18 10 2 0 1 0 1 1 0 0 0 0 0 4 0 0⟩,
  ⟨ 87, 1, mkK4RouteBoxG 30 18  9 3 0 1 0 1 1 0 0 0 1 0 4 0 0⟩,
  ⟨ 87, 0, mkK4RouteBoxG 30 18  8 4 0 1 0 1 1 0 0 0 2 0 4 0 0⟩,
  ⟨ 99, 0, mkK4RouteBoxG 30 18  7 5 0 1 0 1 1 0 0 0 4 0 4 0 0⟩,
  ⟨ 86, 0, mkK4RouteBoxG 30 18 10 2 0 1 0 1 1 1 1 0 0 0 4 0 0⟩,
  ⟨ 85, 0, mkK4RouteBoxG 30 18  9 3 0 1 0 1 1 1 1 0 1 0 4 0 0⟩,
  ⟨ 85, 1, mkK4RouteBoxG 30 18  8 4 0 1 0 1 1 1 1 0 2 0 4 0 0⟩
]

theorem zeroFan18Table_ok :
    zeroFan18Table.all (fun e => checkFdSliceRouteStrict e.fdIdx e.si e.box) = true := by
  native_decide

theorem zeroFan18Table_all_a0_ok :
    zeroFan18Table.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, _) => (bun.slices.getD e.si default).a == 0
      | none => false) = true := by
  native_decide

theorem zeroFan18Table_extra_ok :
    zeroFan18Table.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, _) =>
        let sl := bun.slices.getD e.si default
        decide (2 ≤ sl.d) && DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuard sl e.box
      | none => false) = true := by
  native_decide

/-- `zeroFanTopo151719Route` with the exact `Complete` residual dispatch signature:
routes every `ZeroFanEarChordCase D ∧ D.B ≠ 18` cover strictly through `zeroFan151719Table`
(`69` verified entries) and `fd[194][0]` (non-excluded tuples), leaving ONLY:
- `k4ShardOnlineParity`, `k4A0BundleOk` (on the `a = 0` entries + non-excluded `fd[194][0]`),
- `k4A1SliceClosed` (on `fd[67, 105..107, 196, 198]` for `B = 17, a = 1`),
- `hFd194ExclZeroFan: ZeroFanFd194ExclCase D → False`,
- `hTip4: ZeroFan151719C1Ge2Tip4 D → False`. -/
theorem zeroFanTopo151719Route_of_remaining
    (hParity : K4ShardOnlineParityHyp)
    (hA0Ok : K4A0BundleOkHyp)
    (hK4A1 : K4A1SliceClosedHyp)
    (hFd194Excl : ∀ D, ZeroFanFd194ExclCase D → False)
    (hTip4 : ∀ D, ZeroFan151719C1Ge2Tip4 D → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D) (hZ : ZeroFanEarChordCase D)
    (hBne18 : D.B ≠ 18)
    (hRt : TopoB151719K4Route D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) : False := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hdHi := m30_deepCount_le_23_sub_B D hT hm30
  have hc2Le := doublePocketCount_le_one_of_m30 D hT hm30
  have haLe := attachedLeafCount_le_one_of_m30 D hT hm30
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hA1NoC2 : attachedLeafCount D = 1 → doublePocketCount D = 0 := fun ha1 => by
    rcases hRt with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> omega
  have hHit : ∀ e ∈ zeroFan151719Table, extractDomainPoint D ∈ e.box → False := fun e he hm =>
    close_m30_route_table_mem_direct hParity hA0Ok hK4A1 D hT hm30 zeroFan151719Table_ok ⟨e, he, hm⟩
  have hC1Pos := hZ.2.1
  have hC1Le := hZ.2.2.1
  have hWl := hZ.2.2.2.2.2.2
  rcases hWl with ⟨_, hq0, ⟨hB16, he1, hc1⟩ | ⟨hB17, he1Lo, he1Hi⟩ | ⟨hB18, _⟩ |
      ⟨hB19, he1Lo, he1Hi, ha0, hc20⟩⟩ | ⟨hB18, _⟩
  · -- B = 16, e1 = 1, e2 = 0, a = 0, c1 = 1, c2 ∈ {0, 1}, d ∈ {2..7}
    have ha0 := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB16 (by omega)
    have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
    have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
      deepCount D = 5 ∨ deepCount D = 6 ∨ deepCount D = 7 by omega) with hd | hd | hd | hd | hd | hd
    · exact hHit ⟨33, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 1 1 0 0 0 0 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨36, 0, mkK4RouteBoxG 30 16 11 3 1 0 0 1 1 0 0 0 1 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hf_eq2 : dddFaceCount D = 2
      · exact hHit ⟨12, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 0 0 2 2 0 3 0 0⟩ (by simp [zeroFan151719Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (Nat.zero_le _) hgC3 (by omega) (by omega))
      · exact hHit ⟨37, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 0 0 0 1 0 3 0 0⟩ (by simp [zeroFan151719Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨37, 1, mkK4RouteBoxG 30 16 9 5 1 0 0 1 1 0 0 0 4 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨37, 2, mkK4RouteBoxG 30 16 8 6 1 0 0 1 1 0 0 0 6 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨37, 3, mkK4RouteBoxG 30 16 7 7 1 0 0 1 1 0 0 0 8 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨33, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 1 1 1 1 0 0 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨33, 1, mkK4RouteBoxG 30 16 11 3 1 0 0 1 1 1 1 0 1 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨33, 2, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 1 1 0 2 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨34, 0, mkK4RouteBoxG 30 16 9 5 1 0 0 1 1 1 1 0 4 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨34, 1, mkK4RouteBoxG 30 16 8 6 1 0 0 1 1 1 1 0 6 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · exact hHit ⟨34, 2, mkK4RouteBoxG 30 16 7 7 1 0 0 1 1 1 1 0 8 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
  · -- B = 17, e1 ∈ {1, 2}, e2 = 0, a ∈ {0, 1}, 1 ≤ c1 ≤ e1, d ∈ {2..6}
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1
    · have hc1 : singlePocketCount D = 1 := by omega
      have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
      by_cases ha0 : attachedLeafCount D = 0
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
          deepCount D = 5 ∨ deepCount D = 6 by omega) with hd | hd | hd | hd | hd
        · exact hHit ⟨58, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd
          by_cases hf0 : dddFaceCount D = 0
          · exact hHit ⟨183, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · have hf_eq1 : dddFaceCount D = 1 := by omega
            by_cases hgC4e : maxCoreFanDegree D = 4
            · exact hHit ⟨179, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 1 1 4 4 0 0⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            · have hEuler := (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.deep_euler_of_connected D hT
                (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30)).1
              by_cases hEx : coreTupleListOfEulerD3 D hd hEuler ∈ exclTuplesOf 194
              · exact hFd194Excl D ⟨hm30, hB17, by omega, hd, he1, hq0, ha0, hc2, hc1, hf_eq1,
                  by omega, hgT0, hEuler, hEx⟩
              · have h194 := fd194_zeroFan_verified_ok
                cases hL : k4BundleLoc 194 with
                | none => simp [hL] at h194
                | some loc =>
                  rcases loc with ⟨piL, biL⟩
                  cases hD : decodeFdBundlePair 194 with
                  | none => simp [hL, hD] at h194
                  | some tup =>
                    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
                    simp only [hL, hD, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h194
                    obtain ⟨hbi, hpi, _, hdB, hdP, hB, hP⟩ := decodeFdBundlePair_unpack hD
                    rcases h194 with ⟨_, _, _, _, _, _, hSz, _, hA0S, _, _, hBox, hC2, _, _, _, _⟩
                    have hMem194 : extractDomainPoint D ∈ fd194ZeroFanBox :=
                      mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0
                        (by omega) (by omega) (by omega) (by omega)
                        (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (by omega)
                    exact close_m30_a0_slice_direct hParity D hT hm30 hbi hpi hdB hdP hB hP
                      (by omega) fd194ZeroFanBox hBox hC2 hMem194 hA0S (fun {cache} =>
                        hA0Ok D hT (cache := cache) hbi hpi hdB hdP hB hP (by omega)
                          fd194ZeroFanBox hMem194 hA0S)
        · exact hHit ⟨63, 0, mkK4RouteBoxG 30 17 9 4 1 0 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨22, 9, mkK4RouteBoxG 30 17 8 5 1 0 0 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨22, 1, mkK4RouteBoxG 30 17 7 6 1 0 0 1 1 0 0 0 6 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · by_cases hgC3ge : 3 ≤ maxCoreFanDegree D
          · exact hHit ⟨165, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 1 1 0 0 3 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                hgC3ge hgC4 (by omega) (by omega))
          · exact hHit ⟨202, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 1 1 0 0 0 2 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                (Nat.zero_le _) (by omega) (by omega) (by omega))
        · exact hHit ⟨144, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨56, 0, mkK4RouteBoxG 30 17 9 4 1 0 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨57, 0, mkK4RouteBoxG 30 17 8 5 1 0 0 1 1 1 1 0 4 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨56, 1, mkK4RouteBoxG 30 17 7 6 1 0 0 1 1 1 1 0 6 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
      · have ha1 : attachedLeafCount D = 1 := by omega
        have hc20 := hA1NoC2 ha1
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
          deepCount D = 5 ∨ deepCount D = 6 by omega) with hd | hd | hd | hd | hd
        · exact hHit ⟨196, 4, mkK4RouteBoxG_e1 30 17 11 2 0 1 0 1 1 1 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_e1_extract D hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨196, 2, mkK4RouteBoxG_e1 30 17 10 3 0 1 0 1 1 1 0 0 0 1 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_e1_extract D hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨196, 0, mkK4RouteBoxG_e1 30 17 9 4 0 1 0 1 1 1 0 0 0 2 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_e1_extract D hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨67, 0, mkK4RouteBoxG 30 17 8 5 1 0 1 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨107, 0, mkK4RouteBoxG 30 17 7 6 1 0 1 1 1 0 0 0 6 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
    · -- B = 17, e1 = 2, e2 = 0, c1 ∈ {1, 2}
      by_cases ha0 : attachedLeafCount D = 0
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
          deepCount D = 5 ∨ deepCount D = 6 by omega) with hd | hd | hd | hd | hd
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨100, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨180, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 0 0 0 0 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                  (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨100, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 0 0 0 0 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨101, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨185, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 0 0 0 1 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
                  (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨101, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · exact hHit ⟨16, 0, mkK4RouteBoxG 30 17 9 4 2 0 0 1 2 0 0 0 2 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨23, 6, mkK4RouteBoxG 30 17 8 5 2 0 0 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inr (Or.inl ⟨hB17, ha0, hc2, Or.inl hd⟩)⟩
            · exact hHit ⟨23, 6, mkK4RouteBoxG 30 17 8 5 2 0 0 2 2 0 0 0 4 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨23, 0, mkK4RouteBoxG 30 17 7 6 2 0 0 1 1 0 0 0 6 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inr (Or.inl ⟨hB17, ha0, hc2, Or.inr hd⟩)⟩
            · exact hHit ⟨23, 0, mkK4RouteBoxG 30 17 7 6 2 0 0 2 2 0 0 0 6 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨162, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨207, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 1 1 0 0 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                  (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨162, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 1 1 0 0 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨163, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨209, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 1 1 0 1 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
                  (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨163, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 1 1 0 1 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨134, 0, mkK4RouteBoxG 30 17 9 4 2 0 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inl ⟨hB17, ha0, hc2, Or.inl hd⟩⟩
            · exact hHit ⟨134, 0, mkK4RouteBoxG 30 17 9 4 2 0 0 2 2 1 1 0 2 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨135, 0, mkK4RouteBoxG 30 17 8 5 2 0 0 1 1 1 1 0 4 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inl ⟨hB17, ha0, hc2, Or.inr (Or.inl hd)⟩⟩
            · exact hHit ⟨135, 0, mkK4RouteBoxG 30 17 8 5 2 0 0 2 2 1 1 0 4 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨136, 0, mkK4RouteBoxG 30 17 7 6 2 0 0 1 1 1 1 0 6 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inl ⟨hB17, ha0, hc2, Or.inr (Or.inr hd)⟩⟩
            · exact hHit ⟨136, 0, mkK4RouteBoxG 30 17 7 6 2 0 0 2 2 1 1 0 6 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
      · have ha1 : attachedLeafCount D = 1 := by omega
        have hc20 := hA1NoC2 ha1
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
          deepCount D = 5 ∨ deepCount D = 6 by omega) with hd | hd | hd | hd | hd
        · exact hHit ⟨198, 2, mkK4RouteBoxG_e1 30 17 11 2 1 2 0 1 1 2 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_e1_extract D hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨198, 1, mkK4RouteBoxG_e1 30 17 10 3 1 2 0 1 1 2 0 0 0 1 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_e1_extract D hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨198, 0, mkK4RouteBoxG_e1 30 17 9 4 1 2 0 1 1 2 0 0 0 2 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_e1_extract D hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨105, 0, mkK4RouteBoxG 30 17 8 5 2 0 1 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha1 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inr (Or.inr (Or.inl ⟨hB17, ha1, hc20, Or.inl hd⟩))⟩
            · exact hHit ⟨105, 0, mkK4RouteBoxG 30 17 8 5 2 0 1 2 2 0 0 0 4 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha1 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨106, 0, mkK4RouteBoxG 30 17 7 6 2 0 1 1 1 0 0 0 6 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha1 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inr (Or.inr (Or.inl ⟨hB17, ha1, hc20, Or.inr hd⟩))⟩
            · exact hHit ⟨106, 0, mkK4RouteBoxG 30 17 7 6 2 0 1 2 2 0 0 0 6 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd he1 hq0 ha1 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
                  (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · exact (hBne18 hB18).elim
  · -- B = 19, e1 ∈ {1, 2}, e2 = 0, a = 0, c2 = 0, 1 ≤ c1 ≤ e1, d ∈ {2, 3, 4}
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB19, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB19, gReqByB] using this
    rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 <;>
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
    · exact hHit ⟨18, 0, mkK4RouteBoxG 30 19 9 2 1 0 0 1 1 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨22, 7, mkK4RouteBoxG 30 19 8 3 1 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨22, 5, mkK4RouteBoxG 30 19 7 4 1 0 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨19, 0, mkK4RouteBoxG 30 19 9 2 2 0 0 1 2 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
    · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨23, 7, mkK4RouteBoxG 30 19 8 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inr (Or.inr (Or.inr ⟨hB19, ha0, hc20, Or.inl hd⟩))⟩
        · exact hHit ⟨23, 7, mkK4RouteBoxG 30 19 8 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨23, 3, mkK4RouteBoxG 30 19 7 4 2 0 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨he1, hq0, hc1, hg4, Or.inr (Or.inr (Or.inr ⟨hB19, ha0, hc20, Or.inr hd⟩))⟩
        · exact hHit ⟨23, 3, mkK4RouteBoxG 30 19 7 4 2 0 0 2 2 0 0 0 2 0 4 0 3⟩ (by simp [zeroFan151719Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · exact (hBne18 hB18).elim

/-- `zeroFanTopo18Route` with the exact `Complete` residual dispatch signature:
routes every `ZeroFanEarChordCase D ∧ D.B = 18` cover strictly through `zeroFan18Table`
(`49` verified all-`a = 0` entries) and `FlowDuality.RouteTable.hB18D5_closed` (`d = 5, c2 = 1`),
leaving ONLY:
- `k4ShardOnlineParity`, `k4A0BundleOk` (on those `49` `a = 0` entries),
- `hTip4: ZeroFan18C1Ge2Tip4 D → False`.
(**ZERO** `k4A1SliceClosed`, **ZERO** `b18A1Res`, **ZERO** `b18D2G3`, **ZERO** `k4PeelRefuted`!) -/
theorem zeroFanTopo18Route_of_remaining
    (hParity : K4ShardOnlineParityHyp)
    (hA0Ok : K4A0BundleOkHyp)
    (hTip4 : ∀ D, ZeroFan18C1Ge2Tip4 D → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D) (hZ : ZeroFanEarChordCase D)
    (hB18 : D.B = 18)
    (_hRt : TopoB18K4Route (deepCount D) (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) : False := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hdHi := m30_deepCount_le_23_sub_B D hT hm30
  have hc2Le := doublePocketCount_le_one_of_m30 D hT hm30
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hHit : ∀ e ∈ zeroFan18Table, extractDomainPoint D ∈ e.box → False := fun e he hm =>
    close_m30_route_table_mem_a0_only hParity hA0Ok D hT hm30 zeroFan18Table_ok
      zeroFan18Table_all_a0_ok ⟨e, he, hm⟩
  have hC1Pos := hZ.2.1
  have hC1Le := hZ.2.2.1
  have hWl := hZ.2.2.2.2.2.2
  rcases hWl with ⟨_, hq0, ⟨hB16, _⟩ | ⟨hB17, _⟩ | ⟨_, he1Lo, he1Hi⟩ | ⟨hB19, _⟩⟩ |
      ⟨_, he0, hq1, ha0, hc1⟩
  · omega
  · omega
  · -- B = 18, e1 ∈ {1, 2, 3}, e2 = 0, a = 0, 1 ≤ c1 ≤ e1, c2 ∈ {0, 1}, d ∈ {2..5}
    have ha0 := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB18 (by omega)
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 ∨ singleEarCount D = 3 by omega)
      with he1 | he1 | he1 <;>
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨ deepCount D = 5 by omega)
      with hd | hd | hd | hd
    -- c2 = 0, e1 = 1
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨170, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨84, 0, mkK4RouteBoxG 30 18 9 3 1 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨22, 6, mkK4RouteBoxG 30 18 8 4 1 0 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨22, 4, mkK4RouteBoxG 30 18 7 5 1 0 0 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    -- c2 = 0, e1 = 2
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨108, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨189, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 0 0 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨108, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 0 0 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨109, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨186, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 2 2 0 0 0 1 0 4 4 4⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨109, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨23, 4, mkK4RouteBoxG 30 18 8 4 2 0 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inl he1, by omega, by omega, hg4, Or.inl ⟨hc2, Or.inl hd⟩⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨23, 4, mkK4RouteBoxG 30 18 8 4 2 0 0 2 2 0 0 0 2 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨23, 2, mkK4RouteBoxG 30 18 7 5 2 0 0 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inl he1, by omega, by omega, hg4, Or.inl ⟨hc2, Or.inr hd⟩⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨23, 2, mkK4RouteBoxG 30 18 7 5 2 0 0 2 2 0 0 0 4 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    -- c2 = 0, e1 = 3
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨71, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨204, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 0 0 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨71, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 0 0 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨72, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨205, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 2 3 0 0 0 1 0 4 4 4⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨72, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 2 3 0 0 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨73, 0, mkK4RouteBoxG 30 18 8 4 3 0 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inr he1, by omega, by omega, hg4, Or.inl ⟨hc2, Or.inl hd⟩⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨73, 0, mkK4RouteBoxG 30 18 8 4 3 0 0 2 3 0 0 0 2 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨90, 0, mkK4RouteBoxG 30 18 7 5 3 0 0 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inr he1, by omega, by omega, hg4, Or.inl ⟨hc2, Or.inr hd⟩⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨90, 0, mkK4RouteBoxG 30 18 7 5 3 0 0 2 3 0 0 0 4 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    -- c2 = 1, e1 = 1
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      by_cases hgC3ge : 3 ≤ maxCoreFanDegree D
      · exact hHit ⟨174, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 1 1 0 0 3 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            hgC3ge hgC4 (by omega) (by omega))
      · exact hHit ⟨188, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 1 1 0 0 0 2 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) (by omega) (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨82, 0, mkK4RouteBoxG 30 18 9 3 1 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨82, 1, mkK4RouteBoxG 30 18 8 4 1 0 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · -- (18, 5, 1, 0, 0, c2 = 1): `B = 18, d = 5, c2 = 1` is refuted by `FlowDuality.RouteTable.hB18D5_closed`? No, wait: `e1 = 1`.
      -- Check `fd[82][2]` (`Part11[3][2]`, `B=18, K=7, d=5, e1=1, e2=0, a=0, c2=1, f=0..5, gM=4, s1g=3`).
      have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      have hOk82 : checkFdSliceRouteStrict 82 2 (mkK4RouteBoxG 30 18 7 5 1 0 0 1 1 1 1 0 4 0 4 0 0) = true := by
        native_decide
      exact close_m30_route_table_mem_a0_only hParity hA0Ok D hT hm30 (tbl := [⟨82, 2, mkK4RouteBoxG 30 18 7 5 1 0 0 1 1 1 1 0 4 0 4 0 0⟩])
        (by simp [hOk82]) (by native_decide)
        ⟨⟨82, 2, mkK4RouteBoxG 30 18 7 5 1 0 0 1 1 1 1 0 4 0 4 0 0⟩, by simp,
         mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
           (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
           (Nat.zero_le _) hgC4 (by omega) (by omega)⟩
    -- c2 = 1, e1 = 2
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨184, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨212, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 1 1 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨184, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 1 1 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨138, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inl he1, by omega, by omega, hg4, Or.inr (Or.inl ⟨hc2, Or.inl hd⟩)⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨138, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 2 2 1 1 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨139, 0, mkK4RouteBoxG 30 18 8 4 2 0 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inl he1, by omega, by omega, hg4, Or.inr (Or.inl ⟨hc2, Or.inr hd⟩)⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨139, 0, mkK4RouteBoxG 30 18 8 4 2 0 0 2 2 1 1 0 2 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · -- (18, 5, 2, 0, 0, c2 = 1): `fd[140][0]` (`Part01[1][1]`, `s1g = 3`).
      by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        have hOk140 : checkFdSliceRouteStrict 140 0 (mkK4RouteBoxG 30 18 7 5 2 0 0 1 1 1 1 0 4 0 4 0 0) = true := by
          native_decide
        exact close_m30_route_table_mem_a0_only hParity hA0Ok D hT hm30 (tbl := [⟨140, 0, mkK4RouteBoxG 30 18 7 5 2 0 0 1 1 1 1 0 4 0 4 0 0⟩])
          (by simp [hOk140]) (by native_decide)
          ⟨⟨140, 0, mkK4RouteBoxG 30 18 7 5 2 0 0 1 1 1 1 0 4 0 4 0 0⟩, by simp,
           mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
             (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
             (Nat.zero_le _) hgC4 (by omega) (by omega)⟩
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inl he1, by omega, by omega, hg4, Or.inr (Or.inr ⟨hc2, hd, he1⟩)⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          have hOk140 : checkFdSliceRouteStrict 140 0 (mkK4RouteBoxG 30 18 7 5 2 0 0 2 2 1 1 0 4 0 4 0 3) = true := by
            native_decide
          exact close_m30_route_table_mem_a0_only hParity hA0Ok D hT hm30 (tbl := [⟨140, 0, mkK4RouteBoxG 30 18 7 5 2 0 0 2 2 1 1 0 4 0 4 0 3⟩])
            (by simp [hOk140]) (by native_decide)
            ⟨⟨140, 0, mkK4RouteBoxG 30 18 7 5 2 0 0 2 2 1 1 0 4 0 4 0 3⟩, by simp,
             mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
               (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
               (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega)⟩
    -- c2 = 1, e1 = 3
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨178, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨213, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 1 1 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨178, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 1 1 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨166, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inr he1, by omega, by omega, hg4, Or.inr (Or.inl ⟨hc2, Or.inl hd⟩)⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨166, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 2 3 1 1 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨167, 0, mkK4RouteBoxG 30 18 8 4 3 0 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
            (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hTip4 D ⟨hB18, hq0, ha0, Or.inr he1, by omega, by omega, hg4, Or.inr (Or.inl ⟨hc2, Or.inr hd⟩)⟩
        · have := hg.2.2; simp [hB18, gReqByB] at this
          exact hHit ⟨167, 0, mkK4RouteBoxG 30 18 8 4 3 0 0 2 3 1 1 0 2 0 4 0 3⟩ (by simp [zeroFan18Table])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · exact hB18D5_closed D hT ⟨hm30, hB18, hd, hc2, ha0, Or.inl ⟨he1, hq0⟩⟩
  · omega
  · -- B = 18, e1 = 0, e2 = 1, a = 0, c1 = 1, c2 ∈ {0, 1}, d ∈ {2..5}
    have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨ deepCount D = 5 by omega)
      with hd | hd | hd | hd
    · exact hHit ⟨87, 2, mkK4RouteBoxG 30 18 10 2 0 1 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨87, 1, mkK4RouteBoxG 30 18 9 3 0 1 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨87, 0, mkK4RouteBoxG 30 18 8 4 0 1 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨99, 0, mkK4RouteBoxG 30 18 7 5 0 1 0 1 1 0 0 0 4 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨86, 0, mkK4RouteBoxG 30 18 10 2 0 1 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨85, 0, mkK4RouteBoxG 30 18 9 3 0 1 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨85, 1, mkK4RouteBoxG 30 18 8 4 0 1 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan18Table])
        (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hB18D5_closed D hT ⟨hm30, hB18, hd, hc2, ha0, Or.inr ⟨he0, hq1⟩⟩

end DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
