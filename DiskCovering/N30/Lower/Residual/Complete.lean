module

public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
public import DiskCovering.N30.Lower.Residual.OneDeep.RingDispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapShortCut
public import DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.EffFanBound
public import DiskCovering.N30.Lower.Residual.FlowDuality.GuardedDispatch
public import DiskCovering.N30.Lower.Residual.Frontend.TipFourExclusion
public import DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
public import DiskCovering.N30.Lower.Residual.Frontend.ZeroFanRemainder
public import DiskCovering.N30.Lower.Residual.CyclicDP.WeightedDispatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeeled
public import DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeelGuards
public import DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch
public import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
public import DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDPFull
public import DiskCovering.N30.Lower.Residual.PartitionTree.EngineExclusion
public import DiskCovering.N30.Lower.Residual.PartitionTree.EngineThreeGuard
public import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion
public import DiskCovering.N30.Lower.Residual.OneDeep.EmbeddedLeaf
public import DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity.KernelBridge

@[expose] public section

/-!
Complete `185`-cell residual lower-bound dispatch for `N = 30`.

Discharges all nine fields of `CoveragePartition.KernelDispatch
ActivePartitionTable.actualActivePartitionCerts` unconditionally, yielding
`DiskCovering.N30.Lower.Residual.Complete.no_strict_cover:
DiskCovering.Proof.NoStrictCover 30 DiskCovering.N30.Root.radius`.
-/

namespace DiskCovering.N30.Lower.Residual.Complete

open DiskCovering.N30.Root (radius)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (deepCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree singleEarCount quadCapCount attachedLeafCount doublePocketCount)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (CellApplies CoverageCell CellCertificate KernelDispatch activeSummaryCells)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (actualActivePartitionCerts no_strict_cover_of_actual_dispatch)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline (checkK4OnlineShardPayloads)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator FlowShardVerified)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (dddFaceCount_le_fMaxPlanarNonOuterplanar)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch
  (ZeroFanEarChordCase EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
  (topoB151719HConn_zero topoB18M3SGe1HConn_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload actualK4FlowShardVerified)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
  (actualK4_hK2 k3HigherDEarCorePeelHyp_of_sliceClosures)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (hB18D5_closed hEmbRoute_of_a1_close hZeroRoute_of_routes)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapShortCut
  (k4A1SliceClosed_all_closed a1ExcisedClose_all_closed)
open DiskCovering.N30.Lower.Residual.FlowDuality.GuardedDispatch
  (refuteK4Summary_guarded refuteK4SubBox_guarded hK4Side_of_d1Clean_guarded
   hK4_151719_guarded hK4_18_guarded)
open DiskCovering.N30.Lower.Residual.Frontend.TipFourExclusion
  (b18_e2_one_maxTipFanDegree_le_three b17_c2_one_maxTipFanDegree_le_three)
open DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
  (k3EarLeafPosRefuted_of_a1 k3EarSliceClose_closed)
open DiskCovering.N30.Lower.Residual.Frontend.ZeroFanRemainder
  (zeroFanTopo151719Route_closed zeroFanTopo18Route_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.WeightedDispatch
  (refuteK3Weighted_of_peeled7)
open DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeeled
  (refute_peeled7_of_k4Peel)
open DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeelGuards
  (k3WeightedK4Peel15_closed)
open DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch (refuteK3TwoDeep_of_guards)
open DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
  (peelBunPayloads peelPotPayloads peelHintPayload D2PeelK4Hooks d2PeelCallbacks_of_k4)
open DiskCovering.N30.Lower.Residual.PartitionTree.EngineExclusion (refuteK3Tree_complete)
open DiskCovering.N30.Lower.Residual.PartitionTree.EngineThreeGuard (k3Engine3DPFixed_ok)
open DiskCovering.N30.Lower.Residual.OneDeep.EmbeddedLeaf
  (hB17D1OpenChain_closed d1Nonclean_embeddedLeaf_excluded)
open DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity
  (flowShardVerified_imp_checkK4OnlineShardPayloads)

private theorem summary_frontend_cell_cases
    {c : CoverageCell} {cert : CellCertificate}
    (hc : c ∈ activeSummaryCells)
    (hCert : cert ∈ actualActivePartitionCerts)
    (hId : cert.cellId = c.id)
    (hPrim : cert.primaryKernel = .frontend) :
    c.id = .summary .topoB151719HConn ∨
    c.id = .summary .topoB18M3SGe1HConn ∨
    c.id = .summary .topoWrittenConsolidation ∨
    c.id = .summary .b18E21A1D13 := by
  have hCheck : actualActivePartitionCerts.all (fun ct =>
      match ct.cellId with
      | .summary sid =>
        !(ct.primaryKernel == .frontend) ||
        sid == .topoB151719HConn || sid == .topoB18M3SGe1HConn ||
        sid == .topoWrittenConsolidation || sid == .b18E21A1D13
      | .multiDeep _ => true) = true := by
    decide +kernel
  have hRow := List.all_eq_true.mp hCheck cert hCert
  rw [hId] at hRow
  have hSum : ∃ sid, c.id = .summary sid := by
    have : activeSummaryCells.all (fun cc =>
        match cc.id with | .summary _ => true | _ => false) = true := by
      decide +kernel
    have hs := List.all_eq_true.mp this c hc
    cases hid : c.id with
    | summary sid => exact ⟨sid, rfl⟩
    | multiDeep _ => simp [hid] at hs
  rcases hSum with ⟨sid, hsid⟩
  rw [hsid, hPrim] at hRow
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hRow
  rcases hRow with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl hsid
  · exact Or.inr (Or.inl hsid)
  · exact Or.inr (Or.inr (Or.inl hsid))
  · exact Or.inr (Or.inr (Or.inr hsid))

private theorem peel4_flowShardVerified (i : Fin 4) :
    FlowShardVerified (peelBunPayloads i) (peelPotPayloads i) (peelHintPayload i) := by
  fin_cases i
  · exact actualK4FlowShardVerified ⟨2, by decide⟩
  · exact actualK4FlowShardVerified ⟨4, by decide⟩
  · exact actualK4FlowShardVerified ⟨5, by decide⟩
  · exact actualK4FlowShardVerified ⟨14, by decide⟩

private theorem mkD2PeelK4Hooks : D2PeelK4Hooks where
  hK2 := actualK4_hK2
  hShardOnlineOk := fun i =>
    flowShardVerified_imp_checkK4OnlineShardPayloads actualK4_hK2 (peel4_flowShardVerified i)
  hBoxedParams := fun fdIdx hfd D hT {pi bi cache rawBun rawPot bun pots}
      hLoc hbi hpi hdB hdP hB hP env pi1 entries hwf hinit hSlOk hcache hEntSpec
      hchk hMatch hGuards hConn ha0 hNo00Case hNoP3M29 {box} hMem hBoxOk hPairOk => by
    have hGeom := DiskCovering.N30.Lower.Residual.FlowDuality.EffFanBound.d2PeelBoxedParams_geom_closed_noEff149
      (flowShardVerified_imp_checkK4OnlineShardPayloads actualK4_hK2
        (actualK4FlowShardVerified ⟨4, by decide⟩))
      fdIdx hfd D hT hcache hLoc hbi hpi hdB hdP hB hP env pi1 entries hwf hinit
      hchk hMatch hGuards hConn ha0 hNo00Case hMem hBoxOk hPairOk
    have hm30 : D.m = 30 := hGeom.1
    have hRes := DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams.d2PeelBoxedParams_of_single_geom
      fdIdx hfd D hT hm30 hcache hLoc hbi hpi hdB hdP hB hP env pi1 entries
      hwf hinit hSlOk hEntSpec hchk hMatch hGuards hConn ha0 hNo00Case hGeom.2
    simpa [hm30] using hRes
  hFd174Params := fun D hT {cache rawBun rawPot bun pots} h7B h7P hdB hdP hB hP
      env pi1 entries hwf hinit hSlOk hcache hEntSpec hchk hMatch hGuards hConn
      ha0 hNo00 hc1 hNoP3M29 => by
    have hRes := DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter.d2PeelFd174Params_closed
      D hT hcache h7B h7P hdB hdP hB hP env pi1 entries hwf hinit hSlOk hEntSpec
      hchk hMatch hGuards hConn ha0 hNo00 hc1
    have hm30 : D.m = 30 := by
      have h30 : bun.nTarget = 30 := by
        have hDec : DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.decodePeelBundlePair 174 =
            some (⟨1, by decide⟩, 7, rawBun, rawPot, bun, pots) := by
          unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.decodePeelBundlePair
          rw [DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2PeelFd174Loc]; dsimp only
          rw [Array.getElem?_eq_getElem h7B, Array.getElem?_eq_getElem h7P]; dsimp only
          erw [hdB, hdP]; dsimp only
          rw [hB, hP]
        have hPr := DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2Peel_5_slices_decoded_ok.2.2.2.2
        unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkFd174Header at hPr
        rw [hDec] at hPr
        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hPr
        exact hPr.2.1
      exact hMatch.m_eq.trans ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h30)
    simpa [hm30] using hRes

/-- Complete 9-field `KernelDispatch actualActivePartitionCerts`, 100% premise-free. -/
theorem actualKernelDispatch :
    KernelDispatch actualActivePartitionCerts := by
  have hParity20 : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true :=
    fun _ => flowShardVerified_imp_checkK4OnlineShardPayloads actualK4_hK2
  have hShardOnline20 : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true :=
    fun i => hParity20 i (actualK4FlowShardVerified i)
  have hParityB16 :
      FlowShardVerified DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4.bundlePayloads
        DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4.potPayloads
        DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4.bundlePayloads
        DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4.potPayloads
        DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4.k2_hints_b16cm4 = true :=
    flowShardVerified_imp_checkK4OnlineShardPayloads actualK4_hK2
  have hK4A1 := k4A1SliceClosed_all_closed hParity20 hParityB16 hB17D1OpenChain_closed
  have hA1Exc := a1ExcisedClose_all_closed hParity20 hParityB16
  have hPeel15Src := k3WeightedK4Peel15_closed hParity20
  have hPeel15 : DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeeled.K3WeightedK4Peel15Hyp :=
    ⟨hPeel15Src.fd6_excl, hPeel15Src.fd0_excl, hPeel15Src.fd8_excl, hPeel15Src.fd9_excl,
     hPeel15Src.fd203_excl, hPeel15Src.fd190_excl, hPeel15Src.fd191_excl, hPeel15Src.fd7_excl,
     hPeel15Src.fd1_excl, hPeel15Src.fd195_excl, hPeel15Src.fd10_excl, hPeel15Src.fd154_excl,
     hPeel15Src.fd192_excl, hPeel15Src.fd193_excl, hPeel15Src.fd194_excl⟩
  exact {
    refuteFrontendSummary := fun D hT c hc hApp ⟨cert, hCert, hId, hPrim⟩ => by
      have hEmb : ∀ (hT' : ResidualTarget D), D.m = 30 → 2 ≤ deepCount D →
          EmbeddedLeafInDoublePocketCase D → False := fun hT' hm30 hd2 =>
        hEmbRoute_of_a1_close D hT' hm30 hd2 (dddFaceCount_le_fMaxPlanarNonOuterplanar D)
          (hA1Exc D hT')
      have hZero : ∀ (hT' : ResidualTarget D), D.m = 30 → 2 ≤ deepCount D →
          ZeroFanEarChordCase D → False := fun hT' hm30 hd2 hZ =>
        hZeroRoute_of_routes D hT' hm30 hd2
          (zeroFanTopo151719Route_closed hParity20 hK4A1 D hT' hm30 hd2 hZ)
          (zeroFanTopo18Route_closed hParity20 D hT' hm30 hd2 hZ)
          (hEmb hT' hm30 hd2) hZ
      rcases summary_frontend_cell_cases hc hCert hId hPrim with h1 | h2 | h3 | h4
      · rw [h1] at hApp
        rcases hApp with ⟨hReg, hB1516⟩ | hM30
        · exact DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover
            D hT hReg.1 hReg.2.1 hB1516
        · exact topoB151719HConn_zero D hT (Or.inr hM30)
            (hZero hT hM30.1 hM30.2.1)
            (hEmb hT hM30.1 hM30.2.1)
            (hK4_151719_guarded hShardOnline20 hK4A1 b17_c2_one_maxTipFanDegree_le_three D hT)
      · rw [h2] at hApp
        exact topoB18M3SGe1HConn_zero D hT hApp
          (hZero hT hApp.1 hApp.2.1)
          (hEmb hT hApp.1 hApp.2.1)
          (hB18D5_closed D hT)
          (hK4_18_guarded hShardOnline20 hK4A1 b18_e2_one_maxTipFanDegree_le_three D hT)
      · rw [h3] at hApp
        exact DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.topoWrittenConsolidation_closed D hT hApp
      · rw [h4] at hApp
        exact DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.b18E21A1D13_closed D hT hApp
    refuteFrontendSubBox := DiskCovering.N30.Lower.Residual.OneDeep.RingDispatch.refuteFrontendSubBox
    refuteOneDeepRing :=
      DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch.refuteOneDeepRing
        DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
        (hK4Side_of_d1Clean_guarded hShardOnline20 hK4A1)
        DiskCovering.N30.Lower.Residual.OneDeep.RingDispatch.hC2Le1_of_d1Clean
        DiskCovering.N30.Lower.Certificates.RingCover.Part00Online.d1_n30_online_rows
        DiskCovering.N30.Lower.Residual.OneDeep.RingDispatch.d1Online40_checked
    refuteK4Summary := refuteK4Summary_guarded hShardOnline20 hK4A1
      (d1Nonclean_embeddedLeaf_excluded hParity20 hParityB16)
    refuteK4SubBox := refuteK4SubBox_guarded hShardOnline20 hK4A1
    refuteK3Weighted := refuteK3Weighted_of_peeled7 ⟨refute_peeled7_of_k4Peel hPeel15⟩
    refuteK3TwoDeep :=
      refuteK3TwoDeep_of_guards
        DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDPFull.d2SectorGuardsFixed
        (d2PeelCallbacks_of_k4 mkD2PeelK4Hooks)
    refuteK3Tree :=
      refuteK3Tree_complete
        (k3HigherDEarCorePeelHyp_of_sliceClosures
          (k3EarLeafPosRefuted_of_a1 hK4A1)
          (k3EarSliceClose_closed hParity20))
        k3Engine3DPFixed_ok
    refuteK5Obstruction := DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch.refuteK5Obstruction
  }

/-- Premise-free `N = 30` residual lower-bound theorem. -/
public theorem no_strict_cover :
    NoStrictCover 30 radius :=
  no_strict_cover_of_actual_dispatch actualKernelDispatch

end DiskCovering.N30.Lower.Residual.Complete
