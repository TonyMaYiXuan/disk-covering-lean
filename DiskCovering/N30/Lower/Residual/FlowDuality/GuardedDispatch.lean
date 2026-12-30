module

public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion
public import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
public import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
meta import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion

@[expose] public section

/-!
Guarded `K4` dispatchers wiring `FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded` directly
(zero `hA0BundleOk` hypotheses, zero
`set_option linter.* false`):

1. `close_k4_slice_any_a_guarded`: uniform single-slice dispatcher (`a = 0` via
   `k4A0BundleOk_guarded`, `a = 1` via `hK4A1`).
2. `refuteK4SubBox_guarded` (Field #5): all `311/311` expanded `.k4Slice` sub-boxes
   verified against `checkA0BoxExtraGuard sl box = true && decide (2 ≤ sl.d)`.
3. `hK4Side_of_d1Clean_guarded` (Field #3 callback): `6/6` `k4SideRouteTable` entries
   in `fd[156]` verified with `checkA0BoxExtraGuard` and exact `degDMin`.
4. `refuteK4Summary_guarded` (Field #4): closes `.m29Outerplanar`, `.m29B16K8D5W4`,
   and `.d1NoncleanB1719All54` with exact `checkA0BoxExtraGuard` and `degDMin` checks.
5. `hK4_151719_guarded` (Field #1 `.topoB151719HConn`): simplifies via `OB3` (`K = 7`
   impossible, `K = 8 → c1 = c2 = 0`, `K = 9 ∧ c2 = 1 → c1 = 0`), discharges
   `fd[143][0]` via `hTip4B17`, reroutes `(17, 2, 1, 0, 0, c2=0, c1∈[6,7], gTip=4)`
   to `fd[177][1]`, and handles `a = 1` directly via `hK4A1`.
6. `hK4_18_guarded` (Field #1 `.topoB18M3SGe1HConn`): same `OB3` cleanup, discharges
   `fd[86][0]` and `fd[87][1, 2]` via `hTip4B18`, and handles `a = 1` directly via
   `hK4A1`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.GuardedDispatch

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree singleEarCount quadCapCount attachedLeafSites attachedLeafCount
   pureShellSites singlePocketSites singlePocketCount doublePocketEdges doublePocketCount
   RegimeD1Clean)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainBox extractDomainPoint gReqByB fMaxPlanarNonOuterplanar
   maxCoreFanDegree maxTipFanDegree dddFaceCount CellApplies CoverageCell CellCertificate
   MultiDeepCellSpec multiDeepCellSpecs activeSummaryCells
   checkExactDisjointPeel_sound)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D1NoncleanRowKey MultiDeepPartitionEntry CellSubBoxSpec
   actualMultiDeepPartitionSpecs actualActivePartitionCerts
   d1NoncleanFlow37 d1NoncleanOpenChain17 d1Nonclean_37_17_partition_ok)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K4RawBundle K4RawSlice K4PotSlice decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineShardPayloads)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (checkRawSliceC2PriceBoxGuard)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected extractDeepCoreRing)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (k4_slice_payload_final_closed_a0 checkK4BundlePayloadAllGuards_of_shard)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (inMultiDeepFamilyTable dddFaceCount_le_fMaxPlanarNonOuterplanar
   unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (m29_polish_unconditional_of_cover noP3_pureShell_of_cover
   pureShell_pocket_conservation_of_cover ob2_one_deep_b15_b16_excluded_of_m_le_30)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (m29_doublePocketCount_eq_zero_of_cover doublePocketCount_le_one_of_m30
   attachedLeafCount_le_one_of_m30 disjoint_attachedLeaf_doublePocket_excluded_of_m30
   b19_doublePocketCount_eq_zero_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (deepGraphConnected_of_m30 m30_multiDeep_deepGraphConnected_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
  (TopoB151719ZeroObligation TopoB18ZeroObligation)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc decodeFdBundlePair
   actualK4AllShardGuards k4s_four_bundles_paired_ok
   k4Slice_box_verified_of_mem all_249_k4Slices_a_le_one
   m29_outerplanar_13_bundles_all_a0_ok m29_b16k8d5w4_fd172_a0_ok
   d1_nonclean_6_bundles_a_le_one_ok hK4Side_fd156_all_a0_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
  (actualK4_hK2 actualK4_hMultiDeepM29 actualK4_hM29NonAdjD2 actualK4_hM29NoP3)
open DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion
  (checkA0BoxExtraGuard k4A0BundleOk_guarded)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (FdSliceRouteEntry mkK4RouteBox maxFanDegrees_le_B singlePocketCount_le_shellCount
   extractDomainPoint_mem_mkK4RouteBox checkFdSliceRouteReal fdSliceRouteReal_sound
   k4SideRouteTable m29OuterplanarRouteTable d1NoncleanRowBox
   hM29B16K8D5W4Route_wired embeddedLeafTargetTable embeddedLeafTargetTable_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
  (PartSliceRouteEntry mkK4RouteBoxG m29_attachedLeafCount_eq_zero
   m29_outerplanar_fLeOuter)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
  (partBundlesAll partPotsAll checkPartSliceRouteAll residualA0RouteTable
   b17D4C20GapEntry)
open DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
  (deepCoreRing_R_add_pureShell_card ob3_pureShell_card_ge_of_conn
   shellCount_eq_seven_impossible_of_conn pureShell_eq_empty_of_shellCount_eq_eight_of_conn
   m29_hNoK7_closed m29_hC1ZeroK8_closed m29_hB17D1DegGe6_closed
   topoB151719_k4Residual_a0_fully_closed topoB18_k4Residual_a0_fully_closed)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder (attachedLeaf_mem_pureShell)
open DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion
  (d1NoncleanInAll54_excised_closed d1NoncleanOpenChain17_excised_closed)

open scoped Classical

/-! ## Section 1: Verified Guarded Helpers & `close_k4_slice_any_a_guarded` -/

private theorem decodeFdBundlePair_of_parts {fdIdx : Nat} {pi : Fin 20} {bi : Nat}
    {hbi : bi < (k4BunPayloads pi).size} {hpi : bi < (k4PotPayloads pi).size}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hLoc : k4BundleLoc fdIdx = some (pi, bi))
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots) :
    decodeFdBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
  unfold decodeFdBundlePair
  simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]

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

private theorem partBundlesAll_eq_k4 {p : Nat} {bps pps : Array Payload}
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

private theorem checkRawSliceMatchesBox_a_eq {bun : K4RawBundle} {sl : K4RawSlice}
    {box : DomainBox} (h : checkRawSliceMatchesBox bun sl box none = true) :
    box.a = IntInterval.point (sl.a : Int) := by
  unfold checkRawSliceMatchesBox at h
  cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
  | none => simp [hk] at h
  | some _ =>
    simp only [hk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.2

/-- Exact `a = 0` guarded single-slice check for `FdSliceRouteEntry`. -/
private def checkFdSliceGuarded (fdIdx si : Nat) (box : DomainBox) : Bool :=
  match decodeFdBundlePair fdIdx with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    let sl := bun.slices.getD si default
    decide (si < bun.slices.size ∧ bun.slices.size = pots.size ∧ sl.a ≤ 1) &&
    checkRawSliceMatchesBox bun sl box none &&
    checkRawSliceC2PriceBoxGuard sl box &&
    checkA0BoxExtraGuard sl box

/-- Exact `d ≥ 2` guarded single-slice check for `FdSliceRouteEntry`. -/
private def checkFdSliceGuardedD2 (fdIdx si : Nat) (box : DomainBox) : Bool :=
  match decodeFdBundlePair fdIdx with
  | none => false
  | some (_, _, _, _, bun, _) =>
    decide (2 ≤ (bun.slices.getD si default).d) &&
    checkFdSliceGuarded fdIdx si box

/-- Exact `a = 0` guarded single-slice check for `PartSliceRouteEntry`. -/
private def checkPartSliceGuarded (e : PartSliceRouteEntry) : Bool :=
  match partBundlesAll e.pi, partPotsAll e.pi with
  | some bps, some pps =>
    match bps[e.bi]?.bind Payload.decode |>.bind decodeK4RawBundle,
          pps[e.bi]?.bind Payload.decode |>.bind decodeK4Pot with
    | some bun, some pots =>
      let sl := bun.slices.getD e.si default
      decide (e.si < bun.slices.size ∧ bun.slices.size = pots.size ∧ sl.a ≤ 1 ∧ 2 ≤ sl.d) &&
      checkRawSliceMatchesBox bun sl e.box none &&
      checkRawSliceC2PriceBoxGuard sl e.box &&
      checkA0BoxExtraGuard sl e.box
    | _, _ => false
  | _, _ => false

/-- Helper: in any `d = 1` cover, all `v ∈ DeepSites D` share the unique deep site's degree. -/
private theorem siteDegree_eq_of_d1 {D : RadialStrictVoronoiCover 30 radius}
    (hd1 : deepCount D = 1) {v₀ v : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hv : v ∈ DeepSites D) :
    siteDegree D v = siteDegree D v₀ := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (DeepSites D).card = 1 from hd1)
  have h1 : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
  have h2 : v = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv)
  rw [h1, h2]

private theorem maxTipFanDegree_le_three_of_c1_zero {D : RadialStrictVoronoiCover 30 radius}
    (hc10 : singlePocketCount D = 0) : maxTipFanDegree D ≤ 3 := by
  have h0 : maxTipFanDegree D = 0 := by
    unfold maxTipFanDegree
    have hEmp : singlePocketSites D = ∅ := Finset.card_eq_zero.mp hc10
    rw [hEmp]; simp
  omega

/-- Helper: `mem_mkK4RouteBoxG` on `extractDomainPoint D`. -/
private theorem extract_mem_mkK4RouteBoxG (D : RadialStrictVoronoiCover 30 radius)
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

/-- Helper: `OB3` at `shellCount D = 9` forces `(pureShellSites D).card ≤ 2`. -/
private theorem pureShell_card_le_two_of_shellCount_eq_nine_of_conn
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) (hK9 : shellCount D = 9) :
    (pureShellSites D).card ≤ 2 := by
  let CR := extractDeepCoreRing D hT hConn
  have hsum := deepCoreRing_R_add_pureShell_card D CR
  have hOB := ob3_pureShell_card_ge_of_conn D hT hConn CR
  by_contra hgt; push Not at hgt
  have hcases : CR.R = 5 ∨ CR.R = 6 := by omega
  rcases hcases with h5 | h6
  · have := hOB.2.1 h5; omega
  · have := hOB.2.2.1 h6; omega

/-- Helper: on `m = 30`, `c2 = 0` implies `attachedLeafSites D ⊆ singlePocketSites D`. -/
private theorem attachedLeafSites_sub_singlePocketSites_of_c2_0_m30
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hc20 : doublePocketCount D = 0) :
    attachedLeafSites D ⊆ singlePocketSites D := by
  intro x hx
  have hxP : x ∈ pureShellSites D := attachedLeaf_mem_pureShell D hT hx
  refine Finset.mem_filter.mpr ⟨hxP, fun y hyP hxy => ?_⟩
  have hNoP3 := noP3_pureShell_of_cover D hT hm30
  have hNx : neighbors D.center x ∩ pureShellSites D = {y} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxy, hyP⟩))
      (by rw [Finset.card_singleton]; exact (hNoP3 x hxP).1)).symm
  have hNy : neighbors D.center y ∩ pureShellSites D = {x} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxy.symm, hxP⟩))
      (by rw [Finset.card_singleton]; exact (hNoP3 y hyP).1)).symm
  have hEdge : ({x, y} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
    Finset.mem_filter.mpr
      ⟨(DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center x y).mpr hxy,
       x, y, hxP, hyP, hxy.1, rfl, hNx, hNy⟩
  have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{x, y}, hEdge⟩
  omega

/-- **1. Guarded uniform single-slice dispatcher (`0` `hA0BundleOk` hypothesis)**:
routes `a = 0` directly through `FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded` and
`a = 1` through `hK4A1`, with `actualK4_hMultiDeepM29`, `actualK4_hM29NonAdjD2`,
and `actualK4_hM29NoP3` already wired unconditionally. -/
theorem close_k4_slice_any_a_guarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
    {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hC2 : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hBoxExtra : checkA0BoxExtraGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (hALe1 : (bun.slices.getD si default).a ≤ 1)
    (hD1Exact : (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = (bun.slices.getD si default).degDMin) :
    False := by
  have hMD : 3 ≤ deepCount D → DeepGraphConnected D :=
    hT.2.2.1.elim (actualK4_hMultiDeepM29 D hT)
      (fun hm30 => m30_multiDeep_deepGraphConnected_of_cover D hT hm30)
  by_cases ha0 : (bun.slices.getD si default).a = 0
  · obtain ⟨_, cache, hcache, hBunOk⟩ :=
      DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) (hShardOnlineOk pi)
    exact k4_slice_payload_final_closed_a0 D hT (k4BunPayloads pi)[bi] (k4PotPayloads pi)[bi]
      hcache (hBunOk bi hbi hpi)
      (checkK4BundlePayloadAllGuards_of_shard (actualK4AllShardGuards.allGuards pi) hbi)
      hdB hdP hB hP si hsi box hBox hC2 hMem ha0 hMD (actualK4_hM29NonAdjD2 D hT)
      (k4A0BundleOk_guarded (hShardOnlineOk ⟨4, by decide⟩) D hT hbi hpi hdB hdP hB hP
        hsi box hBox hC2 hBoxExtra hMem ha0 hD1Exact)
      (actualK4_hM29NoP3 D hT)
  · have ha1 : (bun.slices.getD si default).a = 1 := by omega
    exact hK4A1 D hT hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem ha1

private theorem fam_false_c1_ge {B d e1 e2 a c2 c1 m : Nat}
    (hF : inMultiDeepFamilyTable B d e1 e2 a c2 c1 = false)
    (hAll : (List.range m).all (fun c => inMultiDeepFamilyTable B d e1 e2 a c2 c) = true) :
    m ≤ c1 := by
  by_contra hlt; push Not at hlt
  have hT := List.all_eq_true.mp hAll c1 (List.mem_range.mpr hlt)
  rw [hT] at hF; cases hF

/-- Close a cover matching `checkFdSliceGuarded fdIdx si box = true` (with explicit `ha0` & `hD1Exact`). -/
private theorem close_of_fdSliceGuarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {fdIdx si : Nat} {box : DomainBox}
    (hOk : checkFdSliceGuarded fdIdx si box = true)
    (hMem : extractDomainPoint D ∈ box)
    (hD1Exact : ∀ bun pots pi bi rawBun rawPot,
      decodeFdBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) →
      (bun.slices.getD si default).a = 0 →
      (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = (bun.slices.getD si default).degDMin) :
    False := by
  unfold checkFdSliceGuarded at hOk
  cases hDec : decodeFdBundlePair fdIdx with
  | none => simp [hDec] at hOk
  | some tup =>
    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, decide_eq_true_eq] at hOk
    obtain ⟨hbi, hpi, _, hdB, hdP, hB, hP⟩ := decodeFdBundlePair_unpack hDec
    by_cases ha0 : (bun.slices.getD si default).a = 0
    · exact close_k4_slice_any_a_guarded hShardOnlineOk hK4A1 D hT hbi hpi hdB hdP hB hP
        hOk.1.1.1.1 box hOk.1.1.2 hOk.1.2 hOk.2 hMem hOk.1.1.1.2.2
        (hD1Exact bun pots pi bi rawBun rawPot hDec ha0)
    · exact hK4A1 D hT hbi hpi hdB hdP hB hP hOk.1.1.1.1 box hOk.1.1.2 hOk.1.2 hMem
        (by have := hOk.1.1.1.2.2; omega)

/-- Close a cover matching `checkFdSliceGuardedD2 fdIdx si box = true` (`hD1Exact` vacuous). -/
private theorem close_of_fdSliceGuardedD2
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {fdIdx si : Nat} {box : DomainBox}
    (hOk : checkFdSliceGuardedD2 fdIdx si box = true)
    (hMem : extractDomainPoint D ∈ box) :
    False := by
  unfold checkFdSliceGuardedD2 at hOk
  cases hDec : decodeFdBundlePair fdIdx with
  | none => simp [hDec] at hOk
  | some tup =>
    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, decide_eq_true_eq] at hOk
    exact close_of_fdSliceGuarded hShardOnlineOk hK4A1 D hT hOk.2 hMem
      (fun bun' _ _ _ _ _ hDec' _ hd1 => by
        rw [hDec] at hDec'; cases hDec'; omega)

/-- Close a cover matching `checkPartSliceGuarded e = true` (`hD1Exact` vacuous). -/
private theorem close_of_partSliceGuarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {e : PartSliceRouteEntry}
    (hOk : checkPartSliceGuarded e = true)
    (hMem : extractDomainPoint D ∈ e.box) :
    False := by
  unfold checkPartSliceGuarded at hOk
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
                  obtain ⟨pi, rfl, rfl⟩ := partBundlesAll_eq_k4 hBP hPP
                  obtain ⟨hbi, hBEq⟩ := Array.getElem?_eq_some_iff.mp hBOpt
                  obtain ⟨hpi, hPEq⟩ := Array.getElem?_eq_some_iff.mp hPOpt
                  exact close_k4_slice_any_a_guarded hShardOnlineOk hK4A1 D hT hbi hpi
                    (by rwa [hBEq]) (by rwa [hPEq]) hBun hPot hOk.1.1.1.1 e.box
                    hOk.1.1.2 hOk.1.2 hOk.2 hMem hOk.1.1.1.2.2.1
                    (fun hd1 => by have := hOk.1.1.1.2.2.2; omega)

/-- Close any `a = 1` cover matching a verified `checkFdSliceRouteReal` entry directly via `hK4A1`. -/
private theorem close_a1_of_fdSliceRouteReal
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {fdIdx si : Nat} {box : DomainBox}
    (hOk : checkFdSliceRouteReal fdIdx si box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha1D : attachedLeafCount D = 1) :
    False := by
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, _, hdB, hdP, hBun, hPot, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound hOk
  have haEq := checkRawSliceMatchesBox_a_eq hBox
  have hMemI := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
  have haM := hMemI.2.2.2.2.2.2.1
  rw [haEq, IntInterval.point, IntInterval.mem_iff] at haM
  dsimp [extractDomainPoint] at haM
  exact hK4A1 D hT hbi hpi hdB hdP hBun hPot hsi box hBox hC2 hMem (by omega)

/-! ## Section 2: `refuteK4SubBox_guarded` (Field #5, `311/311` Boxes Verified) -/

/-- All `311/311` expanded `.k4Slice` sub-boxes in `multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs`
satisfy `checkA0BoxExtraGuard sl box = true && decide (2 ≤ sl.d)`. -/
private def checkAllMultiDeepK4BoxesExtraAndD2 : Bool :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all fun (spec, ent) =>
    ent.items.all fun it =>
      match it with
      | .multi _ => true
      | .k4Slice s =>
        match decodeFdBundlePair s.bundleIdx with
        | none => false
        | some (_, _, _, _, bun, _) =>
          let sl := bun.slices.getD s.sliceIdx default
          decide (2 ≤ sl.d) &&
          (((CellSubBoxSpec.k4Slice s).toSubBoxes spec).map Prod.fst).all fun box =>
            checkA0BoxExtraGuard sl box

private theorem all_311_k4Boxes_extra_and_d2_ok :
    checkAllMultiDeepK4BoxesExtraAndD2 = true := by
  native_decide

/-- **2. Guarded Field #5 (`refuteK4SubBox_guarded`)**:
zero `hA0BundleOk` and zero `hMultiDeepM29` hypotheses beyond `(hShardOnlineOk, hK4A1)`. -/
theorem refuteK4SubBox_guarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (spec : MultiDeepCellSpec) (_hSpec : spec ∈ multiDeepCellSpecs)
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hEx : ∃ cert ∈ actualActivePartitionCerts,
      cert.cellId = .multiDeep spec ∧ (box, .k4Flow) ∈ cert.subBoxes) :
    False := by
  obtain ⟨cert, hCert, hId, hSub⟩ := hEx
  unfold actualActivePartitionCerts at hCert
  rcases List.mem_append.mp hCert with hSum | hMd
  · obtain ⟨s, _, hsEq⟩ := List.mem_map.mp hSum
    rw [← hsEq] at hId; cases hId
  · obtain ⟨⟨spec', ent⟩, hPair, hEq⟩ := List.mem_map.mp hMd
    rw [← hEq] at hId hSub
    dsimp only at hId hSub
    cases hId
    obtain ⟨it, hItMem, hBoxMem⟩ := List.mem_flatMap.mp hSub
    cases it with
    | multi m =>
      have hK4Only : ent.items.all (fun it' =>
          match it' with
          | .k4Slice _ => true
          | .multi m' => decide (m'.kernel ≠ .k4Flow)) = true := by
        have hAll : actualMultiDeepPartitionSpecs.all (fun e =>
            e.items.all fun it' =>
              match it' with
              | .k4Slice _ => true
              | .multi m' => decide (m'.kernel ≠ .k4Flow)) = true := by
          decide +kernel
        exact List.all_eq_true.mp hAll ent (List.of_mem_zip hPair).2
      have hNe : m.kernel ≠ .k4Flow :=
        of_decide_eq_true (List.all_eq_true.mp hK4Only (.multi m) hItMem)
      simp only [CellSubBoxSpec.toSubBoxes, List.mem_singleton, Prod.mk.injEq] at hBoxMem
      exact hNe hBoxMem.2.symm
    | k4Slice s =>
      obtain ⟨pi, bi, hbi, hpi, rawBun, rawPot, bun, pots, hLoc, hdB, hdP, hB, hP, hsi, _, hBox, hC2⟩ :=
        k4Slice_box_verified_of_mem hPair hItMem hBoxMem
      have haLe1 : (bun.slices.getD s.sliceIdx default).a ≤ 1 := by
        have hA := List.all_eq_true.mp all_249_k4Slices_a_le_one (spec, ent) hPair
        have hI := List.all_eq_true.mp hA (.k4Slice s) hItMem
        dsimp only at hI
        rw [decodeFdBundlePair_of_parts hLoc hdB hdP hB hP] at hI
        simp only [decide_eq_true_eq] at hI
        exact hI
      have hExtraD2 : 2 ≤ (bun.slices.getD s.sliceIdx default).d ∧
          checkA0BoxExtraGuard (bun.slices.getD s.sliceIdx default) box = true := by
        have hE := List.all_eq_true.mp all_311_k4Boxes_extra_and_d2_ok (spec, ent) hPair
        have hI := List.all_eq_true.mp hE (.k4Slice s) hItMem
        dsimp only at hI
        rw [decodeFdBundlePair_of_parts hLoc hdB hdP hB hP] at hI
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hI
        exact ⟨hI.1, hI.2 box (List.mem_map.mpr ⟨(box, .k4Flow), hBoxMem, rfl⟩)⟩
      exact close_k4_slice_any_a_guarded hShardOnlineOk hK4A1 D hT hbi hpi hdB hdP hB hP hsi
        box hBox hC2 hExtraD2.2 hMem haLe1 (fun hd1 => by omega)

/-! ## Section 3: `hK4Side_of_d1Clean_guarded` (Field #3 Callback, `fd[156]`) -/

private def k4SideExpectedDeg : List (Nat × Nat × Nat × DomainBox) := [
  (156, 9, 9, mkK4RouteBox 30 17 12 1 0 0 0 0 12 0 0 0 0),
  (156, 8, 9, mkK4RouteBox 30 17 12 1 0 0 0 0 12 1 1 0 0),
  (156, 0, 5, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0),
  (156, 1, 6, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0),
  (156, 3, 7, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0),
  (156, 5, 8, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0)
]

private theorem k4SideExpectedDeg_ok :
    k4SideExpectedDeg.all (fun (fd, si, deg, box) =>
      checkFdSliceGuarded fd si box &&
      match decodeFdBundlePair fd with
      | some (_, _, _, _, bun, _) =>
        let sl := bun.slices.getD si default
        sl.d == 1 && sl.a == 0 && sl.degDMin == deg
      | none => false) = true := by
  native_decide

/-- **3. Guarded Field #3 callback (`hK4Side_of_d1Clean_guarded`)** matching
`CyclicDP.Dispatch.refuteOneDeepRing`'s `(D) (hT) (hR: RegimeD1Clean D) (hSide) → False`. -/
theorem hK4Side_of_d1Clean_guarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hSide : (D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
             (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) :
    False := by
  have hm30 : D.m = 30 := hR.1
  have hd1 : deepCount D = 1 := hR.2.1
  have he1 : singleEarCount D = 0 := hR.2.2.1
  have he2 : quadCapCount D = 0 := hR.2.2.2.1
  have ha0 : attachedLeafCount D = 0 := hR.2.2.2.2.1
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hf0 : dddFaceCount D = 0 :=
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
  have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
  have hPick : ∀ (fd si deg : Nat) (box : DomainBox),
      (fd, si, deg, box) ∈ k4SideExpectedDeg →
      extractDomainPoint D ∈ box →
      (∀ v ∈ DeepSites D, siteDegree D v = deg) → False := by
    intro fd si deg box hmem hMem hDegEq
    have hOk := List.all_eq_true.mp k4SideExpectedDeg_ok (fd, si, deg, box) hmem
    simp only [Bool.and_eq_true] at hOk
    refine close_of_fdSliceGuarded hShardOnlineOk hK4A1 D hT hOk.1 hMem ?_
    intro bun pots pi bi rawBun rawPot hDec _ _ v hv
    have h2 := hOk.2
    rw [hDec] at h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rw [h2.2]; exact hDegEq v hv
  rcases hSide with ⟨hB17, hDeg9⟩ | ⟨hB19, hDeg⟩
  · have hK12 : shellCount D = 12 := by omega
    have hc2Le1 := doublePocketCount_le_one_of_m30 D hT hm30
    by_cases hc20 : doublePocketCount D = 0
    · exact hPick 156 9 9 (mkK4RouteBox 30 17 12 1 0 0 0 0 12 0 0 0 0) (by simp [k4SideExpectedDeg])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 hK12 hd1 he1 he2 ha0
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega)) hDeg9
    · have hc21 : doublePocketCount D = 1 := by omega
      exact hPick 156 8 9 (mkK4RouteBox 30 17 12 1 0 0 0 0 12 1 1 0 0) (by simp [k4SideExpectedDeg])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 hK12 hd1 he1 he2 ha0
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega)) hDeg9
  · have hK10 : shellCount D = 10 := by omega
    have hc20 : doublePocketCount D = 0 := b19_doublePocketCount_eq_zero_of_cover D hT hm30 hB19
    have hMemB19 : extractDomainPoint D ∈ mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0 :=
      extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB19 hK10 hd1 he1 he2 ha0
        (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
      change 0 < deepCount D; omega)
    have hdb := hDeg v₀ hv₀
    rcases (show siteDegree D v₀ = 5 ∨ siteDegree D v₀ = 6 ∨
        siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 by omega) with h5 | h6 | h7 | h8
    · exact hPick 156 0 5 (mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0) (by simp [k4SideExpectedDeg]) hMemB19
        (fun v hv => (siteDegree_eq_of_d1 hd1 hv₀ hv).trans h5)
    · exact hPick 156 1 6 (mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0) (by simp [k4SideExpectedDeg]) hMemB19
        (fun v hv => (siteDegree_eq_of_d1 hd1 hv₀ hv).trans h6)
    · exact hPick 156 3 7 (mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0) (by simp [k4SideExpectedDeg]) hMemB19
        (fun v hv => (siteDegree_eq_of_d1 hd1 hv₀ hv).trans h7)
    · exact hPick 156 5 8 (mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0) (by simp [k4SideExpectedDeg]) hMemB19
        (fun v hv => (siteDegree_eq_of_d1 hd1 hv₀ hv).trans h8)

/-! ## Section 4: `refuteK4Summary_guarded` (Field #4, All 3 `.k4Flow` Summary Cells) -/

private theorem summary_k4_cell_cases
    {c : CoverageCell} {cert : CellCertificate}
    (hc : c ∈ activeSummaryCells)
    (hCert : cert ∈ actualActivePartitionCerts)
    (hId : cert.cellId = c.id)
    (hPrim : cert.primaryKernel = .k4Flow) :
    c.id = .summary .m29Outerplanar ∨
    c.id = .summary .m29B16K8D5W4 ∨
    c.id = .summary .d1NoncleanB1719All54 := by
  have hCheck : actualActivePartitionCerts.all (fun ct =>
      match ct.cellId with
      | .summary sid =>
        !(ct.primaryKernel == .k4Flow) ||
        sid == .m29Outerplanar || sid == .m29B16K8D5W4 || sid == .d1NoncleanB1719All54
      | .multiDeep _ => true) = true := by
    decide +kernel
  have hRow := List.all_eq_true.mp hCheck cert hCert
  rw [hId] at hRow
  have hSum : ∃ sid, c.id = .summary sid := by
    have : activeSummaryCells.all (fun cc => match cc.id with | .summary _ => true | _ => false) = true := by
      decide +kernel
    have h := List.all_eq_true.mp this c hc
    cases hid : c.id with
    | summary sid => exact ⟨sid, rfl⟩
    | multiDeep _ => simp [hid] at h
  rcases hSum with ⟨sid, hsid⟩
  rw [hsid, hPrim] at hRow
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hRow
  rcases hRow with (rfl | rfl) | rfl
  · exact Or.inl hsid
  · exact Or.inr (Or.inl hsid)
  · exact Or.inr (Or.inr hsid)

private def m29OuterplanarGuardedTable : List (Nat × Nat × Nat × DomainBox) := [
  (118, 0, 0, mkK4RouteBox 29 16 11 2 0 0 0 0 11 0 0 0 0),
  (117, 0, 0, mkK4RouteBox 29 16 10 3 0 0 0 0 10 0 0 0 1),
  (120, 0, 0, mkK4RouteBox 29 16  9 4 0 0 0 0  9 0 0 0 2),
  (119, 0, 0, mkK4RouteBox 29 16  8 5 0 0 0 0  0 0 0 0 3),
  (155, 0, 6, mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0),
  (155, 1, 7, mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0),
  (121, 0, 0, mkK4RouteBox 29 17 10 2 0 0 0 0 10 0 0 0 0),
  (125, 0, 0, mkK4RouteBox 29 17  9 3 0 0 0 0  9 0 0 0 1),
  (123, 0, 0, mkK4RouteBox 29 17  8 4 0 0 0 0  0 0 0 0 2),
  (155, 4, 5, mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0),
  (155, 5, 6, mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0),
  (128, 0, 0, mkK4RouteBox 29 18  9 2 0 0 0 0  9 0 0 0 0),
  (127, 0, 0, mkK4RouteBox 29 18  8 3 0 0 0 0  0 0 0 0 1)
]

private theorem m29OuterplanarGuardedTable_ok :
    m29OuterplanarGuardedTable.all (fun (fd, si, deg, box) =>
      checkFdSliceGuarded fd si box &&
      match decodeFdBundlePair fd with
      | some (_, _, _, _, bun, _) =>
        let sl := bun.slices.getD si default
        sl.a == 0 && (sl.d != 1 || sl.degDMin == deg)
      | none => false) = true := by
  native_decide

private theorem fd172_guarded_ok :
    checkFdSliceGuardedD2 172 0 (mkK4RouteBox 29 16 8 5 0 0 0 0 0 0 0 4 4) = true := by
  native_decide

private theorem d1NoncleanFlow37_guarded_ok :
    (d1NoncleanFlow37.zipIdx).all (fun (r, si) =>
      decide (r.B ≤ 19 ∧ r.B + r.kStar + r.h + r.a + 1 = 30 ∧ r.c1 + 2 * r.c2 = r.h) &&
      checkFdSliceGuarded 148 si (d1NoncleanRowBox r) &&
      match decodeFdBundlePair 148 with
      | some (_, _, _, _, bun, _) =>
        let sl := bun.slices.getD si default
        sl.d == 1 && (sl.a != 0 || sl.degDMin == r.kStar)
      | none => false) = true := by
  native_decide

/-- **4. Guarded Field #4 (`refuteK4Summary_guarded`)**:
matches `CoveragePartition.KernelDispatch.refuteK4Summary`'s exact signature with zero
hypotheses beyond `(hShardOnlineOk, hK4A1, hD1EmbLeaf)`. -/
theorem refuteK4Summary_guarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (hD1EmbLeaf : ∀ D, ResidualTarget D → CellApplies D (.summary .d1NoncleanB1719All54) →
      attachedLeafCount D = 1 → doublePocketCount D = 1 →
      ¬ DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.EmbeddedLeafInDoublePocketCase D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (c : CoverageCell) (hc : c ∈ activeSummaryCells) (hApp : CellApplies D c.id)
    (hEx : ∃ cert ∈ actualActivePartitionCerts, cert.cellId = c.id ∧ cert.primaryKernel = .k4Flow) :
    False := by
  obtain ⟨cert, hCert, hId, hPrim⟩ := hEx
  rcases summary_k4_cell_cases hc hCert hId hPrim with hM29 | hB16 | hD1
  · -- `.summary .m29Outerplanar`
    rw [hM29] at hApp
    have hm29 : D.m = 29 := hApp.1.1
    have hBmem := hApp.1.2.1
    have hd1 : 1 ≤ deepCount D := hApp.1.2.2.1
    have hdUb : deepCount D + D.B + 7 ≤ 29 := hApp.1.2.2.2
    have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
    obtain ⟨_, he1, he2, _, hDeg17, hDeg18⟩ := m29_polish_unconditional_of_cover D hT hm29
    have ha0 : attachedLeafCount D = 0 := m29_attachedLeafCount_eq_zero D hT hm29
    have hBDisj : D.B = 16 ∨ D.B = 17 ∨ D.B = 18 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hBmem
    have hc20 : doublePocketCount D = 0 :=
      m29_doublePocketCount_eq_zero_of_cover D hT hm29 hBDisj he1 he2
    have hNoK7 := m29_hNoK7_closed D hT hm29
    have hFLeOuter := m29_outerplanar_fLeOuter D hApp hNoK7
    have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
    have hPick : ∀ (fd si deg : Nat) (box : DomainBox),
        (fd, si, deg, box) ∈ m29OuterplanarGuardedTable →
        extractDomainPoint D ∈ box →
        (deepCount D = 1 → ∀ v ∈ DeepSites D, siteDegree D v = deg) → False := by
      intro fd si deg box hmem hMem hDegEq
      have hOk := List.all_eq_true.mp m29OuterplanarGuardedTable_ok (fd, si, deg, box) hmem
      simp only [Bool.and_eq_true] at hOk
      refine close_of_fdSliceGuarded hShardOnlineOk hK4A1 D hT hOk.1 hMem ?_
      intro bun pots pi bi rawBun rawPot hDec _ hd1Sl v hv
      have h2 := hOk.2
      rw [hDec] at h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h2
      have hdegM : (bun.slices.getD si default).degDMin = deg :=
        h2.2.resolve_left (fun h => h hd1Sl)
      have hMemI := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
      have hOk' := hOk.1
      unfold checkFdSliceGuarded at hOk'
      rw [hDec] at hOk'
      simp only [Bool.and_eq_true] at hOk'
      have hdEq : deepCount D = 1 := by
        have hbx := hOk'.1.1.2
        unfold checkRawSliceMatchesBox at hbx
        cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
        | none => simp [hk] at hbx
        | some _ =>
          simp only [hk, Bool.and_eq_true, beq_iff_eq] at hbx
          have hdm := hMemI.2.2.2.1
          rw [hbx.1.1.1.1.1.1.1.1.1.1.2, IntInterval.point, IntInterval.mem_iff] at hdm
          dsimp [extractDomainPoint] at hdm; omega
      rw [hdegM]; exact hDegEq hdEq v hv
    rcases hBDisj with hB16' | hB17 | hB18
    · have hne1 : deepCount D ≠ 1 := fun h =>
        ob2_one_deep_b15_b16_excluded_of_m_le_30 D hT (by omega) h (Or.inr hB16')
      have hne6 : deepCount D ≠ 6 := fun h => hNoK7 (Or.inl ⟨hB16', h⟩)
      rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨ deepCount D = 5 by omega)
        with hd2 | hd3 | hd4 | hd5
      · exact hPick 118 0 0 (mkK4RouteBox 29 16 11 2 0 0 0 0 11 0 0 0 0) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16' (by omega) hd2 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (by rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]))
          (fun h => by omega)
      · exact hPick 117 0 0 (mkK4RouteBox 29 16 10 3 0 0 0 0 10 0 0 0 1) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16' (by omega) hd3 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_le_one_of_deepCount_eq_three D hd3))
          (fun h => by omega)
      · exact hPick 120 0 0 (mkK4RouteBox 29 16 9 4 0 0 0 0 9 0 0 0 2) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16' (by omega) hd4 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (hFLeOuter.1 hd4))
          (fun h => by omega)
      · have hc10 := (m29_hC1ZeroK8_closed D hT hm29 (Or.inl ⟨hB16', hd5⟩)).1
        exact hPick 119 0 0 (mkK4RouteBox 29 16 8 5 0 0 0 0 0 0 0 0 3) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16' (by omega) hd5 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (hFLeOuter.2 hd5))
          (fun h => by omega)
    · have hne5 : deepCount D ≠ 5 := fun h => hNoK7 (Or.inr (Or.inl ⟨hB17, h⟩))
      rcases (show deepCount D = 1 ∨ deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega)
        with hd1' | hd2 | hd3 | hd4
      · have hMem17 : extractDomainPoint D ∈ mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0 :=
          extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd1' he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (by rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
          change 0 < deepCount D; omega)
        have hge6 := m29_hB17D1DegGe6_closed D hT hm29 hB17 hd1' hc20 v₀ hv₀
        have hle7 := (hDeg17 hB17 v₀ hv₀).2
        rcases (show siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 by omega) with h6 | h7
        · exact hPick 155 0 6 (mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0) (by simp [m29OuterplanarGuardedTable]) hMem17
            (fun _ v hv => (siteDegree_eq_of_d1 hd1' hv₀ hv).trans h6)
        · exact hPick 155 1 7 (mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0) (by simp [m29OuterplanarGuardedTable]) hMem17
            (fun _ v hv => (siteDegree_eq_of_d1 hd1' hv₀ hv).trans h7)
      · exact hPick 121 0 0 (mkK4RouteBox 29 17 10 2 0 0 0 0 10 0 0 0 0) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd2 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (by rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]))
          (fun h => by omega)
      · exact hPick 125 0 0 (mkK4RouteBox 29 17 9 3 0 0 0 0 9 0 0 0 1) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd3 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_le_one_of_deepCount_eq_three D hd3))
          (fun h => by omega)
      · have hc10 := (m29_hC1ZeroK8_closed D hT hm29 (Or.inr (Or.inl ⟨hB17, hd4⟩))).1
        exact hPick 123 0 0 (mkK4RouteBox 29 17 8 4 0 0 0 0 0 0 0 0 2) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd4 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (hFLeOuter.1 hd4))
          (fun h => by omega)
    · have hne4 : deepCount D ≠ 4 := fun h => hNoK7 (Or.inr (Or.inr ⟨hB18, h⟩))
      rcases (show deepCount D = 1 ∨ deepCount D = 2 ∨ deepCount D = 3 by omega)
        with hd1' | hd2 | hd3
      · have hMem18 : extractDomainPoint D ∈ mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0 :=
          extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB18 (by omega) hd1' he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (by rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
          change 0 < deepCount D; omega)
        have hbd := hDeg18 hB18 v₀ hv₀
        rcases (show siteDegree D v₀ = 5 ∨ siteDegree D v₀ = 6 by omega) with h5 | h6
        · exact hPick 155 4 5 (mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0) (by simp [m29OuterplanarGuardedTable]) hMem18
            (fun _ v hv => (siteDegree_eq_of_d1 hd1' hv₀ hv).trans h5)
        · exact hPick 155 5 6 (mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0) (by simp [m29OuterplanarGuardedTable]) hMem18
            (fun _ v hv => (siteDegree_eq_of_d1 hd1' hv₀ hv).trans h6)
      · exact hPick 128 0 0 (mkK4RouteBox 29 18 9 2 0 0 0 0 9 0 0 0 0) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB18 (by omega) hd2 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (by rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]))
          (fun h => by omega)
      · have hc10 := (m29_hC1ZeroK8_closed D hT hm29 (Or.inr (Or.inr ⟨hB18, hd3⟩))).1
        exact hPick 127 0 0 (mkK4RouteBox 29 18 8 3 0 0 0 0 0 0 0 0 1) (by simp [m29OuterplanarGuardedTable])
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB18 (by omega) hd3 he1 he2 ha0
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_le_one_of_deepCount_eq_three D hd3))
          (fun h => by omega)
  · -- `.summary .m29B16K8D5W4`
    rw [hB16] at hApp
    have hm29 : D.m = 29 := hApp.1.1
    have hB16' : D.B = 16 := hApp.2.1
    have hd5 : deepCount D = 5 := hApp.2.2.1
    have hf4 : dddFaceCount D = 4 := hApp.2.2.2
    obtain ⟨_, he1, he2, _, _, _⟩ := m29_polish_unconditional_of_cover D hT hm29
    have ha0 : attachedLeafCount D = 0 := m29_attachedLeafCount_eq_zero D hT hm29
    have hc12 := m29_hC1ZeroK8_closed D hT hm29 (Or.inl ⟨hB16', hd5⟩)
    have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
    have hMem : extractDomainPoint D ∈ mkK4RouteBox 29 16 8 5 0 0 0 0 0 0 0 4 4 :=
      extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16' (by omega) hd5 he1 he2 ha0
        (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (by omega) (by omega)
    exact close_of_fdSliceGuardedD2 hShardOnlineOk hK4A1 D hT fd172_guarded_ok hMem
  · -- `.summary .d1NoncleanB1719All54`
    rw [hD1] at hApp
    have hm30 : D.m = 30 := hApp.1.1
    have hd1 : deepCount D = 1 := hApp.1.2.1
    have hEmb := hD1EmbLeaf D hT hApp
    have haLe1 := attachedLeafCount_le_one_of_m30 D hT hm30
    have hc2Le1 := doublePocketCount_le_one_of_m30 D hT hm30
    have haLeC1 : attachedLeafCount D ≤ singlePocketCount D := by
      rcases (show attachedLeafCount D = 0 ∨ attachedLeafCount D = 1 by omega) with ha0 | ha1
      · omega
      · have hc20 : doublePocketCount D = 0 := by
          by_contra hne
          have hc21 : doublePocketCount D = 1 := by omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (attachedLeafSites D).card by
            change 0 < attachedLeafCount D; omega)
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (doublePocketEdges D).card by
            change 0 < doublePocketCount D; omega)
          exact disjoint_attachedLeaf_doublePocket_excluded_of_m30 D hT hm30 hx he
            (fun hxin => hEmb ha1 hc21 ⟨x, hx, e, he, hxin⟩)
        exact Finset.card_le_card (attachedLeafSites_sub_singlePocketSites_of_c2_0_m30 D hT hm30 hc20)
    obtain ⟨v₀, hv₀, hr54⟩ := d1NoncleanInAll54_excised_closed D hT hApp hEmb
    set r : D1NoncleanRowKey :=
      ⟨D.B, singleEarCount D, quadCapCount D, attachedLeafCount D,
       siteDegree D v₀, shellCount D - siteDegree D v₀ - attachedLeafCount D,
       singlePocketCount D - attachedLeafCount D, doublePocketCount D⟩
    have hPart := (checkExactDisjointPeel_sound d1Nonclean_37_17_partition_ok.2.2.2.1).1 r
    rcases hPart.mp hr54 with hr37 | hr17
    · obtain ⟨si, hsiLt, hEq⟩ := List.mem_iff_getElem.mp hr37
      have hsiMem : (r, si) ∈ d1NoncleanFlow37.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨si, by simp [hsiLt], by simp [List.getElem_zipIdx, hEq]⟩
      have hOk := List.all_eq_true.mp d1NoncleanFlow37_guarded_ok (r, si) hsiMem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
      have hf0 : dddFaceCount D = 0 :=
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
      have hB19 : D.B ≤ 19 := hOk.1.1.1
      have hMem : extractDomainPoint D ∈ d1NoncleanRowBox r :=
        extractDomainPoint_mem_mkK4RouteBox D hB19 hm30 rfl (by dsimp [r]; omega) hd1
          rfl rfl rfl (by dsimp [r]; omega) (by dsimp [r]; omega)
          (by dsimp [r]; omega) (by dsimp [r]; omega) (Nat.zero_le _) (by omega)
      refine close_of_fdSliceGuarded hShardOnlineOk hK4A1 D hT hOk.1.2 hMem ?_
      intro bun pots pi bi rawBun rawPot hDec ha0Sl _ v hv
      have h2 := hOk.2
      rw [hDec] at h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h2
      have hdegM : (bun.slices.getD si default).degDMin = r.kStar :=
        h2.2.resolve_left (fun h => h ha0Sl)
      rw [hdegM]; exact siteDegree_eq_of_d1 hd1 hv₀ hv
    · exact d1NoncleanOpenChain17_excised_closed D hT hApp r hr17
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: `hK4_151719_guarded` (Field #1 `.topoB151719HConn`) -/

private theorem topoB151719_a0_slice_guarded_ok :
    ([
      ( 21, 4, mkK4RouteBoxG 30 16  8 6 0 0 0 0  0 0 0 0 6 0 3 0 3),
      ( 31, 5, mkK4RouteBoxG 30 16 10 4 0 0 0 0  0 1 1 0 2 0 3 0 3),
      ( 31, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1 10 1 1 0 2 0 3 0 3),
      ( 31, 1, mkK4RouteBoxG 30 16  9 5 0 0 0 0  0 1 1 0 4 0 3 0 3),
      ( 37, 2, mkK4RouteBoxG 30 16  8 6 1 0 0 0  0 0 0 0 6 0 3 0 3),
      ( 37, 1, mkK4RouteBoxG 30 16  9 5 1 0 0 0  2 0 0 0 4 0 3 0 3),
      ( 34, 0, mkK4RouteBoxG 30 16  9 5 1 0 0 0  0 1 1 0 4 0 3 0 3),
      ( 92, 0, mkK4RouteBoxG 30 16  9 5 0 0 0 1  2 0 0 0 4 0 3 0 3),
      ( 21, 7, mkK4RouteBoxG 30 17  8 5 0 0 0 0  0 0 0 0 4 0 4 0 3),
      ( 50, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 0  0 1 1 0 2 0 4 0 3),
      (143, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 1 10 1 1 0 1 0 4 0 3),
      ( 22, 9, mkK4RouteBoxG 30 17  8 5 1 0 0 0  0 0 0 0 4 0 4 0 3),
      ( 56, 0, mkK4RouteBoxG 30 17  9 4 1 0 0 0  0 1 1 0 2 0 4 0 3),
      ( 23, 6, mkK4RouteBoxG 30 17  8 5 2 0 0 0  0 0 0 0 4 0 4 0 3),
      (134, 0, mkK4RouteBoxG 30 17  9 4 2 0 0 0  0 1 1 0 2 0 4 0 3)
    ] : List (Nat × Nat × DomainBox)).all (fun (fd, si, box) =>
      checkFdSliceGuardedD2 fd si box) = true := by
  native_decide

private theorem b17D4C20_guarded_ok :
    checkPartSliceGuarded b17D4C20GapEntry = true ∧
    checkPartSliceGuarded ⟨16, 8, 0, mkK4RouteBoxG 30 17 9 4 0 0 0 2 2 0 0 0 2 4 4 0 4⟩ = true ∧
    checkPartSliceGuarded ⟨16, 8, 0, mkK4RouteBoxG 30 17 9 4 0 0 0 2 2 0 0 0 2 0 4 4 4⟩ = true := by
  native_decide

private theorem residualA0_except_3_3_0_guarded_ok :
    (residualA0RouteTable.filter (fun e =>
      !(e.box == mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4))).all
      checkPartSliceGuarded = true ∧
    checkFdSliceGuardedD2 177 1 (mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4) = true := by
  native_decide

private theorem topoB151719_a1_fd_ok :
    ([
      ( 28, 0, mkK4RouteBox 30 16  8 6 0 0 1 0  8 0 0 0 6),
      ( 47, 0, mkK4RouteBox 30 17  8 5 0 0 1 0  8 0 0 0 4),
      ( 67, 0, mkK4RouteBox 30 17  8 5 1 0 1 0  8 0 0 0 4),
      (105, 0, mkK4RouteBox 30 17  8 5 2 0 1 0  8 0 0 0 4)
    ] : List (Nat × Nat × DomainBox)).all (fun (fd, si, box) =>
      checkFdSliceRouteReal fd si box) = true := by
  native_decide

/-- **5. Guarded `hK4_151719_guarded` (Field #1 `.topoB151719HConn`)**. -/
theorem hK4_151719_guarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (hTip4B17 : ∀ D, ResidualTarget D → D.m = 30 → D.B = 17 → doublePocketCount D = 1 →
      maxTipFanDegree D ≤ 3)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hOb : TopoB151719ZeroObligation D) :
    False := by
  have hm30 : D.m = 30 := hOb.1
  have hC1Ub := hOb.2.2.2.2.1
  have hNotFam := hOb.2.2.2.2.2.2.1
  have hCons := hOb.2.2.2.2.2.2.2.2.2.2.1
  have hRt := hOb.2.2.2.2.2.2.2.2.2.2.2.2
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hFLe := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hK7False : shellCount D = 7 → False := shellCount_eq_seven_impossible_of_conn D hT hConn
  have hK8Zero : shellCount D = 8 → singlePocketCount D = 0 ∧ doublePocketCount D = 0 :=
    fun h8 => let r := pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn h8; ⟨r.2.1, r.2.2⟩
  have hK9Le2 : shellCount D = 9 → (pureShellSites D).card ≤ 2 :=
    pureShell_card_le_two_of_shellCount_eq_nine_of_conn D hT hConn
  have hK9C21 : shellCount D = 9 → doublePocketCount D = 1 → singlePocketCount D = 0 :=
    fun h9 hc2 => by have := hK9Le2 h9; omega
  have hB19Le : D.B ≤ 19 := by
    have := hT.2.2.2.2 hm30
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h <;> omega
  have hPickA0 : ∀ (fd si : Nat) (box : DomainBox),
      (fd, si, box) ∈ ([
        ( 21, 4, mkK4RouteBoxG 30 16  8 6 0 0 0 0  0 0 0 0 6 0 3 0 3),
        ( 31, 5, mkK4RouteBoxG 30 16 10 4 0 0 0 0  0 1 1 0 2 0 3 0 3),
        ( 31, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1 10 1 1 0 2 0 3 0 3),
        ( 31, 1, mkK4RouteBoxG 30 16  9 5 0 0 0 0  0 1 1 0 4 0 3 0 3),
        ( 37, 2, mkK4RouteBoxG 30 16  8 6 1 0 0 0  0 0 0 0 6 0 3 0 3),
        ( 37, 1, mkK4RouteBoxG 30 16  9 5 1 0 0 0  2 0 0 0 4 0 3 0 3),
        ( 34, 0, mkK4RouteBoxG 30 16  9 5 1 0 0 0  0 1 1 0 4 0 3 0 3),
        ( 92, 0, mkK4RouteBoxG 30 16  9 5 0 0 0 1  2 0 0 0 4 0 3 0 3),
        ( 21, 7, mkK4RouteBoxG 30 17  8 5 0 0 0 0  0 0 0 0 4 0 4 0 3),
        ( 50, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 0  0 1 1 0 2 0 4 0 3),
        (143, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 1 10 1 1 0 1 0 4 0 3),
        ( 22, 9, mkK4RouteBoxG 30 17  8 5 1 0 0 0  0 0 0 0 4 0 4 0 3),
        ( 56, 0, mkK4RouteBoxG 30 17  9 4 1 0 0 0  0 1 1 0 2 0 4 0 3),
        ( 23, 6, mkK4RouteBoxG 30 17  8 5 2 0 0 0  0 0 0 0 4 0 4 0 3),
        (134, 0, mkK4RouteBoxG 30 17  9 4 2 0 0 0  0 1 1 0 2 0 4 0 3)
      ] : List (Nat × Nat × DomainBox)) →
      extractDomainPoint D ∈ box → False := fun _ _ _ hmem hMem =>
    close_of_fdSliceGuardedD2 hShardOnlineOk hK4A1 D hT
      (List.all_eq_true.mp topoB151719_a0_slice_guarded_ok _ hmem) hMem
  have hPickA1 : ∀ (fd si : Nat) (box : DomainBox),
      (fd, si, box) ∈ ([
        ( 28, 0, mkK4RouteBox 30 16  8 6 0 0 1 0  8 0 0 0 6),
        ( 47, 0, mkK4RouteBox 30 17  8 5 0 0 1 0  8 0 0 0 4),
        ( 67, 0, mkK4RouteBox 30 17  8 5 1 0 1 0  8 0 0 0 4),
        (105, 0, mkK4RouteBox 30 17  8 5 2 0 1 0  8 0 0 0 4)
      ] : List (Nat × Nat × DomainBox)) →
      extractDomainPoint D ∈ box → attachedLeafCount D = 1 → False := fun _ _ _ hmem hMem ha1 =>
    close_a1_of_fdSliceRouteReal hK4A1 D hT
      (List.all_eq_true.mp topoB151719_a1_fd_ok _ hmem) hMem ha1
  have hPickEmbA1 : ∀ (fd B K d e1 fHi : Nat),
      (⟨fd, 0, mkK4RouteBox 30 B K d e1 0 1 0 K 0 0 0 fHi⟩ : FdSliceRouteEntry) ∈ embeddedLeafTargetTable →
      D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      quadCapCount D = 0 → attachedLeafCount D = 1 → doublePocketCount D = 0 →
      dddFaceCount D ≤ fHi → False := fun _ _ _ _ _ _ hmem hB hK hd he1 he2 ha1 hc2 hfHi => by
    have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
    exact close_a1_of_fdSliceRouteReal hK4A1 D hT
      (List.all_eq_true.mp embeddedLeafTargetTable_ok _ hmem)
      (extractDomainPoint_mem_mkK4RouteBox D hB19Le hm30 hB hK hd he1 he2 ha1
        (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) hfHi) ha1
  have hOB3_K10_c1 : ∀ {c1 : Nat}, shellCount D = 10 → 6 ≤ c1 →
      c1 ≤ (pureShellSites D).card → False := fun hK10 h6 hle => by
    let CR := extractDeepCoreRing D hT hConn
    have hring := deepCoreRing_R_add_pureShell_card D CR
    have hR5 := (ob3_pureShell_card_ge_of_conn D hT hConn CR).1
    omega
  rcases hRt with hSl | hRes
  · obtain ⟨he2, hBcases⟩ := hSl
    rcases hBcases with ⟨hB16, h16⟩ | ⟨hB17, h17⟩
    · have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
      have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
      rcases h16 with ⟨he1, ha1, hc2, hd⟩ | ⟨he1, ha0, hc2Le, hd⟩ | ⟨he1, ha0, hc2Le, hd⟩
      · rcases hd with hd | hd
        · exact hPickA1 28 0 (mkK4RouteBox 30 16 8 6 0 0 1 0 8 0 0 0 6) (by simp)
            (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha1
              (Nat.zero_le _) (by have := singlePocketCount_le_shellCount D; omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)) ha1
        · exact hK7False (by omega)
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
        · rcases hd with hd | hd | hd | hd
          · -- (16, 4, 0, c2=0): fam_c1Max = 5 → c1 ≥ 6 → CR.R ≤ 4
            rw [hB16, hd, he1, he2, ha0, hc20] at hNotFam
            have hc1Ge6 : 6 ≤ singlePocketCount D := fam_false_c1_ge hNotFam (by decide)
            exact hOB3_K10_c1 (by omega) hc1Ge6 (by omega)
          · -- (16, 5, 0, c2=0): K = 9 → c1 ∈ {1, 2} → fd[92][0]
            have hc1Le2 : singlePocketCount D ≤ 2 := by have := hK9Le2 (by omega); omega
            rw [hB16, hd, he1, he2, ha0, hc20] at hNotFam
            have hc1Ge1 : 1 ≤ singlePocketCount D := fam_false_c1_ge hNotFam (by decide)
            exact hPickA0 92 0 (mkK4RouteBoxG 30 16 9 5 0 0 0 1 2 0 0 0 4 0 3 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Ge1 hc1Le2
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
          · have hc10 := (hK8Zero (by omega)).1
            exact hPickA0 21 4 (mkK4RouteBoxG 30 16 8 6 0 0 0 0 0 0 0 0 6 0 3 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
          · exact hK7False (by omega)
        · rcases hd with hd | hd | hd | hd
          · by_cases hc10 : singlePocketCount D = 0
            · exact hPickA0 31 5 (mkK4RouteBoxG 30 16 10 4 0 0 0 0 0 1 1 0 2 0 3 0 3) (by simp)
                (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                  (by omega) (by omega) (Nat.zero_le _)
                  (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                  (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
            · exact hPickA0 31 0 (mkK4RouteBoxG 30 16 10 4 0 0 0 1 10 1 1 0 2 0 3 0 3) (by simp)
                (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 (by omega)
                  (by have := singlePocketCount_le_shellCount D; omega)
                  (by omega) (by omega) (Nat.zero_le _)
                  (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                  (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
          · have hc10 := hK9C21 (by omega) hc21
            exact hPickA0 31 1 (mkK4RouteBoxG 30 16 9 5 0 0 0 0 0 1 1 0 4 0 3 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
          · have := (hK8Zero (by omega)).2; omega
          · exact hK7False (by omega)
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
        · rcases hd with hd | hd | hd
          · have hc1Le2 : singlePocketCount D ≤ 2 := by have := hK9Le2 (by omega); omega
            exact hPickA0 37 1 (mkK4RouteBoxG 30 16 9 5 1 0 0 0 2 0 0 0 4 0 3 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 (Nat.zero_le _) hc1Le2
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
          · have hc10 := (hK8Zero (by omega)).1
            exact hPickA0 37 2 (mkK4RouteBoxG 30 16 8 6 1 0 0 0 0 0 0 0 6 0 3 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
          · exact hK7False (by omega)
        · rcases hd with hd | hd | hd
          · have hc10 := hK9C21 (by omega) hc21
            exact hPickA0 34 0 (mkK4RouteBoxG 30 16 9 5 1 0 0 0 0 1 1 0 4 0 3 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB16 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
          · have := (hK8Zero (by omega)).2; omega
          · exact hK7False (by omega)
    · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
      have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
      rcases h17 with ⟨he1, ha1, hc2, hd⟩ | ⟨he1, ha1, hc2, hd⟩ | ⟨he1, ha1, hc2, hd⟩ |
        ⟨he1, ha0, hc2Le, hd⟩ | ⟨he1, ha0, hc2Le, hd⟩ | ⟨he1, ha0, hc2Le, hd⟩
      · rcases hd with hd | hd
        · exact hPickA1 47 0 (mkK4RouteBox 30 17 8 5 0 0 1 0 8 0 0 0 4) (by simp)
            (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
              (Nat.zero_le _) (by have := singlePocketCount_le_shellCount D; omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)) ha1
        · exact hK7False (by omega)
      · rcases hd with hd | hd
        · exact hPickA1 67 0 (mkK4RouteBox 30 17 8 5 1 0 1 0 8 0 0 0 4) (by simp)
            (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
              (Nat.zero_le _) (by have := singlePocketCount_le_shellCount D; omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)) ha1
        · exact hK7False (by omega)
      · rcases hd with hd | hd
        · exact hPickA1 105 0 (mkK4RouteBox 30 17 8 5 2 0 1 0 8 0 0 0 4) (by simp)
            (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
              (Nat.zero_le _) (by have := singlePocketCount_le_shellCount D; omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)) ha1
        · exact hK7False (by omega)
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
        · rcases hd with ⟨hd, _⟩ | hd | hd | hd
          · -- (17, 3, 0, c2=0): fam_c1Max = 5 → c1 ≥ 6 → CR.R ≤ 4
            rw [hB17, hd, he1, he2, ha0, hc20] at hNotFam
            have hc1Ge6 : 6 ≤ singlePocketCount D := fam_false_c1_ge hNotFam (by decide)
            exact hOB3_K10_c1 (by omega) hc1Ge6 (by omega)
          · -- (17, 4, 0, c2=0): K = 9 → c1 ≤ 2, fam covers {0,1} → c1 = 2
            have hc1Le2 : singlePocketCount D ≤ 2 := by have := hK9Le2 (by omega); omega
            rw [hB17, hd, he1, he2, ha0, hc20] at hNotFam
            have hc1Ge2 : 2 ≤ singlePocketCount D := fam_false_c1_ge hNotFam (by decide)
            have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe
            by_cases hgC4e : maxCoreFanDegree D = 4
            · exact close_of_partSliceGuarded hShardOnlineOk hK4A1 D hT b17D4C20_guarded_ok.2.1
                (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                  (by omega) (by omega) (Nat.zero_le _) hf2 (by omega) (by omega) (Nat.zero_le _) hgT4)
            · by_cases hgT4e : maxTipFanDegree D = 4
              · exact close_of_partSliceGuarded hShardOnlineOk hK4A1 D hT b17D4C20_guarded_ok.2.2
                  (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                    (by omega) (by omega) (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (by omega) (by omega))
              · exact close_of_partSliceGuarded hShardOnlineOk hK4A1 D hT b17D4C20_guarded_ok.1
                  (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                    (by omega) (by omega) (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
          · have hc10 := (hK8Zero (by omega)).1
            exact hPickA0 21 7 (mkK4RouteBoxG 30 17 8 5 0 0 0 0 0 0 0 0 4 0 4 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC4 (Nat.zero_le _) (maxTipFanDegree_le_three_of_c1_zero hc10))
          · exact hK7False (by omega)
        · rcases hd with ⟨hd, hc1ge1⟩ | hd | hd | hd
          · have hgT3 := hTip4B17 D hT hm30 hB17 hc21
            exact hPickA0 143 0 (mkK4RouteBoxG 30 17 10 3 0 0 0 1 10 1 1 0 1 0 4 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 hc1ge1
                (by have := singlePocketCount_le_shellCount D; omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT3)
          · have hc10 := hK9C21 (by omega) hc21
            have hgT3 := hTip4B17 D hT hm30 hB17 hc21
            exact hPickA0 50 0 (mkK4RouteBoxG 30 17 9 4 0 0 0 0 0 1 1 0 2 0 4 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT3)
          · have := (hK8Zero (by omega)).2; omega
          · exact hK7False (by omega)
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
        · rcases hd with hd | hd | hd
          · -- (17, 4, 1, c2=0): K = 9 → c1 ≤ 2 → inMultiDeepFamilyTable = true.
            have hc1Le2 : singlePocketCount D ≤ 2 := by have := hK9Le2 (by omega); omega
            rw [hB17, hd, he1, he2, ha0, hc20] at hNotFam
            have := fam_false_c1_ge hNotFam (m := 3) (by decide); omega
          · have hc10 := (hK8Zero (by omega)).1
            exact hPickA0 22 9 (mkK4RouteBoxG 30 17 8 5 1 0 0 0 0 0 0 0 4 0 4 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC4 (Nat.zero_le _) (maxTipFanDegree_le_three_of_c1_zero hc10))
          · exact hK7False (by omega)
        · rcases hd with hd | hd | hd
          · have hc10 := hK9C21 (by omega) hc21
            have hgT3 := hTip4B17 D hT hm30 hB17 hc21
            exact hPickA0 56 0 (mkK4RouteBoxG 30 17 9 4 1 0 0 0 0 1 1 0 2 0 4 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT3)
          · have := (hK8Zero (by omega)).2; omega
          · exact hK7False (by omega)
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
        · rcases hd with hd | hd | hd
          · -- (17, 4, 2, c2=0): K = 9 → c1 ≤ 2 → inMultiDeepFamilyTable = true.
            have hc1Le2 : singlePocketCount D ≤ 2 := by have := hK9Le2 (by omega); omega
            rw [hB17, hd, he1, he2, ha0, hc20] at hNotFam
            have := fam_false_c1_ge hNotFam (m := 3) (by decide); omega
          · have hc10 := (hK8Zero (by omega)).1
            exact hPickA0 23 6 (mkK4RouteBoxG 30 17 8 5 2 0 0 0 0 0 0 0 4 0 4 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC4 (Nat.zero_le _) (maxTipFanDegree_le_three_of_c1_zero hc10))
          · exact hK7False (by omega)
        · rcases hd with hd | hd | hd
          · have hc10 := hK9C21 (by omega) hc21
            have hgT3 := hTip4B17 D hT hm30 hB17 hc21
            exact hPickA0 134 0 (mkK4RouteBoxG 30 17 9 4 2 0 0 0 0 1 1 0 2 0 4 0 3) (by simp)
              (extract_mem_mkK4RouteBoxG D hm30 hB17 (by omega) hd he1 he2 ha0 (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _)
                (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
                (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT3)
          · have := (hK8Zero (by omega)).2; omega
          · exact hK7False (by omega)
  · -- `TopoB151719K4Residual`
    have haLe1 := attachedLeafCount_le_one_of_m30 D hT hm30
    by_cases ha0 : attachedLeafCount D = 0
    · obtain ⟨e, he, _, hMem⟩ := topoB151719_k4Residual_a0_fully_closed D hT hm30 hC1Ub ha0
        (ha0 ▸ hRes) (ha0 ▸ hNotFam)
      by_cases h330 : e.box = mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4
      · -- Reroute `(17, 2, 1, 0, 0, c2=0, c1∈[6,7], gTip=4)` to `fd[177][1]`.
        have hMem177 : extractDomainPoint D ∈
            mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4 := by
          rwa [← h330]
        exact close_of_fdSliceGuardedD2 hShardOnlineOk hK4A1 D hT
          residualA0_except_3_3_0_guarded_ok.2 hMem177
      · have hInFilt : e ∈ residualA0RouteTable.filter
            (fun x => !(x.box == mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4)) := by
          refine List.mem_filter.mpr ⟨he, ?_⟩
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          exact h330
        exact close_of_partSliceGuarded hShardOnlineOk hK4A1 D hT
          (List.all_eq_true.mp residualA0_except_3_3_0_guarded_ok.1 e hInFilt) hMem
    · have ha1 : attachedLeafCount D = 1 := by omega
      have hRes1 := ha1 ▸ hRes
      rcases hRes1 with ⟨he2, hCases⟩
      rcases hCases with ⟨_, _, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ |
        ⟨hB16, he1, _, hc2, hdLo, hdHi⟩ | ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ |
        ⟨_, _, h0, _⟩ | ⟨hB17, he1Le, _, hc2, hdLo, hdHi⟩ | ⟨_, _, h0, _⟩
      · omega
      · omega
      · omega
      · rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨ deepCount D = 5 by omega)
          with hd | hd | hd | hd
        · exact hPickEmbA1 24 16 12 2 0 0 (by simp [embeddedLeafTargetTable]) hB16 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 25 16 11 3 0 1 (by simp [embeddedLeafTargetTable]) hB16 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 26 16 10 4 0 2 (by simp [embeddedLeafTargetTable]) hB16 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 27 16 9 5 0 4 (by simp [embeddedLeafTargetTable]) hB16 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
      · omega
      · omega
      · omega
      · rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega)
          with he1 | he1 | he1 <;>
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
        · exact hPickEmbA1 44 17 11 2 0 0 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 45 17 10 3 0 1 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 46 17 9 4 0 2 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 64 17 11 2 1 0 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 65 17 10 3 1 1 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 66 17 9 4 1 2 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 102 17 11 2 2 0 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 103 17 10 3 2 1 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
        · exact hPickEmbA1 104 17 9 4 2 2 (by simp [embeddedLeafTargetTable]) hB17 (by omega) hd he1 he2 ha1 hc2
            (by have := hFLe; rw [hd, fMaxPlanarNonOuterplanar] at this; exact this)
      · omega

/-! ## Section 6: `hK4_18_guarded` (Field #1 `.topoB18M3SGe1HConn`) -/

private theorem topoB18_a0_slice_guarded_ok :
    ([
      ( 21, 10, mkK4RouteBoxG 30 18  8 4 0 0 0 0  0 0 0 0 2 0 4 0 3),
      ( 22,  6, mkK4RouteBoxG 30 18  8 4 1 0 0 0  0 0 0 0 2 0 4 0 3),
      ( 23,  4, mkK4RouteBoxG 30 18  8 4 2 0 0 0  0 0 0 0 2 0 4 0 3),
      ( 73,  0, mkK4RouteBoxG 30 18  8 4 3 0 0 0  0 0 0 0 2 0 4 0 3),
      ( 78,  0, mkK4RouteBoxG 30 18  9 3 0 0 0 0  0 1 1 0 1 0 4 0 3),
      ( 82,  0, mkK4RouteBoxG 30 18  9 3 1 0 0 0  0 1 1 0 1 0 4 0 3),
      (138,  0, mkK4RouteBoxG 30 18  9 3 2 0 0 0  0 1 1 0 1 0 4 0 3),
      (166,  0, mkK4RouteBoxG 30 18  9 3 3 0 0 0  0 1 1 0 1 0 4 0 3),
      ( 87,  0, mkK4RouteBoxG 30 18  8 4 0 1 0 0  0 0 0 0 2 0 4 0 3),
      ( 87,  1, mkK4RouteBoxG 30 18  9 3 0 1 0 0  9 0 0 0 1 0 4 0 3),
      ( 87,  2, mkK4RouteBoxG 30 18 10 2 0 1 0 0 10 0 0 0 0 0 4 0 3),
      ( 85,  0, mkK4RouteBoxG 30 18  9 3 0 1 0 0  0 1 1 0 1 0 4 0 3),
      ( 86,  0, mkK4RouteBoxG 30 18 10 2 0 1 0 0 10 1 1 0 0 0 4 0 3)
    ] : List (Nat × Nat × DomainBox)).all (fun (fd, si, box) =>
      checkFdSliceGuardedD2 fd si box) = true := by
  native_decide

private theorem fd76_a1_ok :
    checkFdSliceRouteReal 76 0 (mkK4RouteBox 30 18 8 4 0 0 1 0 8 0 0 0 2) = true := by
  native_decide

/-- **6. Guarded `hK4_18_guarded` (Field #1 `.topoB18M3SGe1HConn`)**. -/
theorem hK4_18_guarded
    (hShardOnlineOk : ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      {pi : Fin 20} {bi si : Nat} {rawBun rawPot : Array Int}
      {bun : K4RawBundle} {pots : Array K4PotSlice}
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
      (_ha1 : (bun.slices.getD si default).a = 1), False)
    (hTip4B18 : ∀ D, ResidualTarget D → D.m = 30 → D.B = 18 → quadCapCount D = 1 →
      maxTipFanDegree D ≤ 3)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hOb : TopoB18ZeroObligation D) :
    False := by
  have hm30 : D.m = 30 := hOb.1
  have hB18 : D.B = 18 := hOb.2.1
  have hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D := by
    have := hOb.2.2.2.2.1; omega
  have hNotFam := hOb.2.2.2.2.2.2.1
  have hCons := hOb.2.2.2.2.2.2.2.2.1
  have hRt := hOb.2.2.2.2.2.2.2.2.2.2.1
  have hNotD5C2 := hOb.2.2.2.2.2.2.2.2.2.2.2
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hFLe := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
  have hK7False : shellCount D = 7 → False := shellCount_eq_seven_impossible_of_conn D hT hConn
  have hK8Zero : shellCount D = 8 → singlePocketCount D = 0 ∧ doublePocketCount D = 0 :=
    fun h8 => let r := pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn h8; ⟨r.2.1, r.2.2⟩
  have hK9Le2 : shellCount D = 9 → (pureShellSites D).card ≤ 2 :=
    pureShell_card_le_two_of_shellCount_eq_nine_of_conn D hT hConn
  have hK9C21 : shellCount D = 9 → doublePocketCount D = 1 → singlePocketCount D = 0 :=
    fun h9 hc2 => by have := hK9Le2 h9; omega
  have hPickA0 : ∀ (fd si : Nat) (box : DomainBox),
      (fd, si, box) ∈ ([
        ( 21, 10, mkK4RouteBoxG 30 18  8 4 0 0 0 0  0 0 0 0 2 0 4 0 3),
        ( 22,  6, mkK4RouteBoxG 30 18  8 4 1 0 0 0  0 0 0 0 2 0 4 0 3),
        ( 23,  4, mkK4RouteBoxG 30 18  8 4 2 0 0 0  0 0 0 0 2 0 4 0 3),
        ( 73,  0, mkK4RouteBoxG 30 18  8 4 3 0 0 0  0 0 0 0 2 0 4 0 3),
        ( 78,  0, mkK4RouteBoxG 30 18  9 3 0 0 0 0  0 1 1 0 1 0 4 0 3),
        ( 82,  0, mkK4RouteBoxG 30 18  9 3 1 0 0 0  0 1 1 0 1 0 4 0 3),
        (138,  0, mkK4RouteBoxG 30 18  9 3 2 0 0 0  0 1 1 0 1 0 4 0 3),
        (166,  0, mkK4RouteBoxG 30 18  9 3 3 0 0 0  0 1 1 0 1 0 4 0 3),
        ( 87,  0, mkK4RouteBoxG 30 18  8 4 0 1 0 0  0 0 0 0 2 0 4 0 3),
        ( 87,  1, mkK4RouteBoxG 30 18  9 3 0 1 0 0  9 0 0 0 1 0 4 0 3),
        ( 87,  2, mkK4RouteBoxG 30 18 10 2 0 1 0 0 10 0 0 0 0 0 4 0 3),
        ( 85,  0, mkK4RouteBoxG 30 18  9 3 0 1 0 0  0 1 1 0 1 0 4 0 3),
        ( 86,  0, mkK4RouteBoxG 30 18 10 2 0 1 0 0 10 1 1 0 0 0 4 0 3)
      ] : List (Nat × Nat × DomainBox)) →
      extractDomainPoint D ∈ box → False := fun _ _ _ hmem hMem =>
    close_of_fdSliceGuardedD2 hShardOnlineOk hK4A1 D hT
      (List.all_eq_true.mp topoB18_a0_slice_guarded_ok _ hmem) hMem
  have hD3FamFalse : ∀ {e1 : Nat}, singleEarCount D = e1 → e1 ≤ 3 →
      quadCapCount D = 0 → attachedLeafCount D = 0 → doublePocketCount D = 0 →
      deepCount D = 3 → False := fun {e1} he1 hle he2 ha0 hc2 hd3 => by
    have hc1Le2 : singlePocketCount D ≤ 2 := by have := hK9Le2 (by omega); omega
    rw [hd3, he1, he2, ha0, hc2] at hNotFam
    rcases (show e1 = 0 ∨ e1 = 1 ∨ e1 = 2 ∨ e1 = 3 by omega) with h | h | h | h <;> rw [h] at hNotFam
    · have := fam_false_c1_ge hNotFam (m := 3) (by decide); omega
    · have := fam_false_c1_ge hNotFam (m := 3) (by decide); omega
    · have := fam_false_c1_ge hNotFam (m := 3) (by decide); omega
    · have := fam_false_c1_ge hNotFam (m := 3) (by decide); omega
  have hgT3OfC1Zero : singlePocketCount D = 0 → maxTipFanDegree D ≤ 3 :=
    maxTipFanDegree_le_three_of_c1_zero
  rcases hRt with hSl | hRes
  · rcases hSl with ⟨he2, ha1, he1, hc2, hd⟩ | ⟨he2, ha0, he1, hc2Le, hd⟩ |
      ⟨he2, ha0, he1, hc2Le, hd⟩ | ⟨he2, ha0, he1, hc2Le, hd⟩ |
      ⟨he2, ha0, he1, hc2Le, hd⟩ | ⟨he2, ha0, he1, hc2, hd⟩ |
      ⟨he2, ha0, he1, hc2Le, hd⟩ | ⟨he2, ha0, he1, hc2, hd⟩
    · rcases hd with hd | hd
      · exact close_a1_of_fdSliceRouteReal hK4A1 D hT fd76_a1_ok
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha1
            (Nat.zero_le _) (by have := singlePocketCount_le_shellCount D; omega)
            (by omega) (by omega) (Nat.zero_le _)
            (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)) ha1
      · exact hK7False (by omega)
    · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
      · rcases hd with hd | hd | hd
        · exact hD3FamFalse he1 (by omega) he2 ha0 hc20 hd
        · have hc10 := (hK8Zero (by omega)).1
          exact hPickA0 21 10 (mkK4RouteBoxG 30 18 8 4 0 0 0 0 0 0 0 0 2 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · exact hK7False (by omega)
      · rcases hd with hd | hd | hd
        · have hc10 := hK9C21 (by omega) hc21
          exact hPickA0 78 0 (mkK4RouteBoxG 30 18 9 3 0 0 0 0 0 1 1 0 1 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · have := (hK8Zero (by omega)).2; omega
        · exact hK7False (by omega)
    · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
      · rcases hd with hd | hd | hd
        · exact hD3FamFalse he1 (by omega) he2 ha0 hc20 hd
        · have hc10 := (hK8Zero (by omega)).1
          exact hPickA0 22 6 (mkK4RouteBoxG 30 18 8 4 1 0 0 0 0 0 0 0 2 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · exact hK7False (by omega)
      · rcases hd with hd | hd | hd
        · have hc10 := hK9C21 (by omega) hc21
          exact hPickA0 82 0 (mkK4RouteBoxG 30 18 9 3 1 0 0 0 0 1 1 0 1 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · have := (hK8Zero (by omega)).2; omega
        · exact hK7False (by omega)
    · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
      · rcases hd with hd | hd | hd
        · exact hD3FamFalse he1 (by omega) he2 ha0 hc20 hd
        · have hc10 := (hK8Zero (by omega)).1
          exact hPickA0 23 4 (mkK4RouteBoxG 30 18 8 4 2 0 0 0 0 0 0 0 2 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · exact hK7False (by omega)
      · rcases hd with hd | hd | hd
        · have hc10 := hK9C21 (by omega) hc21
          exact hPickA0 138 0 (mkK4RouteBoxG 30 18 9 3 2 0 0 0 0 1 1 0 1 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · have := (hK8Zero (by omega)).2; omega
        · exact hK7False (by omega)
    · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
      · rcases hd with hd | hd
        · exact hD3FamFalse he1 (by omega) he2 ha0 hc20 hd
        · have hc10 := (hK8Zero (by omega)).1
          exact hPickA0 73 0 (mkK4RouteBoxG 30 18 8 4 3 0 0 0 0 0 0 0 2 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
      · rcases hd with hd | hd
        · have hc10 := hK9C21 (by omega) hc21
          exact hPickA0 166 0 (mkK4RouteBoxG 30 18 9 3 3 0 0 0 0 1 1 0 1 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · have := (hK8Zero (by omega)).2; omega
    · exact hK7False (by omega)
    · have hgT3 := hTip4B18 D hT hm30 hB18 he2
      rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc20 | hc21
      · rcases hd with hd | hd | hd
        · exact hPickA0 87 2 (mkK4RouteBoxG 30 18 10 2 0 1 0 0 10 0 0 0 0 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (Nat.zero_le _)
              (by have := singlePocketCount_le_shellCount D; omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT3)
        · exact hPickA0 87 1 (mkK4RouteBoxG 30 18 9 3 0 1 0 0 9 0 0 0 1 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (Nat.zero_le _)
              (by have := singlePocketCount_le_shellCount D; omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT3)
        · have hc10 := (hK8Zero (by omega)).1
          exact hPickA0 87 0 (mkK4RouteBoxG 30 18 8 4 0 1 0 0 0 0 0 0 2 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
      · rcases hd with hd | hd | hd
        · exact hPickA0 86 0 (mkK4RouteBoxG 30 18 10 2 0 1 0 0 10 1 1 0 0 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (Nat.zero_le _)
              (by have := singlePocketCount_le_shellCount D; omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT3)
        · have hc10 := hK9C21 (by omega) hc21
          exact hPickA0 85 0 (mkK4RouteBoxG 30 18 9 3 0 1 0 0 0 1 1 0 1 0 4 0 3) (by simp)
            (extract_mem_mkK4RouteBoxG D hm30 hB18 (by omega) hd he1 he2 ha0 (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _)
              (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)
              (Nat.zero_le _) hgC4 (Nat.zero_le _) (hgT3OfC1Zero hc10))
        · have := (hK8Zero (by omega)).2; omega
    · exact hK7False (by omega)
  · -- `TopoB18K4Residual`
    have haLe1 := attachedLeafCount_le_one_of_m30 D hT hm30
    by_cases ha0 : attachedLeafCount D = 0
    · obtain ⟨e, he, _, hMem⟩ := topoB18_k4Residual_a0_fully_closed D hT hm30 hB18 hC1Ub ha0
        (ha0 ▸ hRes) (fun ⟨hd5, hc21⟩ => hNotD5C2 ⟨hm30, hB18, hd5, hc21, ha0, by
          rcases hRes with ⟨_, he1, he2, _, _⟩ | ⟨_, he1, he2, _, _⟩ | ⟨hd2, _⟩ | ⟨hd2, _⟩ | ⟨hd3, _⟩
          · exact Or.inl ⟨he1, he2⟩
          · exact Or.inr ⟨he1, he2⟩
          · omega
          · omega
          · omega⟩) (ha0 ▸ hNotFam)
      have hNot330 : e.box ≠ mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4 := fun hEq => by
        rw [hEq] at hMem
        have hMemI := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff _ _).mp hMem
        have hbm := hMemI.2.1; rw [IntInterval.mem_iff] at hbm
        dsimp [extractDomainPoint, mkK4RouteBoxG, mkK4RouteBox, IntInterval.point] at hbm; omega
      have hInFilt : e ∈ residualA0RouteTable.filter
          (fun x => !(x.box == mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4)) := by
        refine List.mem_filter.mpr ⟨he, ?_⟩
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        exact hNot330
      exact close_of_partSliceGuarded hShardOnlineOk hK4A1 D hT
        (List.all_eq_true.mp residualA0_except_3_3_0_guarded_ok.1 e hInFilt) hMem
    · have ha1 : attachedLeafCount D = 1 := by omega
      have hRes1 := ha1 ▸ hRes
      rcases hRes1 with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ |
        ⟨hd2, he2, _, he1, hc2⟩ | ⟨hd3, he2, _, he1, hc2⟩
      · omega
      · omega
      · omega
      · have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
        exact close_a1_of_fdSliceRouteReal hK4A1 D hT
          (List.all_eq_true.mp embeddedLeafTargetTable_ok
            ⟨74, 0, mkK4RouteBox 30 18 10 2 0 0 1 0 10 0 0 0 0⟩
            (by simp [embeddedLeafTargetTable]))
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd2 he1 he2 ha1
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (by simpa [fMaxPlanarNonOuterplanar, hd2] using hFLe)) ha1
      · have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
        exact close_a1_of_fdSliceRouteReal hK4A1 D hT
          (List.all_eq_true.mp embeddedLeafTargetTable_ok
            ⟨75, 0, mkK4RouteBox 30 18 9 3 0 0 1 0 9 0 0 0 1⟩
            (by simp [embeddedLeafTargetTable]))
          (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd3 he1 he2 ha1
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
            (by simpa [fMaxPlanarNonOuterplanar, hd3] using hFLe)) ha1

end DiskCovering.N30.Lower.Residual.FlowDuality.GuardedDispatch
