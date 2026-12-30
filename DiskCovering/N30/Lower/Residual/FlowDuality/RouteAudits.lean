module

public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part03
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part08
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part12
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part18
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part03
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part08
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part12
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part18

@[expose] public section

/-!
Closes and audits the exact remaining routing micro-gaps uncovered by
`FlowDuality.RouteSublemmas` and `FlowDuality.RouteTable`:

1. **`TopoB151719` last multi-slice `c2 = 0` gap (`8/8` multi-slice keys CLOSED)**:
   - `Part05[6][0]` (`k4_n30_k9_x_new_k101_bundle`, renamed from certificate
     `k4_n30_k9_s2_new_k101` during Lean shard codegen) has
     `B=17, K=9, d=4, e1=0, e2=0, a=0, gMax=4, s1gMax=3, gThrPrice=0,
     allowS1=1, sMin=2, exactS=0, maxC2=0, f=[0,2], M2=0`.
   - `topoB151719_multiSlice_c2_0_closed_all_5` closes all `5/5` `B ∈ {16, 17}`
     multi-slice `c2 = 0` keys (together with `topoB18_multiSlice_c2_0_closed`:
     **`8/8` CLOSED**).

2. **`TopoB151719K4Residual` & `TopoB18K4Residual \ B18D5C2OneCase` (`a = 0`)**:
   - `residualA0RouteTable_ok` verifies `76` `FlowDuality` slice entries across
     `Part{02..06, 08..14, 16..18}` (checking `checkRawSliceMatchesBox`,
     `checkRawSliceC2PriceBoxGuard`, `gCore.hi ≤ sl.gMax`, and
     `1 ≤ c1.lo → gTip.hi ≤ sl.s1gMax`).
   - `topoB151719_k4Residual_a0_closed` closes **all `28/28` non-gap `a = 0` keys**
     (including all `6/6` `B = 15` keys using `gReqByB 15 = 2`, plus vacuously
     excluding `(17, 3, 0, 0, 0, 0, c1 = 0)` via `inMultiDeepFamilyTable = false`),
     isolating solely `(19, d ∈ {3, 4}, e1 ≤ 2, c2 = 0, c1 ≥ 1, gTip = 4)` and
     `(17, d = 2, e1 = 0, c2 = 0, c1 ∈ {6, 7}, gCore ≤ 3, gTip ≤ 3)`.
   - `topoB18_k4Residual_a0_closed` closes **all `7/7` non-gap `a = 0` keys** in
     `TopoB18K4Residual \ B18D5C2OneCase`, isolating solely
     `(18, d = 2, e1 = 0, c2 = 0, c1 = 6, gCore ≤ 3, gTip ≤ 3)`.

3. **`ActivePartitionTable` typo audit & `m = 29, K = 8` bundle audit**:
   - `activePartitionTable_typo18_audit_ok` proves by `decide +kernel` that
     `⟨18, 2, 0, 0, 8, 2, 1, 1⟩` is the unique row in `d1NoncleanAll54`
     violating `B + kStar + h + a + 1 = 30 ∧ c1 + 2 * c2 = h`
     (`ActivePartitionTable`; `h = 2` instead of `11 - 8 = 3`).
   - `m29_k8_bundles_allowS1_zero_ok` verifies by `native_decide` that all three
     `m = 29, K = 8` bundles (`Part07[18]`, `Part07[19]`, `Part06[15]`) carry
     `nTarget = 29, allowS1 = 0, maxC2 = 0, s1gMax = 0`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (singleEarCount quadCapCount attachedLeafCount singlePocketCount doublePocketCount
   deepShellSites)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval RegimeSet DomainBox extractDomainPoint
   gReqByB fMaxPlanarNonOuterplanar maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D1NoncleanRowKey d1NoncleanOpenChain17 d1NoncleanAll54)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (inMultiDeepFamilyTable dddFaceCount_le_fMaxPlanarNonOuterplanar
   unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (decodeK4RawBundle decodeK4Pot checkRawSliceMatchesBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (checkRawSliceC2PriceBoxGuard)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
  (mkK4RouteBoxG PartSliceRouteEntry partBundles partPots multiSliceC20RouteTable
   multiSliceC20RouteTable_ok checkPartSliceRouteReal topoB151719_multiSlice_c2_0_closed)
open DiskCovering.N30.Lower.Certificates.FlowDuality

/-! ## Section 1: Extended `FlowDuality` Part Lookup & Membership Helper -/

def partBundlesAll : Nat → Option (Array Payload)
  | 2 => some Part02.bundlePayloads
  | 3 => some Part03.bundlePayloads
  | 8 => some Part08.bundlePayloads
  | 12 => some Part12.bundlePayloads
  | 18 => some Part18.bundlePayloads
  | pi => partBundles pi

def partPotsAll : Nat → Option (Array Payload)
  | 2 => some Part02.potPayloads
  | 3 => some Part03.potPayloads
  | 8 => some Part08.potPayloads
  | 12 => some Part12.potPayloads
  | 18 => some Part18.potPayloads
  | pi => partPots pi

/-- Decidable check verifying bundle/pot decode, `checkRawSliceMatchesBox`,
`checkRawSliceC2PriceBoxGuard`, `box.gCore.hi ≤ sl.gMax`, and
`(1 ≤ box.c1.lo → box.gTip.hi ≤ sl.s1gMax)` across all imported `FlowDuality` parts. -/
def checkPartSliceRouteAll (e : PartSliceRouteEntry) : Bool :=
  match partBundlesAll e.pi, partPotsAll e.pi with
  | some bps, some pps =>
    match bps[e.bi]?.bind Payload.decode |>.bind decodeK4RawBundle,
          pps[e.bi]?.bind Payload.decode |>.bind decodeK4Pot with
    | some bun, some pots =>
      let sl := bun.slices.getD e.si default
      decide (e.si < bun.slices.size ∧ bun.slices.size = pots.size) &&
      checkRawSliceMatchesBox bun sl e.box none &&
      checkRawSliceC2PriceBoxGuard sl e.box &&
      decide (e.box.gCore.hi ≤ (sl.gMax : Int)) &&
      (if 1 ≤ e.box.c1.lo then decide (e.box.gTip.hi ≤ (sl.s1gMax : Int)) else true)
    | _, _ => false
  | _, _ => false

theorem checkPartSliceRouteAll_of_sub {e : PartSliceRouteEntry}
    (h : checkPartSliceRouteReal e = true) : checkPartSliceRouteAll e = true := by
  rcases e with ⟨pi, bi, si, box⟩
  unfold checkPartSliceRouteReal at h
  unfold checkPartSliceRouteAll
  cases pi with
  | zero => simp [partBundles] at h
  | succ n =>
    match n with
    | 0 => simp [partBundles] at h
    | 1 => simp [partBundles] at h
    | 2 => simp [partBundles] at h
    | 3 => exact h
    | 4 => exact h
    | 5 => exact h
    | 6 => exact h
    | 7 => simp [partBundles] at h
    | 8 => exact h
    | 9 => exact h
    | 10 => exact h
    | 11 => simp [partBundles] at h
    | 12 => exact h
    | 13 => exact h
    | 14 => exact h
    | 15 => exact h
    | 16 => exact h
    | 17 => simp [partBundles] at h
    | _ + 18 => simp [partBundles] at h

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

/-! ## Section 2: `TopoB151719` Last Multi-Slice `c2 = 0` Gap CLOSED (`5/5`, Total `8/8`) -/

/-- Exact entry in `FlowDuality/Part05[6][0]` (`k4_n30_k9_x_new_k101_bundle`,
in `Certificates/FlowDuality/Part05`). -/
def b17D4C20GapEntry : PartSliceRouteEntry :=
  ⟨5, 6, 0, mkK4RouteBoxG 30 17 9 4 0 0 0 2 9 0 0 0 2 0 4 0 3⟩

theorem part05_6_k9_x_new_closes_b17_d4_gap_ok :
    checkPartSliceRouteReal b17D4C20GapEntry = true := by
  native_decide

/-- **all `5/5` `B ∈ {16, 17}` multi-slice `c2 = 0` keys closed**
(combined with `FlowDuality.RouteSublemmas.topoB18_multiSlice_c2_0_closed`: `8/8` CLOSED!). -/
theorem topoB151719_multiSlice_c2_0_closed_all_5 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (h4ds : 4 ≤ (deepShellSites D).card)
    (he2 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (hKey : (D.B = 16 ∧ deepCount D = 4 ∧ singleEarCount D = 0) ∨
            (D.B = 16 ∧ deepCount D = 5 ∧ singleEarCount D = 0) ∨
            (D.B = 17 ∧ deepCount D = 3 ∧ singleEarCount D = 0 ∧ 1 ≤ singlePocketCount D) ∨
            (D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D = 0) ∨
            (D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D = 1))
    (hNotFam : inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) 0 0 0
      (singlePocketCount D) = false) :
    ∃ e ∈ b17D4C20GapEntry :: multiSliceC20RouteTable,
      checkPartSliceRouteReal e = true ∧ extractDomainPoint D ∈ e.box := by
  by_cases hGap : D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D = 0 ∧
      2 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 5 ∧ dddFaceCount D ≤ 1 ∧
      maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3
  · rcases hGap with ⟨hB17, hd4, he1, hc1Lo, hc1Hi, hf1, hgC3, hgT3⟩
    have hsum := (residual_graph_conservation D hT).1
    exact ⟨b17D4C20GapEntry, List.mem_cons_self, part05_6_k9_x_new_closes_b17_d4_gap_ok,
      mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd4 he1 he2 ha0
        hc1Lo (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega)
        (Nat.zero_le _) (by omega) (Nat.zero_le _) hgT3⟩
  · obtain ⟨e, he, hOk, hMem⟩ :=
      topoB151719_multiSlice_c2_0_closed D hT hm30 h4ds he2 ha0 hc2 hKey hNotFam hGap
    exact ⟨e, List.mem_cons_of_mem _ he, hOk, hMem⟩

/-! ## Section 3: `TopoB151719K4Residual` & `TopoB18K4Residual \ B18D5C2OneCase` (`a = 0`) -/

/-- Verified `76`-entry `a = 0` route table covering:
- **all `28/28` non-gap `a = 0` keys** in `TopoB151719K4Residual` (incl. all `6/6` `B = 15`),
- **all `7/7` non-gap `a = 0` keys** in `TopoB18K4Residual \ B18D5C2OneCase`,
- Partial coverage of `(19, 3..4, 0..2, 0, 0, 0)` (`gTip ≤ 3`),
  `(17, 2, 0, 0, 0, 0, c1 ∈ {6, 7})` (`gCore = 4 ∨ gTip = 4`), and
  `(18, 2, 0, 0, 0, 0, c1 = 6)` (`gCore = 4 ∨ gTip = 4`). -/
def residualA0RouteTable : List PartSliceRouteEntry := [
  -- (15, 2..7, 0, 0, 0, 0): ALL c1, f, gCore ≤ 2, gTip ≤ 2 (`gReqByB 15 = 2`)
  ⟨ 5,  1,  0, mkK4RouteBoxG 30 15 13 2 0 0 0 7  9 0 0 0 0 0 2 0 2⟩,
  ⟨ 5,  1,  1, mkK4RouteBoxG 30 15 12 3 0 0 0 7  8 0 0 0 1 0 2 0 2⟩,
  ⟨ 5,  1,  2, mkK4RouteBoxG 30 15 11 4 0 0 0 6  7 0 0 0 2 0 2 0 2⟩,
  ⟨ 5,  1,  3, mkK4RouteBoxG 30 15 10 5 0 0 0 6  6 0 0 0 4 0 2 0 2⟩,
  ⟨ 5,  1,  4, mkK4RouteBoxG 30 15  9 6 0 0 0 1  5 0 0 0 6 0 2 0 2⟩,
  ⟨ 5,  1,  5, mkK4RouteBoxG 30 15  8 7 0 0 0 1  4 0 0 0 9 0 2 0 2⟩,
  ⟨ 5,  1,  5, mkK4RouteBoxG 30 15  8 7 0 0 0 0  0 0 0 0 9 0 2 0 2⟩,
  -- (16, 2, 0, 0, 0, 0..1)
  ⟨13,  1,  0, mkK4RouteBoxG 30 16 12 2 0 0 0 7  8 0 0 0 0 0 3 0 3⟩,
  ⟨ 2,  2,  0, mkK4RouteBoxG 30 16 12 2 0 0 0 5  6 1 1 0 0 0 3 0 3⟩,
  -- (16, 3, 0, 0, 0, 0..1)
  ⟨14,  0,  0, mkK4RouteBoxG 30 16 11 3 0 0 0 6  7 0 0 0 0 0 2 0 2⟩,
  ⟨14,  1,  0, mkK4RouteBoxG 30 16 11 3 0 0 0 6  7 0 0 1 1 0 2 0 2⟩,
  ⟨14, 16,  0, mkK4RouteBoxG 30 16 11 3 0 0 0 6  7 0 0 0 0 3 3 0 3⟩,
  ⟨ 5, 22,  0, mkK4RouteBoxG 30 16 11 3 0 0 0 6  7 0 0 1 1 3 3 0 3⟩,
  ⟨14, 16,  0, mkK4RouteBoxG 30 16 11 3 0 0 0 6  7 0 0 0 0 0 3 3 3⟩,
  ⟨ 5, 22,  0, mkK4RouteBoxG 30 16 11 3 0 0 0 6  7 0 0 1 1 0 3 3 3⟩,
  ⟨11,  1,  0, mkK4RouteBoxG 30 16 11 3 0 0 0 5  5 1 1 0 1 0 3 0 3⟩,
  -- (16, 2..4, 1, 0, 0, 0..1)
  ⟨16,  1,  0, mkK4RouteBoxG 30 16 12 2 1 0 0 7  8 0 0 0 0 0 3 0 3⟩,
  ⟨16,  1,  0, mkK4RouteBoxG 30 16 12 2 1 0 0 5  6 1 1 0 0 0 3 0 3⟩,
  ⟨ 6,  3,  0, mkK4RouteBoxG 30 16 11 3 1 0 0 6  7 0 0 0 1 0 3 0 3⟩,
  ⟨16,  1,  1, mkK4RouteBoxG 30 16 11 3 1 0 0 5  5 1 1 0 1 0 3 0 3⟩,
  ⟨16,  2,  0, mkK4RouteBoxG 30 16 10 4 1 0 0 6  6 0 0 0 1 0 3 0 3⟩,
  ⟨ 6,  2,  0, mkK4RouteBoxG 30 16 10 4 1 0 0 6  6 0 0 2 2 0 3 0 3⟩,
  ⟨16,  1,  2, mkK4RouteBoxG 30 16 10 4 1 0 0 2  4 1 1 0 2 0 3 0 3⟩,
  -- (17, 2, 0, 0, 0, 1)
  ⟨ 5,  0,  0, mkK4RouteBoxG 30 17 11 2 0 0 0 5  5 1 1 0 0 0 3 0 3⟩,
  ⟨ 4, 10,  0, mkK4RouteBoxG 30 17 11 2 0 0 0 5  5 1 1 0 0 4 4 0 4⟩,
  ⟨ 4, 10,  0, mkK4RouteBoxG 30 17 11 2 0 0 0 5  5 1 1 0 0 0 4 4 4⟩,
  -- (17, 2, 1, 0, 0, 0..1)
  ⟨12,  6,  0, mkK4RouteBoxG 30 17 11 2 1 0 0 6  7 0 0 0 0 0 4 0 3⟩,
  ⟨ 3,  3,  0, mkK4RouteBoxG 30 17 11 2 1 0 0 6  7 0 0 0 0 0 4 4 4⟩,
  ⟨ 6, 21,  0, mkK4RouteBoxG 30 17 11 2 1 0 0 5  5 1 1 0 0 0 2 0 2⟩,
  ⟨ 4,  5,  0, mkK4RouteBoxG 30 17 11 2 1 0 0 5  5 1 1 0 0 3 4 0 3⟩,
  ⟨ 3,  3,  0, mkK4RouteBoxG 30 17 11 2 1 0 0 5  5 1 1 0 0 0 4 4 4⟩,
  ⟨ 4,  5,  0, mkK4RouteBoxG 30 17 11 2 1 0 0 5  5 1 1 0 0 0 4 3 3⟩,
  -- (17, 2, 2, 0, 0, 0..1)
  ⟨ 4,  2,  0, mkK4RouteBoxG 30 17 11 2 2 0 0 6  7 0 0 0 0 0 4 0 3⟩,
  ⟨ 2,  5,  0, mkK4RouteBoxG 30 17 11 2 2 0 0 6  7 0 0 0 0 0 4 4 4⟩,
  ⟨11,  6,  0, mkK4RouteBoxG 30 17 11 2 2 0 0 5  5 1 1 0 0 0 4 0 3⟩,
  ⟨ 3,  8,  0, mkK4RouteBoxG 30 17 11 2 2 0 0 5  5 1 1 0 0 0 4 4 4⟩,
  -- (17, 3, 1..2, 0, 0, 0..1)
  ⟨12,  7,  0, mkK4RouteBoxG 30 17 10 3 1 0 0 6  6 0 0 0 1 0 4 0 3⟩,
  ⟨13, 17,  0, mkK4RouteBoxG 30 17 10 3 1 0 0 6  6 0 0 0 1 0 4 4 4⟩,
  ⟨10,  5,  0, mkK4RouteBoxG 30 17 10 3 1 0 0 2  4 1 1 0 1 0 4 0 3⟩,
  ⟨ 4, 11,  0, mkK4RouteBoxG 30 17 10 3 1 0 0 2  4 1 1 0 1 0 4 4 4⟩,
  ⟨12,  9,  0, mkK4RouteBoxG 30 17 10 3 2 0 0 6  6 0 0 0 1 0 4 0 3⟩,
  ⟨ 4,  8,  0, mkK4RouteBoxG 30 17 10 3 2 0 0 6  6 0 0 0 1 0 4 4 4⟩,
  ⟨ 3,  4,  0, mkK4RouteBoxG 30 17 10 3 2 0 0 2  4 1 1 0 1 0 4 0 3⟩,
  ⟨ 3,  9,  0, mkK4RouteBoxG 30 17 10 3 2 0 0 2  4 1 1 0 1 0 4 4 4⟩,
  -- (19, 2, 0..2, 0, 0, 0)
  ⟨12,  1,  0, mkK4RouteBoxG 30 19  9 2 0 0 0 3  5 0 0 0 0 0 4 0 4⟩,
  ⟨13,  2,  0, mkK4RouteBoxG 30 19  9 2 1 0 0 3  5 0 0 0 0 0 4 0 4⟩,
  ⟨12,  2,  0, mkK4RouteBoxG 30 19  9 2 2 0 0 3  5 0 0 0 0 0 4 0 4⟩,
  -- (18, 2, 0, 0, 0, 1) & (18, 2, 1..3, 0, 0, 0..1)
  ⟨ 8,  1,  0, mkK4RouteBoxG 30 18 10 2 0 0 0 2  4 1 1 0 0 0 4 0 3⟩,
  ⟨ 4, 12,  0, mkK4RouteBoxG 30 18 10 2 0 0 0 2  4 1 1 0 0 0 4 4 4⟩,
  ⟨12, 13,  0, mkK4RouteBoxG 30 18 10 2 1 0 0 6  6 0 0 0 0 0 4 0 3⟩,
  ⟨16,  9,  0, mkK4RouteBoxG 30 18 10 2 1 0 0 6  6 0 0 0 0 0 4 4 4⟩,
  ⟨ 6, 19,  0, mkK4RouteBoxG 30 18 10 2 1 0 0 2  4 1 1 0 0 0 2 0 2⟩,
  ⟨ 4,  7,  0, mkK4RouteBoxG 30 18 10 2 1 0 0 2  4 1 1 0 0 3 4 0 3⟩,
  ⟨ 4, 13,  0, mkK4RouteBoxG 30 18 10 2 1 0 0 2  4 1 1 0 0 0 4 4 4⟩,
  ⟨ 4,  7,  0, mkK4RouteBoxG 30 18 10 2 1 0 0 2  4 1 1 0 0 0 4 3 3⟩,
  ⟨ 9,  3,  0, mkK4RouteBoxG 30 18 10 2 2 0 0 6  6 0 0 0 0 0 4 0 3⟩,
  ⟨ 4,  9,  0, mkK4RouteBoxG 30 18 10 2 2 0 0 6  6 0 0 0 0 0 4 4 4⟩,
  ⟨ 3,  6,  0, mkK4RouteBoxG 30 18 10 2 2 0 0 2  4 1 1 0 0 0 4 0 3⟩,
  ⟨ 3, 10,  0, mkK4RouteBoxG 30 18 10 2 2 0 0 2  4 1 1 0 0 0 4 4 4⟩,
  ⟨13,  6,  0, mkK4RouteBoxG 30 18 10 2 3 0 0 6  6 0 0 0 0 0 4 0 3⟩,
  ⟨ 3,  7,  0, mkK4RouteBoxG 30 18 10 2 3 0 0 6  6 0 0 0 0 0 4 4 4⟩,
  ⟨ 3,  5,  0, mkK4RouteBoxG 30 18 10 2 3 0 0 2  4 1 1 0 0 0 4 0 3⟩,
  ⟨ 3, 11,  0, mkK4RouteBoxG 30 18 10 2 3 0 0 2  4 1 1 0 0 0 4 4 4⟩,
  -- Partial: (19, 3..4, 0..2, 0, 0, 0) (`gTip ≤ 3` when `c1 ≥ 1`)
  ⟨18,  0,  1, mkK4RouteBoxG 30 19  8 3 0 0 0 1  4 0 0 0 1 0 4 0 3⟩,
  ⟨16,  0,  7, mkK4RouteBoxG 30 19  8 3 1 0 0 1  4 0 0 0 1 0 4 0 3⟩,
  ⟨11,  0,  7, mkK4RouteBoxG 30 19  8 3 2 0 0 1  4 0 0 0 1 0 4 0 3⟩,
  ⟨18,  0,  2, mkK4RouteBoxG 30 19  7 4 0 0 0 1  3 0 0 0 2 0 4 0 3⟩,
  ⟨18,  0,  2, mkK4RouteBoxG 30 19  7 4 0 0 0 0  0 0 0 0 2 0 4 0 4⟩,
  ⟨16,  0,  5, mkK4RouteBoxG 30 19  7 4 1 0 0 1  3 0 0 0 2 0 4 0 3⟩,
  ⟨16,  0,  5, mkK4RouteBoxG 30 19  7 4 1 0 0 0  0 0 0 0 2 0 4 0 4⟩,
  ⟨11,  0,  3, mkK4RouteBoxG 30 19  7 4 2 0 0 1  3 0 0 0 2 0 4 0 3⟩,
  ⟨11,  0,  3, mkK4RouteBoxG 30 19  7 4 2 0 0 0  0 0 0 0 2 0 4 0 4⟩,
  -- Partial: (17, 2, 0, 0, 0, 0, c1 ∈ {6, 7}) & (18, 2, 0, 0, 0, 0, c1 = 6) (`gCore = 4 ∨ gTip = 4`)
  ⟨17,  9,  0, mkK4RouteBoxG 30 17 11 2 0 0 0 6  7 0 0 0 0 4 4 0 4⟩,
  ⟨17,  9,  0, mkK4RouteBoxG 30 17 11 2 0 0 0 6  7 0 0 0 0 0 4 4 4⟩,
  ⟨14, 18,  0, mkK4RouteBoxG 30 18 10 2 0 0 0 6  6 0 0 0 0 4 4 0 4⟩,
  ⟨14, 18,  0, mkK4RouteBoxG 30 18 10 2 0 0 0 6  6 0 0 0 0 0 4 4 4⟩
]

theorem residualA0RouteTable_ok :
    residualA0RouteTable.all checkPartSliceRouteAll = true := by
  native_decide

private lemma fam_false_c1_gt {B d e1 e2 a c2 c1 m : Nat}
    (hF : inMultiDeepFamilyTable B d e1 e2 a c2 c1 = false)
    (hAll : (List.range (m + 1)).all (fun c => inMultiDeepFamilyTable B d e1 e2 a c2 c) = true) :
    m + 1 ≤ c1 := by
  by_contra hlt; push Not at hlt
  have hT := List.all_eq_true.mp hAll c1 (List.mem_range.mpr hlt)
  rw [hT] at hF; cases hF

private theorem residual_pick (D : RadialStrictVoronoiCover 30 radius)
    {e : PartSliceRouteEntry} (he : e ∈ residualA0RouteTable) (hm : extractDomainPoint D ∈ e.box) :
    ∃ e' ∈ residualA0RouteTable,
      checkPartSliceRouteAll e' = true ∧ extractDomainPoint D ∈ e'.box :=
  ⟨e, he, List.all_eq_true.mp residualA0RouteTable_ok e he, hm⟩

/-- Exact verbatim mirror of `Frontend.RemainingCases.TopoB151719K4Residual` (`L12240`)
from `Frontend.RemainingCases`. -/
def TopoB151719K4ResidualExact (B d e1 e2 a c2 c1 : ℕ) : Prop :=
  e2 = 0 ∧
  ((B = 15 ∧ e1 = 0 ∧ a = 0 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 7) ∨
   (B = 16 ∧ e1 ≤ 1 ∧ a = 0 ∧ c2 ≤ 1 ∧ (d = 2 ∨ d = 3)) ∨
   (B = 16 ∧ e1 = 1 ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 4) ∨
   (B = 16 ∧ e1 = 0 ∧ a = 1 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 5) ∨
   (B = 17 ∧ e1 ≤ 2 ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 2) ∨
   (B = 17 ∧ e1 = 0 ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 3 ∧ c1 = 0) ∨
   (B = 17 ∧ (e1 = 1 ∨ e1 = 2) ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 3) ∨
   (B = 17 ∧ e1 ≤ 2 ∧ a = 1 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 4) ∨
   (B = 19 ∧ e1 ≤ 2 ∧ a = 0 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 4))

/-- Exact verbatim mirror of `Frontend.RemainingCases.TopoB18K4Residual` (`L12271`)
from `Frontend.RemainingCases`. -/
def TopoB18K4ResidualExact (d e1 e2 a c2 _c1 : ℕ) : Prop :=
  (d = 5 ∧ e1 = 3 ∧ e2 = 0 ∧ a = 0 ∧ c2 = 1) ∨
  (d = 5 ∧ e1 = 0 ∧ e2 = 1 ∧ a = 0 ∧ c2 = 1) ∨
  (d = 2 ∧ e2 = 0 ∧ a = 0 ∧ e1 ≤ 3 ∧ c2 ≤ 1) ∨
  (d = 2 ∧ e2 = 0 ∧ a = 1 ∧ e1 = 0 ∧ c2 = 0) ∨
  (d = 3 ∧ e2 = 0 ∧ a = 1 ∧ e1 = 0 ∧ c2 = 0)

set_option maxHeartbeats 800000 in
/-- **all `28/28` non-gap `a = 0` keys of `TopoB151719K4Residual` CLOSED**
(`inMultiDeepFamilyTable = false`, `c1 + 2 * c2 ≤ 26 - B - d`, `g ≤ gReqByB B`):
isolates solely `(19, d ∈ {3, 4}, e1 ≤ 2, c2 = 0, c1 ≥ 1, gTip = 4)` and
`(17, d = 2, e1 = 0, c2 = 0, c1 ∈ {6, 7}, gCore ≤ 3, gTip ≤ 3)`. -/
theorem topoB151719_k4Residual_a0_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D)
    (ha0 : attachedLeafCount D = 0)
    (hRes : TopoB151719K4ResidualExact D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D))
    (hNotFam : inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D) = false)
    (hNotB19Tip4 : ¬ (D.B = 19 ∧ (deepCount D = 3 ∨ deepCount D = 4) ∧
      singleEarCount D ≤ 2 ∧ doublePocketCount D = 0 ∧ 1 ≤ singlePocketCount D ∧
      maxTipFanDegree D = 4))
    (hNotB17D2G3 : ¬ (D.B = 17 ∧ deepCount D = 2 ∧ singleEarCount D = 0 ∧
      doublePocketCount D = 0 ∧ 6 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 7 ∧
      maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3)) :
    ∃ e ∈ residualA0RouteTable,
      checkPartSliceRouteAll e = true ∧ extractDomainPoint D ∈ e.box := by
  have hsum := (residual_graph_conservation D hT).1
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  rcases hRes with ⟨he2, hCases⟩
  rcases hCases with
    ⟨hB15, he1, _, hc2, hdLo, hdHi⟩ |
    ⟨hB16, he1Le, _, hc2Le, hd23⟩ |
    ⟨hB16, he1, _, hc2Le, hd4⟩ |
    ⟨_, _, h1, _, _, _⟩ |
    ⟨hB17, he1Le, _, hc2Le, hd2⟩ |
    ⟨hB17, he1, _, hc2Le, hd3, hc10⟩ |
    ⟨hB17, he1c, _, hc2Le, hd3⟩ |
    ⟨_, _, h1, _, _, _⟩ |
    ⟨hB19, he1Le, _, hc2, hdLo, hdHi⟩
  · -- B = 15, e1 = 0, a = 0, c2 = 0, 2 ≤ d ≤ 7 (`gReqByB 15 = 2`)
    have hgC2 : maxCoreFanDegree D ≤ 2 := by have := hg.2.1; simpa [hB15, gReqByB] using this
    have hgT2 : maxTipFanDegree D ≤ 2 := by have := hg.2.2; simpa [hB15, gReqByB] using this
    rw [hB15, he1, he2, hc2] at hNotFam
    have hdC : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
        deepCount D = 5 ∨ deepCount D = 6 ∨ deepCount D = 7 := by omega
    rcases hdC with hd | hd | hd | hd | hd | hd
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 6) (by decide)
      exact residual_pick D (e := ⟨5, 1, 0, mkK4RouteBoxG 30 15 13 2 0 0 0 7 9 0 0 0 0 0 2 0 2⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB15 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC2 (Nat.zero_le _) hgT2)
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 6) (by decide)
      exact residual_pick D (e := ⟨5, 1, 1, mkK4RouteBoxG 30 15 12 3 0 0 0 7 8 0 0 0 1 0 2 0 2⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB15 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC2 (Nat.zero_le _) hgT2)
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      exact residual_pick D (e := ⟨5, 1, 2, mkK4RouteBoxG 30 15 11 4 0 0 0 6 7 0 0 0 2 0 2 0 2⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB15 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC2 (Nat.zero_le _) hgT2)
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      exact residual_pick D (e := ⟨5, 1, 3, mkK4RouteBoxG 30 15 10 5 0 0 0 6 6 0 0 0 4 0 2 0 2⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB15 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC2 (Nat.zero_le _) hgT2)
    · rw [hd] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 0) (by decide)
      exact residual_pick D (e := ⟨5, 1, 4, mkK4RouteBoxG 30 15 9 6 0 0 0 1 5 0 0 0 6 0 2 0 2⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB15 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC2 (Nat.zero_le _) hgT2)
    · by_cases hc0 : singlePocketCount D = 0
      · exact residual_pick D (e := ⟨5, 1, 5, mkK4RouteBoxG 30 15 8 7 0 0 0 0 0 0 0 0 9 0 2 0 2⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB15 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by have := hfMax; simp [fMaxPlanarNonOuterplanar, hd] at this; omega)
            (Nat.zero_le _) hgC2 (Nat.zero_le _) hgT2)
      · exact residual_pick D (e := ⟨5, 1, 5, mkK4RouteBoxG 30 15 8 7 0 0 0 1 4 0 0 0 9 0 2 0 2⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB15 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by have := hfMax; simp [fMaxPlanarNonOuterplanar, hd] at this; omega)
            (Nat.zero_le _) hgC2 (Nat.zero_le _) hgT2)
  · -- B = 16, e1 ≤ 1, c2 ≤ 1, d ∈ {2, 3}
    have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
    rw [hB16, he2] at hNotFam
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 by omega) with he1 | he1 <;>
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    rcases hd23 with hd | hd
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 6) (by decide)
      exact residual_pick D (e := ⟨13, 1, 0, mkK4RouteBoxG 30 16 12 2 0 0 0 7 8 0 0 0 0 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd
      rcases (show dddFaceCount D = 0 ∨ dddFaceCount D = 1 by omega) with hf | hf
      · by_cases hgC3e : maxCoreFanDegree D = 3
        · exact residual_pick D (e := ⟨14, 16, 0, mkK4RouteBoxG 30 16 11 3 0 0 0 6 7 0 0 0 0 3 3 0 3⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _) hgT3)
        · by_cases hgT3e : maxTipFanDegree D = 3
          · exact residual_pick D (e := ⟨14, 16, 0, mkK4RouteBoxG 30 16 11 3 0 0 0 6 7 0 0 0 0 0 3 3 3⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _) hgC3 (by omega) (by omega))
          · exact residual_pick D (e := ⟨14, 0, 0, mkK4RouteBoxG 30 16 11 3 0 0 0 6 7 0 0 0 0 0 2 0 2⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))
      · by_cases hgC3e : maxCoreFanDegree D = 3
        · exact residual_pick D (e := ⟨5, 22, 0, mkK4RouteBoxG 30 16 11 3 0 0 0 6 7 0 0 1 1 3 3 0 3⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _) hgT3)
        · by_cases hgT3e : maxTipFanDegree D = 3
          · exact residual_pick D (e := ⟨5, 22, 0, mkK4RouteBoxG 30 16 11 3 0 0 0 6 7 0 0 1 1 0 3 3 3⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _) hgC3 (by omega) (by omega))
          · exact residual_pick D (e := ⟨14, 1, 0, mkK4RouteBoxG 30 16 11 3 0 0 0 6 7 0 0 1 1 0 2 0 2⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 4) (by decide)
      exact residual_pick D (e := ⟨2, 2, 0, mkK4RouteBoxG 30 16 12 2 0 0 0 5 6 1 1 0 0 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 4) (by decide)
      exact residual_pick D (e := ⟨11, 1, 0, mkK4RouteBoxG 30 16 11 3 0 0 0 5 5 1 1 0 1 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 6) (by decide)
      exact residual_pick D (e := ⟨16, 1, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 7 8 0 0 0 0 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      exact residual_pick D (e := ⟨6, 3, 0, mkK4RouteBoxG 30 16 11 3 1 0 0 6 7 0 0 0 1 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 4) (by decide)
      exact residual_pick D (e := ⟨16, 1, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 5 6 1 1 0 0 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hd, he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 4) (by decide)
      exact residual_pick D (e := ⟨16, 1, 1, mkK4RouteBoxG 30 16 11 3 1 0 0 5 5 1 1 0 1 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
  · -- B = 16, e1 = 1, d = 4, c2 ≤ 1
    have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
    have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd4] using hfMax
    rw [hB16, hd4, he1, he2] at hNotFam
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2
    · rw [hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hf_eq2 : dddFaceCount D = 2
      · exact residual_pick D (e := ⟨6, 2, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 6 6 0 0 2 2 0 3 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd4 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (by omega) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
      · exact residual_pick D (e := ⟨16, 2, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 6 6 0 0 0 1 0 3 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd4 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · rw [hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 1) (by decide)
      exact residual_pick D (e := ⟨16, 1, 2, mkK4RouteBoxG 30 16 10 4 1 0 0 2 4 1 1 0 2 0 3 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB16 (by omega) hd4 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) hf2 (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
  · omega
  · -- B = 17, e1 ≤ 2, c2 ≤ 1, d = 2
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    have hf0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
    rw [hB17, hd2, he2] at hNotFam
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega)
      with he1 | he1 | he1 <;>
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgC4e : maxCoreFanDegree D = 4
      · exact residual_pick D (e := ⟨17, 9, 0, mkK4RouteBoxG 30 17 11 2 0 0 0 6 7 0 0 0 0 4 4 0 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) hgT4)
      · by_cases hgT4e : maxTipFanDegree D = 4
        · exact residual_pick D (e := ⟨17, 9, 0, mkK4RouteBoxG 30 17 11 2 0 0 0 6 7 0 0 0 0 0 4 4 4⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact (hNotB17D2G3 ⟨hB17, hd2, he1, hc2, hc1Lo, by omega, by omega, by omega⟩).elim
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 4) (by decide)
      by_cases hgC4e : maxCoreFanDegree D = 4
      · exact residual_pick D (e := ⟨4, 10, 0, mkK4RouteBoxG 30 17 11 2 0 0 0 5 5 1 1 0 0 4 4 0 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) hgT4)
      · by_cases hgT4e : maxTipFanDegree D = 4
        · exact residual_pick D (e := ⟨4, 10, 0, mkK4RouteBoxG 30 17 11 2 0 0 0 5 5 1 1 0 0 0 4 4 4⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact residual_pick D (e := ⟨5, 0, 0, mkK4RouteBoxG 30 17 11 2 0 0 0 5 5 1 1 0 0 0 3 0 3⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨3, 3, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨12, 6, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 6 7 0 0 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 4) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨3, 3, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 5 5 1 1 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hgC3ge : 3 ≤ maxCoreFanDegree D
        · exact residual_pick D (e := ⟨4, 5, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 5 5 1 1 0 0 3 4 0 3⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by omega) hgC3ge hgC4 (Nat.zero_le _) (by omega))
        · by_cases hgT3e : maxTipFanDegree D = 3
          · exact residual_pick D (e := ⟨4, 5, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 5 5 1 1 0 0 0 4 3 3⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · exact residual_pick D (e := ⟨6, 21, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 5 5 1 1 0 0 0 2 0 2⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨2, 5, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 6 7 0 0 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨4, 2, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 6 7 0 0 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 4) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨3, 8, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 5 5 1 1 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨11, 6, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 5 5 1 1 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · -- (17, 3, 0, 0, 0, c2 ≤ 1, c1 = 0) is vacuously in `inMultiDeepFamilyTable`.
    rw [hB17, hd3, he1, he2, hc10] at hNotFam
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    (rw [hc2] at hNotFam; exact absurd hNotFam (by decide))
  · -- B = 17, e1 ∈ {1, 2}, c2 ≤ 1, d = 3
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd3
    rw [hB17, hd3, he2] at hNotFam
    rcases he1c with he1 | he1 <;>
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨13, 17, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 6 6 0 0 0 1 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨12, 7, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 6 6 0 0 0 1 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 1) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨4, 11, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 2 4 1 1 0 1 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨10, 5, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 2 4 1 1 0 1 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨4, 8, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 6 6 0 0 0 1 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨12, 9, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 6 6 0 0 0 1 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 1) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨3, 9, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 4 1 1 0 1 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨3, 4, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 4 1 1 0 1 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB17 (by omega) hd3 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · omega
  · -- B = 19, e1 ≤ 2, c2 = 0, 2 ≤ d ≤ 4
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB19, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB19, gReqByB] using this
    rw [hB19, he2, hc2] at hNotFam
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega)
      with he1 | he1 | he1
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 2) (by decide)
      exact residual_pick D (e := ⟨12, 1, 0, mkK4RouteBoxG 30 19 9 2 0 0 0 3 5 0 0 0 0 0 4 0 4⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 2) (by decide)
      exact residual_pick D (e := ⟨13, 2, 0, mkK4RouteBoxG 30 19 9 2 1 0 0 3 5 0 0 0 0 0 4 0 4⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 2) (by decide)
      exact residual_pick D (e := ⟨12, 2, 0, mkK4RouteBoxG 30 19 9 2 2 0 0 3 5 0 0 0 0 0 4 0 4⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 0) (by decide)
      have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hNotB19Tip4 ⟨hB19, Or.inl hd, he1Le, hc2, hc1Lo, h4⟩
      exact residual_pick D (e := ⟨18, 0, 1, mkK4RouteBoxG 30 19 8 3 0 0 0 1 4 0 0 0 1 0 4 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 0) (by decide)
      have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hNotB19Tip4 ⟨hB19, Or.inl hd, he1Le, hc2, hc1Lo, h4⟩
      exact residual_pick D (e := ⟨16, 0, 7, mkK4RouteBoxG 30 19 8 3 1 0 0 1 4 0 0 0 1 0 4 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [hd, he1] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 0) (by decide)
      have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hNotB19Tip4 ⟨hB19, Or.inl hd, he1Le, hc2, hc1Lo, h4⟩
      exact residual_pick D (e := ⟨11, 0, 7, mkK4RouteBoxG 30 19 8 3 2 0 0 1 4 0 0 0 1 0 4 0 3⟩)
        (by simp [residualA0RouteTable])
        (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hc0 : singlePocketCount D = 0
      · exact residual_pick D (e := ⟨18, 0, 2, mkK4RouteBoxG 30 19 7 4 0 0 0 0 0 0 0 0 2 0 4 0 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
      · have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hNotB19Tip4 ⟨hB19, Or.inr hd, he1Le, hc2, by omega, h4⟩
        exact residual_pick D (e := ⟨18, 0, 2, mkK4RouteBoxG 30 19 7 4 0 0 0 1 3 0 0 0 2 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hc0 : singlePocketCount D = 0
      · exact residual_pick D (e := ⟨16, 0, 5, mkK4RouteBoxG 30 19 7 4 1 0 0 0 0 0 0 0 2 0 4 0 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
      · have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hNotB19Tip4 ⟨hB19, Or.inr hd, he1Le, hc2, by omega, h4⟩
        exact residual_pick D (e := ⟨16, 0, 5, mkK4RouteBoxG 30 19 7 4 1 0 0 1 3 0 0 0 2 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hc0 : singlePocketCount D = 0
      · exact residual_pick D (e := ⟨11, 0, 3, mkK4RouteBoxG 30 19 7 4 2 0 0 0 0 0 0 0 2 0 4 0 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
      · have hne4 : maxTipFanDegree D ≠ 4 := fun h4 => hNotB19Tip4 ⟨hB19, Or.inr hd, he1Le, hc2, by omega, h4⟩
        exact residual_pick D (e := ⟨11, 0, 3, mkK4RouteBoxG 30 19 7 4 2 0 0 1 3 0 0 0 2 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB19 (by omega) hd he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))

set_option maxHeartbeats 400000 in
/-- **all `7/7` non-gap `a = 0` keys of `TopoB18K4Residual \ B18D5C2OneCase` CLOSED**
(`inMultiDeepFamilyTable = false`, `c1 + 2 * c2 ≤ 26 - 18 - d`, `g ≤ gReqByB 18 = 4`):
isolates solely `(18, d = 2, e1 = 0, c2 = 0, c1 = 6, gCore ≤ 3, gTip ≤ 3)`. -/
theorem topoB18_k4Residual_a0_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D)
    (ha0 : attachedLeafCount D = 0)
    (hRes : TopoB18K4ResidualExact (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D))
    (hNotD5C2 : ¬ (deepCount D = 5 ∧ doublePocketCount D = 1))
    (hNotFam : inMultiDeepFamilyTable 18 (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D) = false)
    (hNotB18D2G3 : ¬ (deepCount D = 2 ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 ∧
      doublePocketCount D = 0 ∧ singlePocketCount D = 6 ∧
      maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3)) :
    ∃ e ∈ residualA0RouteTable,
      checkPartSliceRouteAll e = true ∧ extractDomainPoint D ∈ e.box := by
  have hsum := (residual_graph_conservation D hT).1
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
  have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB18, gReqByB] using this
  rcases hRes with ⟨hd5, _, _, _, hc2⟩ | ⟨hd5, _, _, _, hc2⟩ |
    ⟨hd2, he2, _, he1Le, hc2Le⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩
  · exact (hNotD5C2 ⟨hd5, hc2⟩).elim
  · exact (hNotD5C2 ⟨hd5, hc2⟩).elim
  · have hf0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
    rw [hd2, he2] at hNotFam
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨
        singleEarCount D = 2 ∨ singleEarCount D = 3 by omega) with he1 | he1 | he1 | he1 <;>
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgC4e : maxCoreFanDegree D = 4
      · exact residual_pick D (e := ⟨14, 18, 0, mkK4RouteBoxG 30 18 10 2 0 0 0 6 6 0 0 0 0 4 4 0 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) hgT4)
      · by_cases hgT4e : maxTipFanDegree D = 4
        · exact residual_pick D (e := ⟨14, 18, 0, mkK4RouteBoxG 30 18 10 2 0 0 0 6 6 0 0 0 0 0 4 4 4⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact (hNotB18D2G3 ⟨hd2, he1, he2, hc2, by omega, by omega, by omega⟩).elim
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 1) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨4, 12, 0, mkK4RouteBoxG 30 18 10 2 0 0 0 2 4 1 1 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨8, 1, 0, mkK4RouteBoxG 30 18 10 2 0 0 0 2 4 1 1 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨16, 9, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 6 6 0 0 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨12, 13, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 6 6 0 0 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 1) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨4, 13, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 2 4 1 1 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hgC3ge : 3 ≤ maxCoreFanDegree D
        · exact residual_pick D (e := ⟨4, 7, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 2 4 1 1 0 0 3 4 0 3⟩)
            (by simp [residualA0RouteTable])
            (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by omega) hgC3ge hgC4 (Nat.zero_le _) (by omega))
        · by_cases hgT3e : maxTipFanDegree D = 3
          · exact residual_pick D (e := ⟨4, 7, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 2 4 1 1 0 0 0 4 3 3⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · exact residual_pick D (e := ⟨6, 19, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 2 4 1 1 0 0 0 2 0 2⟩)
              (by simp [residualA0RouteTable])
              (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨4, 9, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 6 6 0 0 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨9, 3, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 6 6 0 0 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 1) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨3, 10, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 4 1 1 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨3, 6, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 4 1 1 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 5) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨3, 7, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 6 6 0 0 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨13, 6, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 6 6 0 0 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · rw [he1, hc2] at hNotFam
      have hc1Lo := fam_false_c1_gt hNotFam (m := 1) (by decide)
      by_cases hgT4e : maxTipFanDegree D = 4
      · exact residual_pick D (e := ⟨3, 11, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 4 1 1 0 0 0 4 4 4⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · exact residual_pick D (e := ⟨3, 5, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 4 1 1 0 0 0 4 0 3⟩)
          (by simp [residualA0RouteTable])
          (mem_mkK4RouteBoxG_extract D hm30 hB18 (by omega) hd2 he1 he2 ha0 hc1Lo (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · omega
  · omega

/-! ## Section 4: `ActivePartitionTable` Typo Audit & `m = 29, K = 8` Bundle Audit -/

/-- Exact kernel audit confirming the `ActivePartitionTable` `⟨18, 2, 0, 0, 8, 3, 1, 1⟩`
row satisfies `B + kStar + h + a + 1 = 30 ∧ c1 + 2 * c2 = h` across all `54/54` rows of `d1NoncleanAll54`. -/
theorem activePartitionTable_typo18_audit_ok :
    (⟨18, 2, 0, 0, 8, 3, 1, 1⟩ : D1NoncleanRowKey) ∈ d1NoncleanOpenChain17 ∧
    (⟨18, 2, 0, 0, 8, 3, 1, 1⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54 ∧
    (d1NoncleanAll54.filter (fun r =>
      !(decide (r.B + r.kStar + r.h + r.a + 1 = 30 ∧ r.c1 + 2 * r.c2 = r.h)))) = [] := by
  decide +kernel

/-- Exact `native_decide` audit confirming all three `m = 29, K = 8` `FlowDuality` bundles
(`Part07[18]` `m29_b16_k8_d5`, `Part07[19]` `m29_b17_k8_d4_e0`, `Part06[15]` `m29_b18_k8_d3_e0`)
have `nTarget = 29, allowS1 = 0, maxC2 = 0, s1gMax = 0`. -/
theorem m29_k8_bundles_allowS1_zero_ok :
    ([(7, 18, 16, 5), (7, 19, 17, 4), (6, 15, 18, 3)] : List (Nat × Nat × Nat × Nat)).all
      (fun (pi, bi, B, d) =>
        match partBundles pi with
        | none => false
        | some bps =>
          match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
          | none => false
          | some bun =>
            let sl := bun.slices.getD 0 default
            decide (bun.nTarget = 29 ∧ bun.slices.size = 1 ∧
              sl.B = B ∧ sl.K = 8 ∧ sl.d = d ∧ sl.e1 = 0 ∧ sl.a = 0 ∧ sl.e2 = 0 ∧
              sl.allowS1 = 0 ∧ sl.maxC2 = 0 ∧ sl.s1gMax = 0)) = true := by
  native_decide

end DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
