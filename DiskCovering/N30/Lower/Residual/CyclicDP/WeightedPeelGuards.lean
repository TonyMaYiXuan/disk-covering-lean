module

public import DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion
meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
meta import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar

@[expose] public section

/-!
Discharges all `15/15` fields of `CyclicDP.WeightedPeeled.K3WeightedK4Peel15Hyp`
(`fd[6, 0, 8, 9, 203, 190, 191, 7, 1, 195, 10, 154, 192, 193, 194]`) directly against
`FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0`, without importing
`CyclicDP.WeightedPeeled` .

Structure:
1. Exact `DomainBox` definitions for all `15` `FlowDuality` core-peel bundles (`18` boxes total:
   `fd[203, 195, 154]` each split into `HiCore` and `HiTip` matching their `gThrPrice` guard).
2. `checkOneD3Peel` + `k3WeightedPeel15_verified_ok` (`native_decide`): verifies every bundle's
   `(pi, bi)` slot, `kind = 102`, `nTarget = 30`, `slices.size = pots.size = 1`, `a = 0`,
   `reg ≠ 0`, `useIc = 1`, `d = 3`, `checkRawSliceMatchesBox`, `checkRawSliceC2PriceBoxGuard`,
   `bx.gCore.hi ≤ sl.gMax`, `1 ≤ bx.c1.lo → bx.gTip.hi ≤ sl.s1gMax`, and exact bidirectional
   length+set equality between `decodeExclCoreTuples sl.d sl.exclCore` and `exclTuplesOf fd`.
3. `peel15_c1_ge2_excl_sums_ok` (`decide +kernel`): checks that every excluded tuple in
   `fd[8, 9, 203]` sums to `9` (`K = 11 ⇒ c1 = 2`) and every excluded tuple in `fd[10, 154]`
   sums to `8` (`K = 10 ⇒ c1 = 2`), while the peel boxes cover the full `c1 ∈ [2, 5]` range.
4. `fd6_excl_of_a0_nonExcl` .. `fd194_excl_of_a0_nonExcl` (honest non-excluded contract matching
   `Frontend.ZeroFanAndEar.k3EarSliceClose_of_a0_nonExcl`) and
   `fd6_excl_proved` .. `fd194_excl_proved` (exact `k4A0BundleOk` residual dispatch
   contract matching `Frontend.ZeroFanAndEar.k3EarSliceClose_of_remaining`), plus bundled
   `k3WeightedK4Peel15_of_a0_nonExcl` and `k3WeightedK4Peel15_of_remaining`.

Every theorem signature matches `CyclicDP.WeightedPeeled.K3WeightedK4Peel15Hyp` verbatim
(`C30`, `d3CoreTupleList`, and `exclTuplesOf` are definitionally equal to those in
`PartitionTree.CoverIsoCore` / `CyclicDP.WeightedPeeled`).
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeelGuards

open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (singleEarCount quadCapCount attachedLeafCount singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainBox extractDomainPoint maxCoreFanDegree maxTipFanDegree dddFaceCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction (deep_euler_of_connected)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (deepVoronoiEdges)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2VerifiedCache K4RawBundle K4PotSlice decodeK4RawBundle decodeK4Pot
   decodeExclCoreTuples checkRawSliceMatchesBox checkK4OnlineShardPayloads)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (checkRawSliceC2PriceBoxGuard)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge (checkK4OnlineShardPayloads_bundle_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (k4_slice_payload_final_closed_a0 checkK4BundlePayloadAllGuards_of_shard)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (deepGraphConnected_of_m30 m30_multiDeep_deepGraphConnected_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc decodeFdBundlePair
   actualK4FlowShardVerified actualK4AllShardGuards K4A0ParamsAt)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (actualK4_hK2)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar (exclTuplesOf)
open DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
  (K4A0BundleOkHyp K4ShardOnlineParityHyp coreTupleListOfEulerD3
   exclCoreTuples_list_ne_and_notMem_of_notMem)

/-- Definitionally equal to `PartitionTree.CoverIsoCore.C30`. -/
abbrev C30 := RadialStrictVoronoiCover 30 radius

/-- Definitionally equal to `CyclicDP.WeightedPeeled.d3CoreTupleList`. -/
noncomputable def d3CoreTupleList (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) : List Nat :=
  let hEuler := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  coreTupleListOfEulerD3 D hd3 hEuler

/-- Verbatim mirror of `CyclicDP.WeightedPeeled.K3WeightedK4Peel15Hyp`. -/
structure K3WeightedK4Peel15Hyp : Prop where
  fd6_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 0 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 6
  fd0_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 0
  fd8_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 2 →
    (dddFaces D).card = 0 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 8
  fd9_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 2 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 9
  fd203_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    ((maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
     (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3)) →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 203
  fd190_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 190
  fd191_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D = 3 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 191
  fd7_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 0 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 7
  fd1_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 1
  fd195_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    ((maxCoreFanDegree D = 4 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 4) ∨
     (maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D = 4)) →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 195
  fd10_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 2 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 10
  fd154_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    ((maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
     (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3)) →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 154
  fd192_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 192
  fd193_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    3 ≤ maxCoreFanDegree D → maxCoreFanDegree D ≤ 4 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 193
  fd194_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 1 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 194

/-! ## Section 1: Exact `15`-Bundle (`18`-Box) Verification -/

def fd6Box : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 1 1 0 0 0 0 0 3 1 3
def fd0Box : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 1 1 0 0 1 1 0 3 1 3
def fd8Box : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 2 5 0 0 0 0 0 2 1 2
def fd9Box : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 2 5 0 0 1 1 0 2 1 2
def fd203BoxHiCore : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 2 5 0 0 1 1 3 3 1 3
def fd203BoxHiTip : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 2 5 0 0 1 1 0 2 3 3
def fd190Box : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 0 0 1 1 0 1 0 2 0 0
def fd191Box : DomainBox := mkK4RouteBoxG 30 16 11 3 0 0 0 0 0 1 1 0 1 3 3 0 0
def fd7Box : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 1 1 0 0 0 0 0 3 1 3
def fd1Box : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 1 1 0 0 1 1 0 3 1 3
def fd195BoxHiCore : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 1 1 0 0 0 1 4 4 1 4
def fd195BoxHiTip : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 1 1 0 0 0 1 0 3 4 4
def fd10Box : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 2 5 0 0 1 1 0 2 1 2
def fd154BoxHiCore : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 2 5 0 0 1 1 3 3 1 3
def fd154BoxHiTip : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 2 5 0 0 1 1 0 2 3 3
def fd192Box : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 0 0 1 1 0 1 0 2 0 0
def fd193Box : DomainBox := mkK4RouteBoxG 30 17 10 3 0 0 0 0 0 1 1 0 1 3 4 0 0
def fd194Box : DomainBox := mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 1 1 0 3 1 3

/-- Strict per-bundle checker verifying exact `(pi, bi)` slot, `kind = 102`, `nTarget = 30`,
`slices.size = pots.size = 1`, `a = 0`, `reg ≠ 0`, `useIc = 1`, `d = 3`,
`checkRawSliceMatchesBox`, `checkRawSliceC2PriceBoxGuard`, `gCore.hi ≤ gMax`,
`1 ≤ c1.lo → gTip.hi ≤ s1gMax`, and exact bidirectional length+set equality between
`decodeExclCoreTuples sl.d sl.exclCore` and `exclTuplesOf fd`. -/
def checkOneD3Peel (fd piExp biExp : Nat) (boxes : List DomainBox) : Bool :=
  match k4BundleLoc fd, decodeFdBundlePair fd with
  | some (piL, biL), some (pi, bi, _, _, bun, pots) =>
    piL.val == piExp && biL == biExp && pi == piL && bi == biL &&
    bun.kind == 102 && bun.nTarget == 30 && bun.slices.size == 1 && pots.size == 1 &&
    let sl := bun.slices.getD 0 default
    let dec := (decodeExclCoreTuples sl.d sl.exclCore).map (fun ct => ct.graphId :: ct.degs.toList)
    let ex := exclTuplesOf fd
    sl.a == 0 && sl.reg != 0 && sl.useIc == 1 && sl.d == 3 &&
    boxes.all (fun bx =>
      checkRawSliceMatchesBox bun sl bx none &&
      checkRawSliceC2PriceBoxGuard sl bx &&
      DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuardNoExcl sl bx &&
      decide (bx.gCore.hi ≤ (sl.gMax : Int)) &&
      (if 1 ≤ bx.c1.lo then decide (bx.gTip.hi ≤ (sl.s1gMax : Int)) else true)) &&
    dec.length == ex.length &&
    dec.all (fun t => ex.contains t) && ex.all (fun t => dec.contains t)
  | _, _ => false

theorem k3WeightedPeel15_verified_ok :
    checkOneD3Peel   6 17  1 [fd6Box] = true ∧
    checkOneD3Peel   0 13  0 [fd0Box] = true ∧
    checkOneD3Peel   8 14  0 [fd8Box] = true ∧
    checkOneD3Peel   9 14  1 [fd9Box] = true ∧
    checkOneD3Peel 203  5 22 [fd203BoxHiCore, fd203BoxHiTip] = true ∧
    checkOneD3Peel 190  7 21 [fd190Box] = true ∧
    checkOneD3Peel 191 14 19 [fd191Box] = true ∧
    checkOneD3Peel   7 17  2 [fd7Box] = true ∧
    checkOneD3Peel   1  6  0 [fd1Box] = true ∧
    checkOneD3Peel 195 13 19 [fd195BoxHiCore, fd195BoxHiTip] = true ∧
    checkOneD3Peel  10 14  2 [fd10Box] = true ∧
    checkOneD3Peel 154  5 13 [fd154BoxHiCore, fd154BoxHiTip] = true ∧
    checkOneD3Peel 192  7 22 [fd192Box] = true ∧
    checkOneD3Peel 193  5 18 [fd193Box] = true ∧
    checkOneD3Peel 194  5 19 [fd194Box] = true := by
  native_decide

/-- Sanity check on `c1 ∈ [2, 5]` peel bundles: every excluded tuple in `fd[8, 9, 203]`
has `degs` sum `9` (`K = 11 ⇒ c1 = 2`), and every excluded tuple in `fd[10, 154]` has `degs`
sum `8` (`K = 10 ⇒ c1 = 2`). -/
theorem peel15_c1_ge2_excl_sums_ok :
    (exclTuplesOf   8).all (fun t => t.tail.sum == 9) = true ∧
    (exclTuplesOf   9).all (fun t => t.tail.sum == 9) = true ∧
    (exclTuplesOf 203).all (fun t => t.tail.sum == 9) = true ∧
    (exclTuplesOf  10).all (fun t => t.tail.sum == 8) = true ∧
    (exclTuplesOf 154).all (fun t => t.tail.sum == 8) = true := by
  decide +kernel

/-! ## Section 2: Shared Non-Excluded `a = 0` Closure Engine -/

/-- Honest non-excluded per-slice `K4A0ParamsAt` contract across the `15` `K3WeightedK4Peel15Hyp`
bundles (parallel to `Frontend.ZeroFanAndEar.k3EarSliceClose_of_a0_nonExcl`). -/
abbrev K3WeightedPeelA0NonExclHyp : Prop :=
  ∀ (fd : Nat) (pi : Fin 20) (bi : Nat) (bx : DomainBox)
    (D : C30) (hT : ResidualTarget D)
    (hd : deepCount D = 3)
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
    (_hBox : checkRawSliceMatchesBox bun (bun.slices.getD 0 default) bx none = true)
    (_hC2 : checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) bx = true)
    (_hExtra : DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuardNoExcl (bun.slices.getD 0 default) bx = true)
    (_hd3 : (bun.slices.getD 0 default).d = 3)
    (_ha0 : (bun.slices.getD 0 default).a = 0)
    (_hNotExcl : coreTupleListOfEulerD3 D hd hEuler ∉ exclTuplesOf fd)
    (_hExclNe : ∀ ct ∈ decodeExclCoreTuples (bun.slices.getD 0 default).d
        (bun.slices.getD 0 default).exclCore,
      ct.graphId :: ct.degs.toList ≠ coreTupleListOfEulerD3 D hd hEuler),
    @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
      (bun.slices.getD 0 default) (pots.getD 0 default)

private theorem dddFaceCount_eq_card (D : C30) :
    dddFaceCount D = (dddFaces D).card := by
  unfold dddFaceCount DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces dddFaces
  congr 1; ext f; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
  constructor
  · intro hsub; rw [Finset.inter_eq_left.mpr hsub]; exact D.face_card f
  · intro hc
    have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [D.face_card f, hc])
    rw [← hEq]; exact Finset.inter_subset_right

private theorem mem_mkK4RouteBoxG_extract (D : C30)
    {m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat}
    (hm : D.m = m) (hB : D.B = B) (hK : shellCount D = K)
    (hd : deepCount D = d) (he1 : singleEarCount D = e1) (he2 : quadCapCount D = e2)
    (ha : attachedLeafCount D = a)
    (hc1Lo : c1Lo ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ c1Hi)
    (hc2Lo : c2Lo ≤ doublePocketCount D) (hc2Hi : doublePocketCount D ≤ c2Hi)
    (hfLo : fLo ≤ (dddFaces D).card) (hfHi : (dddFaces D).card ≤ fHi)
    (hgCLo : gCLo ≤ maxCoreFanDegree D) (hgCHi : maxCoreFanDegree D ≤ gCHi)
    (hgTLo : gTLo ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ gTHi) :
    extractDomainPoint D ∈
      mkK4RouteBoxG m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi := by
  have hfEq := dddFaceCount_eq_card D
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
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint, hfEq]; omega
  · cases (extractDomainPoint D).regime <;> rfl

private theorem decodeFdBundlePair_unpack {fdIdx : Nat} {pi : Fin 20} {bi : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h : decodeFdBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots)) :
    ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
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
                exact ⟨hbi, hpi, by rwa [hBEq], by rwa [hPEq], hBun, hPot⟩

private theorem checkOneD3Peel_unpack
    {fd piExp biExp : Nat} {bx : DomainBox} {bxs : List DomainBox}
    (h : checkOneD3Peel fd piExp biExp bxs = true) (hbx : bx ∈ bxs) :
    ∃ (pi : Fin 20) (bi : Nat)
      (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      0 < bun.slices.size ∧
      (bun.slices.getD 0 default).a = 0 ∧
      (bun.slices.getD 0 default).d = 3 ∧
      checkRawSliceMatchesBox bun (bun.slices.getD 0 default) bx none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) bx = true ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuardNoExcl (bun.slices.getD 0 default) bx = true ∧
      (decodeExclCoreTuples (bun.slices.getD 0 default).d (bun.slices.getD 0 default).exclCore).all
        (fun ct => (exclTuplesOf fd).contains (ct.graphId :: ct.degs.toList)) = true := by
  unfold checkOneD3Peel at h
  cases hLoc : k4BundleLoc fd with
  | none => simp [hLoc] at h
  | some loc =>
    rcases loc with ⟨piL, biL⟩
    cases hDec : decodeFdBundlePair fd with
    | none => simp [hLoc, hDec] at h
    | some tup =>
      rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
      simp only [hLoc, hDec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] at h
      obtain ⟨hbi, hpi, hdB, hdP, hB, hP⟩ := decodeFdBundlePair_unpack hDec
      rcases h with ⟨_, _, _, _, _, _, hSz, _, ha0, _, _, hd3, hBoxes, _, hDecSub, _⟩
      have hBC := hBoxes bx hbx
      have hSub : (decodeExclCoreTuples (bun.slices.getD 0 default).d
            (bun.slices.getD 0 default).exclCore).all
            (fun ct => (exclTuplesOf fd).contains (ct.graphId :: ct.degs.toList)) = true := by
        rw [List.all_eq_true]
        intro ct hct
        exact hDecSub (ct.graphId :: ct.degs.toList) (List.mem_map.mpr ⟨ct, hct, rfl⟩)
      exact ⟨pi, bi, hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP,
        by omega, ha0, hd3, hBC.1, hBC.2.1, hBC.2.2.1, hSub⟩

private theorem peel_excl_of_check
    (hParity : K4ShardOnlineParityHyp)
    (hA0NonExcl : K3WeightedPeelA0NonExclHyp)
    {fd piExp biExp : Nat} {bx : DomainBox} {bxs : List DomainBox}
    (hChk : checkOneD3Peel fd piExp biExp bxs = true) (hbx : bx ∈ bxs)
    (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hMem : extractDomainPoint D ∈ bx) :
    d3CoreTupleList D hT hm30 hd3 ∈ exclTuplesOf fd := by
  by_contra hNotExcl
  obtain ⟨pi, bi, hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, h0, ha0, hd3Sl, hBox, hC2, hExtra, hSub⟩ :=
    checkOneD3Peel_unpack hChk hbx
  have hEuler := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  have hNotExcl' : coreTupleListOfEulerD3 D hd3 hEuler ∉ exclTuplesOf fd := hNotExcl
  have hExclNe := (exclCoreTuples_list_ne_and_notMem_of_notMem hSub hNotExcl').1
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi)
      (hParity pi (actualK4FlowShardVerified pi))
  exact k4_slice_payload_final_closed_a0 D hT (k4BunPayloads pi)[bi] (k4PotPayloads pi)[bi]
    hcache (hBunOk bi hbi hpi)
    (checkK4BundlePayloadAllGuards_of_shard (actualK4AllShardGuards.allGuards pi) hbi)
    hdB hdP hB hP 0 h0 bx hBox hC2 hMem ha0
    (m30_multiDeep_deepGraphConnected_of_cover D hT hm30)
    (fun hm29 => by omega)
    (hA0NonExcl fd pi bi bx D hT hd3 hEuler (cache := cache)
      hbi hpi hdB hdP hB hP h0 hMem hBox hC2 hExtra hd3Sl ha0 hNotExcl' hExclNe)
    (fun _ _ _ _ _ _ _ hm29 => by omega)

private theorem toNonExclHyp (hA0Ok : K4A0BundleOkHyp) : K3WeightedPeelA0NonExclHyp :=
  fun _ _ _ bx D hT _ _ {cache} _ _ _ _ hbi hpi hdB hdP hB hP h0 hMem _ _ _ _ ha0 _ _ =>
    hA0Ok D hT (cache := cache) hbi hpi hdB hdP hB hP h0 bx hMem ha0

/-! ## Section 3: All `15/15` Honest Non-Excluded Theorems (`*_excl_of_a0_nonExcl`) -/

theorem fd6_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 0) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 6 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.1 (bx := fd6Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

theorem fd0_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 0 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.1 (bx := fd0Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

theorem fd8_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 2)
    (hf : (dddFaces D).card = 0) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 8 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.1 (bx := fd8Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha hc1Lo hc1Hi (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

theorem fd9_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 2)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 9 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.1 (bx := fd9Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha hc1Lo hc1Hi (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

theorem fd203_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hg : (maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
          (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3))
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 203 := by
  rcases hg with ⟨hgC, hgTLo, hgTHi⟩ | ⟨hgC, hgT⟩
  · exact peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.1
      (bx := fd203BoxHiCore) (by simp) D hT hm hd
      (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha hc1Lo hc1Hi (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hgTLo hgTHi)
  · exact peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.1
      (bx := fd203BoxHiTip) (by simp) D hT hm hd
      (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha hc1Lo hc1Hi (by omega) (by omega)
        (by omega) (by omega) (Nat.zero_le _) hgC (by omega) (by omega))

theorem fd190_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 190 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.1 (bx := fd190Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (Nat.zero_le _) hf (Nat.zero_le _) hgC (by omega) (by omega))

theorem fd191_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D = 3) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 191 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.1 (bx := fd191Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (Nat.zero_le _) hf (by omega) (by omega) (by omega) (by omega))

theorem fd7_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 0) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 7 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.1 (bx := fd7Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

theorem fd1_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 1 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.1 (bx := fd1Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

theorem fd195_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hg : (maxCoreFanDegree D = 4 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 4) ∨
          (maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D = 4))
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 195 := by
  rcases hg with ⟨hgC, hgTLo, hgTHi⟩ | ⟨hgC, hgT⟩
  · exact peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.1
      (bx := fd195BoxHiCore) (by simp) D hT hm hd
      (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
        (Nat.zero_le _) hf (by omega) (by omega) hgTLo hgTHi)
  · exact peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.1
      (bx := fd195BoxHiTip) (by simp) D hT hm hd
      (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
        (Nat.zero_le _) hf (Nat.zero_le _) hgC (by omega) (by omega))

theorem fd10_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 2)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 10 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.2.1
    (bx := fd10Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha hc1Lo hc1Hi (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

theorem fd154_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hg : (maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
          (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3))
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 154 := by
  rcases hg with ⟨hgC, hgTLo, hgTHi⟩ | ⟨hgC, hgT⟩
  · exact peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.2.2.1
      (bx := fd154BoxHiCore) (by simp) D hT hm hd
      (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha hc1Lo hc1Hi (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hgTLo hgTHi)
  · exact peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.2.2.1
      (bx := fd154BoxHiTip) (by simp) D hT hm hd
      (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha hc1Lo hc1Hi (by omega) (by omega)
        (by omega) (by omega) (Nat.zero_le _) hgC (by omega) (by omega))

theorem fd192_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 192 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
    (bx := fd192Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (Nat.zero_le _) hf (Nat.zero_le _) hgC (by omega) (by omega))

theorem fd193_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgCLo : 3 ≤ maxCoreFanDegree D) (hgCHi : maxCoreFanDegree D ≤ 4) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 193 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (bx := fd193Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (Nat.zero_le _) hf hgCLo hgCHi (by omega) (by omega))

theorem fd194_excl_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 194 :=
  peel_excl_of_check hParity hA0 k3WeightedPeel15_verified_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (bx := fd194Box) (by simp) D hT hm hd
    (mem_mkK4RouteBoxG_extract D hm hB hK hd he1 he2 ha (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (Nat.zero_le _) hgC hgTLo hgTHi)

/-- Bundled `15/15` constructor from `k4ShardOnlineParity` and honest non-excluded `hA0`. -/
theorem k3WeightedK4Peel15_of_a0_nonExcl
    (hParity : K4ShardOnlineParityHyp) (hA0 : K3WeightedPeelA0NonExclHyp) :
    K3WeightedK4Peel15Hyp where
  fd6_excl   := fd6_excl_of_a0_nonExcl hParity hA0
  fd0_excl   := fd0_excl_of_a0_nonExcl hParity hA0
  fd8_excl   := fd8_excl_of_a0_nonExcl hParity hA0
  fd9_excl   := fd9_excl_of_a0_nonExcl hParity hA0
  fd203_excl := fd203_excl_of_a0_nonExcl hParity hA0
  fd190_excl := fd190_excl_of_a0_nonExcl hParity hA0
  fd191_excl := fd191_excl_of_a0_nonExcl hParity hA0
  fd7_excl   := fd7_excl_of_a0_nonExcl hParity hA0
  fd1_excl   := fd1_excl_of_a0_nonExcl hParity hA0
  fd195_excl := fd195_excl_of_a0_nonExcl hParity hA0
  fd10_excl  := fd10_excl_of_a0_nonExcl hParity hA0
  fd154_excl := fd154_excl_of_a0_nonExcl hParity hA0
  fd192_excl := fd192_excl_of_a0_nonExcl hParity hA0
  fd193_excl := fd193_excl_of_a0_nonExcl hParity hA0
  fd194_excl := fd194_excl_of_a0_nonExcl hParity hA0

/-! ## Section 4: All `15/15` Theorems for `Complete` Residual Dispatch (`*_excl_proved`) -/

theorem fd6_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 0) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 6 :=
  fd6_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgTLo hgTHi hf

theorem fd0_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 0 :=
  fd0_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgTLo hgTHi hf

theorem fd8_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 2)
    (hf : (dddFaces D).card = 0) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 8 :=
  fd8_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1Lo hc1Hi hc2 he1 he2 hgC hgTLo hgTHi hf

theorem fd9_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 2)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 9 :=
  fd9_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1Lo hc1Hi hc2 he1 he2 hgC hgTLo hgTHi hf

theorem fd203_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hg : (maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
          (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3))
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 203 :=
  fd203_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1Lo hc1Hi hc2 he1 he2 hg hf

theorem fd190_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 190 :=
  fd190_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgT hf

theorem fd191_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 16) (hK : shellCount D = 11) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D = 3) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 191 :=
  fd191_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgT hf

theorem fd7_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 0) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 7 :=
  fd7_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgTLo hgTHi hf

theorem fd1_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 1 :=
  fd1_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgTLo hgTHi hf

theorem fd195_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hg : (maxCoreFanDegree D = 4 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 4) ∨
          (maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D = 4))
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 195 :=
  fd195_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hg hf

theorem fd10_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 2)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 10 :=
  fd10_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1Lo hc1Hi hc2 he1 he2 hgC hgTLo hgTHi hf

theorem fd154_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1Lo : 2 ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ 5)
    (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hg : (maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
          (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3))
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 154 :=
  fd154_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1Lo hc1Hi hc2 he1 he2 hg hf

theorem fd192_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 2) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 192 :=
  fd192_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgT hf

theorem fd193_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (hgCLo : 3 ≤ maxCoreFanDegree D) (hgCHi : maxCoreFanDegree D ≤ 4) (hgT : maxTipFanDegree D = 0)
    (hf : (dddFaces D).card ≤ 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 193 :=
  fd193_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgCLo hgCHi hgT hf

theorem fd194_excl_proved (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp)
    (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3)
    (hB : D.B = 17) (hK : shellCount D = 10) (ha : attachedLeafCount D = 0)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (he2 : quadCapCount D = 0)
    (hgC : maxCoreFanDegree D ≤ 3) (hgTLo : 1 ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ 3)
    (hf : (dddFaces D).card = 1) : d3CoreTupleList D hT hm hd ∈ exclTuplesOf 194 :=
  fd194_excl_of_a0_nonExcl hParity (toNonExclHyp hA0Ok) D hT hm hd hB hK ha hc1 hc2 he1 he2 hgC hgTLo hgTHi hf

/-- Bundled `15/15` constructor from the residual dispatch premises `{k4ShardOnlineParity, k4A0BundleOk}`. -/
theorem k3WeightedK4Peel15_of_remaining
    (hParity : K4ShardOnlineParityHyp) (hA0Ok : K4A0BundleOkHyp) :
    K3WeightedK4Peel15Hyp :=
  k3WeightedK4Peel15_of_a0_nonExcl hParity (toNonExclHyp hA0Ok)

/-- **Field #6 (`K3WeightedK4Peel15Hyp`) — no `hA0Ok` PREMISE**:
directly wires `FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded_noExcl` into all `15/15`
peeled K4 bundles, depending ONLY on `hParity`. -/
theorem k3WeightedK4Peel15_closed
    (hParity : K4ShardOnlineParityHyp) :
    K3WeightedK4Peel15Hyp :=
  k3WeightedK4Peel15_of_a0_nonExcl hParity
    (fun _ _ _ bx D hT _ _ {cache} _ _ _ _ hbi hpi hdB hdP hB hP h0 hMem hBox hC2 hExtra hd3 ha0 _ hExclNe =>
      DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded_noExcl
        (hParity ⟨4, by decide⟩ (actualK4FlowShardVerified ⟨4, by decide⟩))
        D hT hbi hpi hdB hdP hB hP h0 bx hBox hC2 hExtra hMem ha0
        (fun hd1 => by omega)
        (fun _ hd' hEuler' hMemEx => hExclNe _ hMemEx rfl))

end DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeelGuards
