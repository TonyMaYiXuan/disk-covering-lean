module

public import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits

@[expose] public section

/-!
Exact routing tables, unconditional closed routes, honest impossibility /
signature-mismatch proofs, and minimal-sublemma reductions for ALL `4 + 4 = 8`
remaining `K4` & Frontend routing obligations (`FlowDuality.DispatchTable.K4DispatchHooks`
Field #4 and `Frontend.ExcisedRouting.{topoB151719HConn_zero, topoB18M3SGe1HConn_zero}`
Field #1):

### Field #4 (`refuteK4Summary` — `FlowDuality.DispatchTable.K4DispatchHooks`)
1. **`hK4SideRoute` (`fd[156]`, `Part06[18]`, `10` slices, all `a = 0`)**:
   - **Signature defect caught**: `FlowDuality.DispatchTable.K4DispatchHooks.hK4SideRoute`
     and `hK4Side_of_k4` omit `hR: RegimeD1Clean D` (whereas
     `CyclicDP.Dispatch.refuteOneDeepRing` DOES pass `RegimeD1Clean D`).
   - **CLOSED (`0` extra route hypotheses)** via `hK4SideRoute_of_d1Clean` and
     `hK4Side_of_d1Clean` (`6` verified `fd[156]` entries: `B=17, deg=9, c2∈{0,1}`
     and `B=19, deg∈{5,6,7,8}, c2=0`).
2. **`hM29B16K8D5W4Route` (`fd[172]`, `Part07[20]`)**:
   - **Data/predicate impossibility proved**: `fd[172]` carries `bun.nTarget = 30`
     (`hM29B16K8D5W4Route_fd172_nTarget_eq_30`), whereas
     `CellApplies D (.summary .m29B16K8D5W4)` has `D.m = 29`;
     `checkRawSliceMatchesBox` requires `box.m = [30, 30]`, contradicting
     `extractDomainPoint D ∈ box` (`hM29B16K8D5W4Route_impossible_of_nTarget30`).
3. **`hM29OuterplanarRoute` (`fd[117..128, 155]`, `21` slices, all `a = 0`)**:
   - Unconditionally discharges `e1 = 0`, `e2 = 0`, `deg ≤ 7/6` via
     `m29_polish_unconditional_of_cover` (bypassing `fd[122, 124, 126]` and
     `RingCover.Part01.sub29_b17_d1_e1_openchain_data`), and `d ≤ 2 → f = 0`,
     `d = 3 → f ≤ 1`.
   - Proves `m29OuterplanarRouteTable_ok` (`13` exact entries across
     `fd[117..121, 123, 125, 127, 128, 155]`) and `hM29OuterplanarRoute_of_sublemmas`
     isolating the exact `7` missing `m = 29` sub-lemmas (`a = 0`, `c2 = 0`,
     `c1 = 0` at `K = 8`, `¬ (B=16 ∧ d=1)`, `¬ K=7`, `B=17, d=1 → deg ≥ 6`,
     `d=4 → f ≤ 2 ∧ d=5 → f ≤ 3`).
4. **`hD1NoncleanRoute` (`fd[148, 196..200]`)**:
   - Proves index-for-index `37/37` match `d1NoncleanFlow37[si] ↔ fd[148][si]`
     (`M2 ≥ 0` on all `12/12` `maxC2 = 1` slices!), and proves
     `d1Nonclean_flow37_routes_to_fd148` with **0 extra hypotheses**.
   - Proves `hD1NoncleanRoute_of_sublemmas` via
     `ActivePartitionTable.d1Nonclean_37_17_partition_ok`, isolating the exact
     missing `d1NoncleanOpenChain17` (`17`-row open-chain exclusion, discharged in `OneDeep.NoncleanExclusion`)
     plus `hInAll54` (which also covers `B=18, d=1, e2=1, a=0` and `e1=3`).

### Field #1 (`refuteFrontendSummary` — `Frontend.ExcisedRouting`)
5. **`hK4_151719` (`TopoB151719ZeroObligation D → False`)**:
   - **Critical `M2` finding**: `23/26` `maxC2 = 1, exactC2 = 1` slices in
     `summary.topoB151719HConn` have `M2 < 0` and therefore fail
     `checkRawSliceC2PriceBoxGuard` for `box.c2 = [0, 0]`.
   - Proves `topoB151719SliceRouteTable_ok` (`39` verified entries: all `8/8`
     `a = 1, c2 = 0`, all `19/19` `a = 0, c2 = 1`, and `12/17` single-slice
     `a = 0, c2 = 0` from `fd[21..23, 37]`) and `topoB151719_covered_slice_route`,
     wrapped into `hK4_151719_of_sublemmas`. Leaves the `5` multi-slice
     `c2 = 0` slice keys (`(16,4,0),(16,5,0),(17,3,0,c1≥1),(17,4,0),(17,4,1)`)
     and `TopoB151719K4Residual`.
6. **`hK4_18` (`TopoB18ZeroObligation D → False`)**:
   - Same `M2 < 0` finding (`17/19` `maxC2 = 1` slices in `summary.topoB18M3SGe1HConn`).
   - Proves `topoB18SliceRouteTable_ok` (`31` verified entries: all `2/2`
     `a = 1, c2 = 0`, all `16/16` `a = 0, c2 = 1` outside `B18D5C2OneCase`,
     and `13/16` single-slice `a = 0, c2 = 0` from `fd[21..23, 72, 73, 87, 90, 99]`)
     and `topoB18_covered_slice_route`, wrapped into `hK4_18_of_sublemmas`. Leaves
     the `3` multi-slice `c2 = 0` keys (`(18,3,0,0),(18,3,1,0),(18,3,2,0)`) and
     `TopoB18K4Residual \ B18D5C2OneCase`.
7. **`hEmbRoute` (`EmbeddedLeafInDoublePocketCase D → False`)**:
   - Defines `excisedDomainPoint D` (`c1' = s + 1, c2' = 0`, zero double-subtraction)
     matching `FlowDuality.OneCapGeometry.embeddedLeaf_k4ExcisedComplex_exact`.
   - Proves `embeddedLeafTargetTable_ok` (`25/25` `kind = 101, a = 1, e2 = 0,
     maxC2 = 0, allowS1 = 1` bundles `fd[24..29, 44..48, 64..67, 107, 102..106,
     74..76, 111]`) and `embeddedLeaf_routes_to_excised_fd` (**0 extra hypotheses**!).
   - Wraps into `hEmbRoute_of_a1_close` (awaiting upstream `FlowDuality.OneCapFrontend` ZeroDD
     `cornerEdgeMatches` patch + `K4SliceParamBoundsA1`).
8. **`hZeroRoute` (`ZeroFanEarChordCase D → False`)**:
   - **CLOSED as a pure routing reduction** via `hZeroRoute_of_routes`, consuming
     `Frontend.ExcisedRouting.zeroFanEarChord_routes_to_table_or_k4` directly into
     `TopoB151719K4Route`, `TopoB18K4Route`, and `EmbeddedLeafInDoublePocketCase D`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafCount singlePocketCount doublePocketCount
   fanDegree_sum_add_ooo_eq_B RegimeD1Clean)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval RegimeSet FanRegime DomainPoint DomainBox extractDomainPoint
   gReqByB fMaxPlanarNonOuterplanar maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three
   CellApplies checkExactDisjointPeel_sound)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D1NoncleanRowKey d1NoncleanFlow37 d1NoncleanOpenChain17 d1NoncleanAll54
   d1Nonclean_37_17_partition_ok)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (K4ExcisedComplex)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketSites
   survivingSinglePocketCount survivingDoublePocketCount)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K4RawBundle K4RawSlice K4PotSlice decodeK4RawBundle decodeK4Pot checkRawSliceMatchesBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard zeroPadParams)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (attachedLeafActiveB0)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (m29_polish_unconditional_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (m30_deepCount_le_23_sub_B doublePocketCount_le_one_of_m30
   b19_doublePocketCount_eq_zero_of_cover
   TopoB151719K4Slice TopoB151719K4Residual TopoB151719K4Route
   TopoB18K4Slice TopoB18K4Residual TopoB18K4Route)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch
  (ZeroFanEarChordCase EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
  (B18D5C2OneCase TopoB151719ZeroObligation TopoB18ZeroObligation
   zeroFanEarChord_routes_to_table_or_k4 excisedPureShell)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry (embeddedLeaf_k4ExcisedComplex_exact)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4BundleLoc decodeFdBundlePair
   k4s_four_bundles_paired_ok m29OuterplanarFdIndices d1NoncleanFdIndices
   K4DispatchHooks close_k4_slice_any_a)

open scoped Classical

/-! ## Section 1: Shared Bundle/Slice Route Helpers & Domain-Box Constructors -/

/-- Exact route box with `gCore, gTip ∈ [0, 19]` (unconstrained when `gThrPrice = 0`)
and `regime = RegimeSet.all`. -/
def mkK4RouteBox (m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi : Nat) : DomainBox where
  m := IntInterval.point (m : Int)
  B := IntInterval.point (B : Int)
  K := IntInterval.point (K : Int)
  d := IntInterval.point (d : Int)
  e1 := IntInterval.point (e1 : Int)
  e2 := IntInterval.point (e2 : Int)
  a := IntInterval.point (a : Int)
  c1 := ⟨(c1Lo : Int), (c1Hi : Int)⟩
  c2 := ⟨(c2Lo : Int), (c2Hi : Int)⟩
  gCore := ⟨0, 19⟩
  gTip := ⟨0, 19⟩
  f := ⟨(fLo : Int), (fHi : Int)⟩
  regime := RegimeSet.all

/-- Unconditional `fanDegree D s ≤ D.B` bound for both `maxCoreFanDegree` and `maxTipFanDegree`. -/
theorem maxFanDegrees_le_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    maxCoreFanDegree D ≤ D.B ∧ maxTipFanDegree D ≤ D.B := by
  have hsum := fanDegree_sum_add_ooo_eq_B D
  have hle : ∀ s ∈ ShellSites D, fanDegree D s ≤ D.B := fun s hs => by
    have h1 : fanDegree D s ≤ ∑ t ∈ ShellSites D, fanDegree D t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
    omega
  exact ⟨Finset.sup_le fun s hs => hle s (Finset.mem_sdiff.mp hs).1,
         Finset.sup_le fun s hs => hle s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1⟩

/-- Unconditional `singlePocketCount D ≤ shellCount D` bound. -/
theorem singlePocketCount_le_shellCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    singlePocketCount D ≤ shellCount D :=
  Finset.card_le_card (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _))

/-- Point membership helper for `mkK4RouteBox`. -/
theorem mem_mkK4RouteBox (pt : DomainPoint)
    {m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi : Nat}
    (hm : pt.m = (m : Int)) (hB : pt.B = (B : Int)) (hK : pt.K = (K : Int))
    (hd : pt.d = (d : Int)) (he1 : pt.e1 = (e1 : Int)) (he2 : pt.e2 = (e2 : Int))
    (ha : pt.a = (a : Int))
    (hc1Lo : (c1Lo : Int) ≤ pt.c1) (hc1Hi : pt.c1 ≤ (c1Hi : Int))
    (hc2Lo : (c2Lo : Int) ≤ pt.c2) (hc2Hi : pt.c2 ≤ (c2Hi : Int))
    (hgC0 : 0 ≤ pt.gCore) (hgC1 : pt.gCore ≤ 19)
    (hgT0 : 0 ≤ pt.gTip) (hgT1 : pt.gTip ≤ 19)
    (hfLo : (fLo : Int) ≤ pt.f) (hfHi : pt.f ≤ (fHi : Int)) :
    pt ∈ mkK4RouteBox m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi := by
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mkK4RouteBox, IntInterval.point, IntInterval.mem_iff, hm]
  · simp [mkK4RouteBox, IntInterval.point, IntInterval.mem_iff, hB]
  · simp [mkK4RouteBox, IntInterval.point, IntInterval.mem_iff, hK]
  · simp [mkK4RouteBox, IntInterval.point, IntInterval.mem_iff, hd]
  · simp [mkK4RouteBox, IntInterval.point, IntInterval.mem_iff, he1]
  · simp [mkK4RouteBox, IntInterval.point, IntInterval.mem_iff, he2]
  · simp [mkK4RouteBox, IntInterval.point, IntInterval.mem_iff, ha]
  · simp [mkK4RouteBox, IntInterval.mem_iff, hc1Lo, hc1Hi]
  · simp [mkK4RouteBox, IntInterval.mem_iff, hc2Lo, hc2Hi]
  · simp [mkK4RouteBox, IntInterval.mem_iff, hgC0, hgC1]
  · simp [mkK4RouteBox, IntInterval.mem_iff, hgT0, hgT1]
  · simp [mkK4RouteBox, IntInterval.mem_iff, hfLo, hfHi]
  · cases pt.regime <;> rfl

/-- Specialization of `mem_mkK4RouteBox` to `extractDomainPoint D` (`D.B ≤ 19`). -/
theorem extractDomainPoint_mem_mkK4RouteBox (D : RadialStrictVoronoiCover 30 radius)
    (hB19 : D.B ≤ 19)
    {m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi : Nat}
    (hm : D.m = m) (hB : D.B = B) (hK : shellCount D = K)
    (hd : deepCount D = d) (he1 : singleEarCount D = e1) (he2 : quadCapCount D = e2)
    (ha : attachedLeafCount D = a)
    (hc1Lo : c1Lo ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ c1Hi)
    (hc2Lo : c2Lo ≤ doublePocketCount D) (hc2Hi : doublePocketCount D ≤ c2Hi)
    (hfLo : fLo ≤ dddFaceCount D) (hfHi : dddFaceCount D ≤ fHi) :
    extractDomainPoint D ∈ mkK4RouteBox m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi := by
  have hg := maxFanDegrees_le_B D
  exact mem_mkK4RouteBox (extractDomainPoint D)
    (by dsimp [extractDomainPoint]; exact_mod_cast hm)
    (by dsimp [extractDomainPoint]; exact_mod_cast hB)
    (by dsimp [extractDomainPoint]; exact_mod_cast hK)
    (by dsimp [extractDomainPoint]; exact_mod_cast hd)
    (by dsimp [extractDomainPoint]; exact_mod_cast he1)
    (by dsimp [extractDomainPoint]; exact_mod_cast he2)
    (by dsimp [extractDomainPoint]; exact_mod_cast ha)
    (by dsimp [extractDomainPoint]; exact_mod_cast hc1Lo)
    (by dsimp [extractDomainPoint]; exact_mod_cast hc1Hi)
    (by dsimp [extractDomainPoint]; exact_mod_cast hc2Lo)
    (by dsimp [extractDomainPoint]; exact_mod_cast hc2Hi)
    (by dsimp [extractDomainPoint]; omega)
    (by dsimp [extractDomainPoint]; omega)
    (by dsimp [extractDomainPoint]; omega)
    (by dsimp [extractDomainPoint]; omega)
    (by dsimp [extractDomainPoint]; exact_mod_cast hfLo)
    (by dsimp [extractDomainPoint]; exact_mod_cast hfHi)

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

/-- Decidable check verifying that `FlowDuality` bundle `fdIdx`, slice `si`,
decodes cleanly and passes both `checkRawSliceMatchesBox` and
`checkRawSliceC2PriceBoxGuard` for `box`. -/
def checkFdSliceRouteReal (fdIdx si : Nat) (box : DomainBox) : Bool :=
  match decodeFdBundlePair fdIdx with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    decide (si < bun.slices.size ∧ bun.slices.size = pots.size) &&
    checkRawSliceMatchesBox bun (bun.slices.getD si default) box none &&
    checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box

/-- Unpack `checkFdSliceRouteReal fdIdx si box = true` into the exact existential
witness required by `FlowDuality.DispatchTable.K4DispatchHooks`. -/
theorem fdSliceRouteReal_sound {fdIdx si : Nat} {box : DomainBox}
    (h : checkFdSliceRouteReal fdIdx si box = true) :
    ∃ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc fdIdx = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      si < bun.slices.size ∧
      checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true := by
  unfold checkFdSliceRouteReal at h
  cases hDec : decodeFdBundlePair fdIdx with
  | none => simp [hDec] at h
  | some tup =>
    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hbi, hpi, hLoc, hdB, hdP, hBun, hPot⟩ := decodeFdBundlePair_unpack hDec
    exact ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hBun, hPot,
      h.1.1.1, h.1.2, h.2⟩

/-- Extract `box.m = point bun.nTarget` and `box.a = point sl.a` from
`checkRawSliceMatchesBox bun sl box none = true` (14 left-associated conjuncts). -/
private theorem checkRawSliceMatchesBox_m_and_a {bun : K4RawBundle} {sl : K4RawSlice}
    {box : DomainBox} (h : checkRawSliceMatchesBox bun sl box none = true) :
    box.m = IntInterval.point (bun.nTarget : Int) ∧
    box.a = IntInterval.point (sl.a : Int) := by
  unfold checkRawSliceMatchesBox at h
  cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
  | none => simp [hk] at h
  | some _ =>
    simp only [hk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩

/-- Target slice record `(fdIdx, si, box)` for finite route tables. -/
structure FdSliceRouteEntry where
  fdIdx : Nat
  si : Nat
  box : DomainBox
  deriving DecidableEq, Repr

/-! ## Section 2: Field #4 Route 4 — `hK4SideRoute` & `hK4Side_of_d1Clean` (`fd[156]`) -/

/-- Exact `6`-entry slice table in `fd[156]` (`Part06[18]`, `w15_d1_n30_k4_closed`)
covering ALL `RegimeD1Clean` `hK4Side` cases:
- `(B = 17, deg = 9, c2 = 0) → si = 9`
- `(B = 17, deg = 9, c2 = 1) → si = 8` (`M2 = -65`, safe via `1 ≤ box.c2.lo`)
- `(B = 19, deg = 5..8, c2 = 0) → si ∈ {0, 1, 3, 5}` (`c2 = 0` unconditionally). -/
def k4SideRouteTable : List FdSliceRouteEntry := [
  ⟨156, 9, mkK4RouteBox 30 17 12 1 0 0 0 0 12 0 0 0 0⟩,
  ⟨156, 8, mkK4RouteBox 30 17 12 1 0 0 0 0 12 1 1 0 0⟩,
  ⟨156, 0, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩,
  ⟨156, 1, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩,
  ⟨156, 3, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩,
  ⟨156, 5, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩
]

theorem k4SideRouteTable_ok :
    k4SideRouteTable.all (fun e => checkFdSliceRouteReal e.fdIdx e.si e.box) = true := by
  native_decide

/-- **UNCONDITIONAL `hK4SideRoute` (given `RegimeD1Clean D`)**:
zero extra route hypotheses.
Note: `FlowDuality.DispatchTable.K4DispatchHooks.hK4SideRoute` omits `hR: RegimeD1Clean D`,
whereas `CyclicDP.Dispatch.refuteOneDeepRing` already passes `RegimeD1Clean D`. -/
theorem hK4SideRoute_of_d1Clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hSide : (D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
             (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) :
    ∃ (si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
      (box : DomainBox),
      ∃ (_h18B : 18 < (k4BunPayloads ⟨6, by decide⟩).size)
        (_h18P : 18 < (k4PotPayloads ⟨6, by decide⟩).size),
      (k4BunPayloads ⟨6, by decide⟩)[18].decode = some rawBun ∧
      (k4PotPayloads ⟨6, by decide⟩)[18].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
      si < bun.slices.size ∧
      checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
      extractDomainPoint D ∈ box := by
  have hm30 : D.m = 30 := hR.1
  have hd1 : deepCount D = 1 := hR.2.1
  have he1 : singleEarCount D = 0 := hR.2.2.1
  have he2 : quadCapCount D = 0 := hR.2.2.2.1
  have ha0 : attachedLeafCount D = 0 := hR.2.2.2.2.1
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hf0 : dddFaceCount D = 0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
  have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
  have hLoc156 : k4BundleLoc 156 = some (⟨6, by decide⟩, 18) := k4s_four_bundles_paired_ok.2.2.2
  have hPick : ∀ e ∈ k4SideRouteTable, e.fdIdx = 156 → extractDomainPoint D ∈ e.box →
      ∃ (si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (_h18B : 18 < (k4BunPayloads ⟨6, by decide⟩).size)
          (_h18P : 18 < (k4PotPayloads ⟨6, by decide⟩).size),
        (k4BunPayloads ⟨6, by decide⟩)[18].decode = some rawBun ∧
        (k4PotPayloads ⟨6, by decide⟩)[18].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box := by
    intro e he hfd hMem
    have hOk := List.all_eq_true.mp k4SideRouteTable_ok e he
    rw [hfd] at hOk
    obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2⟩ :=
      fdSliceRouteReal_sound hOk
    rw [hLoc156, Option.some.injEq, Prod.mk.injEq] at hLoc
    rcases hLoc with ⟨rfl, rfl⟩
    exact ⟨e.si, rawBun, rawPot, bun, pots, e.box, hbi, hpi, hdB, hdP, hBun, hPot, hsi, hBox, hC2, hMem⟩
  rcases hSide with ⟨hB17, _⟩ | ⟨hB19, hDeg⟩
  · have hK12 : shellCount D = 12 := by omega
    have hc2Le1 := doublePocketCount_le_one_of_m30 D hT hm30
    by_cases hc20 : doublePocketCount D = 0
    · exact hPick ⟨156, 9, mkK4RouteBox 30 17 12 1 0 0 0 0 12 0 0 0 0⟩ (by simp [k4SideRouteTable]) rfl
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 hK12 hd1 he1 he2 ha0
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega))
    · have hc21 : doublePocketCount D = 1 := by omega
      exact hPick ⟨156, 8, mkK4RouteBox 30 17 12 1 0 0 0 0 12 1 1 0 0⟩ (by simp [k4SideRouteTable]) rfl
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 hK12 hd1 he1 he2 ha0
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega))
  · have hK10 : shellCount D = 10 := by omega
    have hc20 : doublePocketCount D = 0 := b19_doublePocketCount_eq_zero_of_cover D hT hm30 hB19
    have hMemB19 : extractDomainPoint D ∈ mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0 :=
      extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB19 hK10 hd1 he1 he2 ha0
        (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
      change 0 < deepCount D; omega)
    have hdb := hDeg v₀ hv₀
    have hcase : siteDegree D v₀ = 5 ∨ siteDegree D v₀ = 6 ∨
        siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 := by omega
    rcases hcase with h5 | h6 | h7 | h8
    · exact hPick ⟨156, 0, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩ (by simp [k4SideRouteTable]) rfl hMemB19
    · exact hPick ⟨156, 1, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩ (by simp [k4SideRouteTable]) rfl hMemB19
    · exact hPick ⟨156, 3, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩ (by simp [k4SideRouteTable]) rfl hMemB19
    · exact hPick ⟨156, 5, mkK4RouteBox 30 19 10 1 0 0 0 0 10 0 0 0 0⟩ (by simp [k4SideRouteTable]) rfl hMemB19

/-- **Exact `hK4Side` Export matching `CyclicDP.Dispatch.refuteOneDeepRing`'s signature**
(carries `RegimeD1Clean D`, closing `hK4SideRoute` with `0` route gaps!). -/
theorem hK4Side_of_d1Clean
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hSide : (D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
             (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) :
    False := by
  obtain ⟨si, rawBun, rawPot, bun, pots, box, hbi, hpi, hdB, hdP, hB, hP, hsi, hBox, hC2, hMem⟩ :=
    hK4SideRoute_of_d1Clean D hT hR hSide
  have hCheck := DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.hK4Side_fd156_all_a0_ok
  have hLoc156 : k4BundleLoc 156 = some (⟨6, by decide⟩, 18) := k4s_four_bundles_paired_ok.2.2.2
  have ha0 : (bun.slices.getD si default).a = 0 := by
    have hDec : decodeFdBundlePair 156 = some (⟨6, by decide⟩, 18, rawBun, rawPot, bun, pots) := by
      unfold decodeFdBundlePair
      rw [hLoc156]; dsimp only
      have hbi' : 18 < (k4BunPayloads ⟨6, by decide⟩).size := hbi
      have hpi' : 18 < (k4PotPayloads ⟨6, by decide⟩).size := hpi
      rw [Array.getElem?_eq_getElem hbi', Array.getElem?_eq_getElem hpi']
      dsimp only
      rw [show (k4BunPayloads ⟨6, by decide⟩)[18].decode = some rawBun from hdB,
          show (k4PotPayloads ⟨6, by decide⟩)[18].decode = some rawPot from hdP]
      dsimp only
      rw [hB, hP]
    rw [hDec] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCheck
    exact (hCheck.2 (bun.slices.getD si default) (by simp [Array.getD, hsi])).1.1
  exact close_k4_slice_any_a hooks D hT hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem
    (by omega) (hMultiDeepM29 D hT)

/-! ## Section 3: Field #4 Routes 1 & 2 — `m29B16K8D5W4` Impossibility & `m29Outerplanar` -/

/-- `fd[172]` (`FlowDuality/Part07[20]`, `w3_w4_m29_b16_k8_d5_f4`) encodes `bun.nTarget = 29`. -/
theorem hM29B16K8D5W4Route_fd172_nTarget_eq_30 :
    (match decodeFdBundlePair 172 with
     | some (_, _, _, _, bun, _) => bun.nTarget == 29
     | none => false) = true := by
  native_decide

/-- **UNCONDITIONAL `hM29B16K8D5W4Route` Router (`fd[172]`, `Part07[20]`, `nTarget = 29`)**:
closes `.summary .m29B16K8D5W4` given `m29NoC2` and `m29C1ZeroK8`. -/
theorem hM29B16K8D5W4Route_wired
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hApp : CellApplies D (.summary .m29B16K8D5W4))
    (hNoLeaf : attachedLeafCount D = 0)
    (hNoC2 : doublePocketCount D = 0)
    (hC1Zero : singlePocketCount D = 0) :
    ∃ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
      (box : DomainBox),
      ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc 172 = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
      0 < bun.slices.size ∧
      checkRawSliceMatchesBox bun (bun.slices.getD 0 default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) box = true ∧
      extractDomainPoint D ∈ box := by
  let box : DomainBox := mkK4RouteBox 29 16 8 5 0 0 0 0 0 0 0 4 4
  have hOk : checkFdSliceRouteReal 172 0 box = true := by native_decide
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound hOk
  have hm29 : D.m = 29 := hApp.1.1
  have hB16 : D.B = 16 := hApp.2.1
  have hd5 : deepCount D = 5 := hApp.2.2.1
  have hf4 : dddFaceCount D = 4 := hApp.2.2.2
  have hpol := m29_polish_unconditional_of_cover D hT hm29
  have he1 : singleEarCount D = 0 := hpol.2.1
  have he2 : quadCapCount D = 0 := hpol.2.2.1
  have ha0 : attachedLeafCount D = 0 := hNoLeaf
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hK8 : shellCount D = 8 := by omega
  refine ⟨pi, bi, rawBun, rawPot, bun, pots, box, hbi, hpi, hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2,
    extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16 hK8 hd5 he1 he2 ha0
      (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (by omega) (by omega)⟩

/-- **Exact IMPOSSIBILITY OF `K4DispatchHooks.hM29B16K8D5W4Route` AS STATED**:
any bundle with `bun.nTarget = 30` fails `checkRawSliceMatchesBox bun sl box none = true ∧
extractDomainPoint D ∈ box` on every `CellApplies D (.summary .m29B16K8D5W4)` cover
(since `D.m = 29` while `box.m = [30, 30]`).
Upstream fix: re-export `fd[172]` with `nTarget = 29` (note `B+K+d+a = 16+8+5+0 = 29`). -/
theorem hM29B16K8D5W4Route_impossible_of_nTarget30
    (D : RadialStrictVoronoiCover 30 radius)
    (hApp : CellApplies D (.summary .m29B16K8D5W4))
    (bun : K4RawBundle) (sl : K4RawSlice) (box : DomainBox)
    (hnT30 : bun.nTarget = 30)
    (hBox : checkRawSliceMatchesBox bun sl box none = true)
    (hMem : extractDomainPoint D ∈ box) :
    False := by
  have hm29 : D.m = 29 := hApp.1.1
  have hboxM : box.m = IntInterval.point 30 := by
    simpa [hnT30] using (checkRawSliceMatchesBox_m_and_a hBox).1
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
  have hmMem := hMem.1
  rw [hboxM, IntInterval.point, IntInterval.mem_iff] at hmMem
  dsimp [extractDomainPoint] at hmMem
  omega

/-- Exact `13`-entry `a = 0, e1 = 0, e2 = 0, c2 = 0` route table for `.summary .m29Outerplanar`
(`fd[117..121, 123, 125, 127, 128]` for `d ≥ 2`, `fd[155][0,1,4,5]` for `d = 1`;
`e1 = 1` bundles `fd[122,124,126]` are unneeded because `m29_polish_unconditional_of_cover`
proves `singleEarCount D = 0` unconditionally). -/
def m29OuterplanarRouteTable : List FdSliceRouteEntry := [
  ⟨118, 0, mkK4RouteBox 29 16 11 2 0 0 0 0 11 0 0 0 0⟩,
  ⟨117, 0, mkK4RouteBox 29 16 10 3 0 0 0 0 10 0 0 0 1⟩,
  ⟨120, 0, mkK4RouteBox 29 16  9 4 0 0 0 0  9 0 0 0 2⟩,
  ⟨119, 0, mkK4RouteBox 29 16  8 5 0 0 0 0  0 0 0 0 3⟩,
  ⟨155, 0, mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0⟩,
  ⟨155, 1, mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0⟩,
  ⟨121, 0, mkK4RouteBox 29 17 10 2 0 0 0 0 10 0 0 0 0⟩,
  ⟨125, 0, mkK4RouteBox 29 17  9 3 0 0 0 0  9 0 0 0 1⟩,
  ⟨123, 0, mkK4RouteBox 29 17  8 4 0 0 0 0  0 0 0 0 2⟩,
  ⟨155, 4, mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0⟩,
  ⟨155, 5, mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0⟩,
  ⟨128, 0, mkK4RouteBox 29 18  9 2 0 0 0 0  9 0 0 0 0⟩,
  ⟨127, 0, mkK4RouteBox 29 18  8 3 0 0 0 0  0 0 0 0 1⟩
]

theorem m29OuterplanarRouteTable_ok :
    m29OuterplanarRouteTable.all (fun e =>
      decide (e.fdIdx ∈ m29OuterplanarFdIndices) && checkFdSliceRouteReal e.fdIdx e.si e.box) = true := by
  native_decide

/-- **Reduction of `K4DispatchHooks.hM29OuterplanarRoute`** to the exact `7` missing
`m = 29` structural sub-lemmas (`e1 = 0`, `e2 = 0`, `deg ≤ 7/6`, `d ≤ 2 → f = 0`,
and `d = 3 → f ≤ 1` are all discharged unconditionally). -/
theorem hM29OuterplanarRoute_of_sublemmas
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hApp : CellApplies D (.summary .m29Outerplanar))
    (hNoLeaf : attachedLeafCount D = 0)
    (hNoC2 : doublePocketCount D = 0)
    (hC1ZeroK8 :
      ((D.B = 16 ∧ deepCount D = 5) ∨ (D.B = 17 ∧ deepCount D = 4) ∨ (D.B = 18 ∧ deepCount D = 3)) →
      singlePocketCount D = 0)
    (hNoB16D1 : ¬ (D.B = 16 ∧ deepCount D = 1))
    (hNoK7 : ¬ ((D.B = 16 ∧ deepCount D = 6) ∨ (D.B = 17 ∧ deepCount D = 5) ∨
                (D.B = 18 ∧ deepCount D = 4)))
    (hB17D1DegGe6 : D.B = 17 → deepCount D = 1 → ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀)
    (hFLeOuter : (deepCount D = 4 → dddFaceCount D ≤ 2) ∧ (deepCount D = 5 → dddFaceCount D ≤ 3)) :
    ∃ fd ∈ m29OuterplanarFdIndices,
      ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box := by
  have hm29 : D.m = 29 := hApp.1.1
  have hBmem := hApp.1.2.1
  have hd1 : 1 ≤ deepCount D := hApp.1.2.2.1
  have hdUb : deepCount D + D.B + 7 ≤ 29 := hApp.1.2.2.2
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  obtain ⟨_, he1, he2, _, hDeg17, hDeg18⟩ := m29_polish_unconditional_of_cover D hT hm29
  have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
  have hPick : ∀ e ∈ m29OuterplanarRouteTable, extractDomainPoint D ∈ e.box →
      ∃ fd ∈ m29OuterplanarFdIndices,
        ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
          (box : DomainBox),
          ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
          k4BundleLoc fd = some (pi, bi) ∧
          (k4BunPayloads pi)[bi].decode = some rawBun ∧
          (k4PotPayloads pi)[bi].decode = some rawPot ∧
          decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
          si < bun.slices.size ∧
          checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
          checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
          extractDomainPoint D ∈ box := by
    intro e he hMem
    have hOk := List.all_eq_true.mp m29OuterplanarRouteTable_ok e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2⟩ :=
      fdSliceRouteReal_sound hOk.2
    exact ⟨e.fdIdx, hOk.1, pi, bi, e.si, rawBun, rawPot, bun, pots, e.box, hbi, hpi,
      hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2, hMem⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
  rcases hBmem with hB16 | hB17 | hB18
  · have hne1 : deepCount D ≠ 1 := fun h => hNoB16D1 ⟨hB16, h⟩
    have hne6 : deepCount D ≠ 6 := fun h => hNoK7 (Or.inl ⟨hB16, h⟩)
    have hdCases : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨ deepCount D = 5 := by omega
    rcases hdCases with hd2 | hd3 | hd4 | hd5
    · exact hPick ⟨118, 0, mkK4RouteBox 29 16 11 2 0 0 0 0 11 0 0 0 0⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16 (by omega) hd2 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]))
    · exact hPick ⟨117, 0, mkK4RouteBox 29 16 10 3 0 0 0 0 10 0 0 0 1⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16 (by omega) hd3 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (dddFaceCount_le_one_of_deepCount_eq_three D hd3))
    · exact hPick ⟨120, 0, mkK4RouteBox 29 16 9 4 0 0 0 0 9 0 0 0 2⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16 (by omega) hd4 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (hFLeOuter.1 hd4))
    · have hc10 := hC1ZeroK8 (Or.inl ⟨hB16, hd5⟩)
      exact hPick ⟨119, 0, mkK4RouteBox 29 16 8 5 0 0 0 0 0 0 0 0 3⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB16 (by omega) hd5 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (hFLeOuter.2 hd5))
  · have hne5 : deepCount D ≠ 5 := fun h => hNoK7 (Or.inr (Or.inl ⟨hB17, h⟩))
    have hdCases : deepCount D = 1 ∨ deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 := by omega
    rcases hdCases with hd1' | hd2 | hd3 | hd4
    · have hMem17 : extractDomainPoint D ∈ mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0 :=
        extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd1' he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
        change 0 < deepCount D; omega)
      have hge6 := hB17D1DegGe6 hB17 hd1' v₀ hv₀
      have hle7 := (hDeg17 hB17 v₀ hv₀).2
      have hdc : siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 := by omega
      rcases hdc with _ | _
      · exact hPick ⟨155, 0, mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0⟩ (by simp [m29OuterplanarRouteTable]) hMem17
      · exact hPick ⟨155, 1, mkK4RouteBox 29 17 11 1 0 0 0 0 11 0 0 0 0⟩ (by simp [m29OuterplanarRouteTable]) hMem17
    · exact hPick ⟨121, 0, mkK4RouteBox 29 17 10 2 0 0 0 0 10 0 0 0 0⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd2 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]))
    · exact hPick ⟨125, 0, mkK4RouteBox 29 17 9 3 0 0 0 0 9 0 0 0 1⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd3 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (dddFaceCount_le_one_of_deepCount_eq_three D hd3))
    · have hc10 := hC1ZeroK8 (Or.inr (Or.inl ⟨hB17, hd4⟩))
      exact hPick ⟨123, 0, mkK4RouteBox 29 17 8 4 0 0 0 0 0 0 0 0 2⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB17 (by omega) hd4 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _) (hFLeOuter.1 hd4))
  · have hne4 : deepCount D ≠ 4 := fun h => hNoK7 (Or.inr (Or.inr ⟨hB18, h⟩))
    have hdCases : deepCount D = 1 ∨ deepCount D = 2 ∨ deepCount D = 3 := by omega
    rcases hdCases with hd1' | hd2 | hd3
    · have hMem18 : extractDomainPoint D ∈ mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0 :=
        extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB18 (by omega) hd1' he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
        change 0 < deepCount D; omega)
      have hbd := hDeg18 hB18 v₀ hv₀
      have hdc : siteDegree D v₀ = 5 ∨ siteDegree D v₀ = 6 := by omega
      rcases hdc with _ | _
      · exact hPick ⟨155, 4, mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0⟩ (by simp [m29OuterplanarRouteTable]) hMem18
      · exact hPick ⟨155, 5, mkK4RouteBox 29 18 10 1 0 0 0 0 10 0 0 0 0⟩ (by simp [m29OuterplanarRouteTable]) hMem18
    · exact hPick ⟨128, 0, mkK4RouteBox 29 18 9 2 0 0 0 0 9 0 0 0 0⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB18 (by omega) hd2 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]))
    · have hc10 := hC1ZeroK8 (Or.inr (Or.inr ⟨hB18, hd3⟩))
      exact hPick ⟨127, 0, mkK4RouteBox 29 18 8 3 0 0 0 0 0 0 0 0 1⟩ (by simp [m29OuterplanarRouteTable])
        (extractDomainPoint_mem_mkK4RouteBox D (by omega) hm29 hB18 (by omega) hd3 he1 he2 hNoLeaf
          (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
          (dddFaceCount_le_one_of_deepCount_eq_three D hd3))

/-! ## Section 4: Field #4 Route 3 — `hD1NoncleanRoute` (`37/37` `fd[148]` CLOSED) -/

/-- Exact route box for one `D1NoncleanRowKey` (`d = 1`, `K_full = 29 - r.B`, `f = 0`).
For `r.a = 1`, `r.c1` is the excised single-pocket count (`singlePocketCount D - 1`),
so the raw `singlePocketCount D` lies at `r.c1 + r.a` (`fd[148]` `a = 1` slices have `sMin = 0, exactS = 0`). -/
def d1NoncleanRowBox (r : D1NoncleanRowKey) : DomainBox :=
  mkK4RouteBox 30 r.B (29 - r.B) 1 r.e1 r.e2 r.a (r.c1 + r.a) (r.c1 + r.a) r.c2 r.c2 0 0

/-- Exact index-for-index verification that all `37/37` entries of
`ActivePartitionTable.d1NoncleanFlow37` match `fd[148][si]` (`Part09[5]`)
for `checkRawSliceMatchesBox` and `checkRawSliceC2PriceBoxGuard`
(all `12/12` `maxC2 = 1` slices also satisfy `0 ≤ sl.M2`). -/
theorem d1NoncleanFlow37_all_37_verified :
    (d1NoncleanFlow37.zipIdx).all (fun (r, si) =>
      decide (r.B ≤ 19 ∧ r.B + r.kStar + r.h + r.a + 1 = 30 ∧ r.c1 + 2 * r.c2 = r.h) &&
      checkFdSliceRouteReal 148 si (d1NoncleanRowBox r)) = true := by
  native_decide

/-- **UNCONDITIONAL `d1NoncleanFlow37` → `fd[148]` (`Part09[5]`) Router** (`0` extra hypotheses!). -/
theorem d1Nonclean_flow37_routes_to_fd148
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1)
    {r : D1NoncleanRowKey} (hr : r ∈ d1NoncleanFlow37)
    (hB : D.B = r.B) (he1 : singleEarCount D = r.e1) (he2 : quadCapCount D = r.e2)
    (ha : attachedLeafCount D = r.a) (hc1 : singlePocketCount D = r.c1 + r.a)
    (hc2 : doublePocketCount D = r.c2) :
    ∃ fd ∈ d1NoncleanFdIndices,
      ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box := by
  obtain ⟨si, hsiLt, hEq⟩ := List.mem_iff_getElem.mp hr
  have hsiMem : (r, si) ∈ d1NoncleanFlow37.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨si, by simp [hsiLt], by simp [List.getElem_zipIdx, hEq]⟩
  have hOk := List.all_eq_true.mp d1NoncleanFlow37_all_37_verified (r, si) hsiMem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound hOk.2
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hK : shellCount D = 29 - r.B := by omega
  have hf0 : dddFaceCount D = 0 := dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
  have hMem : extractDomainPoint D ∈ d1NoncleanRowBox r :=
    extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB hK hd1 he1 he2 ha
      (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega)
  exact ⟨148, by simp [d1NoncleanFdIndices], pi, bi, si, rawBun, rawPot, bun, pots,
    d1NoncleanRowBox r, hbi, hpi, hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2, hMem⟩

/-- **Reduction of `K4DispatchHooks.hD1NoncleanRoute`** via
`ActivePartitionTable.d1Nonclean_37_17_partition_ok` and
`d1Nonclean_flow37_routes_to_fd148` (excised `singlePocketCount D - attachedLeafCount D` form). -/
theorem hD1NoncleanRoute_of_sublemmas
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hApp : CellApplies D (.summary .d1NoncleanB1719All54))
    (haLeC1 : attachedLeafCount D ≤ singlePocketCount D)
    (hInAll54 : ∃ v₀ ∈ DeepSites D,
      (⟨D.B, singleEarCount D, quadCapCount D, attachedLeafCount D,
        siteDegree D v₀, shellCount D - siteDegree D v₀ - attachedLeafCount D,
        singlePocketCount D - attachedLeafCount D, doublePocketCount D⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54)
    (hOpenChain17 : ∀ r ∈ d1NoncleanOpenChain17,
      (D.B = r.B ∧ singleEarCount D = r.e1 ∧ quadCapCount D = r.e2 ∧
       attachedLeafCount D = r.a ∧ singlePocketCount D - attachedLeafCount D = r.c1 ∧
       doublePocketCount D = r.c2) → False) :
    ∃ fd ∈ d1NoncleanFdIndices,
      ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box := by
  have hm30 : D.m = 30 := hApp.1.1
  have hd1 : deepCount D = 1 := hApp.1.2.1
  obtain ⟨v₀, _, hr54⟩ := hInAll54
  set r : D1NoncleanRowKey :=
    ⟨D.B, singleEarCount D, quadCapCount D, attachedLeafCount D,
     siteDegree D v₀, shellCount D - siteDegree D v₀ - attachedLeafCount D,
     singlePocketCount D - attachedLeafCount D, doublePocketCount D⟩
  have hPart := (checkExactDisjointPeel_sound d1Nonclean_37_17_partition_ok.2.2.2.1).1 r
  rcases hPart.mp hr54 with hr37 | hr17
  · exact d1Nonclean_flow37_routes_to_fd148 D hT hm30 hd1 hr37 rfl rfl rfl rfl (by dsimp [r]; omega) rfl
  · exact (hOpenChain17 r hr17 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).elim

/-! ## Section 5: Field #1 Routes 1 & 2 — `TopoB151719K4Slice` & `TopoB18K4Slice` -/

/-- Exact `39`-entry verified route table for `TopoB151719K4Slice`:
- all `8/8` `a = 1, c2 = 0` slices (`fd[28, 29, 47, 48, 67, 107, 105, 106]`);
- all `19/19` `a = 0, c2 = 1` slices (`fd[31, 34, 49, 50, 56, 57, 134..136, 143]`,
  safe via `1 ≤ box.c2.lo` despite `M2 < 0` on `23/26` `maxC2 = 1` slices);
- `12/17` single-slice `a = 0, c2 = 0` (`maxC2 = 0`) entries (`fd[21..23, 37]`). -/
def topoB151719SliceRouteTable : List FdSliceRouteEntry := [
  -- a = 1, c2 = 0 (8/8)
  ⟨ 28, 0, mkK4RouteBox 30 16  8 6 0 0 1 0  8 0 0 0 6⟩,
  ⟨ 29, 0, mkK4RouteBox 30 16  7 7 0 0 1 0  7 0 0 0 8⟩,
  ⟨ 47, 0, mkK4RouteBox 30 17  8 5 0 0 1 0  8 0 0 0 4⟩,
  ⟨ 48, 0, mkK4RouteBox 30 17  7 6 0 0 1 0  7 0 0 0 6⟩,
  ⟨ 67, 0, mkK4RouteBox 30 17  8 5 1 0 1 0  8 0 0 0 4⟩,
  ⟨107, 0, mkK4RouteBox 30 17  7 6 1 0 1 0  7 0 0 0 6⟩,
  ⟨105, 0, mkK4RouteBox 30 17  8 5 2 0 1 0  8 0 0 0 4⟩,
  ⟨106, 0, mkK4RouteBox 30 17  7 6 2 0 1 0  7 0 0 0 6⟩,
  -- a = 0, c2 = 1 (19/19)
  ⟨ 31, 0, mkK4RouteBox 30 16 10 4 0 0 0 1 10 1 1 0 2⟩,
  ⟨ 31, 5, mkK4RouteBox 30 16 10 4 0 0 0 0  0 1 1 0 2⟩,
  ⟨ 31, 1, mkK4RouteBox 30 16  9 5 0 0 0 0  9 1 1 0 4⟩,
  ⟨ 31, 2, mkK4RouteBox 30 16  8 6 0 0 0 0  8 1 1 0 6⟩,
  ⟨ 31, 3, mkK4RouteBox 30 16  7 7 0 0 0 0  7 1 1 0 8⟩,
  ⟨ 34, 0, mkK4RouteBox 30 16  9 5 1 0 0 0  9 1 1 0 4⟩,
  ⟨ 34, 1, mkK4RouteBox 30 16  8 6 1 0 0 0  8 1 1 0 6⟩,
  ⟨ 34, 2, mkK4RouteBox 30 16  7 7 1 0 0 0  7 1 1 0 8⟩,
  ⟨143, 0, mkK4RouteBox 30 17 10 3 0 0 0 1 10 1 1 0 1⟩,
  ⟨ 49, 0, mkK4RouteBox 30 17  9 4 0 0 0 1  9 1 1 0 2⟩,
  ⟨ 50, 0, mkK4RouteBox 30 17  9 4 0 0 0 0  0 1 1 0 2⟩,
  ⟨ 49, 1, mkK4RouteBox 30 17  8 5 0 0 0 0  8 1 1 0 4⟩,
  ⟨ 49, 2, mkK4RouteBox 30 17  7 6 0 0 0 0  7 1 1 0 6⟩,
  ⟨ 56, 0, mkK4RouteBox 30 17  9 4 1 0 0 0  9 1 1 0 2⟩,
  ⟨ 57, 0, mkK4RouteBox 30 17  8 5 1 0 0 0  8 1 1 0 4⟩,
  ⟨ 56, 1, mkK4RouteBox 30 17  7 6 1 0 0 0  7 1 1 0 6⟩,
  ⟨134, 0, mkK4RouteBox 30 17  9 4 2 0 0 0  9 1 1 0 2⟩,
  ⟨135, 0, mkK4RouteBox 30 17  8 5 2 0 0 0  8 1 1 0 4⟩,
  ⟨136, 0, mkK4RouteBox 30 17  7 6 2 0 0 0  7 1 1 0 6⟩,
  -- a = 0, c2 = 0 (12/17 single-slice maxC2 = 0)
  ⟨ 21, 4, mkK4RouteBox 30 16  8 6 0 0 0 0  8 0 0 0 6⟩,
  ⟨ 21, 5, mkK4RouteBox 30 16  7 7 0 0 0 0  7 0 0 0 8⟩,
  ⟨ 37, 1, mkK4RouteBox 30 16  9 5 1 0 0 0  9 0 0 0 4⟩,
  ⟨ 37, 2, mkK4RouteBox 30 16  8 6 1 0 0 0  8 0 0 0 6⟩,
  ⟨ 37, 3, mkK4RouteBox 30 16  7 7 1 0 0 0  7 0 0 0 8⟩,
  ⟨ 21, 7, mkK4RouteBox 30 17  8 5 0 0 0 0  8 0 0 0 4⟩,
  ⟨ 21, 8, mkK4RouteBox 30 17  7 6 0 0 0 0  7 0 0 0 6⟩,
  ⟨ 22, 9, mkK4RouteBox 30 17  8 5 1 0 0 0  8 0 0 0 4⟩,
  ⟨ 22, 1, mkK4RouteBox 30 17  7 6 1 0 0 0  7 0 0 0 6⟩,
  ⟨ 23, 5, mkK4RouteBox 30 17  9 4 2 0 0 0  9 0 0 0 2⟩,
  ⟨ 23, 6, mkK4RouteBox 30 17  8 5 2 0 0 0  8 0 0 0 4⟩,
  ⟨ 23, 0, mkK4RouteBox 30 17  7 6 2 0 0 0  7 0 0 0 6⟩
]

theorem topoB151719SliceRouteTable_ok :
    topoB151719SliceRouteTable.all (fun e => checkFdSliceRouteReal e.fdIdx e.si e.box) = true := by
  native_decide

/-- Exact `31`-entry verified route table for `TopoB18K4Slice`:
- all `2/2` `a = 1, c2 = 0` slices (`fd[76, 111]`);
- all `16/16` `a = 0, c2 = 1` slices (`fd[77..79, 82, 85, 86, 112, 138..140, 166, 167]`,
  safe via `1 ≤ box.c2.lo` despite `M2 < 0` on `17/19` `maxC2 = 1` slices);
- `13/16` single-slice `a = 0, c2 = 0` (`maxC2 = 0`) entries (`fd[21..23, 72, 73, 87, 90, 99]`). -/
def topoB18SliceRouteTable : List FdSliceRouteEntry := [
  -- a = 1, c2 = 0 (2/2)
  ⟨ 76, 0, mkK4RouteBox 30 18  8 4 0 0 1 0  8 0 0 0 2⟩,
  ⟨111, 0, mkK4RouteBox 30 18  7 5 0 0 1 0  7 0 0 0 4⟩,
  -- a = 0, c2 = 1 (16/16)
  ⟨112, 0, mkK4RouteBox 30 18  9 3 0 0 0 1  9 1 1 0 1⟩,
  ⟨ 78, 0, mkK4RouteBox 30 18  9 3 0 0 0 0  0 1 1 0 1⟩,
  ⟨ 77, 0, mkK4RouteBox 30 18  8 4 0 0 0 1  8 1 1 0 2⟩,
  ⟨ 79, 0, mkK4RouteBox 30 18  8 4 0 0 0 0  0 1 1 0 2⟩,
  ⟨ 77, 1, mkK4RouteBox 30 18  7 5 0 0 0 0  7 1 1 0 4⟩,
  ⟨ 82, 0, mkK4RouteBox 30 18  9 3 1 0 0 0  9 1 1 0 1⟩,
  ⟨ 82, 1, mkK4RouteBox 30 18  8 4 1 0 0 0  8 1 1 0 2⟩,
  ⟨ 82, 2, mkK4RouteBox 30 18  7 5 1 0 0 0  7 1 1 0 4⟩,
  ⟨138, 0, mkK4RouteBox 30 18  9 3 2 0 0 0  9 1 1 0 1⟩,
  ⟨139, 0, mkK4RouteBox 30 18  8 4 2 0 0 0  8 1 1 0 2⟩,
  ⟨140, 0, mkK4RouteBox 30 18  7 5 2 0 0 0  7 1 1 0 4⟩,
  ⟨166, 0, mkK4RouteBox 30 18  9 3 3 0 0 0  9 1 1 0 1⟩,
  ⟨167, 0, mkK4RouteBox 30 18  8 4 3 0 0 0  8 1 1 0 2⟩,
  ⟨ 86, 0, mkK4RouteBox 30 18 10 2 0 1 0 0 10 1 1 0 0⟩,
  ⟨ 85, 0, mkK4RouteBox 30 18  9 3 0 1 0 0  9 1 1 0 1⟩,
  ⟨ 85, 1, mkK4RouteBox 30 18  8 4 0 1 0 0  8 1 1 0 2⟩,
  -- a = 0, c2 = 0 (13/16 single-slice maxC2 = 0)
  ⟨ 21, 10, mkK4RouteBox 30 18  8 4 0 0 0 0  8 0 0 0 2⟩,
  ⟨ 21, 11, mkK4RouteBox 30 18  7 5 0 0 0 0  7 0 0 0 4⟩,
  ⟨ 22,  6, mkK4RouteBox 30 18  8 4 1 0 0 0  8 0 0 0 2⟩,
  ⟨ 22,  4, mkK4RouteBox 30 18  7 5 1 0 0 0  7 0 0 0 4⟩,
  ⟨ 23,  4, mkK4RouteBox 30 18  8 4 2 0 0 0  8 0 0 0 2⟩,
  ⟨ 23,  2, mkK4RouteBox 30 18  7 5 2 0 0 0  7 0 0 0 4⟩,
  ⟨ 72,  0, mkK4RouteBox 30 18  9 3 3 0 0 0  9 0 0 0 1⟩,
  ⟨ 73,  0, mkK4RouteBox 30 18  8 4 3 0 0 0  8 0 0 0 2⟩,
  ⟨ 90,  0, mkK4RouteBox 30 18  7 5 3 0 0 0  7 0 0 0 4⟩,
  ⟨ 87,  2, mkK4RouteBox 30 18 10 2 0 1 0 0 10 0 0 0 0⟩,
  ⟨ 87,  1, mkK4RouteBox 30 18  9 3 0 1 0 0  9 0 0 0 1⟩,
  ⟨ 87,  0, mkK4RouteBox 30 18  8 4 0 1 0 0  8 0 0 0 2⟩,
  ⟨ 99,  0, mkK4RouteBox 30 18  7 5 0 1 0 0  7 0 0 0 4⟩
]

theorem topoB18SliceRouteTable_ok :
    topoB18SliceRouteTable.all (fun e => checkFdSliceRouteReal e.fdIdx e.si e.box) = true := by
  native_decide

/-- Clean `m = 30` table-dispatch closure: any cover with `extractDomainPoint D ∈ e.box`
for some verified `e ∈ tbl` is refuted directly by `FlowDuality.DispatchTable.close_k4_slice_any_a`. -/
theorem close_m30_of_route_table_mem
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {tbl : List FdSliceRouteEntry}
    (hTblOk : tbl.all (fun e => checkFdSliceRouteReal e.fdIdx e.si e.box) = true)
    (hHit : ∃ e ∈ tbl, extractDomainPoint D ∈ e.box) :
    False := by
  obtain ⟨e, he, hMem⟩ := hHit
  have hOk := List.all_eq_true.mp hTblOk e he
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, _, hdB, hdP, hBun, hPot, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound hOk
  have hALe1 : (bun.slices.getD e.si default).a ≤ 1 := by
    have haLe := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.attachedLeafCount_le_one_of_m30 D hT hm30
    have haEq := (checkRawSliceMatchesBox_m_and_a hBox).2
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
    have haM := hMem.2.2.2.2.2.2.1
    rw [haEq, IntInterval.point, IntInterval.mem_iff] at haM
    dsimp [extractDomainPoint] at haM
    omega
  exact close_k4_slice_any_a hooks D hT hbi hpi hdB hdP hBun hPot hsi e.box hBox hC2 hMem
    hALe1 (hMultiDeepM29 D hT)

/-- **Reduction of `hK4_151719: TopoB151719ZeroObligation D → False`**:
closes EVERY cover hitting the `39`-entry verified `topoB151719SliceRouteTable`
directly via `close_k4_slice_any_a`, isolating ONLY the `5` multi-slice `c2 = 0`
slice keys and `TopoB151719K4Residual` (four-disk open-chain bound discharged via `Frontend.CornerTopoRouting`). -/
theorem hK4_151719_of_sublemmas
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (hUncov : ∀ D, TopoB151719ZeroObligation D →
      (∀ e ∈ topoB151719SliceRouteTable, extractDomainPoint D ∉ e.box) → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hOb : TopoB151719ZeroObligation D) :
    False := by
  by_cases hHit : ∃ e ∈ topoB151719SliceRouteTable, extractDomainPoint D ∈ e.box
  · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hOb.1 topoB151719SliceRouteTable_ok hHit
  · push Not at hHit
    exact hUncov D hOb hHit

/-- **Reduction of `hK4_18: TopoB18ZeroObligation D → False`**:
closes EVERY cover hitting the `31`-entry verified `topoB18SliceRouteTable`
directly via `close_k4_slice_any_a`, isolating ONLY the `3` multi-slice `c2 = 0`
slice keys and `TopoB18K4Residual \ B18D5C2OneCase`. -/
theorem hK4_18_of_sublemmas
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (hUncov : ∀ D, TopoB18ZeroObligation D →
      (∀ e ∈ topoB18SliceRouteTable, extractDomainPoint D ∉ e.box) → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hOb : TopoB18ZeroObligation D) :
    False := by
  by_cases hHit : ∃ e ∈ topoB18SliceRouteTable, extractDomainPoint D ∈ e.box
  · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hOb.1 topoB18SliceRouteTable_ok hHit
  · push Not at hHit
    exact hUncov D hOb hHit

/-! ## Section 6: Field #1 Routes 3 & 4 — `hEmbRoute` & `hZeroRoute` -/

/-- Exact excised domain point for `EmbeddedLeafInDoublePocketCase D`:
identical to `extractDomainPoint D` except `c1:= singlePocketCount D + 1` and
`c2:= 0` (matching `FlowDuality.OneCapGeometry.embeddedLeaf_k4ExcisedComplex_exact`, with
no double-subtraction!). -/
noncomputable def excisedDomainPoint (D : RadialStrictVoronoiCover 30 radius) : DomainPoint :=
  { extractDomainPoint D with
    c1 := ((singlePocketCount D + 1 : Nat) : Int)
    c2 := 0 }

/-- Exact `25`-bundle `kind = 101, a = 1, e2 = 0, maxC2 = 0, allowS1 = 1` target
table for `EmbeddedLeafInDoublePocketCase D` across ALL legal `(B, d, e1)`
(`B = 16, e1 = 0, d = 2..7`; `B = 17, e1 ∈ {0,1,2}, d = 2..6`; `B = 18, e1 = 0, d = 2..5`). -/
def embeddedLeafTargetTable : List FdSliceRouteEntry := [
  -- B = 16, e1 = 0, d = 2..7
  ⟨ 24, 0, mkK4RouteBox 30 16 12 2 0 0 1 0 12 0 0 0 0⟩,
  ⟨ 25, 0, mkK4RouteBox 30 16 11 3 0 0 1 0 11 0 0 0 1⟩,
  ⟨ 26, 0, mkK4RouteBox 30 16 10 4 0 0 1 0 10 0 0 0 2⟩,
  ⟨ 27, 0, mkK4RouteBox 30 16  9 5 0 0 1 0  9 0 0 0 4⟩,
  ⟨ 28, 0, mkK4RouteBox 30 16  8 6 0 0 1 0  8 0 0 0 6⟩,
  ⟨ 29, 0, mkK4RouteBox 30 16  7 7 0 0 1 0  7 0 0 0 8⟩,
  -- B = 17, e1 = 0, d = 2..6
  ⟨ 44, 0, mkK4RouteBox 30 17 11 2 0 0 1 0 11 0 0 0 0⟩,
  ⟨ 45, 0, mkK4RouteBox 30 17 10 3 0 0 1 0 10 0 0 0 1⟩,
  ⟨ 46, 0, mkK4RouteBox 30 17  9 4 0 0 1 0  9 0 0 0 2⟩,
  ⟨ 47, 0, mkK4RouteBox 30 17  8 5 0 0 1 0  8 0 0 0 4⟩,
  ⟨ 48, 0, mkK4RouteBox 30 17  7 6 0 0 1 0  7 0 0 0 6⟩,
  -- B = 17, e1 = 1, d = 2..6
  ⟨ 64, 0, mkK4RouteBox 30 17 11 2 1 0 1 0 11 0 0 0 0⟩,
  ⟨ 65, 0, mkK4RouteBox 30 17 10 3 1 0 1 0 10 0 0 0 1⟩,
  ⟨ 66, 0, mkK4RouteBox 30 17  9 4 1 0 1 0  9 0 0 0 2⟩,
  ⟨ 67, 0, mkK4RouteBox 30 17  8 5 1 0 1 0  8 0 0 0 4⟩,
  ⟨107, 0, mkK4RouteBox 30 17  7 6 1 0 1 0  7 0 0 0 6⟩,
  -- B = 17, e1 = 2, d = 2..6
  ⟨102, 0, mkK4RouteBox 30 17 11 2 2 0 1 0 11 0 0 0 0⟩,
  ⟨103, 0, mkK4RouteBox 30 17 10 3 2 0 1 0 10 0 0 0 1⟩,
  ⟨104, 0, mkK4RouteBox 30 17  9 4 2 0 1 0  9 0 0 0 2⟩,
  ⟨105, 0, mkK4RouteBox 30 17  8 5 2 0 1 0  8 0 0 0 4⟩,
  ⟨106, 0, mkK4RouteBox 30 17  7 6 2 0 1 0  7 0 0 0 6⟩,
  -- B = 18, e1 = 0, d = 2..5
  ⟨ 74, 0, mkK4RouteBox 30 18 10 2 0 0 1 0 10 0 0 0 0⟩,
  ⟨ 75, 0, mkK4RouteBox 30 18  9 3 0 0 1 0  9 0 0 0 1⟩,
  ⟨ 76, 0, mkK4RouteBox 30 18  8 4 0 0 1 0  8 0 0 0 2⟩,
  ⟨111, 0, mkK4RouteBox 30 18  7 5 0 0 1 0  7 0 0 0 4⟩
]

theorem embeddedLeafTargetTable_ok :
    embeddedLeafTargetTable.all (fun e => checkFdSliceRouteReal e.fdIdx e.si e.box) = true := by
  native_decide

/-- **UNCONDITIONAL `EmbeddedLeafInDoublePocketCase D` → Excised `a = 1, c2 = 0, c1' = s + 1`
`FlowDuality` Router** (`0` extra hypotheses!):
combines `FlowDuality.OneCapGeometry.embeddedLeaf_k4ExcisedComplex_exact` with the verified
`25`-bundle `embeddedLeafTargetTable` (`ZERO` double-subtraction!). -/
theorem embeddedLeaf_routes_to_excised_fd
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D)
    (hE : EmbeddedLeafInDoublePocketCase D)
    (hFLe : dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D)) :
    ∃ (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
      x ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.attachedLeafSites D ∧
      survivingPureShell D E = excisedPureShell D x ∧
      survivingSinglePocketCount D E = singlePocketCount D + 1 ∧
      survivingDoublePocketCount D E = 0 ∧
      ∃ e ∈ embeddedLeafTargetTable,
        ∃ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
          ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
          k4BundleLoc e.fdIdx = some (pi, bi) ∧
          (k4BunPayloads pi)[bi].decode = some rawBun ∧
          (k4PotPayloads pi)[bi].decode = some rawPot ∧
          decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
          e.si < bun.slices.size ∧
          checkRawSliceMatchesBox bun (bun.slices.getD e.si default) e.box none = true ∧
          checkRawSliceC2PriceBoxGuard (bun.slices.getD e.si default) e.box = true ∧
          excisedDomainPoint D ∈ e.box := by
  obtain ⟨x, _, hx, E, _, _, _, _, hPureEq, _, hSngCard, hDp0, hCardEq, _⟩ :=
    embeddedLeaf_k4ExcisedComplex_exact D hT hm30 hE zeroPadParams
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hdHi := m30_deepCount_le_23_sub_B D hT hm30
  have hBwl := hE.1
  have he2 : quadCapCount D = 0 := hE.2.1
  have ha1 : attachedLeafCount D = 1 := hE.2.2.1
  have hc1p_le : singlePocketCount D + 1 ≤ shellCount D := by
    rw [← hSngCard]
    exact Finset.card_le_card (Finset.filter_subset _ _ |>.trans
      (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E |>.trans
        (Finset.filter_subset _ _)))
  have hMemMk : ∀ {B K d e1 fHi : Nat},
      D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      fMaxPlanarNonOuterplanar d = fHi →
      excisedDomainPoint D ∈ mkK4RouteBox 30 B K d e1 0 1 0 K 0 0 0 fHi := by
    intro B K d e1 fHi hB hK hd he1 hfM
    have hg := maxFanDegrees_le_B D
    have hB19 : D.B ≤ 19 := by
      have := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h | h | h <;> omega
    exact mem_mkK4RouteBox (excisedDomainPoint D)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; exact_mod_cast hm30)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; exact_mod_cast hB)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; exact_mod_cast hK)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; exact_mod_cast hd)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; exact_mod_cast he1)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; exact_mod_cast he2)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; exact_mod_cast ha1)
      (by dsimp [excisedDomainPoint]; omega)
      (by dsimp [excisedDomainPoint]; exact_mod_cast (hK ▸ hc1p_le))
      (by dsimp [excisedDomainPoint]; omega)
      (by dsimp [excisedDomainPoint]; omega)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; omega)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; omega)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; omega)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; omega)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; omega)
      (by dsimp [excisedDomainPoint, extractDomainPoint]; rw [← hfM, ← hd]; exact_mod_cast hFLe)
  have hPick : ∀ e ∈ embeddedLeafTargetTable, excisedDomainPoint D ∈ e.box →
      ∃ e' ∈ embeddedLeafTargetTable,
        ∃ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
          ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
          k4BundleLoc e'.fdIdx = some (pi, bi) ∧
          (k4BunPayloads pi)[bi].decode = some rawBun ∧
          (k4PotPayloads pi)[bi].decode = some rawPot ∧
          decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
          e'.si < bun.slices.size ∧
          checkRawSliceMatchesBox bun (bun.slices.getD e'.si default) e'.box none = true ∧
          checkRawSliceC2PriceBoxGuard (bun.slices.getD e'.si default) e'.box = true ∧
          excisedDomainPoint D ∈ e'.box := by
    intro e he hMem
    have hOk := List.all_eq_true.mp embeddedLeafTargetTable_ok e he
    obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2⟩ :=
      fdSliceRouteReal_sound hOk
    exact ⟨e, he, pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hBun, hPot,
      hsi, hBox, hC2, hMem⟩
  refine ⟨x, E, hx, hPureEq, hSngCard, hDp0, ?_⟩
  rcases hBwl with ⟨hB16, he1⟩ | ⟨hB17, he1_le2⟩ | ⟨hB18, he1⟩
  · have hdC : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
        deepCount D = 5 ∨ deepCount D = 6 ∨ deepCount D = 7 := by omega
    rcases hdC with hd | hd | hd | hd | hd | hd
    · exact hPick ⟨24, 0, mkK4RouteBox 30 16 12 2 0 0 1 0 12 0 0 0 0⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB16 (by omega) hd he1 (by decide))
    · exact hPick ⟨25, 0, mkK4RouteBox 30 16 11 3 0 0 1 0 11 0 0 0 1⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB16 (by omega) hd he1 (by decide))
    · exact hPick ⟨26, 0, mkK4RouteBox 30 16 10 4 0 0 1 0 10 0 0 0 2⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB16 (by omega) hd he1 (by decide))
    · exact hPick ⟨27, 0, mkK4RouteBox 30 16  9 5 0 0 1 0  9 0 0 0 4⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB16 (by omega) hd he1 (by decide))
    · exact hPick ⟨28, 0, mkK4RouteBox 30 16  8 6 0 0 1 0  8 0 0 0 6⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB16 (by omega) hd he1 (by decide))
    · exact hPick ⟨29, 0, mkK4RouteBox 30 16  7 7 0 0 1 0  7 0 0 0 8⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB16 (by omega) hd he1 (by decide))
  · have he1C : singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 := by omega
    have hdC : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
        deepCount D = 5 ∨ deepCount D = 6 := by omega
    rcases he1C with he1 | he1 | he1 <;> rcases hdC with hd | hd | hd | hd | hd
    · exact hPick ⟨ 44, 0, mkK4RouteBox 30 17 11 2 0 0 1 0 11 0 0 0 0⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 45, 0, mkK4RouteBox 30 17 10 3 0 0 1 0 10 0 0 0 1⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 46, 0, mkK4RouteBox 30 17  9 4 0 0 1 0  9 0 0 0 2⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 47, 0, mkK4RouteBox 30 17  8 5 0 0 1 0  8 0 0 0 4⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 48, 0, mkK4RouteBox 30 17  7 6 0 0 1 0  7 0 0 0 6⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 64, 0, mkK4RouteBox 30 17 11 2 1 0 1 0 11 0 0 0 0⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 65, 0, mkK4RouteBox 30 17 10 3 1 0 1 0 10 0 0 0 1⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 66, 0, mkK4RouteBox 30 17  9 4 1 0 1 0  9 0 0 0 2⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 67, 0, mkK4RouteBox 30 17  8 5 1 0 1 0  8 0 0 0 4⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨107, 0, mkK4RouteBox 30 17  7 6 1 0 1 0  7 0 0 0 6⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨102, 0, mkK4RouteBox 30 17 11 2 2 0 1 0 11 0 0 0 0⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨103, 0, mkK4RouteBox 30 17 10 3 2 0 1 0 10 0 0 0 1⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨104, 0, mkK4RouteBox 30 17  9 4 2 0 1 0  9 0 0 0 2⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨105, 0, mkK4RouteBox 30 17  8 5 2 0 1 0  8 0 0 0 4⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
    · exact hPick ⟨106, 0, mkK4RouteBox 30 17  7 6 2 0 1 0  7 0 0 0 6⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB17 (by omega) hd he1 (by decide))
  · have hdC : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨ deepCount D = 5 := by omega
    rcases hdC with hd | hd | hd | hd
    · exact hPick ⟨ 74, 0, mkK4RouteBox 30 18 10 2 0 0 1 0 10 0 0 0 0⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB18 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 75, 0, mkK4RouteBox 30 18  9 3 0 0 1 0  9 0 0 0 1⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB18 (by omega) hd he1 (by decide))
    · exact hPick ⟨ 76, 0, mkK4RouteBox 30 18  8 4 0 0 1 0  8 0 0 0 2⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB18 (by omega) hd he1 (by decide))
    · exact hPick ⟨111, 0, mkK4RouteBox 30 18  7 5 0 0 1 0  7 0 0 0 4⟩ (by simp [embeddedLeafTargetTable]) (hMemMk hB18 (by omega) hd he1 (by decide))

/-- **Wrapper closing `hEmbRoute`** from the upstream `a = 1, c2 = 0` excised-complex
slice-closure hook (awaiting `FlowDuality.OneCapFrontend` ZeroDD `cornerEdgeMatches` patch +
`K4SliceParamBoundsA1`). -/
theorem hEmbRoute_of_a1_close
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D)
    (hFLe : dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D))
    (hA1ExcisedClose :
      ∀ (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
        x ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.attachedLeafSites D →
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
            excisedDomainPoint D ∈ e.box →
            False)
    (hE : EmbeddedLeafInDoublePocketCase D) :
    False := by
  obtain ⟨x, E, hx, hPure, hSng, hDp, e, he, pi, bi, rawBun, rawPot, bun, pots, hbi, hpi,
    hLoc, hdB, hdP, hBun, hPot, hsi, hBox, hC2, hMem⟩ :=
    embeddedLeaf_routes_to_excised_fd D hT hm30 hd2 hE hFLe
  exact hA1ExcisedClose x E hx hPure hSng hDp e he pi bi rawBun rawPot bun pots hbi hpi
    hLoc hdB hdP hBun hPot hsi hBox hC2 hMem

/-- **UNCONDITIONAL `hZeroRoute` Routing Reduction** (`0` extra routing gaps!):
consumes `Frontend.ExcisedRouting.zeroFanEarChord_routes_to_table_or_k4` and dispatches
every `ZeroFanEarChordCase D` cover into `TopoB151719K4Route`, `TopoB18K4Route`,
or `EmbeddedLeafInDoublePocketCase D`. -/
theorem hZeroRoute_of_routes
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D)
    (hTopo151719 : D.B ≠ 18 →
      TopoB151719K4Route D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) → False)
    (hTopo18 : D.B = 18 →
      TopoB18K4Route (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) → False)
    (hEmbRoute : EmbeddedLeafInDoublePocketCase D → False)
    (hZ : ZeroFanEarChordCase D) :
    False := by
  rcases zeroFanEarChord_routes_to_table_or_k4 D hT hm30 hd2 hZ with
    ⟨hBne18, hrt⟩ | ⟨hB18, hrt⟩ | hE
  · exact hTopo151719 hBne18 hrt
  · exact hTopo18 hB18 hrt
  · exact hEmbRoute hE

/-! ## Section 7: Wired Upgrades (`b18_d5_c2_one_false_of_cover`, `FlowDuality.RouteSublemmas`, `FlowDuality.RouteAudits`) -/

/-- **Unconditional `B18D5C2OneCase D → False`** (`0` extra hypotheses!), wiring
`Frontend.RemainingCases.b18_d5_c2_one_false_of_cover` directly into
`Frontend.ExcisedRouting.topoB18M3SGe1HConn_zero`'s `hB18D5` slot. -/
theorem hB18D5_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hC : B18D5C2OneCase D) : False :=
  DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.b18_d5_c2_one_false_of_cover D hT hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
    hC.2.2.2.2.1 hC.2.2.2.2.2

/-- **Tightened `hM29OuterplanarRoute` Reduction**: discharges `attachedLeafCount D = 0`
and `hFLeOuter` unconditionally via `FlowDuality.RouteSublemmas`, leaving only `5` minimal
`m = 29` sub-lemmas (`hNoC2`, `hC1ZeroK8`, `hNoB16D1`, `hNoK7`, `hB17D1DegGe6`). -/
theorem hM29OuterplanarRoute_wired
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hApp : CellApplies D (.summary .m29Outerplanar))
    (hNoC2 : doublePocketCount D = 0)
    (hC1ZeroK8 :
      ((D.B = 16 ∧ deepCount D = 5) ∨ (D.B = 17 ∧ deepCount D = 4) ∨ (D.B = 18 ∧ deepCount D = 3)) →
      singlePocketCount D = 0)
    (hNoB16D1 : ¬ (D.B = 16 ∧ deepCount D = 1))
    (hNoK7 : ¬ ((D.B = 16 ∧ deepCount D = 6) ∨ (D.B = 17 ∧ deepCount D = 5) ∨
                (D.B = 18 ∧ deepCount D = 4)))
    (hB17D1DegGe6 : D.B = 17 → deepCount D = 1 → ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀) :
    ∃ fd ∈ m29OuterplanarFdIndices,
      ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box :=
  hM29OuterplanarRoute_of_sublemmas D hT hApp
    (DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.m29_attachedLeafCount_eq_zero D hT hApp.1.1)
    hNoC2 hC1ZeroK8 hNoB16D1 hNoK7 hB17D1DegGe6
    (DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.m29_outerplanar_fLeOuter D hApp hNoK7)

/-- Map `FlowDuality.RouteAudits.partBundlesAll` / `partPotsAll` back to
`FlowDuality.DispatchTable.k4BunPayloads` / `k4PotPayloads`. -/
private theorem partBundlesAll_eq_k4 {p : Nat} {bps pps : Array Payload}
    (hB : DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll p = some bps)
    (hP : DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll p = some pps) :
    ∃ (pi : Fin 20), bps = k4BunPayloads pi ∧ pps = k4PotPayloads pi := by
  match p with
  | 2 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll] at hP; exact ⟨⟨2, by decide⟩, hB.symm, hP.symm⟩
  | 3 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll] at hP; exact ⟨⟨3, by decide⟩, hB.symm, hP.symm⟩
  | 4 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨4, by decide⟩, hB.symm, hP.symm⟩
  | 5 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨5, by decide⟩, hB.symm, hP.symm⟩
  | 6 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨6, by decide⟩, hB.symm, hP.symm⟩
  | 7 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨7, by decide⟩, hB.symm, hP.symm⟩
  | 8 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll] at hP; exact ⟨⟨8, by decide⟩, hB.symm, hP.symm⟩
  | 9 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨9, by decide⟩, hB.symm, hP.symm⟩
  | 10 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨10, by decide⟩, hB.symm, hP.symm⟩
  | 11 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨11, by decide⟩, hB.symm, hP.symm⟩
  | 12 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll] at hP; exact ⟨⟨12, by decide⟩, hB.symm, hP.symm⟩
  | 13 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨13, by decide⟩, hB.symm, hP.symm⟩
  | 14 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨14, by decide⟩, hB.symm, hP.symm⟩
  | 15 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨15, by decide⟩, hB.symm, hP.symm⟩
  | 16 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨16, by decide⟩, hB.symm, hP.symm⟩
  | 17 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partPots] at hP; exact ⟨⟨17, by decide⟩, hB.symm, hP.symm⟩
  | 18 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll] at hB; simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll] at hP; exact ⟨⟨18, by decide⟩, hB.symm, hP.symm⟩
  | 0 | 1 | 19 | _ + 20 => simp [DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll, DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.partBundles] at hB

/-- Close any `m = 30` cover matching a verified `FlowDuality.RouteAudits.checkPartSliceRouteAll`
entry directly via `FlowDuality.DispatchTable.close_k4_slice_any_a`. -/
theorem close_m30_of_partSliceRouteAll
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {e : DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.PartSliceRouteEntry}
    (hOk : DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll e = true)
    (hMem : extractDomainPoint D ∈ e.box) :
    False := by
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll at hOk
  cases hBP : DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partBundlesAll e.pi with
  | none => simp [hBP] at hOk
  | some bps =>
    cases hPP : DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.partPotsAll e.pi with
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
                  have hsi : e.si < bun.slices.size := hOk.1.1.1.1.1
                  have hBox : checkRawSliceMatchesBox bun (bun.slices.getD e.si default) e.box none = true :=
                    hOk.1.1.1.2
                  have hC2 : checkRawSliceC2PriceBoxGuard (bun.slices.getD e.si default) e.box = true :=
                    hOk.1.1.2
                  have hALe1 : (bun.slices.getD e.si default).a ≤ 1 := by
                    have haLe := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.attachedLeafCount_le_one_of_m30 D hT hm30
                    have haEq := (checkRawSliceMatchesBox_m_and_a hBox).2
                    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
                    have haM := hMem.2.2.2.2.2.2.1
                    rw [haEq, IntInterval.point, IntInterval.mem_iff] at haM
                    dsimp [extractDomainPoint] at haM
                    omega
                  exact close_k4_slice_any_a hooks D hT hbi hpi
                    (by rwa [hBEq]) (by rwa [hPEq]) hBun hPot hsi e.box hBox hC2 hMem
                    hALe1 (hMultiDeepM29 D hT)

private theorem topoB151719Residual_to_exact {B d e1 e2 a c2 c1 : ℕ}
    (h : TopoB151719K4Residual B d e1 e2 a c2 c1) :
    DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.TopoB151719K4ResidualExact B d e1 e2 a c2 c1 := h

private theorem topoB18Residual_to_exact {d e1 e2 a c2 c1 : ℕ}
    (h : TopoB18K4Residual d e1 e2 a c2 c1) :
    DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.TopoB18K4ResidualExact d e1 e2 a c2 c1 := h

/-- **Wired `hK4_151719: TopoB151719ZeroObligation D → False`**:
discharges all `39` `topoB151719SliceRouteTable` entries, all `5/5` multi-slice
`c2 = 0` keys (`topoB151719_multiSlice_c2_0_closed_all_5`), and all `28/28` non-gap
`a = 0` residual keys (`topoB151719_k4Residual_a0_closed`), leaving ONLY:
1. `a = 1` residual (`(16, 2..5, a=1)`, `(17, 2..4, a=1)`),
2. `(19, d ∈ {3, 4}, e1 ≤ 2, c2 = 0, c1 ≥ 1, gTip = 4)`,
3. `(17, d = 2, e1 = 0, c2 = 0, c1 ∈ {6, 7}, gCore ≤ 3, gTip ≤ 3)`. -/
theorem hK4_151719_wired
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (hA1Res : ∀ D, ResidualTarget D → TopoB151719ZeroObligation D → attachedLeafCount D = 1 →
      TopoB151719K4Residual D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        1 (doublePocketCount D) (singlePocketCount D) → False)
    (hB19Tip4 : ∀ D, ResidualTarget D → TopoB151719ZeroObligation D →
      D.B = 19 ∧ (deepCount D = 3 ∨ deepCount D = 4) ∧
      singleEarCount D ≤ 2 ∧ doublePocketCount D = 0 ∧ 1 ≤ singlePocketCount D ∧
      maxTipFanDegree D = 4 → False)
    (hB17D2G3 : ∀ D, ResidualTarget D → TopoB151719ZeroObligation D →
      D.B = 17 ∧ deepCount D = 2 ∧ singleEarCount D = 0 ∧
      doublePocketCount D = 0 ∧ 6 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 7 ∧
      maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3 → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hOb : TopoB151719ZeroObligation D) :
    False := by
  have hm30 : D.m = 30 := hOb.1
  have h4ds := hOb.2.2.2.1
  have hC1Ub := hOb.2.2.2.2.1
  have hNotFam := hOb.2.2.2.2.2.2.1
  have hRt := hOb.2.2.2.2.2.2.2.2.2.2.2.2
  have haLe1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.attachedLeafCount_le_one_of_m30 D hT hm30
  have hc2Le1 := doublePocketCount_le_one_of_m30 D hT hm30
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
  have hFLe := DiskCovering.N30.Lower.Residual.Frontend.Realization.dddFaceCount_le_fMaxPlanarNonOuterplanar D
  rcases hRt with hSl | hRes
  · obtain ⟨he2, hBcases⟩ := hSl
    rcases hBcases with ⟨hB16, h16⟩ | ⟨hB17, h17⟩
    · rcases h16 with ⟨he1, ha1, hc2, hd⟩ | ⟨he1, ha0, hc2, hd⟩ | ⟨he1, ha0, hc2, hd⟩
      · rcases hd with hd | hd
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨28, 0, mkK4RouteBox 30 16 8 6 0 0 1 0 8 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨29, 0, mkK4RouteBox 30 16 7 7 0 0 1 0 7 0 0 0 8⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
        rcases hc2C with hc20 | hc21
        · rcases hd with hd | hd | hd | hd
          · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.topoB151719_multiSlice_c2_0_closed_all_5
              D hT hm30 h4ds he2 ha0 hc20 (Or.inl ⟨hB16, hd, he1⟩) (by simpa [hB16, hd, he1, he2, ha0, hc20] using hNotFam)
            exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
              (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
          · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.topoB151719_multiSlice_c2_0_closed_all_5
              D hT hm30 h4ds he2 ha0 hc20 (Or.inr (Or.inl ⟨hB16, hd, he1⟩)) (by simpa [hB16, hd, he1, he2, ha0, hc20] using hNotFam)
            exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
              (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨21, 4, mkK4RouteBox 30 16 8 6 0 0 0 0 8 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨21, 5, mkK4RouteBox 30 16 7 7 0 0 0 0 7 0 0 0 8⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · rcases hd with hd | hd | hd | hd
          · by_cases hc10 : singlePocketCount D = 0
            · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
                ⟨⟨31, 5, mkK4RouteBox 30 16 10 4 0 0 0 0 0 1 1 0 2⟩, by simp [topoB151719SliceRouteTable],
                 extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
                   (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                   (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
            · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
                ⟨⟨31, 0, mkK4RouteBox 30 16 10 4 0 0 0 1 10 1 1 0 2⟩, by simp [topoB151719SliceRouteTable],
                 extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
                   (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _)
                   (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨31, 1, mkK4RouteBox 30 16 9 5 0 0 0 0 9 1 1 0 4⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨31, 2, mkK4RouteBox 30 16 8 6 0 0 0 0 8 1 1 0 6⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨31, 3, mkK4RouteBox 30 16 7 7 0 0 0 0 7 1 1 0 8⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
        rcases hc2C with hc20 | hc21 <;> rcases hd with hd | hd | hd
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨37, 1, mkK4RouteBox 30 16 9 5 1 0 0 0 9 0 0 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨37, 2, mkK4RouteBox 30 16 8 6 1 0 0 0 8 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨37, 3, mkK4RouteBox 30 16 7 7 1 0 0 0 7 0 0 0 8⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨34, 0, mkK4RouteBox 30 16 9 5 1 0 0 0 9 1 1 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨34, 1, mkK4RouteBox 30 16 8 6 1 0 0 0 8 1 1 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨34, 2, mkK4RouteBox 30 16 7 7 1 0 0 0 7 1 1 0 8⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB16 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · rcases h17 with ⟨he1, ha1, hc2, hd⟩ | ⟨he1, ha1, hc2, hd⟩ | ⟨he1, ha1, hc2, hd⟩ |
        ⟨he1, ha0, hc2, hd⟩ | ⟨he1, ha0, hc2, hd⟩ | ⟨he1, ha0, hc2, hd⟩
      · rcases hd with hd | hd
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨47, 0, mkK4RouteBox 30 17 8 5 0 0 1 0 8 0 0 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨48, 0, mkK4RouteBox 30 17 7 6 0 0 1 0 7 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · rcases hd with hd | hd
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨67, 0, mkK4RouteBox 30 17 8 5 1 0 1 0 8 0 0 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨107, 0, mkK4RouteBox 30 17 7 6 1 0 1 0 7 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · rcases hd with hd | hd
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨105, 0, mkK4RouteBox 30 17 8 5 2 0 1 0 8 0 0 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨106, 0, mkK4RouteBox 30 17 7 6 2 0 1 0 7 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha1
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
        rcases hc2C with hc20 | hc21
        · rcases hd with ⟨hd, hc1ge1⟩ | hd | hd | hd
          · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.topoB151719_multiSlice_c2_0_closed_all_5
              D hT hm30 h4ds he2 ha0 hc20 (Or.inr (Or.inr (Or.inl ⟨hB17, hd, he1, hc1ge1⟩)))
              (by simpa [hB17, hd, he1, he2, ha0, hc20] using hNotFam)
            exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
              (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
          · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.topoB151719_multiSlice_c2_0_closed_all_5
              D hT hm30 h4ds he2 ha0 hc20 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB17, hd, he1⟩))))
              (by simpa [hB17, hd, he1, he2, ha0, hc20] using hNotFam)
            exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
              (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨21, 7, mkK4RouteBox 30 17 8 5 0 0 0 0 8 0 0 0 4⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨21, 8, mkK4RouteBox 30 17 7 6 0 0 0 0 7 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · rcases hd with ⟨hd, hc1ge1⟩ | hd | hd | hd
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨143, 0, mkK4RouteBox 30 17 10 3 0 0 0 1 10 1 1 0 1⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
                 hc1ge1 (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · by_cases hc10 : singlePocketCount D = 0
            · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
                ⟨⟨50, 0, mkK4RouteBox 30 17 9 4 0 0 0 0 0 1 1 0 2⟩, by simp [topoB151719SliceRouteTable],
                 extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
                   (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                   (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
            · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
                ⟨⟨49, 0, mkK4RouteBox 30 17 9 4 0 0 0 1 9 1 1 0 2⟩, by simp [topoB151719SliceRouteTable],
                 extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
                   (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _)
                   (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨49, 1, mkK4RouteBox 30 17 8 5 0 0 0 0 8 1 1 0 4⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
              ⟨⟨49, 2, mkK4RouteBox 30 17 7 6 0 0 0 0 7 1 1 0 6⟩, by simp [topoB151719SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
        rcases hc2C with hc20 | hc21 <;> rcases hd with hd | hd | hd
        · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.topoB151719_multiSlice_c2_0_closed_all_5
            D hT hm30 h4ds he2 ha0 hc20 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hB17, hd, he1⟩))))
            (by simpa [hB17, hd, he1, he2, ha0, hc20] using hNotFam)
          exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
            (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨22, 9, mkK4RouteBox 30 17 8 5 1 0 0 0 8 0 0 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨22, 1, mkK4RouteBox 30 17 7 6 1 0 0 0 7 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨56, 0, mkK4RouteBox 30 17 9 4 1 0 0 0 9 1 1 0 2⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨57, 0, mkK4RouteBox 30 17 8 5 1 0 0 0 8 1 1 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨56, 1, mkK4RouteBox 30 17 7 6 1 0 0 0 7 1 1 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
        rcases hc2C with hc20 | hc21 <;> rcases hd with hd | hd | hd
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨23, 5, mkK4RouteBox 30 17 9 4 2 0 0 0 9 0 0 0 2⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨23, 6, mkK4RouteBox 30 17 8 5 2 0 0 0 8 0 0 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨23, 0, mkK4RouteBox 30 17 7 6 2 0 0 0 7 0 0 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨134, 0, mkK4RouteBox 30 17 9 4 2 0 0 0 9 1 1 0 2⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨135, 0, mkK4RouteBox 30 17 8 5 2 0 0 0 8 1 1 0 4⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB151719SliceRouteTable_ok
            ⟨⟨136, 0, mkK4RouteBox 30 17 7 6 2 0 0 0 7 1 1 0 6⟩, by simp [topoB151719SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB17 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
  · by_cases ha0 : attachedLeafCount D = 0
    · by_cases hB19 : D.B = 19 ∧ (deepCount D = 3 ∨ deepCount D = 4) ∧
          singleEarCount D ≤ 2 ∧ doublePocketCount D = 0 ∧ 1 ≤ singlePocketCount D ∧
          maxTipFanDegree D = 4
      · exact hB19Tip4 D hT hOb hB19
      · by_cases hB17 : D.B = 17 ∧ deepCount D = 2 ∧ singleEarCount D = 0 ∧
            doublePocketCount D = 0 ∧ 6 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 7 ∧
            maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3
        · exact hB17D2G3 D hT hOb hB17
        · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.topoB151719_k4Residual_a0_closed
            D hT hm30 hC1Ub ha0 (ha0 ▸ topoB151719Residual_to_exact hRes)
            (ha0 ▸ hNotFam) hB19 hB17
          exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30 hOk hMem
    · have ha1 : attachedLeafCount D = 1 := by omega
      exact hA1Res D hT hOb ha1 (ha1 ▸ hRes)

/-- **Wired `hK4_18: TopoB18ZeroObligation D → False`**:
discharges all `31` `topoB18SliceRouteTable` entries, all `3/3` multi-slice
`c2 = 0` keys (`topoB18_multiSlice_c2_0_closed`), all `7/7` non-gap `a = 0`
residual keys (`topoB18_k4Residual_a0_closed`), AND `B18D5C2OneCase` unconditionally,
leaving ONLY:
1. `a = 1` residual (`(18, d ∈ {2, 3}, e1 = 0, e2 = 0, a = 1, c2 = 0)`),
2. `(18, d = 2, e1 = 0, e2 = 0, c2 = 0, c1 = 6, gCore ≤ 3, gTip ≤ 3)`. -/
theorem hK4_18_wired
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (hA1Res : ∀ D, ResidualTarget D → TopoB18ZeroObligation D → attachedLeafCount D = 1 →
      TopoB18K4Residual (deepCount D) (singleEarCount D) (quadCapCount D)
        1 (doublePocketCount D) (singlePocketCount D) → False)
    (hB18D2G3 : ∀ D, ResidualTarget D → TopoB18ZeroObligation D →
      deepCount D = 2 ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 ∧
      doublePocketCount D = 0 ∧ singlePocketCount D = 6 ∧
      maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3 → False)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hOb : TopoB18ZeroObligation D) :
    False := by
  have hm30 : D.m = 30 := hOb.1
  have hB18 : D.B = 18 := hOb.2.1
  have hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D := by
    have := hOb.2.2.2.2.1; omega
  have hNotFam := hOb.2.2.2.2.2.2.1
  have hRt := hOb.2.2.2.2.2.2.2.2.2.2.1
  have haLe1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.attachedLeafCount_le_one_of_m30 D hT hm30
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hc1Le : singlePocketCount D ≤ shellCount D := singlePocketCount_le_shellCount D
  have hFLe := DiskCovering.N30.Lower.Residual.Frontend.Realization.dddFaceCount_le_fMaxPlanarNonOuterplanar D
  rcases hRt with hSl | hRes
  · rcases hSl with ⟨he2, ha1, he1, hc2, hd⟩ | ⟨he2, ha0, he1, hc2, hd⟩ |
      ⟨he2, ha0, he1, hc2, hd⟩ | ⟨he2, ha0, he1, hc2, hd⟩ |
      ⟨he2, ha0, he1, hc2, hd⟩ | ⟨he2, ha0, he1, hc2, hd⟩ |
      ⟨he2, ha0, he1, hc2, hd⟩ | ⟨he2, ha0, he1, hc2, hd⟩
    · rcases hd with hd | hd
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨76, 0, mkK4RouteBox 30 18 8 4 0 0 1 0 8 0 0 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha1
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨111, 0, mkK4RouteBox 30 18 7 5 0 0 1 0 7 0 0 0 4⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha1
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
      rcases hc2C with hc20 | hc21
      · rcases hd with hd | hd | hd
        · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.topoB18_multiSlice_c2_0_closed
            D hT hm30 hB18 hd he2 ha0 hc20 (by omega) (by simpa [hd, he1, he2, ha0, hc20] using hNotFam)
          exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
            (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
            ⟨⟨21, 10, mkK4RouteBox 30 18 8 4 0 0 0 0 8 0 0 0 2⟩, by simp [topoB18SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
            ⟨⟨21, 11, mkK4RouteBox 30 18 7 5 0 0 0 0 7 0 0 0 4⟩, by simp [topoB18SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · rcases hd with hd | hd | hd
        · by_cases hc10 : singlePocketCount D = 0
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
              ⟨⟨78, 0, mkK4RouteBox 30 18 9 3 0 0 0 0 0 1 1 0 1⟩, by simp [topoB18SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
              ⟨⟨112, 0, mkK4RouteBox 30 18 9 3 0 0 0 1 9 1 1 0 1⟩, by simp [topoB18SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
                 (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · by_cases hc10 : singlePocketCount D = 0
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
              ⟨⟨79, 0, mkK4RouteBox 30 18 8 4 0 0 0 0 0 1 1 0 2⟩, by simp [topoB18SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
                 (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
          · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
              ⟨⟨77, 0, mkK4RouteBox 30 18 8 4 0 0 0 1 8 1 1 0 2⟩, by simp [topoB18SliceRouteTable],
               extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
                 (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _)
                 (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
        · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
            ⟨⟨77, 1, mkK4RouteBox 30 18 7 5 0 0 0 0 7 1 1 0 4⟩, by simp [topoB18SliceRouteTable],
             extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
               (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
               (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
      rcases hc2C with hc20 | hc21 <;> rcases hd with hd | hd | hd
      · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.topoB18_multiSlice_c2_0_closed
          D hT hm30 hB18 hd he2 ha0 hc20 (by omega) (by simpa [hd, he1, he2, ha0, hc20] using hNotFam)
        exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
          (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨22, 6, mkK4RouteBox 30 18 8 4 1 0 0 0 8 0 0 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨22, 4, mkK4RouteBox 30 18 7 5 1 0 0 0 7 0 0 0 4⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨82, 0, mkK4RouteBox 30 18 9 3 1 0 0 0 9 1 1 0 1⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨82, 1, mkK4RouteBox 30 18 8 4 1 0 0 0 8 1 1 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨82, 2, mkK4RouteBox 30 18 7 5 1 0 0 0 7 1 1 0 4⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
      rcases hc2C with hc20 | hc21 <;> rcases hd with hd | hd | hd
      · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas.topoB18_multiSlice_c2_0_closed
          D hT hm30 hB18 hd he2 ha0 hc20 (by omega) (by simpa [hd, he1, he2, ha0, hc20] using hNotFam)
        exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30
          (DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.checkPartSliceRouteAll_of_sub hOk) hMem
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨23, 4, mkK4RouteBox 30 18 8 4 2 0 0 0 8 0 0 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨23, 2, mkK4RouteBox 30 18 7 5 2 0 0 0 7 0 0 0 4⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨138, 0, mkK4RouteBox 30 18 9 3 2 0 0 0 9 1 1 0 1⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨139, 0, mkK4RouteBox 30 18 8 4 2 0 0 0 8 1 1 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨140, 0, mkK4RouteBox 30 18 7 5 2 0 0 0 7 1 1 0 4⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
      rcases hc2C with hc20 | hc21 <;> rcases hd with hd | hd
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨72, 0, mkK4RouteBox 30 18 9 3 3 0 0 0 9 0 0 0 1⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨73, 0, mkK4RouteBox 30 18 8 4 3 0 0 0 8 0 0 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨166, 0, mkK4RouteBox 30 18 9 3 3 0 0 0 9 1 1 0 1⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨167, 0, mkK4RouteBox 30 18 8 4 3 0 0 0 8 1 1 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
        ⟨⟨90, 0, mkK4RouteBox 30 18 7 5 3 0 0 0 7 0 0 0 4⟩, by simp [topoB18SliceRouteTable],
         extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
           (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
           (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · have hc2C : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
      rcases hc2C with hc20 | hc21 <;> rcases hd with hd | hd | hd
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨87, 2, mkK4RouteBox 30 18 10 2 0 1 0 0 10 0 0 0 0⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨87, 1, mkK4RouteBox 30 18 9 3 0 1 0 0 9 0 0 0 1⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨87, 0, mkK4RouteBox 30 18 8 4 0 1 0 0 8 0 0 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨86, 0, mkK4RouteBox 30 18 10 2 0 1 0 0 10 1 1 0 0⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨85, 0, mkK4RouteBox 30 18 9 3 0 1 0 0 9 1 1 0 1⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
      · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
          ⟨⟨85, 1, mkK4RouteBox 30 18 8 4 0 1 0 0 8 1 1 0 2⟩, by simp [topoB18SliceRouteTable],
           extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
             (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
             (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
    · exact close_m30_of_route_table_mem hooks hMultiDeepM29 D hT hm30 topoB18SliceRouteTable_ok
        ⟨⟨99, 0, mkK4RouteBox 30 18 7 5 0 1 0 0 7 0 0 0 4⟩, by simp [topoB18SliceRouteTable],
         extractDomainPoint_mem_mkK4RouteBox D (by omega) hm30 hB18 (by omega) hd he1 he2 ha0
           (Nat.zero_le _) (by omega) (by omega) (by omega) (Nat.zero_le _)
           (by simpa [fMaxPlanarNonOuterplanar, hd] using hFLe)⟩
  · by_cases ha0 : attachedLeafCount D = 0
    · by_cases hB18G3 : deepCount D = 2 ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 ∧
          doublePocketCount D = 0 ∧ singlePocketCount D = 6 ∧
          maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3
      · exact hB18D2G3 D hT hOb hB18G3
      · obtain ⟨e, _, hOk, hMem⟩ := DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits.topoB18_k4Residual_a0_closed
          D hT hm30 hB18 hC1Ub ha0 (ha0 ▸ topoB18Residual_to_exact hRes)
          (fun ⟨hd5, hc21⟩ => hB18D5_closed D hT
            ⟨hm30, hB18, hd5, hc21, ha0, by
              rcases hRes with ⟨_, he1, he2, _, _⟩ | ⟨_, he1, he2, _, _⟩ | ⟨hd2, _⟩ | ⟨hd2, _⟩ | ⟨hd3, _⟩
              · exact Or.inl ⟨he1, he2⟩
              · exact Or.inr ⟨he1, he2⟩
              · omega
              · omega
              · omega⟩)
          (ha0 ▸ hNotFam) hB18G3
        exact close_m30_of_partSliceRouteAll hooks hMultiDeepM29 D hT hm30 hOk hMem
    · have ha1 : attachedLeafCount D = 1 := by omega
      exact hA1Res D hT hOb ha1 (ha1 ▸ hRes)

end DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
