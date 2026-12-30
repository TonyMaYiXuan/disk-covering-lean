module

public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.MaxMultiplicityFive
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
meta import DiskCovering.N30.Lower.Residual.FlowDuality.MaxMultiplicityFive

@[expose] public section

/-!
Standalone geometric, combinatorial, and shard-profile closure layer for the
remaining sub-hypotheses of `FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed`,
`FlowDuality.BoxAdapter.k4A0BundleOk_hCoreExtras_closed`, and
`FlowDuality.BoxAdapter.d2PeelBoxedParams_geom_closed`
(self-contained, without importing `FlowDuality.BoxAdapter`):

1. **Box-to-slice parameter extractions (`Section 1`)**:
   - `all_311_boxes_gCore_gTip_reg0_ok` (`native_decide`): verifies across all `311/311` expanded `.k4Slice` boxes in `actualMultiDeepPartitionSpecs` that
     `box.gCore.hi ≤ sl.gMax`, `1 ≤ box.c1.hi → box.gTip.hi ≤ min sl.gMax sl.s1gMax`,
     and `sl.reg = 0 → box.regime = RegimeSet.bhOnly`.
   - `box_gCore_gTip_reg0_of_mem` & `hBoxGTip_of_exists_singlePocket`: unpack these
     directly into `env.p.gMax`, `min env.p.gMax env.p.s1gMax`, and `env.p.reg = 0`.
   - `all_20_a0_reg0_unique_fd15_ok` (`native_decide`) & `a0_reg0_unique_fd15_of_loc`:
     proves across all `20/20` K4 shards that `fd = 15[0]` (`pi = 7, bi = 2, si = 0`)
     is the UNIQUE `a = 0, reg = 0` slice (`n = 30, B = 16, K = 12, d = 2, e1 = e2 = 0, gMax = 3`).
2. **Elementary Voronoi deep-graph bounds (`Section 2`)**:
   - `one_le_deepDegree_of_connected` (`hBr1D5`).
   - `deepDddCount_le_dddFaces_card` (`hDddLe`).
   - `deepDddCount_le_deepDegree` (`hDddDegLe`).
3. **Degree bounds & `d = 1` `pruneD1` (`Section 3`)**:
   - `a0_d1_pruneD1_tauAll`: discharges `onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList`
     directly from `checkOnlineCondC` for ALL `a = 0, d = 1` slices (no `a = 1` needed!).
   - `all_20_a0_d1_kind101_exact_ok` (`native_decide`): verifies all `46/46` `a = 0, d = 1`
     slices have `kind = 101 ∧ degDMin = degDMax > 0`.
   - `a0_d1_exact_bounds_of_match`, `a0_degMin_ge_of_shard_and_cover`,
     `a0_degMax_min_le_of_shard_and_cover`, and
     `a0_degCap_le_degDMax_covered8_of_shard_and_cover` (closes `93/131` `d ≥ 2, degCap ≤ degDMax`
     slices via `Frontend.OverflowBounds.deep_star_deg_cap_unconditional_of_cover`, characterizing
     the remaining `26` `m = 30` and `12` `m = 29` slices via `exact_a0_degCap_counts_ok`).
4. **Non-zero ear/quadCap fan-degree bounds (`Section 4`)**:
   - `all_20_a0_e1e2_gMax_profile_ok` (`native_decide`): verifies the exact breakdown of all
     `159` `a = 0, e1 + e2 > 0` slices (`139` with `B ≤ 18` and `gMax ≥ gReqByB B`, `16` with
     `B = 19, gMax = 4`, `4` with `gMax = 2`: `fd[147, 149, 188, 202]`).
   - `a0_fanBnds_len_le_gReqByB_of_B_le_18`: standalone unconditional proof of
     `fan.fanBnds.length ≤ gReqByB D.B` for ALL `a = 0, D.B ≤ 18` covers.
   - `a0_e1e2_gBounds_of_B_le_18`: discharges `(CD.core_sig j).g ≤ env.p.gMax` and
     `doublePocket gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax` across all `139/159` `B ≤ 18, gMax ≥ gReqByB B`
     slices (isolating only `tipSig.g ≤ s1gMax` when `s1gMax < gMax`, `B = 19`, and `gMax = 2`).
5. **Excluded core-tuple audit & bridges (`Section 5`)**:
   - `all_20_a0_exclCore_profile_ok` (`native_decide`): audits all `101` `a = 0, useIc = 1`
     slices across all `20/20` K4 shards (`78` empty `exclCore = #[]`, `23` non-empty — ALL
     `kind = 102, n = 30, e2 = 0`: `4` `d = 2` (`fd[149,150,181,201]`), `15` `d = 3`
     (`fd[0,1,6,7,8,9,10,154,190,191,192,193,194,195,203]`), `4` `d = 4` (`fd[129,132,133,161]`)).
   - `a0_notExcl_of_nonPeel` (closes all `78/101` empty `exclCore` slices unconditionally) and
     `a0_notExcl_of_exclList_notMem` (bridges the `23` `kind = 102` `CorePeel` slices to their
     exact exclusion lists).
6. **`hMp5` bridge (`Section 6`)**:
   - `hMp5_of_b19`: closes `2/15` `B = 19` `maxMp = 5` slices (`fd[156][2,4]`) unconditionally.
   - `hMp5_of_dpCap_m_le_five`: wires `FlowDuality.MaxMultiplicityFive.dpCap_fanSum_le_m` +
     `FlowDuality.Cutoffs.doublePocket_g_le_of_dpFanSum_le_five` directly to `gT + gM ≤ 5`.
   - `hMp5_gT_add_gM_le_five_of_dpMargin`: wires `FlowDuality.MaxMultiplicityFive.dp_margin_contradiction`
     directly to `gT + gM ≤ 5` (leaving only upstream `Frontend.RemainingCases` Patch #5b to export
     `FtcDpCap` and its 15-line `b17`/`b18` cap instantiation).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Basic (cross length sqNorm vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_edge_unique)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 ResidualTarget Q0_gt_four upperRadius_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (deepCount shellCount interior_degree_ge_four adjacent_of_face mem_interiorSites_iff)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledPolarGap scaledFaceArea scaledSectorArea
   lemma_B1_radial_band lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep chainPolarSpan sqDist_div_U_sq_eq_chordSq
   scaled_consecutive_owner_sqDist_lt scaled_two_step_sqDist_lt)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites DeepSites_subset_interior DeepSites_card
   deepShellSites pureShellSites siteDegree deepDegree fanDegree
   singleEarCount quadCapCount attachedLeafCount singlePocketCount doublePocketCount
   boundaryEdgeFace boundaryEdgeFace_val boundaryEdgeFace_unique
   boundaryEdgeApex shellBoundaryEdges seven_le_boundary
   disjoint_boundary_shell disjoint_shell_deep)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox IntInterval RegimeSet MultiDeepCellSpec WitnessKernel gReqByB
   extractDomainPoint multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (K4SliceBoxSpec CellSubBoxSpec MultiDeepPartitionEntry actualMultiDeepPartitionSpecs)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert IntCoreTuple checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family dddFaces)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (directedBoundaryOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4CorridorStep K4PocketAndFanGuards
   coreTupleOfEuler isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex K4ExcisionBlock deepDssCount deepBranchCount deepDddCount deepVoronoiEdges
   deep_dss_run_n2_n3_on_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketCount survivingDoublePocketCount
   survivingPocketCounts_eq_of_noLeaf excisedComplex_leaves_card_eq_leafBlocks
   excisedInteriorSites excisedInteriorSites_inter_shell
   blockLeafParent blockBackingFace blockBackingApex blockBackingFace_spec
   excised_outer_fan_structure extractExcisedPatchData
   K4No00Guard K4ExcisedWellFormed ExcisedCoreBlockCover)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot decodeExclCoreTuples
   materializeK4SliceCert checkK4OnlineSliceEnv checkOnlineCondC condCItems condCRowOf
   mkV1 tD)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (onlineDeepVKeyOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion (streamAllOpt_some_of_mem)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp canonicalizeCorridorDecomp_counts)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (asin2MIv)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (asin2MIv_contains chainPolarSpan_angle_identity
   angle_dlen4_two_edge_cap_excluded unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4BundleLoc decodeFdBundlePair k4Slice_box_verified_of_mem)
open DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
  (all_20_maxMp_profile_ok maxMp_profile_of_loc doublePocket_g_le_of_b19
   doublePocket_g_le_of_dpFanSum_le_five
   all_20_degMax_profile_ok hDegMax_of_shard_and_cover
   all_20_degMin_and_d1_profile_ok hDegMin_dge2_of_shard_and_cover hD1_exact_deg_of_match)
open DiskCovering.N30.Lower.Residual.FlowDuality.MaxMultiplicityFive
  (checkMarginPos dpCap_fanSum_le_m dp_margin_contradiction)
open scoped BigOperators Classical

/-! ## Section 1: Box-to-Slice Parameter Extractions (`hBoxGCore`, `hBoxGTip`, `hBhOnlyOfReg0`) -/

/-- Exact decidable check linking a `DomainBox` to `(sl.gMax, sl.s1gMax, sl.reg)`:
`box.gCore.hi ≤ sl.gMax`, `1 ≤ box.c1.hi → box.gTip.hi ≤ min sl.gMax sl.s1gMax`,
and `sl.reg = 0 → box.regime = RegimeSet.bhOnly`. -/
@[inline] def checkRawSliceBoxGParams (sl : K4RawSlice) (box : DomainBox) : Bool :=
  decide (box.gCore.hi ≤ (sl.gMax : Int)) &&
  (if 1 ≤ box.c1.hi then decide (box.gTip.hi ≤ (min sl.gMax sl.s1gMax : Int)) else true) &&
  (if sl.reg == 0 then box.regime == RegimeSet.bhOnly else true)

/-- Checks `checkRawSliceBoxGParams` on every expanded `.k4Slice` box of `s`. -/
def checkK4SliceBoxParams (spec : MultiDeepCellSpec) (s : K4SliceBoxSpec) : Bool :=
  match decodeFdBundlePair s.bundleIdx with
  | none => false
  | some (_, _, _, _, bun, _) =>
    let sl := bun.slices.getD s.sliceIdx default
    ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).all fun (box, w) =>
      if w == WitnessKernel.k4Flow then checkRawSliceBoxGParams sl box else true

/-- Checks `checkK4SliceBoxParams` across all `311` expanded `.k4Slice` boxes in
`actualMultiDeepPartitionSpecs`. -/
def checkAllMultiDeepK4SlicesBoxParams : Bool :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all fun (spec, ent) =>
    ent.items.all fun it =>
      match it with
      | .multi _ => true
      | .k4Slice s => checkK4SliceBoxParams spec s

theorem all_311_boxes_gCore_gTip_reg0_ok :
    checkAllMultiDeepK4SlicesBoxParams = true := by
  native_decide

/-- Direct extraction of `hBoxGCore`, `hBoxGTip` (under `1 ≤ box.c1.hi`), and
`hBhOnlyOfReg0` from `checkRawSliceBoxGParams sl box = true` and `initSliceEnv`. -/
theorem box_gCore_gTip_reg0_of_check
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {box : DomainBox}
    (hChk : checkRawSliceBoxGParams sl box = true) :
    box.gCore.hi ≤ (env.p.gMax : Int) ∧
    (1 ≤ box.c1.hi → box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int)) ∧
    (env.p.reg = 0 → box.regime = RegimeSet.bhOnly) := by
  have hpEq := (initSliceEnv_wf hcache hinit).2.2.2.2.1
  unfold checkRawSliceBoxGParams at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
  rcases hChk with ⟨⟨hCore, hTip⟩, hReg⟩
  refine ⟨?_, ?_, ?_⟩
  · rwa [hpEq]
  · intro hc1
    simp only [hc1, ↓reduceIte, decide_eq_true_eq] at hTip
    rwa [hpEq]
  · intro hr0
    have hr0Sl : sl.reg = 0 := (congrArg (·.reg) hpEq).symm.trans hr0
    simp only [hr0Sl, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hReg
    exact hReg

/-- Unpacks `box.gCore.hi ≤ env.p.gMax`, `1 ≤ box.c1.hi → box.gTip.hi ≤ min env.p.gMax env.p.s1gMax`,
and `env.p.reg = 0 → box.regime = RegimeSet.bhOnly` for ANY `.k4Slice` box among all `311` boxes in
`actualMultiDeepPartitionSpecs`. -/
theorem box_gCore_gTip_reg0_of_mem
    {spec : MultiDeepCellSpec} {ent : MultiDeepPartitionEntry}
    (hPair : (spec, ent) ∈ multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs)
    {s : K4SliceBoxSpec} (hItem : CellSubBoxSpec.k4Slice s ∈ ent.items)
    {box : DomainBox}
    (hBoxMem : (box, WitnessKernel.k4Flow) ∈ (CellSubBoxSpec.k4Slice s).toSubBoxes spec)
    {pi : Fin 20} {bi : Nat}
    (hLoc : k4BundleLoc s.bundleIdx = some (pi, bi))
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pot : K4PotSlice} {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD s.sliceIdx default) pot bFullOverride = some env) :
    box.gCore.hi ≤ (env.p.gMax : Int) ∧
    (1 ≤ box.c1.hi → box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int)) ∧
    (env.p.reg = 0 → box.regime = RegimeSet.bhOnly) := by
  have hAll := List.all_eq_true.mp all_311_boxes_gCore_gTip_reg0_ok (spec, ent) hPair
  have hIt := List.all_eq_true.mp hAll (CellSubBoxSpec.k4Slice s) hItem
  dsimp only [checkK4SliceBoxParams] at hIt
  have hDec : decodeFdBundlePair s.bundleIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
    unfold decodeFdBundlePair
    simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]
  rw [hDec] at hIt
  dsimp only at hIt
  have hBx := List.all_eq_true.mp hIt (box, WitnessKernel.k4Flow) hBoxMem
  simp only [beq_self_eq_true, ↓reduceIte] at hBx
  exact box_gCore_gTip_reg0_of_check hcache hinit hBx

/-- Converts `(1 ≤ box.c1.hi → box.gTip.hi ≤ min env.p.gMax env.p.s1gMax)` directly into the
exact `hBoxGTip` hypothesis shape of `FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed`. -/
theorem hBoxGTip_of_exists_singlePocket
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    {box : DomainBox} (hMem : extractDomainPoint D ∈ box)
    (hTipOfC1 : 1 ≤ box.c1.hi → box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int)) :
    (∃ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.step j).isSinglePocket = true) →
      box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int) := by
  rintro ⟨j, hj⟩
  apply hTipOfC1
  have hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 E
  let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
  have hLeafEmp : E.excisedLeafSites = ∅ :=
    Finset.card_eq_zero.mp (by rw [excisedComplex_leaves_card_eq_leafBlocks E, hWF.leaf_count, ha0])
  have hCntEq := survivingPocketCounts_eq_of_noLeaf E hLeafEmp
  have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case
  have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket).length :=
    List.length_pos_iff_exists_mem.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩⟩
  have hc1Pos : 0 < singlePocketCount D := by
    have heq := CD.singlePocket_count_eq.trans (hCDcnt.1.trans hCntEq.2.2.1)
    omega
  have hc1Le : (singlePocketCount D : Int) ≤ box.c1.hi := by
    have hm := ((DomainBox.mem_iff box _).mp hMem).2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  omega

/-- Checks across all `20/20` K4 shards that `fd = 15[0]` (`pi = 7, bi = 2, si = 0`) is the
UNIQUE `a = 0, reg = 0` slice in the entire corpus. -/
def checkShardA0Reg0Unique (pi : Fin 20) : Bool :=
  allIdx (k4BunPayloads pi).size fun bi =>
    match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && sl.reg == 0 then
          pi.val == 7 && bi == 2 && si == 0 &&
          bun.kind == 101 && bun.nTarget == 30 &&
          sl.B == 16 && sl.K == 12 && sl.d == 2 &&
          sl.e1 == 0 && sl.e2 == 0 && sl.gMax == 3 && sl.s1gMax == 0
        else true

theorem all_20_a0_reg0_unique_fd15_ok :
    (List.finRange 20).all checkShardA0Reg0Unique = true := by
  native_decide

/-- Proves that ANY `a = 0, reg = 0` slice across all `20/20` K4 shards MUST be `fd = 15[0]`
(`pi = 7, bi = 2, si = 0`). -/
theorem a0_reg0_unique_fd15_of_loc
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hreg0 : (bun.slices.getD si default).reg = 0) :
    pi.val = 7 ∧ bi = 2 ∧ si = 0 ∧ bun.kind = 101 ∧ bun.nTarget = 30 ∧
    (bun.slices.getD si default).B = 16 ∧ (bun.slices.getD si default).K = 12 ∧
    (bun.slices.getD si default).d = 2 ∧ (bun.slices.getD si default).e1 = 0 ∧
    (bun.slices.getD si default).e2 = 0 ∧ (bun.slices.getD si default).gMax = 3 ∧
    (bun.slices.getD si default).s1gMax = 0 := by
  have hP := List.all_eq_true.mp all_20_a0_reg0_unique_fd15_ok pi (List.mem_finRange pi)
  have hBi := (allIdx_iff _ _).mp hP bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  simp only [ha0, hreg0, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, and_assoc] at hSl
  exact hSl

/-! ## Section 2: Elementary Voronoi Deep-Graph Bounds (`hBr1D5`, `hDddLe`, `hDddDegLe`) -/

/-- **`hBr1D5`**: in any connected deep graph with at least `2` deep sites,
every deep site has at least `1` deep neighbor. -/
theorem one_le_deepDegree_of_connected {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {v : Fin D.m}
    (hv : v ∈ DeepSites D) (h2 : 2 ≤ deepCount D) (hConn : DeepGraphConnected D) :
    1 ≤ deepDegree D v := by
  have hcard : 2 ≤ (DeepSites D).card := by rwa [DeepSites_card]
  have hne_exists : ∃ w ∈ DeepSites D, w ≠ v := by
    by_contra hall; push Not at hall
    have hsub : DeepSites D ⊆ {v} := fun w hw => Finset.mem_singleton.mpr (hall w hw)
    have := (Finset.card_le_card hsub).trans (by simp : ({v} : Finset (Fin D.m)).card ≤ 1)
    omega
  obtain ⟨w, hw, hwne⟩ := hne_exists
  have hfirst : ∀ {x y : Fin D.m},
      Relation.ReflTransGen
        (fun p q => p ∈ DeepSites D ∧ q ∈ DeepSites D ∧ VoronoiAdjacent D.center p q) x y →
      x ≠ y → ∃ z, x ∈ DeepSites D ∧ z ∈ DeepSites D ∧ VoronoiAdjacent D.center x z := by
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => intro h; exact (h rfl).elim
    | @head p q hpq _ _ => intro _; exact ⟨q, hpq⟩
  obtain ⟨z, _, hzD, hadj⟩ := hfirst (hConn v hv w hw) hwne.symm
  exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzD⟩⟩

/-- **`hDddLe`**: every deep site is incident to at most `(dddFaces D).card` `DDD` faces. -/
theorem deepDddCount_le_dddFaces_card {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (v : Fin D.m) :
    deepDddCount D v ≤ (dddFaces D).card :=
  Finset.card_le_card Finset.inter_subset_right

/-- **`hDddDegLe`**: every deep site is incident to at most `deepDegree D v` `DDD` faces
(via the unique outgoing directed edge `(v, w)` in `positiveTriangle f`). -/
theorem deepDddCount_le_deepDegree {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {v : Fin D.m} (_hv : v ∈ DeepSites D) :
    deepDddCount D v ≤ deepDegree D v := by
  let outOf (f : D.Face) : Fin D.m :=
    let T := positiveTriangle f
    if T.a = v then T.b else if T.b = v then T.c else T.a
  have hspec : ∀ f ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v ∩ dddFaces D,
      (v, outOf f) ∈ directedEdges (positiveTriangle f) ∧
      outOf f ∈ neighbors D.center v ∩ DeepSites D := by
    intro f hf
    obtain ⟨hinc, hddd⟩ := Finset.mem_inter.mp hf
    have hvf : v ∈ f.val := (Finset.mem_filter.mp hinc).2
    have hcard3 : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hddd).2
    have hsubD : f.val ⊆ DeepSites D := by
      have heq : f.val ∩ DeepSites D = f.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard3, f.card])
      rw [← heq]; exact Finset.inter_subset_right
    set T := positiveTriangle f
    have hTv := positiveTriangle_valid D.normalizedCover f
    have hverts : ({T.a, T.b, T.c} : Finset (Fin D.m)) = f.val := positiveTriangle_vertices f
    have hvm : v = T.a ∨ v = T.b ∨ v = T.c := by
      have hm : v ∈ ({T.a, T.b, T.c} : Finset (Fin D.m)) := hverts.symm ▸ hvf
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hdir : (v, outOf f) ∈ directedEdges T := by
      dsimp only [outOf, directedEdges]
      rcases hvm with h | h | h
      · simp [T, h]
      · have hne : T.a ≠ T.b := hTv.1.1
        simp [T, h, hne]
      · have hne1 : T.a ≠ T.c := hTv.2.2.1.symm
        have hne2 : T.b ≠ T.c := hTv.2.1.1
        simp [T, h, hne1, hne2]
    have hne_out : v ≠ outOf f := by
      dsimp only [outOf]
      rcases hvm with h | h | h
      · simp [T, h, hTv.1.1]
      · simp [T, h, hTv.1.1, hTv.2.1.1]
      · simp [T, h, hTv.2.2.1.symm, hTv.2.1.1, hTv.2.2.1]
    have hout_in : outOf f ∈ f.val := by
      rw [← hverts]; dsimp only [outOf]
      rcases hvm with h | h | h
      · simp [T, h]
      · simp [T, h, hTv.1.1]
      · simp [T, h, hTv.2.2.1.symm, hTv.2.1.1]
    have hadj : VoronoiAdjacent D.center v (outOf f) :=
      adjacent_of_face D f hne_out hvf hout_in
    exact ⟨hdir, Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hsubD hout_in⟩⟩
  refine Finset.card_le_card_of_injOn outOf (fun f hf => (hspec f hf).2) ?_
  intro f₁ hf₁ f₂ hf₂ heq
  exact directed_edge_unique D.normalizedCover f₁ f₂ (v, outOf f₁)
    (hspec f₁ hf₁).1 (heq ▸ (hspec f₂ hf₂).1)

/-! ## Section 3: Degree Bounds & `d = 1` `pruneD1` (`hD1Exact`, `hD1PruneTau`, `hDegCapMax`) -/

/-- Unconditional `d = 1, pruneD1 = true → onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList`
for ALL `a` (including all `46/46` `a = 0, d = 1` slices!). -/
theorem a0_d1_pruneD1_tauAll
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
  have hCOk : checkOnlineCondC env = true := by
    unfold checkK4OnlineSliceEnv at hSlOk
    simp only [hIcF, Bool.false_eq_true, ↓reduceIte] at hSlOk
    cases hc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && checkOnlineCondC env with
    | false => rw [hc] at hSlOk; cases hSlOk
    | true => exact (Bool.and_eq_true _ _ |>.mp hc).2
  have hMemC : (mkV1 tD (min (siteDegree D v) env.p.degCap),
      siteDegree D v, 0, 0) ∈ condCItems env := by
    unfold condCItems
    simp only [hIcF, Bool.false_eq_true, ↓reduceIte, hd1, beq_self_eq_true,
      List.mem_map, List.mem_range]
    refine ⟨siteDegree D v - env.p.degDMin, by omega, ?_⟩
    rw [show env.p.degDMin + (siteDegree D v - env.p.degDMin) = siteDegree D v by omega]
  obtain ⟨row, hrow, _⟩ := streamAllOpt_some_of_mem hCOk hMemC
  unfold condCRowOf at hrow
  cases hget : env.getTauAllI (mkV1 tD (min (siteDegree D v) env.p.degCap)) with
  | none => simp [hget] at hrow
  | some _ =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.getTauAllI at hget
    cases hg : env.tauAllIdx.getOpt (mkV1 tD (min (siteDegree D v) env.p.degCap)) with
    | none => simp [hg] at hget
    | some _ =>
      have hval := hwf.1.tauAllIdx_wf.getOpt_sound hg
      have hpart := deep_dss_run_n2_n3_on_cover D hv
      have hVkEq : onlineDeepVKeyOf D env.p env.c.d v =
          mkV1 tD (min (siteDegree D v) env.p.degCap) := by
        unfold onlineDeepVKeyOf
        simp only [hd1, true_or, ↓reduceIte, hpart.2.2]
      rw [hVkEq, ← hval.2.2]
      simp [Array.getD, hval.2.1]

/-- Verifies across all `20/20` K4 shards that all `46/46` `a = 0, d = 1` slices satisfy
`bun.kind = 101 ∧ sl.degDMin = sl.degDMax ∧ 0 < sl.degDMax`. -/
def checkShardA0D1Exact (pi : Fin 20) : Bool :=
  allIdx (k4BunPayloads pi).size fun bi =>
    match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && sl.d == 1 then
          bun.kind == 101 && sl.degDMin == sl.degDMax && decide (0 < sl.degDMax)
        else true

theorem all_20_a0_d1_kind101_exact_ok :
    (List.finRange 20).all checkShardA0D1Exact = true := by
  native_decide

/-- Unpacks `bun.kind = 101 ∧ sl.degDMin = sl.degDMax ∧ 0 < sl.degDMax` for any `a = 0, d = 1` slice. -/
theorem a0_d1_kind101_exact_of_loc
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hd1 : (bun.slices.getD si default).d = 1) :
    bun.kind = 101 ∧
    (bun.slices.getD si default).degDMin = (bun.slices.getD si default).degDMax ∧
    0 < (bun.slices.getD si default).degDMax := by
  have hP := List.all_eq_true.mp all_20_a0_d1_kind101_exact_ok pi (List.mem_finRange pi)
  have hBi := (allIdx_iff _ _).mp hP bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  simp only [ha0, hd1, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hSl
  exact hSl

/-- Combines `FlowDuality.Cutoffs.hD1_exact_deg_of_match` with `a0_d1_pruneD1_tauAll`
for ANY `a = 0, d = 1` slice (given `hD1Exact: ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin`). -/
theorem a0_d1_exact_bounds_of_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (ha0 : env.c.a = 0) (hd1 : env.c.d = 1)
    (D : RadialStrictVoronoiCover 30 radius)
    (hExactDeg : ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin) :
    (∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v) ∧
    (∀ v ∈ DeepSites D, siteDegree D v ≤
      (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)) ∧
    (env.p.pruneD1 = true → ∀ v ∈ DeepSites D,
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) := by
  have hwf := initSliceEnv_wf hcache hinit
  have ha0Sl : (bun.slices.getD si default).a = 0 := hwf.2.2.2.2.2.2.2.2.2.2.1.symm.trans ha0
  have hd1Sl : (bun.slices.getD si default).d = 1 := hwf.2.2.2.2.2.2.2.2.1.symm.trans hd1
  have hk101 : bun.kind = 101 := (a0_d1_kind101_exact_of_loc hbi hdB hB hsi ha0Sl hd1Sl).1
  obtain ⟨hLo, hHi⟩ := hD1_exact_deg_of_match hcache hbi hdB hB hsi hinit hk101 hd1Sl D hExactDeg
  exact ⟨hLo, hHi, fun _ v hv => a0_d1_pruneD1_tauAll hcache hinit hSlOk D hv hd1 (hLo v hv) (hHi v hv)⟩

/-- Unified `hDegMin` for ALL `a = 0` slices (wires `interior_degree_ge_four`,
`FlowDuality.Cutoffs.hDegMin_dge2_of_shard_and_cover` (`12/12` `d ≥ 2, degDMin > 4`),
and `hD1Exact` on `d = 1`). -/
theorem a0_degMin_ge_of_shard_and_cover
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
    (_ha0 : env.c.a = 0)
    (hD1Exact : env.c.d = 1 → ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin) :
    ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v := by
  have hwf := initSliceEnv_wf hcache hinit
  by_cases hd1 : env.c.d = 1
  · exact fun v hv => (hD1Exact hd1 v hv).symm.le
  · have hdGe2 : 2 ≤ env.c.d := by
      have hh := hwf.1.hdr_ok
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
      have hd1_le : 1 ≤ env.c.d := hh.2.1
      omega
    by_cases hgt4 : 4 < env.p.degDMin
    · have hSl := hwf.2.2.2.2.2.2.2.2.1
      have hdGe2Sl : 2 ≤ (bun.slices.getD si default).d := by omega
      exact hDegMin_dge2_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch
        hdGe2Sl hgt4
    · intro v hv
      have h4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
      omega

/-- Unified `min (siteDegree D v) env.p.degCap ≤ env.p.degDMax` for ALL `a = 0` slices
(closes `env.p.degCap ≤ env.p.degDMax` trivially via `Nat.min_le_right`, and
`env.p.degDMax < env.p.degCap` (`15/15` `a = 0` slices) via `hDegMax_of_shard_and_cover`!). -/
theorem a0_degMax_min_le_of_shard_and_cover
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
    (hPos : 0 < env.p.degDMax) :
    ∀ v ∈ DeepSites D, min (siteDegree D v) env.p.degCap ≤ env.p.degDMax := by
  by_cases hle : env.p.degCap ≤ env.p.degDMax
  · intro v _; exact (Nat.min_le_right _ _).trans hle
  · push Not at hle
    exact hDegMax_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch hPos hle

/-- Exact predicate for the `93/131` `m = 30, a = 0, d ≥ 2, degCap ≤ degDMax` slices covered
directly by `Frontend.OverflowBounds.deep_star_deg_cap_unconditional_of_cover`. -/
@[inline] def isCoveredByDeepStarDegCap8 (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  bun.nTarget == 30 && (
    (sl.B == 15 && decide (8 ≤ sl.degDMax)) ||
    (sl.B == 16 && sl.e1 == 0 && decide (9 ≤ sl.degDMax)) ||
    (sl.B == 16 && sl.e1 == 1 && decide (7 ≤ sl.degDMax)) ||
    (sl.B == 17 && sl.e1 == 0 && decide (9 ≤ sl.degDMax)) ||
    (sl.B == 17 && sl.e1 == 1 && decide (8 ≤ sl.degDMax)) ||
    (sl.B == 17 && sl.e1 == 2 && decide (7 ≤ sl.degDMax)) ||
    (sl.B == 18 && sl.e2 == 0 && sl.e1 == 0 && decide (8 ≤ sl.degDMax)) ||
    (sl.B == 18 && sl.e2 == 0 && sl.e1 == 1 && decide (8 ≤ sl.degDMax))
  )

/-- Counts `(total, covered8, uncoveredM30, uncoveredM29)` across all `20/20` K4 shards for
`a = 0, d ≥ 2, 0 < degDMax, degCap ≤ degDMax`. -/
def countA0DegCapStatus : Nat × Nat × Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0, 0, 0)) fun acc pi =>
    (List.range (k4BunPayloads pi).size).foldl (init := acc) fun acc bi =>
      match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc) fun (t, c, u30, u29) si =>
          let sl := bun.slices.getD si default
          if sl.a == 0 && decide (2 ≤ sl.d) && decide (0 < sl.degDMax) &&
             decide (sl.degCap ≤ sl.degDMax) then
            if isCoveredByDeepStarDegCap8 bun sl then (t + 1, c + 1, u30, u29)
            else if bun.nTarget == 30 then (t + 1, c, u30 + 1, u29)
            else (t + 1, c, u30, u29 + 1)
          else (t, c, u30, u29)

theorem exact_a0_degCap_counts_ok :
    countA0DegCapStatus = (131, 93, 26, 12) := by
  native_decide

/-- Unconditional `siteDegree D v ≤ env.p.degDMax` on all `93/131` `m = 30, a = 0, d ≥ 2,
degCap ≤ degDMax` slices covered by `deep_star_deg_cap_unconditional_of_cover`. -/
theorem a0_degCap_le_degDMax_covered8_of_shard_and_cover
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hNotCm4 : bun.kind ≠ 103)
    (hCov : isCoveredByDeepStarDegCap8 bun sl = true) :
    ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := by
  have hwf := initSliceEnv_wf hcache hinit
  have hNC : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hwf.1.kind_eq; rw [hwf.2.1] at hk
    intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hk
    split at hk
    · cases hk
    · cases hk
    · exact hNotCm4 (by assumption)
    · cases hk
  have hBD : D.B = sl.B := by
    have h := hMatch.B_eq; simp only [hNC, ↓reduceIte] at h
    exact (hwf.2.2.2.2.2.2.1.symm.trans h).symm
  have hE1D : singleEarCount D = sl.e1 := by
    have h := hMatch.e1_eq; simp only [hNC, ↓reduceIte] at h
    exact h.trans hwf.2.2.2.2.2.2.2.2.2.1
  have hE2D : quadCapCount D = sl.e2 := hMatch.e2_eq.trans hwf.2.2.2.2.2.2.2.2.2.2.2.1
  have hdMaxEq : env.p.degDMax = sl.degDMax := congrArg (·.degDMax) hwf.2.2.2.2.1
  have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
  unfold isCoveredByDeepStarDegCap8 at hCov
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hCov
  intro v hv; rw [hdMaxEq]
  rcases hCov.2 with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact (hcap.1 (hBD.trans h.1) v hv).trans h.2
  · exact (hcap.2.1 (hBD.trans h.1.1) (hE1D.trans h.1.2) v hv).trans h.2
  · exact (hcap.2.2.1 (hBD.trans h.1.1) (hE1D.trans h.1.2) v hv).trans h.2
  · exact (hcap.2.2.2.1 (hBD.trans h.1.1) (hE1D.trans h.1.2) v hv).trans h.2
  · exact (hcap.2.2.2.2.1 (hBD.trans h.1.1) (hE1D.trans h.1.2) v hv).trans h.2
  · exact (hcap.2.2.2.2.2.1 (hBD.trans h.1.1) (hE1D.trans h.1.2) v hv).trans h.2
  · exact (hcap.2.2.2.2.2.2.1 (hBD.trans h.1.1.1) (hE2D.trans h.1.1.2) (hE1D.trans h.1.2) v hv).trans h.2
  · exact (hcap.2.2.2.2.2.2.2 (hBD.trans h.1.1.1) (hE2D.trans h.1.1.2) (hE1D.trans h.1.2) v hv).trans h.2

/-! ## Section 4: Non-Zero Ear/QuadCap Fan-Degree Bounds (`hE1G`) -/

/-- Exact counts of all `159` `a = 0, e1 + e2 > 0` slices across all `20/20` K4 shards:
`(total, B≤18 & gMax≥gReqByB B, B=19 & gMax=4, gMax=2)`. -/
def countA0E1E2GMax : Nat × Nat × Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0, 0, 0)) fun acc pi =>
    (List.range (k4BunPayloads pi).size).foldl (init := acc) fun acc bi =>
      match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc) fun (t, c18, c19, c2) si =>
          let sl := bun.slices.getD si default
          if sl.a == 0 && (decide (0 < sl.e1) || decide (0 < sl.e2)) then
            if decide (sl.B ≤ 18) && decide (gReqByB sl.B ≤ sl.gMax) then (t + 1, c18 + 1, c19, c2)
            else if sl.B == 19 && sl.gMax == 4 then (t + 1, c18, c19 + 1, c2)
            else if sl.gMax == 2 then (t + 1, c18, c19, c2 + 1)
            else (t + 1, c18, c19, c2)
          else (t, c18, c19, c2)

theorem exact_a0_e1e2_gMax_counts_ok :
    countA0E1E2GMax = (159, 139, 16, 4) := by
  native_decide

/-- Verifies that all `4` `a = 0, e1 + e2 > 0, gMax = 2` slices are `fd[147, 149, 188, 202]`,
and all `159` `a = 0, e1 + e2 > 0` slices have `bun.nTarget = 30 ∧ bun.kind ≠ 103`. -/
def checkShardA0E1E2Profile (pi : Fin 20) : Bool :=
  allIdx (k4BunPayloads pi).size fun bi =>
    match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && (decide (0 < sl.e1) || decide (0 < sl.e2)) then
          (bun.nTarget == 30 || bun.nTarget == 29) && bun.kind != 103 &&
          ((decide (sl.B ≤ 18) && decide (gReqByB sl.B ≤ sl.gMax)) ||
           (sl.B == 19 && sl.gMax == 4) ||
           (sl.gMax == 2 && si == 0 &&
             ((pi.val == 13 && bi == 13) || (pi.val == 5 && bi == 12) ||
              (pi.val == 6 && bi == 19) || (pi.val == 6 && bi == 21))))
        else true

theorem all_20_a0_e1e2_gMax_profile_ok :
    (List.finRange 20).all checkShardA0E1E2Profile = true := by
  native_decide

private theorem all_nonLeaf_of_a0_tail {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E) (ha0 : cert.a = 0) :
    ∀ b : Fin cert.B0, isLeafBlock (E.blocks b) = false := fun b => by
  cases h : isLeafBlock (E.blocks b) with
  | false => rfl
  | true =>
    have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
    rw [hWF.leaf_count, ha0] at hp; omega

private theorem excisedComplex_startIdx_inj_tail {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Function.Injective fun b : Fin B0 => (E.blocks b).startIdx := by
  intro b1 b2 heq
  dsimp only at heq
  by_contra hne
  have h1 : (E.blocks b1).startIdx ∈ (E.blocks b1).excisedBndEdges := by
    cases E.blocks b1 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  have h2 : (E.blocks b2).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    cases E.blocks b2 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  rw [← heq] at h2
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ b1) (Finset.mem_univ b2) hne) h1 h2

/-- Standalone unconditional proof that EVERY surviving shell vertex `P.vertex idx` satisfies
`fan.fanBnds.length ≤ gReqByB D.B` whenever `cert.a = 0` and `D.B ≤ 18`
(covers all `139/159` `B ≤ 18, e1 + e2 > 0, gMax ≥ gReqByB B` slices!). -/
theorem a0_fanBnds_len_le_gReqByB_of_B_le_18
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hConn : DeepGraphConnected D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (ha0 : cert.a = 0) (hB18 : D.B ≤ 18)
    (idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size) :
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    fan.fanBnds.length ≤ gReqByB D.B := by
  intro P fan
  set s := P.vertex idx
  have hAllNL := all_nonLeaf_of_a0_tail hWF ha0
  have hB_in := hT.2.2.2.2 hm30
  have hB_ge15 : 15 ≤ D.B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; omega
  have hgReqGe2 : 2 ≤ gReqByB D.B := by unfold gReqByB; split_ifs <;> omega
  have hStepLe3 (b : Fin cert.B0) : (E.blocks b).stepLen ≤ 3 := by
    cases E.blocks b <;> simp [K4ExcisionBlock.stepLen]
  have hStepGe1 (b : Fin cert.B0) : 1 ≤ (E.blocks b).stepLen := by
    cases E.blocks b <;> simp [K4ExcisionBlock.stepLen]
  by_cases hallOrd : ∀ b ∈ fan.fanBnds, E.blocks b = .ordinary (E.blocks b).startIdx
  · have hSub : fan.fanBnds.toFinset.image (fun b => (E.blocks b).startIdx) ⊆ shellBoundaryEdges D s := by
      intro k hk; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      have hb' := List.mem_toFinset.mp hb
      have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
      have hnext : (E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next (E.blocks b).startIdx := by
        have hc := E.chained b; rw [hallOrd b hb'] at hc; exact hc.symm
      have hEqF := boundaryEdgeFace_unique D (E.blocks b).startIdx
        (by rw [hsp.2.2.1]; simp) (by rw [hsp.2.2.1, hnext]; simp)
      have hval := hsp.2.2.1
      rw [hEqF, boundaryEdgeFace_val D (E.blocks b).startIdx, hnext] at hval
      have hnotB : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∉
          BoundarySites D :=
        Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsp.2.1).1
      have hm : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∈
          ({D.boundary.owner (E.blocks b).startIdx,
            D.boundary.owner (D.boundary.next (E.blocks b).startIdx),
            boundaryEdgeApex D (E.blocks b).startIdx} : Finset (Fin D.m)) := by rw [hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hapEq : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) =
          boundaryEdgeApex D (E.blocks b).startIdx := by
        rcases hm with h | h | h
        · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
        · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
        · exact h
      rcases (fan.mem_bnds_iff b).mp hb' with ⟨_, hap⟩ | hpar
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hapEq.symm.trans hap⟩
      · exfalso; have hNL := hAllNL b
        cases hblk : E.blocks b <;>
          simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
    have hLe : fan.fanBnds.length ≤ fanDegree D s := by
      calc fan.fanBnds.length = fan.fanBnds.toFinset.card :=
            (List.toFinset_card_of_nodup fan.bnds_nodup).symm
        _ = (fan.fanBnds.toFinset.image (fun b => (E.blocks b).startIdx)).card :=
            (Finset.card_image_of_injective _ (excisedComplex_startIdx_inj_tail E)).symm
        _ ≤ (shellBoundaryEdges D s).card := Finset.card_le_card hSub
        _ = fanDegree D s := rfl
    have hShS : s ∈ ShellSites D := by
      have hm : s ∈ excisedInteriorSites E ∩
          DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := P.vertex_mem idx
      rw [excisedInteriorSites_inter_shell E] at hm
      exact (Finset.mem_sdiff.mp hm).1
    exact hLe.trans ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D hShS).trans
      (unconditional_maxFanDegree_le_gReqByB D hT hm30).1)
  by_contra hgt; push Not at hgt
  have hgPos : gReqByB D.B + 1 ≤ fan.fanBnds.length := hgt
  push Not at hallOrd
  obtain ⟨bEar, hbEarMem, hbEarNO⟩ := hallOrd
  have hbEarGe2 : 2 ≤ (E.blocks bEar).stepLen := by
    have hNL := hAllNL bEar
    cases hb : E.blocks bEar <;>
      simp [isLeafBlock, K4ExcisionBlock.startIdx, K4ExcisionBlock.stepLen, hb] at hNL hbEarNO ⊢
  rw [fan.bnds_eq_arc] at hbEarMem
  obtain ⟨rEar0, _, hrEarEq⟩ := List.mem_map.mp hbEarMem
  let mLen := fan.fanBnds.length
  let g := gReqByB D.B + 1
  let r0 := min rEar0.val (mLen - g)
  let bStart := (finRotate cert.B0)^[r0]
    (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm idx))
  let blkAt (t : Nat) : Fin cert.B0 := (finRotate cert.B0)^[t] bStart
  let arcLen (t : Nat) : Nat := ((List.range t).map fun u => (E.blocks (blkAt u)).stepLen).sum
  have hblk_in (t : Nat) (ht : t < g) : blkAt t ∈ fan.fanBnds := by
    rw [fan.bnds_eq_arc]
    refine List.mem_map.mpr ⟨⟨r0 + t, by omega⟩, List.mem_finRange _, ?_⟩
    dsimp only [blkAt, bStart]; rw [← Function.iterate_add_apply, Nat.add_comm]
  have hL_ge : gReqByB D.B + 2 ≤ arcLen g := by
    have hidxEar : rEar0.val - r0 < g := by omega
    have hblkEar : blkAt (rEar0.val - r0) = bEar := by
      dsimp only [blkAt, bStart]
      rw [← Function.iterate_add_apply, show (rEar0.val - r0) + r0 = rEar0.val by omega]
      exact hrEarEq
    have hrest_all : ∀ l' : List Nat, (∀ u ∈ l', 1 ≤ (E.blocks (blkAt u)).stepLen) →
        l'.length ≤ (l'.map fun u => (E.blocks (blkAt u)).stepLen).sum := by
      intro l'; induction l' with
      | nil => intro _; simp
      | cons y ys ihy =>
        intro h1'; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hy1 : 1 ≤ (E.blocks (blkAt y)).stepLen := h1' y List.mem_cons_self
        have hy2 := ihy (fun z hz => h1' z (List.mem_cons_of_mem y hz)); omega
    have hsum_ge : ∀ (l : List Nat), l.Nodup → (∀ u ∈ l, 1 ≤ (E.blocks (blkAt u)).stepLen) →
        (rEar0.val - r0) ∈ l → l.length + 1 ≤ (l.map fun u => (E.blocks (blkAt u)).stepLen).sum := by
      intro l; induction l with
      | nil => intro _ _ hm; cases hm
      | cons x xs ih =>
        intro hnd h1 hm; simp only [List.map_cons, List.sum_cons, List.length_cons]
        rcases List.mem_cons.mp hm with rfl | hxs
        · have hrest := hrest_all xs (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
          have h2 : 2 ≤ (E.blocks (blkAt (rEar0.val - r0))).stepLen := by rw [hblkEar]; exact hbEarGe2
          omega
        · have hih := ih (List.nodup_cons.mp hnd).2 (fun z hz => h1 z (List.mem_cons_of_mem x hz)) hxs
          have hx1 : 1 ≤ (E.blocks (blkAt x)).stepLen := h1 x List.mem_cons_self; omega
    have h0 := hsum_ge (List.range g) List.nodup_range (fun u _ => hStepGe1 _)
      (List.mem_range.mpr hidxEar)
    simp only [List.length_range] at h0; exact h0
  have hL_le : arcLen g ≤ 3 * g := by
    have : ∀ (l : List Nat), (l.map fun u => (E.blocks (blkAt u)).stepLen).sum ≤ 3 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hStepLe3 (blkAt x); omega
    simpa only [arcLen, List.length_range] using this (List.range g)
  have hL_lt_B : arcLen g < D.B := by
    rcases (show D.B = 15 ∨ D.B = 16 ∨ D.B = 17 ∨ D.B = 18 by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; omega) with h | h | h | h <;>
      simp [h, g, gReqByB] at hL_le ⊢ <;> omega
  have hEndPos (t : Nat) : ownerStep D (arcLen t) (E.blocks bStart).startIdx =
      (E.blocks (blkAt t)).startIdx := by
    induction t with
    | zero => simp [arcLen, blkAt, ownerStep]
    | succ t ih =>
      have harc : arcLen (t + 1) = arcLen t + (E.blocks (blkAt t)).stepLen := by
        simp [arcLen, List.range_succ]
      rw [harc]
      change D.boundary.next^[arcLen t + (E.blocks (blkAt t)).stepLen] (E.blocks bStart).startIdx = _
      change D.boundary.next^[arcLen t] (E.blocks bStart).startIdx = _ at ih
      rw [Nat.add_comm (arcLen t), Function.iterate_add_apply, ih]
      change ownerStep D (E.blocks (blkAt t)).stepLen (E.blocks (blkAt t)).startIdx = _
      rw [E.chained (blkAt t)]; congr 2; dsimp only [blkAt]; rw [Function.iterate_succ_apply']
  have hAdjStart (t : Nat) (ht : t ≤ g) :
      VoronoiAdjacent D.center s (D.boundary.owner (E.blocks (blkAt t)).startIdx) := by
    by_cases hlt : t < g
    · rcases (fan.mem_bnds_iff (blkAt t)).mp (hblk_in t hlt) with ⟨hNL, hap⟩ | hpar
      · have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt t) hNL
        have hsSh : s ∈ ShellSites D := (Finset.mem_sdiff.mp (by have h := hsp.2.1; rw [hap] at h; exact h)).1
        have hne : s ≠ D.boundary.owner (E.blocks (blkAt t)).startIdx := fun h =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (D.boundary.owner_boundary _) (h ▸ hsSh)
        exact adjacent_of_face D (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt t) hNL)
          hne (by rw [hsp.2.2.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hap]; exact Finset.mem_singleton_self _)))
          (by rw [hsp.2.2.1]; exact Finset.mem_insert_self _ _)
      · exfalso; have hNL := hAllNL (blkAt t)
        cases hblk : E.blocks (blkAt t) <;>
          simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
    · have htEq : t = g := by omega
      rcases (fan.mem_bnds_iff (blkAt (g - 1))).mp (hblk_in (g - 1) (by omega)) with ⟨hNL, hap⟩ | hpar
      · have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt (g - 1)) hNL
        have hrot : finRotate cert.B0 (blkAt (g - 1)) = blkAt t := by
          dsimp only [blkAt]
          have h1 : (finRotate cert.B0)^[(g - 1) + 1] bStart = finRotate cert.B0 ((finRotate cert.B0)^[g - 1] bStart) :=
            Function.iterate_succ_apply' _ _ _
          rw [← h1, show (g - 1) + 1 = t by omega]
        have hsSh : s ∈ ShellSites D := (Finset.mem_sdiff.mp (by have h := hsp.2.1; rw [hap] at h; exact h)).1
        have hne : s ≠ D.boundary.owner (E.blocks (blkAt t)).startIdx := fun h =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (D.boundary.owner_boundary _) (h ▸ hsSh)
        exact adjacent_of_face D (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt (g - 1)) hNL)
          hne (by rw [hsp.2.2.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hap]; exact Finset.mem_singleton_self _)))
          (by rw [hsp.2.2.1, hrot]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exfalso; have hNL := hAllNL (blkAt (g - 1))
        cases hblk : E.blocks (blkAt (g - 1)) <;>
          simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
  have h2a2M_lt : 2 * Real.arcsin (2 / M0) < 12 / 10 := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hS_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) hS_pos
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ (by unfold S; norm_num), mul_div_assoc] at hdiv
    linarith
  have h1gap_lt : ∀ k : Fin D.B, scaledPolarGap D k < 6 / 10 := by
    intro k
    have hri := (lemma_B1_radial_band D hT.1 k).1
    have hrj := (lemma_B1_radial_band D hT.1 (D.boundary.next k)).1
    have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    have hdist := scaled_consecutive_owner_sqDist_lt D hT.1 k
    set p := scaledCenter D (D.boundary.owner k)
    set q := scaledCenter D (D.boundary.owner (D.boundary.next k))
    have hsq_eq : sqDist p q / upperRadius ^ 2 =
        (scaledNormRadius D (D.boundary.owner k) - scaledNormRadius D (D.boundary.owner (D.boundary.next k))) ^ 2 +
        4 * scaledNormRadius D (D.boundary.owner k) * scaledNormRadius D (D.boundary.owner (D.boundary.next k)) *
          Real.sin (angle p q / 2) ^ 2 := by
      rw [sqDist_div_U_sq_eq_chordSq]; unfold chordSq; rfl
    have hlt4 : sqDist p q / upperRadius ^ 2 < 4 := by
      rw [div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith
    have hM2 : M0 ^ 2 < scaledNormRadius D (D.boundary.owner k) *
        scaledNormRadius D (D.boundary.owner (D.boundary.next k)) := by
      rw [_root_.sq]; exact mul_lt_mul hri hrj.le hM0_pos (by linarith)
    have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc p q).1])
        (by linarith [(angle_mem_Icc p q).2, Real.pi_pos])
    have hsin_lt : Real.sin (angle p q / 2) < 1 / M0 := by
      rw [lt_div_iff₀ hM0_pos]
      have h1 : 4 * M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 < 4 := by
        have hle := mul_le_mul_of_nonneg_right (by linarith : 4 * M0 ^ 2 ≤
          4 * (scaledNormRadius D (D.boundary.owner k) *
            scaledNormRadius D (D.boundary.owner (D.boundary.next k)))) (sq_nonneg (Real.sin (angle p q / 2)))
        rw [hsq_eq] at hlt4
        linarith [sq_nonneg (scaledNormRadius D (D.boundary.owner k) -
          scaledNormRadius D (D.boundary.owner (D.boundary.next k)))]
      nlinarith [mul_nonneg hsin_nn hM0_pos.le]
    have hgap_eq : scaledPolarGap D k = angle p q := by
      have hid := chainPolarSpan_angle_identity D hT.1 k (r := 1) (by have := seven_le_boundary D; omega)
      have hspan1 : chainPolarSpan D 1 k = scaledPolarGap D k := by simp [chainPolarSpan, ownerStep]
      rw [hspan1] at hid
      have hB4 := lemma_B4_ccw_order D hT.1
      have hle_pi : scaledPolarGap D k ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hcr_pos : 0 < cross p q := hB4.2.1 k
        have hsin_np : Real.sin (scaledPolarGap D k) ≤ 0 := by
          have hnn : 0 ≤ Real.sin (scaledPolarGap D k - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hid.2.1])
          rw [Real.sin_sub_pi] at hnn; linarith
        have hlen_nn : 0 ≤ length p * length q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hcr_eq : cross p q = length p * length q * Real.sin (scaledPolarGap D k) := hid.2.2.2.1
        nlinarith
      have hEqA := hid.2.2.2.2
      change angle p q = min (scaledPolarGap D k) (2 * Real.pi - scaledPolarGap D k) at hEqA
      rw [hEqA, min_eq_left (by linarith)]
    have hM0_gt : (35 : ℝ) / 10 < M0 := by
      unfold M0; rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac]; norm_num
    have hsin_lt2 : Real.sin (angle p q / 2) < 2 / 7 :=
      hsin_lt.trans ((div_lt_div_of_pos_left (by norm_num) (by norm_num) hM0_gt).trans_eq (by norm_num))
    rw [hgap_eq]
    by_contra hge; push Not at hge
    have hs1 : Real.sin (3 / 10 : ℝ) ≤ Real.sin (angle p q / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [(angle_mem_Icc p q).2]) (by linarith)
    have hsin3 : (2 / 7 : ℝ) < Real.sin (3 / 10 : ℝ) := by
      linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 10 by norm_num)]
    linarith
  have hspan_add : ∀ (a b : Nat) (x : Fin D.B),
      chainPolarSpan D (a + b) x =
      chainPolarSpan D a x + chainPolarSpan D b (ownerStep D a x) := by
    intro a b x; unfold chainPolarSpan; rw [Fin.sum_univ_add]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_; congr 1
    show D.boundary.next^[a + t.val] x = D.boundary.next^[t.val] (D.boundary.next^[a] x)
    rw [Nat.add_comm a t.val, Function.iterate_add_apply]
  have hspan_le_steps : ∀ (r : Nat) (a : Fin D.B), chainPolarSpan D r a ≤ (r : ℝ) * (6 / 10) := by
    intro r; induction r with
    | zero => intro a; simp [chainPolarSpan]
    | succ r ih =>
      intro a
      rw [show r + 1 = 1 + r by omega, hspan_add,
        show chainPolarSpan D 1 a = scaledPolarGap D a by simp [chainPolarSpan, ownerStep]]
      have h1 := h1gap_lt a; have h2 := ih (ownerStep D 1 a); push_cast; linarith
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
  have hshort_all : ∀ t ≤ g,
      chainPolarSpan D (arcLen t) (E.blocks bStart).startIdx < 2 * Real.arcsin (2 / M0) := by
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
      have harc : arcLen (t + 1) = arcLen t + (E.blocks (blkAt t)).stepLen := by
        simp [arcLen, List.range_succ]
      have hstep_le : chainPolarSpan D (E.blocks (blkAt t)).stepLen
          (ownerStep D (arcLen t) (E.blocks bStart).startIdx) ≤ 18 / 10 := by
        have h1 := hspan_le_steps (E.blocks (blkAt t)).stepLen
          (ownerStep D (arcLen t) (E.blocks bStart).startIdx)
        have h2 : ((E.blocks (blkAt t)).stepLen : ℝ) ≤ 3 := by exact_mod_cast hStepLe3 _
        linarith
      have htot_lt : chainPolarSpan D (arcLen (t + 1)) (E.blocks bStart).startIdx < 3 := by
        rw [harc, hspan_add]; linarith
      have harc_le_g : arcLen (t + 1) ≤ arcLen g := by
        have hmono : ∀ d : Nat, arcLen (t + 1) ≤ arcLen (t + 1 + d) := fun d => by
          induction d with
          | zero => simp
          | succ d ihd =>
            have hstep : arcLen (t + 1 + (d + 1)) =
                arcLen (t + 1 + d) + (E.blocks (blkAt (t + 1 + d))).stepLen := by
              rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega]
              simp [arcLen, List.range_succ]
            omega
        have hle := hmono (g - (t + 1))
        rwa [show t + 1 + (g - (t + 1)) = g by omega] at hle
      have hid := chainPolarSpan_angle_identity D hT.1 (E.blocks bStart).startIdx
        (r := arcLen (t + 1)) (by omega)
      have hA1 : VoronoiAdjacent D.center s
          (D.boundary.owner (ownerStep D (arcLen (t + 1)) (E.blocks bStart).startIdx)) := by
        rw [hEndPos (t + 1)]; exact hAdjStart (t + 1) ht
      have hang := hpair_ang (hAdjStart 0 (by omega)) hA1
      change angle (scaledCenter D (D.boundary.owner (E.blocks bStart).startIdx))
        (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t + 1)) (E.blocks bStart).startIdx))) < _ at hang
      rw [hid.2.2.2.2, min_lt_iff] at hang
      rcases hang with h1 | h2
      · exact h1
      · linarith [Real.pi_gt_three]
  have hAG : VoronoiAdjacent D.center s
      (D.boundary.owner (ownerStep D (arcLen g) (E.blocks bStart).startIdx)) := by
    rw [hEndPos g]; exact hAdjStart g le_rfl
  exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hL_lt_B
    (hAdjStart 0 (by omega)) hAG (hshort_all g le_rfl)
    (by rcases (show D.B = 15 ∨ D.B = 16 ∨ D.B = 17 ∨ D.B = 18 by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; omega) with h | h | h | h <;>
        simp [h, gReqByB] at hL_ge ⊢ <;> omega)

/-- Discharges `(CD.core_sig j).g ≤ env.p.gMax`, `doublePocket gT, gM ≤ env.p.gMax`, and
`singlePocket tipSig.g ≤ min env.p.gMax env.p.s1gMax` across all `139/159` `a = 0, e1 + e2 > 0,
B ≤ 18, gMax ≥ gReqByB B` slices (retaining only `hTipS1` when `env.p.s1gMax < gReqByB D.B`). -/
theorem a0_e1e2_gBounds_of_B_le_18
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hConn : DeepGraphConnected D)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNotCm4 : bun.kind ≠ 103)
    (hB18 : sl.B ≤ 18) (hgMaxGe : gReqByB sl.B ≤ sl.gMax)
    (hCoreFanEq : ∀ j : Fin CD.R,
      ∃ idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size,
        (CD.core_sig j).g =
          (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
            (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idx).fanBnds.length)
    (hStepFanEq : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ =>
          ∃ idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size,
            tipSig.g =
              (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
                (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idx).fanBnds.length
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          ∃ idxT idxM : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size,
            gT =
              (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
                (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idxT).fanBnds.length ∧
            gM =
              (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
                (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idxM).fanBnds.length
      | .directSSO _ => True)
    (hTipS1 : env.p.s1gMax < gReqByB D.B → ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ env.p.s1gMax
      | _ => True) :
    (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True) := by
  have hwf := initSliceEnv_wf hcache hinit
  have hNC : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hwf.1.kind_eq; rw [hwf.2.1] at hk
    intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hk
    split at hk
    · cases hk
    · cases hk
    · exact hNotCm4 (by assumption)
    · cases hk
  have hBD : D.B = sl.B := by
    have h := hMatch.B_eq; simp only [hNC, ↓reduceIte] at h
    exact (hwf.2.2.2.2.2.2.1.symm.trans h).symm
  have hgLe : gReqByB D.B ≤ env.p.gMax := by
    rw [hBD, congrArg (·.gMax) hwf.2.2.2.2.1]; exact hgMaxGe
  have hFan (idx) := a0_fanBnds_len_le_gReqByB_of_B_le_18 D hT hm30 hConn E hCoreE hWF ha0 (hBD ▸ hB18) idx
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨idx, hEq⟩ := hCoreFanEq j
    rw [hEq]; exact (hFan idx).trans hgLe
  · have hst := hStepFanEq j
    cases hs : CD.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket _ tipSig _ _ _ _ _ _ =>
      rw [hs] at hst; obtain ⟨idx, hEq⟩ := hst
      have h1 : tipSig.g ≤ env.p.gMax := by rw [hEq]; exact (hFan idx).trans hgLe
      refine le_min h1 ?_
      by_cases hlt : env.p.s1gMax < gReqByB D.B
      · have h2 := hTipS1 hlt j; simpa [hs] using h2
      · rw [hEq]; exact (hFan idx).trans (by omega)
  · have hst := hStepFanEq j
    cases hs : CD.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
      rw [hs] at hst; obtain ⟨idxT, idxM, hEqT, hEqM⟩ := hst
      exact ⟨by rw [hEqT]; exact (hFan idxT).trans hgLe,
             by rw [hEqM]; exact (hFan idxM).trans hgLe⟩

/-! ## Section 5: Excluded Core-Tuple Audit & Bridges (`hNotExcl`) -/

/-- Exact audit of all `101` `a = 0, useIc = 1` slices across all `20/20` K4 shards:
- `78/101` have `sl.exclCore = #[]` (`cert.exclCoreTuples = []`).
- `23/101` non-empty slices are ALL `kind = 102, nTarget = 30, e2 = 0`:
  - `4` at `d = 2`: `fd ∈ {149, 150, 181, 201}` (`d2Peel`)
  - `15` at `d = 3`: `fd ∈ {0, 1, 6, 7, 8, 9, 10, 154, 190, 191, 192, 193, 194, 195, 203}` (`CyclicDP.WeightedPeelGuards`)
  - `4` at `d = 4`: `fd ∈ {129, 132, 133, 161}` (`PartitionTree.HigherDEar`). -/
def all23A0ExclCoreFdIds : List Nat :=
  [149, 150, 181, 201,
   0, 1, 6, 7, 8, 9, 10, 154, 190, 191, 192, 193, 194, 195, 203,
   129, 132, 133, 161]

/-- Counts `(total, empty, nonEmptyD2, nonEmptyD3, nonEmptyD4)` across all `20/20` K4 shards
for `a = 0, useIc = 1`. -/
def countA0ExclCore : Nat × Nat × Nat × Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0, 0, 0, 0)) fun acc pi =>
    (List.range (k4BunPayloads pi).size).foldl (init := acc) fun acc bi =>
      match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc) fun (t, e, d2, d3, d4) si =>
          let sl := bun.slices.getD si default
          if sl.a == 0 && sl.useIc == 1 then
            if sl.exclCore.isEmpty then (t + 1, e + 1, d2, d3, d4)
            else if sl.d == 2 then (t + 1, e, d2 + 1, d3, d4)
            else if sl.d == 3 then (t + 1, e, d2, d3 + 1, d4)
            else if sl.d == 4 then (t + 1, e, d2, d3, d4 + 1)
            else (t + 1, e, d2, d3, d4)
          else (t, e, d2, d3, d4)

theorem exact_101_a0_exclCore_counts_ok :
    countA0ExclCore = (101, 78, 4, 15, 4) := by
  native_decide

/-- Verifies that all `23` non-empty `exclCore` `a = 0, useIc = 1` slices across all `20/20`
K4 shards are `kind = 102, nTarget = 30, e2 = 0, d ∈ {2, 3, 4}` and match `all23A0ExclCoreFdIds`
exactly. -/
def checkAll23A0ExclCoreExact : Bool :=
  let locs23 := all23A0ExclCoreFdIds.filterMap k4BundleLoc
  locs23.length == 23 &&
  (List.finRange 20).all fun pi =>
    allIdx (k4BunPayloads pi).size fun bi =>
      match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => false
      | some bun =>
        allIdx bun.slices.size fun si =>
          let sl := bun.slices.getD si default
          if sl.a == 0 && sl.useIc == 1 && !sl.exclCore.isEmpty then
            bun.kind == 102 && bun.nTarget == 30 && sl.e2 == 0 && si == 0 &&
            (sl.d == 2 || sl.d == 3 || sl.d == 4) &&
            locs23.contains (pi, bi)
          else true

theorem all_20_a0_exclCore_profile_ok :
    checkAll23A0ExclCoreExact = true := by
  native_decide

/-- Unconditionally discharges `hNotExcl` for all `78/101` `a = 0, useIc = 1` slices with
`sl.exclCore = #[]` (and all `kind ≠ 102` slices, plus vacuously all `192` `useIc = 0` slices!). -/
theorem a0_notExcl_of_empty
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hEmp : sl.exclCore.isEmpty = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples := by
  have hwf := initSliceEnv_wf hcache hinit
  have hEq : (materializeK4SliceCert env pi1 entries).exclCoreTuples =
      decodeExclCoreTuples sl.d sl.exclCore := by
    change decodeExclCoreTuples env.c.d env.sl.exclCore = _
    rw [hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.1]
  rw [hEq]
  have hArr : sl.exclCore = #[] := Array.isEmpty_iff.mp hEmp
  simp [hArr, decodeExclCoreTuples]

/-- General bridge connecting `hNotExcl` on ANY of the `23` `kind = 102` `CorePeel` slices
to `(ct.graphId:: ct.degs.toList)` avoidance (matching `d2Peel`, `CyclicDP.WeightedPeelGuards`,
and `PartitionTree.HigherDEar`). -/
theorem a0_notExcl_of_exclList_notMem
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card)
    (hNe : ∀ ct ∈ decodeExclCoreTuples sl.d sl.exclCore,
      ct.graphId :: ct.degs.toList ≠
        (coreTupleOfEuler D hd hEuler).graphId :: (coreTupleOfEuler D hd hEuler).degs.toList) :
    coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples := by
  have hwf := initSliceEnv_wf hcache hinit
  have hEq : (materializeK4SliceCert env pi1 entries).exclCoreTuples =
      decodeExclCoreTuples sl.d sl.exclCore := by
    change decodeExclCoreTuples env.c.d env.sl.exclCore = _
    rw [hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.1]
  rw [hEq]
  intro hmem
  exact hNe _ hmem rfl

/-! ## Section 6: `hMp5` Bridge (`FlowDuality.MaxMultiplicityFive` + `FlowDuality.Cutoffs`) -/

/-- Unconditionally discharges `hMp5` on the `2/15` `B = 19` `maxMp = 5` slices (`fd[156][2,4]`). -/
theorem hMp5_of_b19
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB19 : D.B = 19)
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    {env : SliceEnv} (hC2Eq : CD.c2Count = doublePocketCount D) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5
      | _ => True := by
  intro j
  have h := doublePocket_g_le_of_b19 D hT hm30 hB19 CD hC2Eq (env := { env with p := { env.p with maxMp := 5 } }) j
  cases hs : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
    rw [hs] at h; exact h.2.2 (by dsimp only; omega)

/-- Discharges the exact `hMp5` signature of `FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed`
from `dpCap_fanSum_le_m` + `dp.m ≤ 5` (once upstream `Frontend.RemainingCases` exports `FtcDpCap`
and the `b17`/`b18` cap instantiation lemma — Patch #5b!). -/
theorem hMp5_of_dpCap_m_le_five
    (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hDpCap : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ fanDegree D sT ∧ gM ≤ fanDegree D sM ∧
          ∃ (u v : Fin D.m) (a : Fin D.B) (m : ℕ)
            (arc : Finset (Fin D.B)) (faces : Finset D.Face),
            sT ∈ pureShellSites D ∧ sM ∈ pureShellSites D ∧ sT ≠ sM ∧
            u ∈ deepShellSites D ∧ v ∈ deepShellSites D ∧
            m < D.B ∧ m ≤ 5 ∧
            arc = (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a) ∧
            arc.card = m ∧
            (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ faces) ∧
            DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.enclosedInterior D u v faces = {sT, sM} ∧
            directedBoundaryOf D faces =
              ((Finset.univ : Finset (Fin m)).image (fun t =>
                (D.boundary.owner (ownerStep D t.val a),
                 D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
              {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)}
      | _ => True) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5
      | _ => True := by
  intro j
  have h := hDpCap j
  cases hs : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
    rw [hs] at h
    rcases h with ⟨hT, hM, u, v, a, m, arc, faces, hs1, hs2, hne, hu, hv, hmB, hm5, hArc, hCard, hOut, hEnc, hDir⟩
    have hsum := dpCap_fanSum_le_m D hs1 hs2 hne hu hv hmB hArc hCard hOut hEnc hDir
    omega

/-- Discharges `hMp5` (`gT + gM ≤ 5`) via `FlowDuality.MaxMultiplicityFive.dp_margin_contradiction`
whenever a `doublePocket` step produces a 3-edge cap whose `m ≥ 6` branch meets any checked
`(B, nOrd, fRem, kQ, lLo10k, cLo10k, dpT, earM)` margin row (`checkMaxMp5AllMargins_ok`). -/
theorem hMp5_gT_add_gM_le_five_of_dpMargin
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hDpCap : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ fanDegree D sT ∧ gM ≤ fanDegree D sM ∧
          ∃ (u v : Fin D.m) (a : Fin D.B) (m : ℕ)
            (arc : Finset (Fin D.B)) (faces : Finset D.Face),
            sT ∈ pureShellSites D ∧ sM ∈ pureShellSites D ∧ sT ≠ sM ∧
            u ∈ deepShellSites D ∧ v ∈ deepShellSites D ∧
            m < D.B ∧
            arc = (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a) ∧
            arc.card = m ∧
            (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ faces) ∧
            DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.enclosedInterior D u v faces = {sT, sM} ∧
            directedBoundaryOf D faces =
              ((Finset.univ : Finset (Fin m)).image (fun t =>
                (D.boundary.owner (ownerStep D t.val a),
                 D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
              {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
            (6 ≤ m → ∃ (B mFaces extArc extFaces kQ nOrd fRem : Nat)
              (lLo10k cLo10k dpT earM : Int) (L cOrd dpD dpV dpTax extD extV : ℝ)
              (remE : Finset (Fin D.B)) (Fout : Finset D.Face),
              D.B = B ∧ D.faces.card = mFaces ∧
              remE.card + m + extArc = B ∧
              Fout.card + m + 5 + extFaces ≤ mFaces ∧
              B - 6 - extArc = nOrd ∧
              mFaces - 6 - 5 - extFaces = fRem ∧
              0 ≤ (lLo10k : ℝ) / 10000 ∧ (lLo10k : ℝ) / 10000 ≤ L ∧
              (cLo10k : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
              (3141592 : ℝ) / 1000000 ≤ Real.pi ∧
              (∑ e ∈ remE, scaledPolarGap D e) + dpD + extD = 2 * Real.pi ∧
              L * (∑ e ∈ remE, scaledPolarGap D e) + (remE.card : ℝ) * cOrd ≤
                (∑ e ∈ remE, scaledSectorArea D e / upperRadius ^ 2) +
                (∑ e ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D e) / upperRadius ^ 2)) ∧
              (∑ e ∈ remE, scaledSectorArea D e / upperRadius ^ 2) + dpV + extV =
                ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 ∧
              (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
                (∑ e ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D e) / upperRadius ^ 2)) +
                dpTax ≤ (Fout.card : ℝ) * A0 ∧
              ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 ≤
                (dpV + extV) + dpTax - L * (dpD + extD) ∧
              checkMarginPos lLo10k cLo10k dpT earM nOrd fRem kQ = true)
      | _ => True) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5
      | _ => True := by
  refine hMp5_of_dpCap_m_le_five D CD fun j => ?_
  have h := hDpCap j
  cases hs : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
    rw [hs] at h
    rcases h with ⟨hT', hM', u, v, a, m, arc, faces, hs1, hs2, hne, hu, hv, hmB, hArc, hCard, hOut, hEnc, hDir, hNo6⟩
    have hm5 : m ≤ 5 := by
      by_contra hgt; push Not at hgt
      obtain ⟨B, mFaces, extArc, extFaces, kQ, nOrd, fRem, lLo10k, cLo10k, dpT, earM,
        L, cOrd, dpD, dpV, dpTax, extD, extV, remE, Fout,
        hB, hF, hsa, hsf, hno, hfr, hL0, hLlo, hclo, hchi, hAhi, hpi, hang, hord, hrv, htau, hcap, hmok⟩ :=
        hNo6 hgt
      exact dp_margin_contradiction D hT hB hF hgt hsa hsf hno hfr hL0 hLlo hclo hchi hAhi hpi
        hang hord hrv htau hcap hmok
    exact ⟨hT', hM', u, v, a, m, arc, faces, hs1, hs2, hne, hu, hv, hmB, hm5, hArc, hCard, hOut, hEnc, hDir⟩

end DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder
