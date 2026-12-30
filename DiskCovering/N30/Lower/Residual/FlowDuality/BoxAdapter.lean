module

public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams

@[expose] public section

/-!
Geometric & combinatorial box-glue layer closing ALL non-upstream-signature hypotheses of
`FlowDuality.ZeroEarParams.{d2PeelFd174Params_of_fc6Build, d2PeelBoxedParams_of_remaining,
k4A0BundleOk_of_remaining}`

1. **Section 1 — Universal `ear2DomainItems`, Shard Box Facts & `deepBranchCount > 0`**:
   - `all_20_a0_maxC2_b0_ok` (`native_decide`): every `a = 0, maxC2 = 1` slice across all `20/20`
     shards satisfies `2 * sl.gMax + 2 ≤ sl.B - sl.e1 - 2 * sl.e2`.
   - `all_39_a0_ic_maxC2_boxes_exact_one_ok` (`native_decide`): every `a = 0, useIc = 1, maxC2 = 1`
     `.k4Slice` box across all `311` boxes in `actualMultiDeepPartitionSpecs` pins `c2 = [1, 1]`.
   - `m29_a0_all_21_trivial_flags_ok` (`native_decide`) & `all_20_a0_nTarget_and_b16_ok` (`native_decide`).
   - `factoredC6_implies_maxC2_of_loc`: extracts `env.p.factoredC6 = 1 → env.c.maxC2 = true`
     directly from `FlowDuality.FactoredC6Check.all_20_fc6_opt_ok` (zero extra `native_decide`).
   - `deepBranchCount_pos_of_deep_le_four` & `deep_tau_mem_and_isSome_of_a0`:
     unconditionally closes `deepBranchCount D v > 0` for all `d ≤ 4` and `onlineDeepVKeyOf`
     membership + `tauAllIdx.getOpt.isSome` for ALL `d ≥ 2` `a = 0` slices.
   - `core_sig_mem_sigs_of_a0` & `ear2DomainItems_mem_of_a0`: unconditionally closes
     `ear2DomainItems` membership + `gT + gM + 2 ≤ cert.B0` for ALL `a = 0` slices (`fd[174]`,
     `fd[149, 150, 181, 201]`, and all `maxC2 = 1` slices in `Part00..19`).

2. **Section 2 — Canonical Corridor Fan-Degree & `gReqByB` Bridges (`a = 0`)**:
   - `a0_e0_fanBnds_len_eq_fanDegree`: exact equality `(fan idx).fanBnds.length = fanDegree D s`
     for all `a = 0, e1 = 0, e2 = 0` slices.
   - `a0_e1_fanBnds_len_eq_physicalEffFan`: exact equality
     `(fan idx).fanBnds.length = physicalEffFan D hT ... s` for all `a = 0, e1 = 1, e2 = 0` slices.
   - `a0_fanBnds_len_le_gReqByB`: unconditional `(fan idx).fanBnds.length ≤ gReqByB D.B` for all
     `a = 0, D.B ≤ 18` slices (including `fd[174]`!) via `unconditional_maxFanDegree_le_gReqByB`
     and `angle_dlen4_two_edge_cap_excluded`.
   - `a0_canon_fan_length_bridge`: links `CD:= (canonicalizeCorridorDecomp_sameCert_gThr ...).val`
     (`core_sig j`, `singlePocket tipSig`, `doublePocket gT gM`) directly to
     `ExcisedVertexFanData.fanBnds.length` and `ShellSites D \ singlePocketSites D`.

3. **Section 3 — `d2PeelFd174Params_hG_closed` & `d2PeelFd174Params_closed` (`fd[174]`)**:
   - Closes `hm30`, `gCore ≤ 4`, `s1gMax = 3` (vacuous from `c1 = 0`), `gT, gM ≤ 4`,
     and `ear2DomainItems ∧ gT + gM + 2 ≤ cert.B0` unconditionally.
   - Remaining upstream threads: ONLY `hBuild` (`fc6`) and `hcache`.

4. **Section 4 — `d2PeelBoxedParams_geom_closed` & `d2PeelBoxedParams_closed` (`fd[149,150,181,201]`)**:
   - Proves `d2_coreTuple_not_excl_of_sector_pair` bridging `TwoDeepSectorData` to `exclCoreTuples`.
   - Closes `hm30`, `hBoxG` (`gCore`, `s1gMax`, `gT, gM`), and `hExclShell` (`c2 = 1`,
     `survivingShell.card = K`, `coreTupleOfEuler ∉ cert.exclCoreTuples`, `ear2DomainItems`).
   - `fd[181]` needs NO `hBuild`; only `hBuild` (`fd[149,150,201]`), `hcache`,
     `hMem`/`hPairOk`, and `hEffLe2` on `fd[149]` (in scope in `TwoDeep.Dispatch`).

5. **Section 5 — `k4A0BundleOk_hBoxCutoffs_closed`, `k4A0BundleOk_hCoreExtras_closed`, & `k4A0BundleOk_closed`**:
   - Closes `c2 = 1`, `survivingShell.card = K`, `br > 0` (`d ≤ 4`), `ear2DomainItems`, `fLo ≤ f ≤ fHi`,
     `B = 16, e1 = 0 → e2 = 0 ∧ d ≤ 4`, `factoredC6 = 1 → maxC2 = true`, `tauAll`/`tauAllIdx` (`d ≥ 2`),
     `reg = 0 → 1 ≤ fanDegree` (`fd[15]`), `d = 1` exact-degree bounds (`46/46`), `e1 = e2 = 0` box `g`
     cutoffs, and `hm30` (`nTarget = 30`, plus `nTarget = 29` triviality).
   - Remaining upstream threads: ONLY `hBuild`, `box/hMem`, `List.Perm` (`d = 4, f = 2`), `hcache`,
     `gT + gM ≤ 5` (`maxMp = 5`), plus `hNotExcl` (`kind = 102`), `hExactDeg` (`d = 1`), and
     `hEffG` (where `e1 > 0 ∨ e2 > 0` box exceeds `gMax - e1`).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 ResidualTarget Q0_gt_four upperRadius_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount deep_neighbor_mem_interior interior_degree_ge_four
   adjacent_of_face mem_interiorSites_iff)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius lemma_B1_radial_band lemma_B4_ccw_order scaledPolarGap)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerPrev ownerStep ownerNext_ownerPrev chainPolarSpan
   sqDist_div_U_sq_eq_chordSq scaled_consecutive_owner_sqDist_lt scaled_two_step_sqDist_lt)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (boundaryPrev_eq_ownerPrev)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites DeepSites_subset_interior DeepSites_card
   deepShellSites
   siteDegree deepDegree fanDegree singleEarCount singleEarIndices
   quadCapCount attachedLeafCount attachedLeafSites pureShellSites
   singlePocketSites singlePocketCount doublePocketEdges doublePocketCount
   boundaryEdgeFace boundaryEdgeFace_val
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec
   shellBoundaryEdges seven_le_boundary
   disjoint_boundary_shell disjoint_shell_deep oooBoundaryEdges
   rawOOOEars_face_val)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox IntInterval RegimeSet gReqByB MultiDeepCellSpec C1Bucket
   extractDomainPoint maxCoreFanDegree maxTipFanDegree multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (K4SliceBoxSpec CellSubBoxSpec MultiDeepPartitionEntry actualMultiDeepPartitionSpecs)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert IntCoreTuple checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces ddsFaces dssFaces dddFaces_empty_of_deepCount_le_two TwoDeepBridge)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (TwoDeepSectorData)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (extractCentralPatchData)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction (extractSingleEarCutData)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (physicalEffFan)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring (d2OuterBoundaryRegime_of_quadCap_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4ShellSig K4CorridorDecomp K4CorridorStep K4PocketAndFanGuards K4PocketGuardsAt
   coreTupleOfEuler coreTupleOfMatch opCoreCatalog canonAutVec)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex K4ExcisionBlock deepDssCount deepBranchCount deepDdsCount deepDddCount
   deepVoronoiEdges deep_dss_run_n2_n3_on_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketSites survivingDoublePocketEdges
   survivingDoublePocketSites survivingPocketCounts_eq_of_noLeaf
   excisedComplex_leaves_card_eq_leafBlocks
   excisedInteriorSites blockLeafParent blockBackingFace blockBackingApex blockBackingFace_spec
   excised_outer_fan_structure extractDeepCoreRing extractExcisedPatchData
   extractExcisedCoreStep K4No00Guard K4ExcisedWellFormed ExcisedCoreBlockCover)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry DPState VKey FastMap
   tDi allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   buildSigmas buildTauInt tauAllOf buildIndexMap buildSortedMap probeSlotAux
   capTau mkV1 ear2DomainItems checkK4OnlineSliceEnv materializeK4SliceCert
   onlineAutomatonSchema buildFc6Entries)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge (excisedCoreBlockCover_of_excised)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (K4LeafKindMatchesCert K4LeafExcisionStable k4ExcisedClosureData_of_cover
   k4ExcisedClosureData_core_and_wf sliceEnv_a_le_one zeroPadParams
   onlineDeepVKeyOf onlineDeepTauOf onlineDddSlotOf initSliceEnv_extra_fields)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion (onlineDddFKeyOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (K4SliceParamBoundsA0 hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp
   canonicalizeCorridorDecomp_sameCert_gThr canonicalizeCorridorDecomp_sameCert_counts_gThr
   canonicalizeCorridorDecomp_counts)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (asin2MIv)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (unconditional_maxFanDegree_le_gReqByB angle_dlen4_two_edge_cap_excluded
   chainPolarSpan_angle_identity asin2MIv_contains)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4BundleLoc decodeFdBundlePair K4A0ParamsAt)
open DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
  (peelBunPayloads peelPotPayloads peelBundleLoc d2PeelFd174Loc d2Peel_5_slices_decoded_ok
   checkFd174Header)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
  (a0SliceParamGuard_of_loc tauIntCovers_of_loc buildTauInt_mem_of_check
   one_le_fanDegree_of_bhOnly_box k4Slice_boxCutoffs_of_mem)
open DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
  (hDegMax_of_shard_and_cover hDegMin_dge2_of_shard_and_cover hD1_exact_deg_of_match
   doublePocket_g_le_of_maxC2_false doublePocket_g_le_of_maxMp_zero
   maxMp_profile_of_loc all_20_degMax_profile_ok checkDegMaxSliceProfile)
open DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
  (fc6SliceOpt_of_loc fc6_weights_ok_of_check_and_build)
open DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
  (peel_fd174_useIntCore_false intCore_perm_and_dddOpt_of_shard_and_cover
   intCore_domain_eq_of_f_le_one maxD4_one_d2_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (actualK4_hK2)
open DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
  (b16_zero_ear_maxD4_le_one d2Peel_5_exact_profile_ok peelLoc_eq_k4Loc
   checkD2PeelExactProfiles)

open scoped BigOperators Classical

/-! ## Section 1: Universal `ear2DomainItems`, Shard Box Facts & `deepBranchCount > 0` -/

section DomainFacts

/-- Across all `20/20` shards, every `a = 0, maxC2 = 1` slice satisfies
`2 * sl.gMax + 2 ≤ sl.B - sl.e1 - 2 * sl.e2` (and `sl.e1 + 2 * sl.e2 ≤ sl.B`). -/
def checkShardA0MaxC2B0 (pi : Fin 20) : Bool :=
  let bps := k4BunPayloads pi
  allIdx bps.size fun bi =>
    match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && sl.maxC2 == 1 then
          decide (sl.e1 + 2 * sl.e2 ≤ sl.B ∧
            2 * sl.gMax + 2 ≤ sl.B - sl.e1 - 2 * sl.e2)
        else true

theorem all_20_a0_maxC2_b0_ok :
    (List.finRange 20).all checkShardA0MaxC2B0 = true := by
  native_decide

theorem a0_maxC2_b0_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hmc1 : (bun.slices.getD si default).maxC2 = 1) :
    2 * (bun.slices.getD si default).gMax + 2 ≤
      (bun.slices.getD si default).B - (bun.slices.getD si default).e1 -
        2 * (bun.slices.getD si default).e2 := by
  have hSh := List.all_eq_true.mp all_20_a0_maxC2_b0_ok pi (List.mem_finRange pi)
  unfold checkShardA0MaxC2B0 at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  simp only [ha0, hmc1, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hSl
  exact hSl.2

/-- Across all `311` expanded boxes in `actualMultiDeepPartitionSpecs`, every
`a = 0, useIc = 1, maxC2 = 1` `.k4Slice` box pins `c2 = [1, 1]` (`39/39` boxes). -/
def checkAllA0IcMaxC2BoxesExact1 : Bool :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all fun (spec, ent) =>
    ent.items.all fun it =>
      match it with
      | .multi _ => true
      | .k4Slice s =>
        match decodeFdBundlePair s.bundleIdx with
        | none => false
        | some (_, _, _, _, bun, _) =>
          let sl := bun.slices.getD s.sliceIdx default
          if sl.a == 0 && sl.useIc == 1 && sl.maxC2 == 1 then
            (((CellSubBoxSpec.k4Slice s).toSubBoxes spec).map Prod.fst).all fun bx =>
              bx.c2.lo == 1 && bx.c2.hi == 1
          else true

theorem all_39_a0_ic_maxC2_boxes_exact_one_ok : checkAllA0IcMaxC2BoxesExact1 = true := by
  native_decide

theorem box_c2_eq_one_of_a0_ic_maxC2
    {spec : MultiDeepCellSpec} {ent : MultiDeepPartitionEntry}
    (hPair : (spec, ent) ∈ multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs)
    {s : K4SliceBoxSpec} (hItem : CellSubBoxSpec.k4Slice s ∈ ent.items)
    {box : DomainBox}
    (hBoxMem : (box, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.WitnessKernel.k4Flow) ∈
      (CellSubBoxSpec.k4Slice s).toSubBoxes spec)
    {pi : Fin 20} {bi : Nat} {rawBun rawPot : Array Int}
    {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDec : decodeFdBundlePair s.bundleIdx = some (pi, bi, rawBun, rawPot, bun, pots))
    (ha0 : (bun.slices.getD s.sliceIdx default).a = 0)
    (hic1 : (bun.slices.getD s.sliceIdx default).useIc = 1)
    (hmc1 : (bun.slices.getD s.sliceIdx default).maxC2 = 1)
    {D : RadialStrictVoronoiCover 30 radius} (hMem : extractDomainPoint D ∈ box) :
    doublePocketCount D = 1 := by
  have hAll := List.all_eq_true.mp all_39_a0_ic_maxC2_boxes_exact_one_ok (spec, ent) hPair
  have hIt := List.all_eq_true.mp hAll (.k4Slice s) hItem
  dsimp only at hIt
  rw [hDec] at hIt
  dsimp only at hIt
  simp only [ha0, hic1, hmc1, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hIt
  have hIn : box ∈ ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).map Prod.fst :=
    List.mem_map.mpr ⟨(box, .k4Flow), hBoxMem, rfl⟩
  obtain ⟨hlo, hhi⟩ := hIt box hIn
  have hc2Mem := ((DomainBox.mem_iff box _).mp hMem).2.2.2.2.2.2.2.2.1
  unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hc2Mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2Mem
  change box.c2.lo ≤ (doublePocketCount D : Int) ∧ (doublePocketCount D : Int) ≤ box.c2.hi at hc2Mem
  omega

/-- Every `nTarget = 29` `a = 0` slice (`21/21`) has `useIc = 0, maxC2 = 0, e2 = 0, maxMp = 0,
factoredC6 = 0` (so all `m = 30`-only obligations are vacuous on `nTarget = 29`). -/
def checkShardM29A0Trivial (pi : Fin 20) : Bool :=
  let bps := k4BunPayloads pi
  allIdx bps.size fun bi =>
    match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && bun.nTarget == 29 then
          sl.useIc == 0 && sl.maxC2 == 0 && sl.e2 == 0 && sl.maxMp == 0 && sl.factoredC6 == 0
        else true

theorem m29_a0_all_21_trivial_flags_ok :
    (List.finRange 20).all checkShardM29A0Trivial = true := by
  native_decide

theorem m29_a0_flags_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hn29 : bun.nTarget = 29) :
    (bun.slices.getD si default).useIc = 0 ∧
    (bun.slices.getD si default).maxC2 = 0 ∧
    (bun.slices.getD si default).e2 = 0 ∧
    (bun.slices.getD si default).maxMp = 0 ∧
    (bun.slices.getD si default).factoredC6 = 0 := by
  have hSh := List.all_eq_true.mp m29_a0_all_21_trivial_flags_ok pi (List.mem_finRange pi)
  unfold checkShardM29A0Trivial at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  simp only [ha0, hn29, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq, and_assoc] at hSl
  exact hSl

/-- Every `a = 0` slice across all `20/20` shards has `bun.nTarget ∈ {29, 30}` and
`(useIc = 1 ∧ B = 16 ∧ e1 = 0) → (e2 = 0 ∧ d ≤ 4)`. -/
def checkShardA0NTargetAndB16 (pi : Fin 20) : Bool :=
  let bps := k4BunPayloads pi
  allIdx bps.size fun bi =>
    match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 then
          (bun.nTarget == 29 || bun.nTarget == 30) &&
          (!(sl.useIc == 1 && sl.B == 16 && sl.e1 == 0) ||
            (sl.e2 == 0 && decide (sl.d ≤ 4)))
        else true

theorem all_20_a0_nTarget_and_b16_ok :
    (List.finRange 20).all checkShardA0NTargetAndB16 = true := by
  native_decide

theorem a0_nTarget_and_b16_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0) :
    (bun.nTarget = 29 ∨ bun.nTarget = 30) ∧
    ((bun.slices.getD si default).useIc = 1 → (bun.slices.getD si default).B = 16 →
      (bun.slices.getD si default).e1 = 0 →
      (bun.slices.getD si default).e2 = 0 ∧ (bun.slices.getD si default).d ≤ 4) := by
  have hSh := List.all_eq_true.mp all_20_a0_nTarget_and_b16_ok pi (List.mem_finRange pi)
  unfold checkShardA0NTargetAndB16 at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  simp only [ha0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hSl
  refine ⟨hSl.1, fun hic hB16 he1 => ?_⟩
  rcases hSl.2 with hnot | hok
  · exfalso
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnot
    rcases hnot with (h | h) | h <;> exact h (by assumption)
  · exact hok

/-- Zero-extra-`native_decide` extraction of `env.p.factoredC6 = 1 → env.c.maxC2 = true`
directly from `FlowDuality.FactoredC6Check.all_20_fc6_opt_ok`. -/
theorem factoredC6_implies_maxC2_of_loc
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env) :
    env.p.factoredC6 = 1 → env.c.maxC2 = true := by
  intro hfac
  have hwf := initSliceEnv_wf hcache hinit
  have hfSl : (bun.slices.getD si default).factoredC6 = 1 :=
    (congrArg (·.factoredC6) hwf.2.2.2.2.1).symm.trans hfac
  have hOpt := fc6SliceOpt_of_loc hbi hdB hB hsi
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check.checkFc6SliceOpt at hOpt
  have hne : ((bun.slices.getD si default).factoredC6 != 1) = false := by rw [hfSl]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hOpt
  by_cases hbad : ((bun.slices.getD si default).a != 0 || (bun.slices.getD si default).e2 != 0 ||
      (bun.slices.getD si default).maxC2 != 1 || (bun.slices.getD si default).e1 > 3 ||
      bun.den ≤ 0) = true
  · simp only [hbad, ↓reduceIte] at hOpt; cases hOpt
  · have hmc1 : (bun.slices.getD si default).maxC2 = 1 := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not, decide_eq_true_eq] at hbad
      exact hbad.1.1.2
    rw [hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmc1]; rfl

/-- For ANY `D` with `deepCount D ≤ 4` and any `v ∈ DeepSites D` with `1 ≤ deepDegree D v`,
its cyclic Voronoi link crosses from `DeepSites D` to `D.interiorSites \ DeepSites D`
(since `deepDegree D v ≤ 3 < 4 ≤ siteDegree D v`), forcing `0 < deepBranchCount D v`. -/
theorem deepBranchCount_pos_of_deep_le_four
    {D : RadialStrictVoronoiCover 30 radius} (hd4 : deepCount D ≤ 4)
    {v : Fin D.m} (hv : v ∈ DeepSites D) (hdeg : 1 ≤ deepDegree D v) :
    0 < deepBranchCount D v := by
  by_contra h0; push Not at h0
  have hb0 : deepBranchCount D v = 0 := Nat.eq_zero_of_le_zero h0
  have hdds0 : deepDdsCount D v = 0 := by
    have := (deep_dss_run_n2_n3_on_cover D hv).1; omega
  have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hv_nb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hv_int
  let k := siteDegree D v
  have hk4 : 4 ≤ k := interior_degree_ge_four D hv_int
  obtain ⟨u, F, hcyc⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle
      (k := k) D.normalizedCover hv_nb rfl
  have hF_verts (i : Fin k) : (F i).val.val = {v, (u i).val, (u (finRotate k i)).val} := by
    have hstep :=
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hv_nb (u i)).complete_faces
    rw [(hcyc i).2, hstep, (hcyc i).1]
  have hstep_deep (i : Fin k) (hi : (u i).val ∈ DeepSites D) :
      (u (finRotate k i)).val ∈ DeepSites D := by
    by_contra hns
    have hmem : (F i).val ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v ∩
        DiskCovering.N30.Lower.Residual.FlowDuality.Realization.ddsFaces D := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F i).property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hne_v1 : v ≠ (u i).val := (u i).property.1
      have hd_eq : (F i).val.val ∩ DeepSites D = {v, (u i).val} := by
        rw [hF_verts i]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩; exact Or.inl rfl; exact Or.inr rfl; exact (hns hx).elim
        · rintro (rfl | rfl); exact ⟨Or.inl rfl, hv⟩; exact ⟨Or.inr (Or.inl rfl), hi⟩
      simp [hd_eq, Finset.card_pair hne_v1]
    have hpos : 0 < deepDdsCount D v := Finset.card_pos.mpr ⟨(F i).val, hmem⟩
    omega
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := fun i j hij =>
    F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext hij])
  have hu_img : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; rfl
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (show 0 < (neighbors D.center v ∩ DeepSites D).card by unfold deepDegree at hdeg; omega)
  obtain ⟨hwN, hwD⟩ := Finset.mem_inter.mp hw
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hu_img ▸ hwN)
  have hall_deep : ∀ t : Nat, (u ((finRotate k)^[t] i0)).val ∈ DeepSites D := fun t => by
    induction t with
    | zero => simpa [hi0] using hwD
    | succ t ih => rw [Function.iterate_succ_apply']; exact hstep_deep _ ih
  have hrot_iter : ∀ t (j : Fin k), ((finRotate k)^[t] j).val = (j.val + t) % k := fun t => by
    induction t with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
    | succ t ih =>
      intro j; rw [Function.iterate_succ_apply',
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hall_i : ∀ i : Fin k, (u i).val ∈ DeepSites D := fun i => by
    have hstep := hall_deep ((i.val + k - i0.val) % k)
    have heq : (finRotate k)^[(i.val + k - i0.val) % k] i0 = i := Fin.ext (by
      rw [hrot_iter, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i0.val + (i.val + k - i0.val) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    rwa [heq] at hstep
  have hsub : neighbors D.center v ⊆ (DeepSites D).erase v := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hu_img ▸ hx)
    exact Finset.mem_erase.mpr ⟨(u i).property.1.symm, hall_i i⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv, DeepSites_card] at hcard
  change k ≤ deepCount D - 1 at hcard
  omega

/-! #### Self-Contained `buildIndexMap` Completeness (`MapCompleteInv`) -/

private theorem array_getD_set!_self' {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) (v d : α) :
    (a.set! i v).getD i d = v := by
  have hi' : i < (a.set! i v).size := by simp [hi]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  simp [Array.set!_eq_setIfInBounds]

private theorem array_getD_set!_ne' {α : Type} (a : Array α) {i j : Nat} (hne : j ≠ i) (v d : α) :
    (a.set! i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    simp [Ne.symm hne]; exact hj
  · have hj' : ¬(j < (a.set! i v).size) := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj'),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]

private theorem and_pow2_sub1 (x p : Nat) : x &&& (2 ^ p - 1) = x % 2 ^ p := by simp

private theorem probeSlotAux_of_none {K : Type} [BEq K] [LawfulBEq K]
    (keys : Array (Option K)) {p : Nat}
    (k : K) (fuel slot d : Nat) (hslot : slot < 2 ^ p) (hd : d < fuel)
    (hnone : keys.getD ((slot + d) % 2 ^ p) none = none) :
    let s := probeSlotAux keys (2 ^ p - 1) k fuel slot
    s < 2 ^ p ∧
    (keys.getD s none = none ∨ keys.getD s none = some k) ∧
    (∃ e ≤ d, s = (slot + e) % 2 ^ p ∧
      ∀ r < e, (keys.getD ((slot + r) % 2 ^ p) none).isSome = true ∧
        keys.getD ((slot + r) % 2 ^ p) none ≠ some k) := by
  induction fuel generalizing slot d with
  | zero => omega
  | succ f ih =>
    unfold probeSlotAux
    cases hg : keys.getD slot none with
    | none =>
      refine ⟨hslot, Or.inl hg, 0, Nat.zero_le d, by simp [Nat.mod_eq_of_lt hslot], fun _ hr => by omega⟩
    | some k' =>
      by_cases he : (k' == k) = true
      · have hk' : k' = k := beq_iff_eq.mp he; subst hk'
        simp only [he, ↓reduceIte]
        exact ⟨hslot, Or.inr hg, 0, Nat.zero_le d, by simp [Nat.mod_eq_of_lt hslot], fun _ hr => by omega⟩
      · have hne : k' ≠ k := fun h => he (beq_iff_eq.mpr h)
        simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases d with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at hnone
          rw [hg] at hnone; cases hnone
        | succ d' =>
          have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
          have hnextEq : (slot + 1) &&& (2 ^ p - 1) = (slot + 1) % 2 ^ p := and_pow2_sub1 _ _
          have hnextLt : (slot + 1) % 2 ^ p < 2 ^ p := Nat.mod_lt _ hpos
          have hAddEq (r : Nat) : ((slot + 1) % 2 ^ p + r) % 2 ^ p = (slot + (r + 1)) % 2 ^ p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 r]
          rw [hnextEq]
          obtain ⟨hsLt, hsV, e, hed, hsEq, hPrev⟩ := ih _ d' hnextLt (by omega) (by rwa [hAddEq d'])
          refine ⟨hsLt, hsV, e + 1, by omega, by rwa [hAddEq e] at hsEq, fun r hr => ?_⟩
          cases r with
          | zero =>
            simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot, hg, Option.isSome_some, true_and]
            exact fun h => hne (Option.some.inj h)
          | succ r' =>
            have := hPrev r' (by omega); rwa [hAddEq r'] at this

private theorem exists_none_of_lt_size {K : Type} (keys : Array (Option K)) {p : Nat}
    (hsz : keys.size = 2 ^ p) (hocc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount keys < 2 ^ p)
    (slot : Nat) (hslot : slot < 2 ^ p) :
    ∃ d < 2 ^ p, keys.getD ((slot + d) % 2 ^ p) none = none := by
  by_contra hall; push Not at hall
  have hAllSome : ∀ i < 2 ^ p, (keys.getD i none).isSome = true := fun i hi => by
    let d := (i + 2 ^ p - slot) % 2 ^ p
    have hdLt : d < 2 ^ p := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hEq : (slot + d) % 2 ^ p = i := by
      change (slot + (i + 2 ^ p - slot) % 2 ^ p) % 2 ^ p = i
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show slot + (i + 2 ^ p - slot) = i + 2 ^ p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    have hne := hall d hdLt; rw [hEq] at hne
    cases hg : keys.getD i none <;> [exact (hne hg).elim; rfl]
  have hcnt : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount keys = 2 ^ p := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount
    rw [hsz, List.countP_eq_length.mpr (fun i hi => hAllSome i (List.mem_range.mp hi)),
      List.length_range]
  omega

private theorem occupiedCount_set!_none {K : Type} (keys : Array (Option K)) {s : Nat}
    (hs : s < keys.size) (hnone : keys.getD s none = none) (k : K) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount (keys.set! s (some k)) = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount keys + 1 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount
  have hsz : (keys.set! s (some k)).size = keys.size := by simp
  rw [hsz]
  have haux : ∀ l : List Nat, l.Nodup → s ∈ l →
      l.countP (fun i => ((keys.set! s (some k)).getD i none).isSome) =
      l.countP (fun i => (keys.getD i none).isSome) + 1 := by
    intro l hnd hm; induction l with
    | nil => cases hm
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | ht
      · have hrest : tl.countP (fun i => ((keys.set! s (some k)).getD i none).isSome) =
            tl.countP (fun i => (keys.getD i none).isSome) :=
          List.countP_congr fun i hi => by
            rw [array_getD_set!_ne' keys (fun h => hnd.1 (by subst h; exact hi))]
        rw [List.countP_cons, List.countP_cons, array_getD_set!_self' keys hs, hnone, hrest]; simp
      · have hih := ih hnd.2 ht
        rw [List.countP_cons, List.countP_cons, array_getD_set!_ne' keys (fun h => hnd.1 (by subst h; exact ht)), hih]
        omega
  exact haux (List.range keys.size) List.nodup_range (List.mem_range.mpr hs)

private structure MapCompleteInv {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (q : Nat) (m : FastMap K) : Prop where
  keys_sz : m.keys.size = 2 ^ q
  mask_eq : m.mask = 2 ^ q - 1
  count_lt : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys < 2 ^ q
  no_hole : ∀ (k : K) (j : Nat), j < 2 ^ q → m.keys.getD j none = some k →
    let slot0 := (hash k).toNat % 2 ^ q
    ∀ r < (j + 2 ^ q - slot0) % 2 ^ q, (m.keys.getD ((slot0 + r) % 2 ^ q) none).isSome = true

private theorem mapCompleteInv_getOpt_isSome {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {q : Nat} {m : FastMap K} (hinv : MapCompleteInv q m)
    {k : K} {j : Nat} (hj : j < 2 ^ q) (hk : m.keys.getD j none = some k) :
    (m.getOpt k).isSome = true := by
  have hpos : 0 < 2 ^ q := Nat.pow_pos (by omega)
  let slot0 := (hash k).toNat % 2 ^ q
  have hslot0Lt : slot0 < 2 ^ q := Nat.mod_lt _ hpos
  obtain ⟨d, hdLt, hnone⟩ := exists_none_of_lt_size m.keys hinv.keys_sz hinv.count_lt slot0 hslot0Lt
  have hsp := probeSlotAux_of_none m.keys k (2 ^ q) slot0 d hslot0Lt hdLt hnone
  set s := probeSlotAux m.keys (2 ^ q - 1) k (2 ^ q) slot0
  have hget : m.getOpt k = match m.keys.getD s none with
      | none => none | some _ => some (m.vals.getD s 0) := by
    unfold FastMap.getOpt
    have h0 : (hash k).toNat &&& m.mask = slot0 := by rw [hinv.mask_eq]; exact and_pow2_sub1 _ _
    rw [h0, hinv.keys_sz, hinv.mask_eq]; rfl
  rw [hget]
  rcases hsp.2.1 with hSnone | hSsome
  · obtain ⟨e, _, hsEq, hPrev⟩ := hsp.2.2
    let dj := (j + 2 ^ q - slot0) % 2 ^ q
    have hdjEq : (slot0 + dj) % 2 ^ q = j := by
      have hm : dj % 2 ^ q = (j + 2 ^ q - slot0) % 2 ^ q := Nat.mod_mod _ _
      calc (slot0 + dj) % 2 ^ q
          = (slot0 % 2 ^ q + dj % 2 ^ q) % 2 ^ q := Nat.add_mod _ _ _
        _ = (slot0 % 2 ^ q + (j + 2 ^ q - slot0) % 2 ^ q) % 2 ^ q := by rw [hm]
        _ = (slot0 + (j + 2 ^ q - slot0)) % 2 ^ q := (Nat.add_mod _ _ _).symm
        _ = (j + 2 ^ q) % 2 ^ q := by rw [show slot0 + (j + 2 ^ q - slot0) = j + 2 ^ q by omega]
        _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    by_cases hlt : e < dj
    · have hS := hinv.no_hole k j hj hk e hlt
      rw [← hsEq, hSnone] at hS; cases hS
    · by_cases heq : e = dj
      · have : m.keys.getD j none = none := by rw [← hdjEq, ← heq, ← hsEq]; exact hSnone
        rw [hk] at this; cases this
      · have hbad := (hPrev dj (by omega)).2
        rw [hdjEq] at hbad; exact (hbad hk).elim
  · rw [hSsome]; rfl

private theorem mapCompleteInv_insertRaw_step {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {q : Nat} {m : FastMap K} (hinv : MapCompleteInv q m) (k : K) (v : Int)
    (hcap : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys + 1 < 2 ^ q) :
    let m' := m.insertRaw k v
    MapCompleteInv q m' ∧
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m'.keys ≤ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys + 1 ∧
    (∀ j < 2 ^ q, ∀ x : K, m.keys.getD j none = some x → m'.keys.getD j none = some x) ∧
    (∃ j < 2 ^ q, m'.keys.getD j none = some k) := by
  have hpos : 0 < 2 ^ q := Nat.pow_pos (by omega)
  let slot0 := (hash k).toNat % 2 ^ q
  have hslot0Lt : slot0 < 2 ^ q := Nat.mod_lt _ hpos
  obtain ⟨d, hdLt, hnoneD⟩ := exists_none_of_lt_size m.keys hinv.keys_sz hinv.count_lt slot0 hslot0Lt
  have hsp := probeSlotAux_of_none m.keys k (2 ^ q) slot0 d hslot0Lt hdLt hnoneD
  set s := probeSlotAux m.keys (2 ^ q - 1) k (2 ^ q) slot0
  have h0 : (hash k).toNat &&& m.mask = slot0 := by rw [hinv.mask_eq]; exact and_pow2_sub1 _ _
  have hsLt : s < m.keys.size := hinv.keys_sz ▸ hsp.1
  have hins_keys : (m.insertRaw k v).keys =
      match m.keys.getD s none with | none => m.keys.set! s (some k) | some _ => m.keys := by
    unfold FastMap.insertRaw; rw [h0, hinv.keys_sz, hinv.mask_eq]; dsimp only
    cases m.keys.getD s none <;> rfl
  have hins_mask : (m.insertRaw k v).mask = m.mask := by
    unfold FastMap.insertRaw; rw [h0, hinv.keys_sz, hinv.mask_eq]; dsimp only
    cases m.keys.getD s none <;> rfl
  cases hgs : m.keys.getD s none with
  | some k' =>
    have hke : k' = k := by
      rcases hsp.2.1 with h | h <;> rw [hgs] at h <;> [cases h; exact Option.some.inj h]
    have hEqM : (m.insertRaw k v).keys = m.keys := by rw [hins_keys, hgs]
    refine ⟨⟨hEqM ▸ hinv.keys_sz, hins_mask.trans hinv.mask_eq, hEqM ▸ hinv.count_lt,
        fun a j hj ha => hEqM ▸ hinv.no_hole a j hj (hEqM ▸ ha)⟩,
      by rw [hEqM]; omega, fun _ _ _ h => hEqM ▸ h, ⟨s, hsp.1, hEqM ▸ (hke ▸ hgs)⟩⟩
  | none =>
    have hEqM : (m.insertRaw k v).keys = m.keys.set! s (some k) := by rw [hins_keys, hgs]
    have hsz' : (m.keys.set! s (some k)).size = 2 ^ q := by simp [hinv.keys_sz]
    have hocc' : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount (m.keys.set! s (some k)) =
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys + 1 := occupiedCount_set!_none m.keys hsLt hgs k
    obtain ⟨e, hed, hsEq, hPrev⟩ := hsp.2.2
    have heEq : (s + 2 ^ q - slot0) % 2 ^ q = e := by
      rw [hsEq]
      by_cases hsum : slot0 + e < 2 ^ q
      · rw [Nat.mod_eq_of_lt hsum, show slot0 + e + 2 ^ q - slot0 = e + 2 ^ q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (slot0 + e) % 2 ^ q = slot0 + e - 2 ^ q := by
          have := Nat.div_add_mod (slot0 + e) (2 ^ q)
          have hdiv : (slot0 + e) / 2 ^ q = 1 := by
            have hge : 1 ≤ (slot0 + e) / 2 ^ q := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
            have hlt2 : (slot0 + e) / 2 ^ q < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
            omega
          rw [hdiv] at this; omega
        rw [hmod, show slot0 + e - 2 ^ q + 2 ^ q - slot0 = e by omega,
          Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hEqM]
    refine ⟨⟨hEqM ▸ hsz', hins_mask.trans hinv.mask_eq, by rw [hEqM]; omega, fun k' j hj hk' r hr => ?_⟩,
      by omega,
      fun j _ x hx => by
        rw [array_getD_set!_ne' m.keys (fun hjs => by rw [hjs, hgs] at hx; cases hx)]; exact hx,
      ⟨s, hsp.1, array_getD_set!_self' m.keys hsLt (some k) none⟩⟩
    rw [hEqM] at hk' ⊢
    by_cases hjs : j = s
    · subst hjs
      rw [array_getD_set!_self' m.keys hsLt] at hk'
      have hkk : k' = k := (Option.some.inj hk').symm; subst hkk
      change r < (s + 2 ^ q - slot0) % 2 ^ q at hr; rw [heEq] at hr
      by_cases hEqr : (slot0 + r) % 2 ^ q = s
      · rw [hEqr, array_getD_set!_self' m.keys hsLt]; rfl
      · rw [array_getD_set!_ne' m.keys hEqr]; exact (hPrev r hr).1
    · rw [array_getD_set!_ne' m.keys hjs] at hk'
      have hPr := hinv.no_hole k' j hj hk' r hr
      by_cases hEqr : ((hash k').toNat % 2 ^ q + r) % 2 ^ q = s
      · rw [hEqr, array_getD_set!_self' m.keys hsLt]; rfl
      · rw [array_getD_set!_ne' m.keys hEqr]; exact hPr

private theorem mapCompleteInv_foldl_preserves {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    [Inhabited K] (arr : Array K) (vals : Array Int) {q : Nat}
    (l : List Nat) (acc : FastMap K) (hinv : MapCompleteInv q acc)
    (hcap : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount acc.keys + l.length < 2 ^ q) :
    let mf := l.foldl (init := acc) fun a i => a.insertRaw (arr.getD i default) (vals.getD i 0)
    MapCompleteInv q mf ∧
    (∀ j < 2 ^ q, ∀ x : K, acc.keys.getD j none = some x → mf.keys.getD j none = some x) ∧
    (∀ i ∈ l, ∃ j < 2 ^ q, mf.keys.getD j none = some (arr.getD i default)) := by
  induction l generalizing acc with
  | nil => exact ⟨hinv, fun _ _ _ h => h, fun _ hi => by cases hi⟩
  | cons hd tl ih =>
    have hs := mapCompleteInv_insertRaw_step hinv (arr.getD hd default) (vals.getD hd 0)
      (by simp at hcap; omega)
    dsimp only at hs
    obtain ⟨hinvF, hpresF, hmemF⟩ := ih _ hs.1 (by simp at hcap; omega)
    refine ⟨hinvF, fun j hj x hx => hpresF j hj x (hs.2.2.1 j hj x hx), fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | htl
    · obtain ⟨j, hj, hjEq⟩ := hs.2.2.2
      exact ⟨j, hj, hpresF j hj _ hjEq⟩
    · exact hmemF i htl

private theorem buildIndexMap_getOpt_isSome {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    [Inhabited K] {arr : Array K} {m : FastMap K} (hm : buildIndexMap arr = some m)
    {k : K} (hk : k ∈ arr.toList) : (m.getOpt k).isSome = true := by
  unfold buildIndexMap at hm
  by_cases hcap : arr.size < 2 ^ 65
  · rw [ite_eq_left hcap] at hm
    unfold buildSortedMap at hm
    simp only [Array.size_map, List.size_toArray, List.length_range, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
    subst hm
    obtain ⟨q, hq1, hq2, _⟩ := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2_spec (by omega : arr.size * 2 + 8 ≤ 2 ^ 67)
    have hocc0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount (FastMap.empty (K := K) arr.size).keys = 0 := by
      unfold FastMap.empty DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount
      rw [hq1, List.countP_eq_zero]; intro _ _; simp [Array.getD]
    have hinv0 : MapCompleteInv q (FastMap.empty (K := K) arr.size) :=
      ⟨by unfold FastMap.empty; simp [hq1], by unfold FastMap.empty; simp [hq1],
        by rw [hocc0]; omega,
        fun _ j _ hj => by unfold FastMap.empty at hj; rw [hq1] at hj; simp [Array.getD] at hj⟩
    have hres := mapCompleteInv_foldl_preserves arr
      ((List.range arr.size).toArray.map fun (j : Nat) => (j : Int))
      (List.range arr.size) (FastMap.empty arr.size) hinv0 (by rw [hocc0, List.length_range]; omega)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
    have hi : idx < arr.size := by simpa using hidx
    obtain ⟨j, hj, hjEq⟩ := hres.2.2 idx (List.mem_range.mpr hi)
    have hEq : arr.getD idx default = arr.toList[idx]'hidx := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some,
        ← Array.getElem_toList]
    rw [hEq] at hjEq
    exact mapCompleteInv_getOpt_isSome hres.1 hj hjEq
  · rw [ite_eq_right hcap] at hm; cases hm

private theorem initSliceEnv_tauAllIdx_eq {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    buildIndexMap env.tauAll = some env.tauAllIdx := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      have htbEq : buildIndexMap pr.tauAll = some tb.tauAllIdx := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables at htb
        match h1 : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) |>.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den),
              h2 : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) |>.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den),
              h3 : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).2.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec).mapM
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified cache pr.bun pr.dm),
              h4 : buildIndexMap (((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)),
              h5 : buildIndexMap (((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)),
              h6 : buildIndexMap ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).2.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec),
              h7 : buildIndexMap pr.tauAll,
              h8 : buildIndexMap pr.keptQBs,
              h9 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 pr.pot with
        | some _, some _, some _, some _, some _, some _, some ti, some _, some _ =>
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Option.some.injEq] at htb
          subst htb; rfl
        | none, _, _, _, _, _, _, _, _ | _, none, _, _, _, _, _, _, _ | _, _, none, _, _, _, _, _, _
        | _, _, _, none, _, _, _, _, _ | _, _, _, _, none, _, _, _, _ | _, _, _, _, _, none, _, _, _
        | _, _, _, _, _, _, none, _, _ | _, _, _, _, _, _, _, none, _ | _, _, _, _, _, _, _, _, none =>
          simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at htb
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        split at hinit
        · simp only [Option.some.injEq] at hinit
          rw [← hinit]; exact htbEq
        · cases hinit

/-- **Unconditional `deep_tau_mem` + `tauAllIdx.getOpt.isSome` across ALL `d ≥ 2` `a = 0` slices**
(closes `d ≤ 4` vacuously via `deepBranchCount_pos_of_deep_le_four` and `d ≥ 5` via
`FlowDuality.SliceParams.all_20_tauIntCovers_ok` + `buildTauInt_mem_of_check` + `buildIndexMap_getOpt_isSome`). -/
private theorem deepDssCount_eq_zero_of_branch_zero
    (D : RadialStrictVoronoiCover 30 radius)
    {v : Fin D.m} (hv : v ∈ DeepSites D) (hdeg : 1 ≤ deepDegree D v)
    (hb0 : deepBranchCount D v = 0) :
    deepDssCount D v = 0 := by
  have hdds0 : deepDdsCount D v = 0 := by
    have := (deep_dss_run_n2_n3_on_cover D hv).1; omega
  have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hv_nb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hv_int
  let k := siteDegree D v
  obtain ⟨u, F, hcyc⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle
      (k := k) D.normalizedCover hv_nb rfl
  have hF_verts (i : Fin k) : (F i).val.val = {v, (u i).val, (u (finRotate k i)).val} := by
    have hstep :=
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hv_nb (u i)).complete_faces
    rw [(hcyc i).2, hstep, (hcyc i).1]
  have hstep_deep (i : Fin k) (hi : (u i).val ∈ DeepSites D) :
      (u (finRotate k i)).val ∈ DeepSites D := by
    by_contra hns
    have hmem : (F i).val ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v ∩ ddsFaces D := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F i).property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hd_eq : (F i).val.val ∩ DeepSites D = {v, (u i).val} := by
        rw [hF_verts i]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩; exact Or.inl rfl; exact Or.inr rfl; exact (hns hx).elim
        · rintro (rfl | rfl); exact ⟨Or.inl rfl, hv⟩; exact ⟨Or.inr (Or.inl rfl), hi⟩
      simp [hd_eq, Finset.card_pair (u i).property.1]
    have hpos : 0 < deepDdsCount D v := Finset.card_pos.mpr ⟨(F i).val, hmem⟩
    omega
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := fun i j hij =>
    F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext hij])
  have hu_img : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; rfl
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (show 0 < (neighbors D.center v ∩ DeepSites D).card by unfold deepDegree at hdeg; omega)
  obtain ⟨hwN, hwD⟩ := Finset.mem_inter.mp hw
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hu_img ▸ hwN)
  have hall_deep : ∀ t : Nat, (u ((finRotate k)^[t] i0)).val ∈ DeepSites D := fun t => by
    induction t with
    | zero => simpa [hi0] using hwD
    | succ t ih => rw [Function.iterate_succ_apply']; exact hstep_deep _ ih
  have hrot_iter : ∀ t (j : Fin k), ((finRotate k)^[t] j).val = (j.val + t) % k := fun t => by
    induction t with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
    | succ t ih =>
      intro j; rw [Function.iterate_succ_apply',
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hall_i : ∀ i : Fin k, (u i).val ∈ DeepSites D := fun i => by
    have hstep := hall_deep ((i.val + k - i0.val) % k)
    have heq : (finRotate k)^[(i.val + k - i0.val) % k] i0 = i := Fin.ext (by
      rw [hrot_iter, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i0.val + (i.val + k - i0.val) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    rwa [heq] at hstep
  have hzero : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v ∩ dssFaces D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hfInc, hfDss⟩ := Finset.mem_inter.mp hf
    have hfV : v ∈ f.val := (Finset.mem_filter.mp hfInc).2
    obtain ⟨i, hiEq⟩ := F.surjective ⟨f, hfV⟩
    have hfv : f.val = {v, (u i).val, (u (finRotate k i)).val} := by
      have := congrArg (fun x => x.val.val) hiEq; rw [← this, hF_verts i]
    have hsub : f.val ⊆ DeepSites D := fun x hx => by
      rw [hfv] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv
      · exact hall_i i
      · exact hall_i (finRotate k i)
    have hcard : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hfDss).2
    rw [Finset.inter_eq_left.mpr hsub, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.card f] at hcard
    omega
  exact Finset.card_eq_zero.mpr hzero

theorem deep_tau_mem_and_isSome_of_a0
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hBr1 : ∀ v ∈ DeepSites D, 1 ≤ deepDegree D v)
    (hDddLe : ∀ v ∈ DeepSites D, deepDddCount D v ≤ (dddFaces D).card)
    (hDddDegLe : ∀ v ∈ DeepSites D, deepDddCount D v ≤ deepDegree D v)
    (v : Fin D.m) (hv : v ∈ DeepSites D) (hd2 : 2 ≤ env.c.d)
    (hb0 : deepBranchCount D v = 0) :
    onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
    (env.tauAllIdx.getOpt (onlineDeepVKeyOf D env.p env.c.d v)).isSome = true := by
  have hwf := initSliceEnv_wf hcache hinit
  have hEx := initSliceEnv_extra_fields hinit
  have hpEq := hwf.2.2.2.2.1
  have hdEq : env.p.d = env.c.d := by rw [hpEq]; exact hwf.2.2.2.2.2.2.2.2.1.symm
  have hfHiEq : env.p.fHi = env.c.fHi := by rw [hpEq]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hdM : deepCount D = env.c.d := hMatch.d_eq
  have hpos5 : 5 ≤ deepCount D := by
    by_contra hlt; push Not at hlt
    have := deepBranchCount_pos_of_deep_le_four (by omega) hv (hBr1 v hv)
    omega
  have hrGe4 : 4 ≤ deepDddCount D v := by
    have hrun := deep_dss_run_n2_n3_on_cover D hv
    have hdss0 : deepDssCount D v = 0 :=
      deepDssCount_eq_zero_of_branch_zero D hv (hBr1 v hv) hb0
    have hdeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
    have h3 : siteDegree D v = deepDssCount D v + 2 * deepBranchCount D v + deepDddCount D v :=
      hrun.2.2.1
    omega
  have hrLtD : deepDddCount D v < env.p.d := by
    have hsub : neighbors D.center v ∩ DeepSites D ⊆ (DeepSites D).erase v := by
      intro x hx; obtain ⟨hxN, hxD⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨(mem_neighbors.mp hxN).1.symm, hxD⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, DeepSites_card] at hc
    change deepDegree D v ≤ deepCount D - 1 at hc
    have := hDddDegLe v hv; omega
  have hrLtF : deepDddCount D v < env.p.fHi + 1 := by
    have h1 := hDddLe v hv; have h2 : (dddFaces D).card ≤ env.c.fHi := hMatch.f_le; omega
  have hVkEq : onlineDeepVKeyOf D env.p env.c.d v =
      capTau env.p.degCap (mkV1 tDi (deepDddCount D v)) := by
    unfold onlineDeepVKeyOf
    rw [ite_eq_right (by omega)]
  have hMemInt : capTau env.p.degCap (mkV1 tDi (deepDddCount D v)) ∈ (buildTauInt env.p).toList := by
    have hCov : DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams.checkBuildTauIntCovers env.p = true := by
      rw [hpEq]; exact tauIntCovers_of_loc hbi hdB hB hsi
    exact DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams.buildTauInt_mem_of_check env.p hrGe4 (lt_min hrLtD hrLtF) hCov
  have hMemAll : onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := by
    rw [hVkEq, hEx.2.2.2.2.2.2.2.1]; unfold tauAllOf
    have hnp : (env.p.d == 1 && env.p.pruneD1) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
    simp only [hnp, Bool.false_eq_true, ↓reduceIte, Array.toList_append, List.mem_append]
    exact Or.inr hMemInt
  exact ⟨hMemAll, buildIndexMap_getOpt_isSome (initSliceEnv_tauAllIdx_eq hinit) hMemAll⟩

/-- Every `a = 0` corridor core signature with `gL = gR = 0` and `g ≤ env.p.gMax`
lies in `env.sigs.toList`. -/
theorem core_sig_mem_sigs_of_a0
    {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) (ha0 : env.c.a = 0)
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hca : cert.a = env.c.a) (j : Fin CD.R)
    (hGLR : (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0)
    (hGLe : (CD.core_sig j).g ≤ env.p.gMax) :
    DPState.ofShellSig (CD.core_sig j) ∈ env.sigs.toList := by
  have hpa0 : env.p.a = 0 := hwf.p_a_eq.trans ha0
  have hlp : (CD.core_sig j).isLp = false := CD.core_lp_guard (hca.trans ha0) j
  have hxb : (CD.core_sig j).xb ≤ 2 := by rw [CD.core_xb_eq j]; exact Nat.min_le_right _ _
  have hstEq : DPState.ofShellSig (CD.core_sig j) =
      ⟨false, (CD.core_sig j).xb, (CD.core_sig j).g, 0, 0⟩ := by
    unfold DPState.ofShellSig; rw [hlp, hGLR.1, hGLR.2]
  rw [hstEq, hwf.sigs_eq]; unfold buildSigmas
  have hxbs : (if env.p.a == 1 && env.p.d == 2 then (#[0, 1] : Array Nat) else #[0, 1, 2]) =
      #[0, 1, 2] := by simp [hpa0]
  rw [hxbs]; simp only [hpa0, beq_self_eq_true, ↓reduceIte]
  have hpush_mem : ∀ (l : List Nat) (init : Array DPState) (xb g : Nat),
      (g ∈ l ∨ (⟨false, xb, g, 0, 0⟩ : DPState) ∈ init.toList) →
      (⟨false, xb, g, 0, 0⟩ : DPState) ∈
        (l.foldl (fun acc g' => acc.push ⟨false, xb, g', 0, 0⟩) init).toList := by
    intro l; induction l with
    | nil => intro init _ _ h; rcases h with hm | hi; cases hm; exact hi
    | cons a rest ih =>
      intro init xb g h; simp only [List.foldl_cons]
      refine ih _ xb g ?_
      rcases h with hm | hi
      · rcases List.mem_cons.mp hm with rfl | hr
        · exact Or.inr (by simp)
        · exact Or.inl hr
      · exact Or.inr (by simp [hi])
  have hfold_keep : ∀ (l : List Nat) (init : Array DPState) (x : DPState),
      x ∈ init.toList →
      x ∈ (l.foldl (fun acc1 xb' =>
        (List.range (env.p.gMax + 1)).foldl (fun acc2 g' =>
          acc2.push ⟨false, xb', g', 0, 0⟩) acc1) init).toList := by
    intro l; induction l with
    | nil => intro _ _ hx; exact hx
    | cons a rest ih =>
      intro init x hx; simp only [List.foldl_cons]
      refine ih _ x ?_
      clear ih rest
      generalize List.range (env.p.gMax + 1) = gs
      induction gs generalizing init with
      | nil => exact hx
      | cons g0 gs' ihg => exact ihg _ (by simp [hx])
  have hfold_in : ∀ (l : List Nat) (init : Array DPState) (xb g : Nat),
      xb ∈ l → g ∈ List.range (env.p.gMax + 1) →
      (⟨false, xb, g, 0, 0⟩ : DPState) ∈
        (l.foldl (fun acc1 xb' =>
          (List.range (env.p.gMax + 1)).foldl (fun acc2 g' =>
            acc2.push ⟨false, xb', g', 0, 0⟩) acc1) init).toList := by
    intro l; induction l with
    | nil => intro _ _ _ hx; cases hx
    | cons a rest ih =>
      intro init xb g hx hg; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hfold_keep rest _ _ (hpush_mem _ init xb g (Or.inl hg))
      · exact ih _ xb g hr hg
  have hxbMem : (CD.core_sig j).xb ∈ ([0, 1, 2] : List Nat) := by
    have : (CD.core_sig j).xb = 0 ∨ (CD.core_sig j).xb = 1 ∨ (CD.core_sig j).xb = 2 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact this
  exact hfold_in [0, 1, 2] #[] (CD.core_sig j).xb (CD.core_sig j).g hxbMem
    (List.mem_range.mpr (by omega))

/-- **UNCONDITIONAL `ear2DomainItems` Membership + `gT + gM + 2 ≤ cert.B0` for ALL `a = 0` slices**
(`fd[174]`, `fd[149, 150, 181, 201]`, and all `maxC2 = 1` slices in `Part00..19`!). -/
theorem ear2DomainItems_mem_of_a0
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    {D : RadialStrictVoronoiCover 30 radius}
    {E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0}
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha0 : env.c.a = 0)
    (hC2Zero : env.c.maxC2 = false → CD.c2Count = 0)
    (hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax)
    (hCoreGLR : ∀ j : Fin CD.R, (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0)
    (hDpG : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧
          gT + gM ≤ (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax)
      | _ => True) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True := by
  have hwfF := initSliceEnv_wf hcache hinit
  have hwf := hwfF.1
  have hEx := initSliceEnv_extra_fields hinit
  intro j
  cases hst : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
    have hmc : env.c.maxC2 = true := by
      cases h : env.c.maxC2 with
      | true => rfl
      | false =>
        have hc0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 :=
          CD.doublePocket_count_eq.trans (hC2Zero h)
        have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length :=
          List.length_pos_iff_exists_mem.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by
            simp [hst, K4CorridorStep.isDoublePocket]⟩⟩
        omega
    have hDp := hDpG j; rw [hst] at hDp
    have hPruneXb : env.isD1Prune = true → ∀ j' : Fin CD.R, (CD.core_sig j').xb = 0 := by
      intro hpr j'
      have hd1Sl : (bun.slices.getD si default).d = 1 := by
        have h := hEx.2.2.2.1; rw [hpr] at h
        exact eq_of_beq (Bool.and_eq_true _ _ |>.mp h.symm).1
      have hd1D : deepCount D = 1 :=
        hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd1Sl)
      have hemp : CD.ddsChain j' = [] := by
        by_contra hne
        obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (CD.ddsChain j') hne
        have hfMem : f ∈ ddsFaces D := by
          have : f ∈ (List.finRange CD.R).flatMap CD.ddsChain :=
            List.mem_flatMap.mpr ⟨j', List.mem_finRange j', hf⟩
          exact Finset.mem_toList.mp (CD.dds_perm.subset this)
        have hc2 : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hfMem).2
        have hle := Finset.card_le_card (Finset.inter_subset_right : f.val ∩ DeepSites D ⊆ DeepSites D)
        rw [hc2, DeepSites_card, hd1D] at hle; omega
      rw [CD.core_xb_eq j', hemp]; rfl
    have hS1 : DPState.ofShellSig (CD.core_sig j) ∈ env.sigs.toList :=
      core_sig_mem_sigs_of_a0 hwf ha0 CD rfl j (hCoreGLR j) (hCoreG j)
    have hS2 : DPState.ofShellSig (CD.core_sig (finRotate CD.R j)) ∈ env.sigs.toList :=
      core_sig_mem_sigs_of_a0 hwf ha0 CD rfl (finRotate CD.R j) (hCoreGLR _) (hCoreG _)
    refine ⟨?_, ?_⟩
    · unfold ear2DomainItems
      simp only [hmc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨DPState.ofShellSig (CD.core_sig j), hS1, ?_⟩
      have hxb1 : (env.isD1Prune && (DPState.ofShellSig (CD.core_sig j)).xb != 0) = false := by
        cases hpr : env.isD1Prune with
        | false => rfl
        | true => change (true && (CD.core_sig j).xb != 0) = false; rw [hPruneXb hpr j]; rfl
      simp only [hxb1, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨DPState.ofShellSig (CD.core_sig (finRotate CD.R j)), hS2, ?_⟩
      have hxb2 : (env.isD1Prune && (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).xb != 0) = false := by
        cases hpr : env.isD1Prune with
        | false => rfl
        | true => change (true && (CD.core_sig (finRotate CD.R j)).xb != 0) = false; rw [hPruneXb hpr (finRotate CD.R j)]; rfl
      simp only [hxb2, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨orient, by cases orient <;> simp, ?_⟩
      refine List.mem_flatMap.mpr ⟨gT - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [show 1 + (gT - 1) = gT by omega]
      refine List.mem_map.mpr ⟨gM, List.mem_range.mpr (by
        have hsum := hDp.2.2
        have hmp : gT ≤ (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax) := by omega
        simp only [hmp, ↓reduceIte]; omega), rfl⟩
    · have haSl : (bun.slices.getD si default).a = 0 :=
        hwfF.2.2.2.2.2.2.2.2.2.2.1.symm.trans ha0
      have hmcSl : (bun.slices.getD si default).maxC2 = 1 := by
        have h := hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hmc] at h; simpa using h.symm
      have hgMaxEq : env.p.gMax = (bun.slices.getD si default).gMax :=
        congrArg (·.gMax) hwfF.2.2.2.2.1
      have hb0 := a0_maxC2_b0_of_loc hbi hdB hB hsi haSl hmcSl
      have hB0Eq : (materializeK4SliceCert env pi1 entries).B0 =
          (bun.slices.getD si default).B - (bun.slices.getD si default).e1 -
            2 * (bun.slices.getD si default).e2 := by
        change env.c.B - env.c.a - env.c.e1 - 2 * env.c.e2 = _
        rw [ha0, hwfF.2.2.2.2.2.2.1, hwfF.2.2.2.2.2.2.2.2.2.1, hwfF.2.2.2.2.2.2.2.2.2.2.2.1]
        omega
      rw [hB0Eq]; omega

end DomainFacts

/-! ## Section 2: Canonical Corridor Fan-Degree & `gReqByB` Bridges (`a = 0`) -/

section FanDegreeBridges

private theorem excisedComplex_startIdx_inj' {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    Function.Injective (fun b : Fin B0 => (E.blocks b).startIdx) := by
  intro b1 b2 heq
  by_contra hne
  have hm1 : (E.blocks b1).startIdx ∈ (E.blocks b1).excisedBndEdges := by
    cases hb : E.blocks b1 <;>
      simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  have hm2 : (E.blocks b1).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    rw [show (E.blocks b1).startIdx = (E.blocks b2).startIdx from heq]
    cases hb : E.blocks b2 <;>
      simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ b1) (Finset.mem_univ b2) hne)
    hm1 hm2

private theorem all_nonLeaf_of_a0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E) (ha0 : cert.a = 0) :
    ∀ b : Fin cert.B0, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock (E.blocks b) = false := fun b => by
  have h0 : (Finset.univ.filter fun i : Fin cert.B0 =>
      DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock (E.blocks i) = true).card = 0 := hWF.leaf_count.trans ha0
  cases hL : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock (E.blocks b) with
  | false => rfl
  | true =>
    have hm : b ∈ Finset.univ.filter fun i : Fin cert.B0 =>
        DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock (E.blocks i) = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hL⟩
    rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty b hm).elim

private theorem no_double_leaf_of_a0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E) (ha0 : cert.a = 0) :
    ∀ i : Fin cert.B0, ∀ p : Fin D.m, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E := fun i p hp => by
  have hNL := all_nonLeaf_of_a0 hWF ha0 i
  cases hblk : E.blocks i <;>
    simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hp hNL

private theorem all_ordinary_of_e0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E)
    (ha0 : cert.a = 0) (he1 : cert.e1 = 0) (he2 : cert.e2 = 0) :
    ∀ b : Fin cert.B0, E.blocks b = .ordinary (E.blocks b).startIdx := fun b => by
  have hNL := all_nonLeaf_of_a0 hWF ha0 b
  have hNE : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks b) = false := by
    cases h : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 =>
          DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks i) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
      rw [hWF.ear1_count, he1] at hp; omega
  have hNQ : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock (E.blocks b) = false := by
    cases h : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 =>
          DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock (E.blocks i) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
      rw [hWF.quad2_count, he2] at hp; omega
  cases hb : E.blocks b <;>
    simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock,
      DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock, K4ExcisionBlock.startIdx, hb] at hNL hNE hNQ ⊢

/-- When `cert.a = 0, cert.e1 = 0, cert.e2 = 0`, EVERY surviving shell vertex `P.vertex idx`
has `(fan idx).fanBnds.length = fanDegree D (P.vertex idx)`. -/
theorem a0_e0_fanBnds_len_eq_fanDegree
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (ha0 : cert.a = 0) (he1 : cert.e1 = 0) (he2 : cert.e2 = 0)
    (idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size) :
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    fan.fanBnds.length = fanDegree D (P.vertex idx) := by
  intro P fan
  have hAllNL := all_nonLeaf_of_a0 hWF ha0
  have hAllOrd := all_ordinary_of_e0 hWF ha0 he1 he2
  have hPadsNil : fan.fanPads = [] := by
    cases hp : fan.fanPads with
    | nil => rfl
    | cons b _ =>
      have hpar := (fan.mem_pads_iff b).mp (hp ▸ List.mem_cons_self)
      have hNL := hAllNL b
      cases hblk : E.blocks b <;>
        simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
  have hBndEqF : fan.fanBnds.length = fan.fanFaces.length := by
    have := fan.bnds_len_eq; rw [hPadsNil, List.length_nil] at this; omega
  have hGe := fan.fanDegree_le_faces
  have hBackOrd (b : Fin cert.B0) :
      blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) =
        boundaryEdgeApex D (E.blocks b).startIdx := by
    have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
    have hnext : (E.blocks (finRotate cert.B0 b)).startIdx =
        D.boundary.next (E.blocks b).startIdx := by
      have hc := E.chained b
      have hlen : (E.blocks b).stepLen = 1 := by rw [hAllOrd b]; rfl
      rw [hlen] at hc; exact hc.symm
    have hEqF : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) =
        boundaryEdgeFace D (E.blocks b).startIdx :=
      boundaryEdgeFace_unique D (E.blocks b).startIdx
        (by rw [hsp.2.2.1]; simp) (by rw [hsp.2.2.1, hnext]; simp)
    have hval := hsp.2.2.1
    rw [hEqF, boundaryEdgeFace_val D (E.blocks b).startIdx, hnext] at hval
    have hnotB1 : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∉
        BoundarySites D :=
      Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsp.2.1).1
    have hm : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∈
        ({D.boundary.owner (E.blocks b).startIdx,
          D.boundary.owner (D.boundary.next (E.blocks b).startIdx),
          boundaryEdgeApex D (E.blocks b).startIdx} : Finset (Fin D.m)) := by
      rw [hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact (hnotB1 (h ▸ D.boundary.owner_boundary _)).elim
    · exact (hnotB1 (h ▸ D.boundary.owner_boundary _)).elim
    · exact h
  have hSub : fan.fanBnds.toFinset.image (fun b => (E.blocks b).startIdx) ⊆
      shellBoundaryEdges D (P.vertex idx) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    rcases (fan.mem_bnds_iff b).mp (List.mem_toFinset.mp hb) with ⟨_, hap⟩ | hpar
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBackOrd b).symm.trans hap⟩
    · exfalso; have hNL := hAllNL b
      cases hblk : E.blocks b <;>
        simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
  have hLe : fan.fanBnds.length ≤ fanDegree D (P.vertex idx) := by
    calc fan.fanBnds.length = fan.fanBnds.toFinset.card :=
          (List.toFinset_card_of_nodup fan.bnds_nodup).symm
      _ = (fan.fanBnds.toFinset.image (fun b => (E.blocks b).startIdx)).card :=
          (Finset.card_image_of_injective _ (excisedComplex_startIdx_inj' E)).symm
      _ ≤ (shellBoundaryEdges D (P.vertex idx)).card := Finset.card_le_card hSub
      _ = fanDegree D (P.vertex idx) := rfl
  omega

/-- When `cert.a = 0, cert.e1 = 1, cert.e2 = 0`, EVERY surviving shell vertex `P.vertex idx`
has `(fan idx).fanBnds.length = physicalEffFan D hT ... (P.vertex idx)`. -/
theorem a0_e1_fanBnds_len_eq_physicalEffFan
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (ha0 : cert.a = 0) (he1 : cert.e1 = 1) (he2 : cert.e2 = 0)
    (ha0D : attachedLeafCount D = 0) (hq0D : quadCapCount D = 0) (he1D : singleEarCount D = 1)
    (idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size) :
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    fan.fanBnds.length = physicalEffFan D hT (coreBlockCover_of_cover D hT ha0D)
      (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0D true (by simpa using he1D))
      (P.vertex idx) := by
  intro P fan
  have hAllNL := all_nonLeaf_of_a0 hWF ha0
  let hCoreD := coreBlockCover_of_cover D hT ha0D
  let hBndD := d2OuterBoundaryRegime_of_quadCap_zero D hT hq0D true (by simpa using he1D)
  let P0 := extractCentralPatchData D hT hCoreD
  let cd := extractSingleEarCutData D hT hCoreD P0 hBndD
  have hNoQ : ∀ b : Fin cert.B0, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock (E.blocks b) = false := fun b => by
    cases h : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 =>
          DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock (E.blocks i) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
      rw [hWF.quad2_count, he2] at hp; omega
  have hEarCard1 : (Finset.univ.filter fun i : Fin cert.B0 =>
      DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks i) = true).card = 1 :=
    hWF.ear1_count.trans he1
  obtain ⟨bEar, hbEarEq⟩ := Finset.card_eq_one.mp hEarCard1
  have hbEarIs : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks bEar) = true := by
    have hm : bEar ∈ Finset.univ.filter fun i : Fin cert.B0 =>
        DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks i) = true := by
      rw [hbEarEq]; exact Finset.mem_singleton_self bEar
    exact (Finset.mem_filter.mp hm).2
  have hbOtherOrd : ∀ b : Fin cert.B0, b ≠ bEar → E.blocks b = .ordinary (E.blocks b).startIdx := by
    intro b hne
    have hNL := hAllNL b; have hNQ := hNoQ b
    have hNE : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks b) = false := by
      cases h : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks b) with
      | false => rfl
      | true =>
        have hm : b ∈ ({bEar} : Finset (Fin cert.B0)) := by
          rw [← hbEarEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩
        exact (hne (Finset.mem_singleton.mp hm)).elim
    cases hb : E.blocks b <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock,
        DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isQuadBlock, K4ExcisionBlock.startIdx, hb] at hNL hNE hNQ ⊢
  obtain ⟨kEar', hkEar', hbEarDef⟩ : ∃ kEar' hk', E.blocks bEar = .singleEar kEar' hk' := by
    cases hb : E.blocks bEar <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock, hb] at hbEarIs
    exact ⟨_, _, rfl⟩
  have hSingleUniq : singleEarIndices D = {cd.kEar} := by
    have hpos : cd.kEar ∈ singleEarIndices D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, cd.isSingle⟩
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hpos, fun k hk => by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp he1D
      exact (Finset.mem_singleton.mp (hx ▸ hk)).trans (Finset.mem_singleton.mp (hx ▸ hpos)).symm⟩
  have hkEarEq : kEar' = cd.kEar := by
    have hnotQ : ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isQuadCap D kEar' := fun hq => by
      have hpos : 0 < quadCapCount D := Finset.card_pos.mpr
        ⟨kEar', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      omega
    have hm : kEar' ∈ singleEarIndices D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkEar', hnotQ⟩
    rw [hSingleUniq, Finset.mem_singleton] at hm; exact hm
  have hEarStart : (E.blocks bEar).startIdx = cd.kPrev := by
    subst hkEarEq; rw [hbEarDef, K4ExcisionBlock.startIdx, cd.kPrev_eq]
  have hEarNext : (E.blocks (finRotate cert.B0 bEar)).startIdx = cd.kNext := by
    have hc := E.chained bEar
    subst hkEarEq
    rw [hbEarDef, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx] at hc
    rw [← hc, cd.kNext_eq]
    change D.boundary.next (D.boundary.next (ownerPrev D cd.kEar)) = D.boundary.next cd.kEar
    rw [ownerNext_ownerPrev]
  have hEarApex : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar) =
      cd.sCut := by
    have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar)
    have hneF : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar) ≠ cd.fEar := by
      intro heq
      have hfExc : cd.fEar ∈ E.excisedFaces := by
        subst hkEarEq
        exact Finset.mem_biUnion.mpr ⟨bEar, Finset.mem_univ _, by
          rw [hbEarDef, K4ExcisionBlock.excisedFaces, Finset.mem_singleton, cd.fEar_eq]⟩
      exact (Finset.mem_sdiff.mp hsp.1).2 (heq ▸ hfExc)
    have hfbEq : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar) = cd.fBack := by
      have h7 := seven_le_boundary D
      have hpk_in : D.boundary.owner cd.kPrev ∈
          (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar)).val := by
        rw [hsp.2.2.1, hEarStart]; simp
      have hnk_in : D.boundary.owner cd.kNext ∈
          (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar)).val := by
        rw [hsp.2.2.1, hEarNext]; simp
      have hneO : D.boundary.owner cd.kPrev ≠ D.boundary.owner cd.kNext :=
        D.owner_injective.ne fun h => by
          have hstep : ownerStep D 2 cd.kPrev = cd.kNext := by
            change D.boundary.next (D.boundary.next cd.kPrev) = cd.kNext
            rw [cd.kPrev_eq, ownerNext_ownerPrev, cd.kNext_eq]
          have h2 : ownerStep D 0 cd.kPrev = ownerStep D 2 cd.kPrev := by
            rw [ownerStep, hstep, h]; rfl
          have := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.ownerStep_inj_lt D cd.kPrev (by omega) (by omega) h2
          omega
      have hadjPN : VoronoiAdjacent D.center (D.boundary.owner cd.kPrev) (D.boundary.owner cd.kNext) :=
        adjacent_of_face D cd.fBack hneO (by rw [cd.fBack_val]; simp) (by rw [cd.fBack_val]; simp)
      let ePN := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadjPN
      have hCard2 : (Finset.univ.filter fun g : D.Face =>
          D.boundary.owner cd.kPrev ∈ g.val ∧ D.boundary.owner cd.kNext ∈ g.val).card ≤ 2 := by
        have hSub : (Finset.univ.filter fun g : D.Face =>
            D.boundary.owner cd.kPrev ∈ g.val ∧ D.boundary.owner cd.kNext ∈ g.val) ⊆
            Finset.univ.filter fun g : D.Face =>
              DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch g ePN := by
          intro g hg; obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hg
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch, ePN,
              DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,
              Finset.insert_subset_iff, h1, h2]⟩
        exact (Finset.card_le_card hSub).trans
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two
            D.normalizedCover ePN)
      have hfE1 : D.boundary.owner cd.kPrev ∈ cd.fEar.val := by
        rw [cd.fEar_eq, rawOOOEars_face_val D cd.isSingle.1, boundaryPrev_eq_ownerPrev, ← cd.kPrev_eq]; simp
      have hfE2 : D.boundary.owner cd.kNext ∈ cd.fEar.val := by
        rw [cd.fEar_eq, rawOOOEars_face_val D cd.isSingle.1, ← cd.kNext_eq]; simp
      have hsub2 : ({cd.fEar, cd.fBack} : Finset D.Face) ⊆
          Finset.univ.filter fun g : D.Face =>
            D.boundary.owner cd.kPrev ∈ g.val ∧ D.boundary.owner cd.kNext ∈ g.val := by
        intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfE1, hfE2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cd.fBack_val]; simp, by rw [cd.fBack_val]; simp⟩
      have hEq2 := Finset.eq_of_subset_of_card_le hsub2
        (by rw [Finset.card_pair cd.fBack_ne_fEar.symm]; exact hCard2)
      have hfm : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar) ∈
          ({cd.fEar, cd.fBack} : Finset D.Face) := by
        rw [hEq2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk_in, hnk_in⟩
      exact (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hfm : _ ∨ _).resolve_left hneF
    have hval := hsp.2.2.1; rw [hfbEq, cd.fBack_val, hEarStart, hEarNext] at hval
    have hnotB : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar) ∉
        BoundarySites D :=
      Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsp.2.1).1
    have hm : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf bEar (hAllNL bEar) ∈
        ({D.boundary.owner cd.kPrev, D.boundary.owner cd.kNext, cd.sCut} : Finset (Fin D.m)) := by
      rw [hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact h
  have hOrdApex (b : Fin cert.B0) (hne : b ≠ bEar) :
      blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) =
        boundaryEdgeApex D (E.blocks b).startIdx := by
    have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
    have hnext : (E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next (E.blocks b).startIdx := by
      have hc := E.chained b; rw [hbOtherOrd b hne] at hc; exact hc.symm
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
          boundaryEdgeApex D (E.blocks b).startIdx} : Finset (Fin D.m)) := by
      rw [hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact h
  have hShS : P.vertex idx ∈ ShellSites D := by
    have hm : P.vertex idx ∈ excisedInteriorSites E ∩
        DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := P.vertex_mem idx
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedInteriorSites_inter_shell E] at hm
    exact (Finset.mem_sdiff.mp hm).1
  have hnotBP : P.vertex idx ∉ BoundarySites D :=
    Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hShS
  have hMapEq : (fan.fanBnds.toFinset.erase bEar).image (fun b => (E.blocks b).startIdx) =
      shellBoundaryEdges D (P.vertex idx) := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase, List.mem_toFinset, shellBoundaryEdges,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, ⟨hne, hb⟩, rfl⟩
      rcases (fan.mem_bnds_iff b).mp hb with ⟨_, hap⟩ | hpar
      · exact (hOrdApex b hne).symm.trans hap
      · exfalso; have hNL := hAllNL b
        cases hblk : E.blocks b <;>
          simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
    · intro hap
      have hkCov : k ∈ Finset.univ.biUnion fun i : Fin cert.B0 => (E.blocks i).excisedBndEdges := by
        rw [E.bnd_cover]; exact Finset.mem_univ k
      obtain ⟨b, _, hkb⟩ := Finset.mem_biUnion.mp hkCov
      have hne : b ≠ bEar := by
        intro hEq
        have hkb' : k ∈ (K4ExcisionBlock.singleEar cd.kEar (hkEarEq ▸ hkEar')).excisedBndEdges := by
          have hb1 : E.blocks b = K4ExcisionBlock.singleEar cd.kEar (hkEarEq ▸ hkEar') := by
            rw [hEq]; subst hkEarEq; exact hbEarDef
          rwa [← hb1]
        rw [K4ExcisionBlock.excisedBndEdges, Finset.mem_insert,
          Finset.mem_singleton] at hkb'
        have hooo : k ∈ oooBoundaryEdges D := by
          rw [cd.ooo_eq, boundaryPrev_eq_ownerPrev, ← cd.kPrev_eq]
          rcases hkb' with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact hnotBP (hap ▸ (Finset.mem_filter.mp hooo).2)
      have hst : (E.blocks b).startIdx = k := by
        have ho := hbOtherOrd b hne
        rw [ho, K4ExcisionBlock.excisedBndEdges, Finset.mem_singleton] at hkb; exact hkb.symm
      refine ⟨b, ⟨hne, (fan.mem_bnds_iff b).mpr (Or.inl ⟨hAllNL b, ?_⟩)⟩, hst⟩
      rw [hOrdApex b hne, hst, hap]
  have hCardErase : (fan.fanBnds.toFinset.erase bEar).card = fanDegree D (P.vertex idx) := by
    change (fan.fanBnds.toFinset.erase bEar).card = (shellBoundaryEdges D (P.vertex idx)).card
    rw [← hMapEq, Finset.card_image_of_injective _ (excisedComplex_startIdx_inj' E)]
  have hbEarInIff : bEar ∈ fan.fanBnds.toFinset ↔ P.vertex idx = cd.sCut := by
    rw [List.mem_toFinset, fan.mem_bnds_iff]
    constructor
    · rintro (⟨_, hap⟩ | hpar)
      · exact hap.symm.trans hEarApex
      · exfalso; have hNL := hAllNL bEar
        cases hblk : E.blocks bEar <;>
          simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
    · intro hEq; exact Or.inl ⟨hAllNL bEar, hEarApex.trans hEq.symm⟩
  change fan.fanBnds.length = fanDegree D (P.vertex idx) + if P.vertex idx = cd.sCut then 1 else 0
  rw [← List.toFinset_card_of_nodup fan.bnds_nodup]
  by_cases hcut : P.vertex idx = cd.sCut
  · rw [ite_eq_left hcut, ← hCardErase, Finset.card_erase_add_one (hbEarInIff.mpr hcut)]
  · rw [ite_eq_right hcut, Nat.add_zero, ← hCardErase,
      Finset.erase_eq_of_notMem (mt hbEarInIff.mp hcut)]

/-- **UNCONDITIONAL `(fan idx).fanBnds.length ≤ gReqByB D.B` for ALL `a = 0, D.B ≤ 18` slices**
(covers `fd[174]` at `B = 18, e1 = 1` without needing `maxCoreFanDegree ≤ 2`!)
via `unconditional_maxFanDegree_le_gReqByB` + `angle_dlen4_two_edge_cap_excluded`. -/
theorem a0_fanBnds_len_le_gReqByB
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
  have hAllNL := all_nonLeaf_of_a0 hWF ha0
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
          simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
    have hLe : fan.fanBnds.length ≤ fanDegree D s := by
      calc fan.fanBnds.length = fan.fanBnds.toFinset.card :=
            (List.toFinset_card_of_nodup fan.bnds_nodup).symm
        _ = (fan.fanBnds.toFinset.image (fun b => (E.blocks b).startIdx)).card :=
            (Finset.card_image_of_injective _ (excisedComplex_startIdx_inj' E)).symm
        _ ≤ (shellBoundaryEdges D s).card := Finset.card_le_card hSub
        _ = fanDegree D s := rfl
    have hShS : s ∈ ShellSites D := by
      have hm : s ∈ excisedInteriorSites E ∩
          DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := P.vertex_mem idx
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedInteriorSites_inter_shell E] at hm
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
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, K4ExcisionBlock.startIdx,
        K4ExcisionBlock.stepLen, hb] at hNL hbEarNO ⊢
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
        intro h1'
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hy1 : 1 ≤ (E.blocks (blkAt y)).stepLen := h1' y List.mem_cons_self
        have hy2 : ys.length ≤ (ys.map fun u => (E.blocks (blkAt u)).stepLen).sum :=
          ihy (fun z hz => h1' z (List.mem_cons_of_mem y hz))
        omega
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
          have hx1 : 1 ≤ (E.blocks (blkAt x)).stepLen := h1 x List.mem_cons_self
          omega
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
      rw [E.chained (blkAt t)]
      congr 2; dsimp only [blkAt]; rw [Function.iterate_succ_apply']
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
          simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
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
          simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
  have h2a2M_lt : 2 * Real.arcsin (2 / M0) < 12 / 10 := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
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
      have hpos_g : 0 < scaledPolarGap D k := hB4.2.2.1 k
      have hle_pi : scaledPolarGap D k ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hcr_pos : 0 < DiskCovering.Geometry.Basic.cross p q := hB4.2.1 k
        have hsin_np : Real.sin (scaledPolarGap D k) ≤ 0 := by
          have hnn : 0 ≤ Real.sin (scaledPolarGap D k - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hid.2.1])
          rw [Real.sin_sub_pi] at hnn; linarith
        have hlen_nn : 0 ≤ DiskCovering.Geometry.Basic.length p * DiskCovering.Geometry.Basic.length q :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hcr_eq : DiskCovering.Geometry.Basic.cross p q =
            DiskCovering.Geometry.Basic.length p * DiskCovering.Geometry.Basic.length q *
              Real.sin (scaledPolarGap D k) := hid.2.2.2.1
        nlinarith
      have hq : ownerStep D 1 k = D.boundary.next k := rfl
      have hEqA : angle (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (ownerStep D 1 k))) =
          min (scaledPolarGap D k) (2 * Real.pi - scaledPolarGap D k) := hid.2.2.2.2
      rw [hq] at hEqA
      change angle p q = _ at hEqA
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
      have hlo := Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 10 by norm_num)
      linarith
    linarith
  have hspan_add : ∀ (a b : Nat) (x : Fin D.B),
      chainPolarSpan D (a + b) x =
      chainPolarSpan D a x + chainPolarSpan D b (ownerStep D a x) := by
    intro a b x
    unfold chainPolarSpan
    rw [Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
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
          4 * (scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j)))
          (sq_nonneg (Real.sin (angle p q / 2)))
        rw [hsq_eq] at hlt16
        linarith [sq_nonneg (scaledNormRadius D (D.boundary.owner i) - scaledNormRadius D (D.boundary.owner j))]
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
      have h0 : arcLen 0 = 0 := rfl
      rw [h0]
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
      have hA1 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D (arcLen (t + 1)) (E.blocks bStart).startIdx)) := by
        rw [hEndPos (t + 1)]; exact hAdjStart (t + 1) ht
      have hang := hpair_ang (hAdjStart 0 (by omega)) hA1
      change angle (scaledCenter D (D.boundary.owner (E.blocks bStart).startIdx))
        (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t + 1)) (E.blocks bStart).startIdx))) < _ at hang
      rw [hid.2.2.2.2, min_lt_iff] at hang
      rcases hang with h1 | h2
      · exact h1
      · linarith [Real.pi_gt_three]
  have hAG : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D (arcLen g) (E.blocks bStart).startIdx)) := by
    rw [hEndPos g]; exact hAdjStart g le_rfl
  exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hL_lt_B
    (hAdjStart 0 (by omega)) hAG
    (hshort_all g le_rfl)
    (by rcases (show D.B = 15 ∨ D.B = 16 ∨ D.B = 17 ∨ D.B = 18 by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; omega) with h | h | h | h <;>
        simp [h, gReqByB] at hL_ge ⊢ <;> omega)

/-- Exact bridge linking `CD:= (canonicalizeCorridorDecomp_sameCert_gThr ...).val`
to `ExcisedVertexFanData.fanBnds.length` for core sites, single-pocket tips, and
double-pocket endpoints `(sT, sM)`. -/
theorem a0_canon_fan_length_bridge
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
    (hNo00 : K4No00Guard D cert) (ha0 : cert.a = 0) :
    let CD := (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
    (∀ j : Fin CD.R, (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
    (∀ j : Fin CD.R, ∃ idx : Fin P.size,
      P.vertex idx = CD.core j ∧
      CD.core j ∈ ShellSites D \ singlePocketSites D ∧
      (CD.core_sig j).g = (fan idx).fanBnds.length) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          ∃ idx : Fin P.size,
            P.vertex idx = tip ∧ tip ∈ singlePocketSites D ∧
            tipSig.g = (fan idx).fanBnds.length
      | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
          ∃ (idxT idxM : Fin P.size),
            P.vertex idxT = sT ∧ P.vertex idxM = sM ∧
            sT ∈ ShellSites D \ singlePocketSites D ∧
            sM ∈ ShellSites D \ singlePocketSites D ∧
            gT = (fan idxT).fanBnds.length ∧ gM = (fan idxM).fanBnds.length
      | .directSSO _ => True) := by
  intro CD P fan
  let hRes := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00
  have hNoLeaf : E.excisedLeafSites = ∅ :=
    Finset.card_eq_zero.mp (by rw [excisedComplex_leaves_card_eq_leafBlocks E, hWF.leaf_count, ha0])
  have hCntEq := survivingPocketCounts_eq_of_noLeaf E hNoLeaf
  let CR := extractDeepCoreRing D hT hConn
  let st := extractExcisedCoreStep D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
    hWF.leaf_per_site_le_one hNoP3 (no_double_leaf_of_a0 hWF ha0) P CR
  have hGLR : ∀ j : Fin CD.R, (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0 :=
    fun j => hRes.property.2.2.2.1 j (CD.core_lp_guard ha0 j)
  refine ⟨hGLR, fun j => ?_, fun j => ?_⟩
  · have hNotTip : CD.core j ∈ ShellSites D \ singlePocketSites D := by
      have hSh : CD.core j ∈ ShellSites D := (Finset.mem_sdiff.mp (CD.core_surv j)).1
      refine Finset.mem_sdiff.mpr ⟨hSh, fun hSng => ?_⟩
      have hPure := (Finset.mem_filter.mp hSng).1
      have hne : CD.core j ≠ CD.deepRight j := fun h =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) hSh (h ▸ CD.deepRight_mem j)
      have hadj := adjacent_of_face D (CD.dssFace j) hne
        (by rw [CD.dssFace_verts j]; simp) (by rw [CD.dssFace_verts j]; simp)
      exact (Finset.mem_filter.mp hPure).2 (CD.deepRight j) (CD.deepRight_mem j) hadj
    have hEqSig : (CD.core_sig j).g = (CD.coreFanBnds j).length := by
      have hf := CD.coreFanBnds_len j
      have hlp := CD.core_lp_guard ha0 j
      simp [K4ShellSig.fanBlocks, hlp] at hf; exact hf.symm
    exact ⟨(st j).idxCore, (st j).idxCore_eq, hNotTip, hEqSig⟩
  · cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      obtain ⟨fanF0, hStEq⟩ : ∃ fanF0, (st j).step = .singlePocket tip tipSig fSss fL fR fanF0 fanB fanP := by
        have hEq0 : DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step =
            .singlePocket tip tipSig fSss fL fR fanF fanB fanP := hst
        cases h0 : (st j).step with
        | directSSO _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
        | singlePocket t' ts' s' l' r' f' b' p' =>
          rw [h0] at hEq0; unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf at hEq0
          injection hEq0 with ht hts hs hl hr _ hb hp
          subst ht hts hs hl hr hb hp
          exact ⟨f', rfl⟩
      have hss := (st j).single_shell_spec _ _ _ _ _ _ _ _ hStEq
      have htipSng : tip ∈ singlePocketSites D := by
        have hm := hss.2.1
        refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hm).1).1,
          fun w hw => (Finset.mem_filter.mp hm).2 w (by rw [hCntEq.2.1]; exact hw)⟩
      have hAdv2 : (st j).stepAdv = 2 := by have := (st j).stepAdv_eq; rw [hStEq] at this; exact this
      have hB1 := (st j).fanBnds_eq
      rw [hStEq, hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hB1
      simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply] at hB1
      have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds :=
        List.append_cancel_left hB1
      have hlen := CD.step_len_ok j; rw [hst] at hlen
      have hlp : tipSig.isLp = false := hlen.2.2 ha0
      have hTipG : tipSig.g = fanB.length := by
        have h1 := hlen.1; simp [K4ShellSig.fanBlocks, hlp] at h1; exact h1.symm
      have htipEq : P.vertex (finRotate P.size (st j).idxCore) = tip := by
        have hP := (st j).shellSites_perm
        rw [hStEq, hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hP
        simp only [K4CorridorStep.shellSites, List.map_cons, List.map_nil, Fin.val_zero,
          Fin.val_succ, Function.iterate_zero_apply, (st j).idxCore_eq] at hP
        exact List.eq_of_mem_singleton (hP.cons_inv.subset (List.mem_singleton_self tip)) |>.symm
      exact ⟨finRotate P.size (st j).idxCore, htipEq, htipSng, by rw [hTipG, hFanBEq]⟩
    | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
      obtain ⟨fanF0, hStEq⟩ : ∃ fanF0, (st j).step = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF0 fanB := by
        have hEq0 : DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step =
            .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB := hst
        cases h0 : (st j).step with
        | directSSO _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
        | singlePocket _ _ _ _ _ _ _ _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
        | doublePocket o' sT' sM' gT' gM' hgT' f1' f2' s1' s2' s3' fF' fB' =>
          rw [h0] at hEq0; unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf at hEq0
          injection hEq0 with ho hsT hsM hgT_e hgM_e hf1 hf2 hs1 hs2 hs3 _ hfB
          subst ho hsT hsM hgT_e hgM_e hf1 hf2 hs1 hs2 hs3 hfB
          exact ⟨fF', rfl⟩
      have hds := (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hStEq
      have heDP : ({sT, sM} : Finset (Fin D.m)) ∈ doublePocketEdges D := by
        have hm := hds.2.1
        rw [survivingDoublePocketEdges, Finset.mem_filter] at hm
        obtain ⟨hE, u, v, hu, hv, huv, heq, hnu, hnv⟩ := hm
        rw [hCntEq.2.1] at hu hv hnu hnv
        exact Finset.mem_filter.mpr ⟨hE, u, v, hu, hv, huv, heq, hnu, hnv⟩
      have hNotSng_of_mem {x : Fin D.m} (hx : x ∈ ({sT, sM} : Finset (Fin D.m))) :
          x ∈ ShellSites D \ singlePocketSites D := by
        obtain ⟨_, u, v, hu, hv, _, heq, hnu, hnv⟩ := Finset.mem_filter.mp heDP
        rw [heq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, fun hSng => ?_⟩
          exact (Finset.mem_filter.mp hSng).2 v hv
            (mem_neighbors.mp (Finset.mem_inter.mp (by rw [hnu]; simp : v ∈ _)).1)
        · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1, fun hSng => ?_⟩
          exact (Finset.mem_filter.mp hSng).2 u hu
            (mem_neighbors.mp (Finset.mem_inter.mp (by rw [hnv]; simp : u ∈ _)).1)
      have hMemT : sT ∈ (st j).step.shellSites := by rw [hStEq]; simp [K4CorridorStep.shellSites]
      have hMemM : sM ∈ (st j).step.shellSites := by rw [hStEq]; simp [K4CorridorStep.shellSites]
      have hIdxOf (x : Fin D.m) (hx : x ∈ (st j).step.shellSites) :
          ∃ idx : Fin P.size, P.vertex idx = x := by
        have hP := (st j).shellSites_perm.subset (List.mem_cons_of_mem _ hx)
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hP
        exact ⟨(finRotate P.size)^[r.val] (st j).idxCore, rfl⟩
      obtain ⟨idxT, hidxT⟩ := hIdxOf sT hMemT
      obtain ⟨idxM, hidxM⟩ := hIdxOf sM hMemM
      have hfbT := (st j).fan_bounds_ok sT (List.mem_cons_of_mem _ hMemT) idxT hidxT
      have hfbM := (st j).fan_bounds_ok sM (List.mem_cons_of_mem _ hMemM) idxM hidxM
      have hC_ne : ∀ {x : Fin D.m}, x ∈ ({sT, sM} : Finset (Fin D.m)) → x ≠ CR.core j := by
        intro x hx hEq
        have hShC : CR.core j ∈ deepShellSites D := CR.core_mem_deepShell j
        obtain ⟨_, u, v, hu, hv, _, heq, _, _⟩ := Finset.mem_filter.mp heDP
        have hxP : x ∈ pureShellSites D := by
          rw [heq] at hx; rcases Finset.mem_insert.mp hx with rfl | h
          · exact hu
          · rw [Finset.mem_singleton.mp h]; exact hv
        obtain ⟨w, hwD, hadj⟩ := (Finset.mem_filter.mp hShC).2
        exact (Finset.mem_filter.mp hxP).2 w hwD (hEq ▸ hadj)
      have hTM_ne : sT ≠ sM := by
        obtain ⟨_, u, v, _, _, huv, heq, _, _⟩ := Finset.mem_filter.mp heDP
        have hcard : ({sT, sM} : Finset (Fin D.m)).card = 2 := by rw [heq, Finset.card_pair huv]
        intro h; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
      have hT_len : gT = (fan idxT).fanBnds.length := by
        rcases hfbT with ⟨heq, _⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩ |
            ⟨o', sT', sM', gT', gM', hgT', f1', f2', s1', s2', s3', fF', fB', hEq, hor⟩
        · exact (hC_ne (by simp) heq).elim
        · rw [hStEq] at hEq; nomatch hEq
        · rw [hStEq] at hEq
          injection hEq with _ hsT_e hsM_e hgT_e _ _ _ _ _ _ _ _
          subst hsT_e hsM_e hgT_e
          rcases hor with ⟨_, h⟩ | ⟨heq, _⟩
          · exact h.symm
          · exact (hTM_ne heq).elim
      have hM_len : gM = (fan idxM).fanBnds.length := by
        rcases hfbM with ⟨heq, _⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩ |
            ⟨o', sT', sM', gT', gM', hgT', f1', f2', s1', s2', s3', fF', fB', hEq, hor⟩
        · exact (hC_ne (by simp) heq).elim
        · rw [hStEq] at hEq; nomatch hEq
        · rw [hStEq] at hEq
          injection hEq with _ hsT_e hsM_e _ hgM_e _ _ _ _ _ _ _
          subst hsT_e hsM_e hgM_e
          rcases hor with ⟨heq, _⟩ | ⟨_, h⟩
          · exact (hTM_ne heq.symm).elim
          · exact h.symm
      exact ⟨idxT, idxM, hidxT, hidxM, hNotSng_of_mem (by simp), hNotSng_of_mem (by simp), hT_len, hM_len⟩

end FanDegreeBridges

/-! ## Section 2b: Helper Bridge for `canonicalizeCorridorDecomp` (`no00` rebound) -/

section CanonBridgeRebound

private theorem a0_canon_fan_length_bridge_canon
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (ha0 : cert.a = 0) :
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
    (∀ j : Fin CD.R, (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
    (∀ j : Fin CD.R, ∃ idx : Fin P.size,
      P.vertex idx = CD.core j ∧
      CD.core j ∈ ShellSites D \ singlePocketSites D ∧
      (CD.core_sig j).g = (fan idx).fanBnds.length) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          ∃ idx : Fin P.size,
            P.vertex idx = tip ∧ tip ∈ singlePocketSites D ∧
            tipSig.g = (fan idx).fanBnds.length
      | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
          ∃ (idxT idxM : Fin P.size),
            P.vertex idxT = sT ∧ P.vertex idxM = sM ∧
            sT ∈ ShellSites D \ singlePocketSites D ∧
            sM ∈ ShellSites D \ singlePocketSites D ∧
            gT = (fan idxT).fanBnds.length ∧ gM = (fan idxM).fanBnds.length
      | .directSSO _ => True) := by
  let c' : K4SliceCert := { cert with no00 := false }
  have hchk' : checkK4Slice c' = true := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkK4Slice_no00_false hchk
  have hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  have hWF' : K4ExcisedWellFormed D c' E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  have h := a0_canon_fan_length_bridge D hT hchk' hMatch' E
    (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF'
    hNoP3 (K4No00Guard.of_false rfl) ha0
  have h1 : ∀ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.core_sig j).gL = 0 ∧
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.core_sig j).gR = 0 := h.1
  have h2 : _ := h.2.1
  have h3 : ∀ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.R,
      match (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          ∃ idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size,
            (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex idx = tip ∧
            tip ∈ singlePocketSites D ∧
            tipSig.g = (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
              (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idx).fanBnds.length
      | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
          ∃ (idxT idxM : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size),
            (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex idxT = sT ∧
            (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex idxM = sM ∧
            sT ∈ ShellSites D \ singlePocketSites D ∧
            sM ∈ ShellSites D \ singlePocketSites D ∧
            gT = (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
              (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idxT).fanBnds.length ∧
            gM = (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
              (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idxM).fanBnds.length
      | .directSSO _ => True := fun j => by
    have hj := h.2.2 j
    cases hs : (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ =>
      have hs' : (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk' hMatch' E
          (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF' hNoP3 (K4No00Guard.of_false rfl)).val.step j = _ := hs
      rw [hs'] at hj; exact hj
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hs' : (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk' hMatch' E
          (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF' hNoP3 (K4No00Guard.of_false rfl)).val.step j = _ := hs
      rw [hs'] at hj; exact hj
  exact ⟨h1, h2, h3⟩

end CanonBridgeRebound

/-! ## Section 3: Closed `d2PeelFd174Params` (`fd[174]`) -/

section Fd174Closed

private theorem decodePeelBundlePair_eq_some {fdIdx : Nat} {pi : Fin 4} {bi : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hLoc : peelBundleLoc fdIdx = some (pi, bi))
    (hbi : bi < (peelBunPayloads pi).size) (hpi : bi < (peelPotPayloads pi).size)
    (hdB : (peelBunPayloads pi)[bi].decode = some rawBun)
    (hdP : (peelPotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots) :
    DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.decodePeelBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
  unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.decodePeelBundlePair
  rw [hLoc]; dsimp only
  rw [Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi]
  simp only [hdB, hdP, hB, hP]

/-- Helper: extract `bun.nTarget = 30` and slice profile directly for `fd[174]` (`Part04[7]`). -/
theorem fd174_bundle_header_of_decode
    {rawBun : Array Int} {bun : K4RawBundle}
    (h7B : 7 < (peelBunPayloads ⟨1, by decide⟩).size)
    (hdB : (peelBunPayloads ⟨1, by decide⟩)[7].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun) :
    bun.kind = 101 ∧ bun.nTarget = 30 ∧ bun.slices.size = 1 ∧
    let sl := bun.slices.getD 0 default
    sl.B = 18 ∧ sl.K = 10 ∧ sl.d = 2 ∧ sl.e1 = 1 ∧ sl.a = 0 ∧ sl.e2 = 0 ∧
    sl.fLo = 0 ∧ sl.fHi = 0 ∧ sl.maxC2 = 1 ∧ sl.maxMp = 0 ∧ sl.factoredC6 = 1 ∧
    sl.gMax = 4 ∧ sl.s1gMax = 3 ∧ sl.gThrPrice = 3 ∧ sl.reg = 1 ∧
    sl.degDMin = 4 ∧ sl.degDMax = 8 ∧ sl.degCap = 8 := by
  have h1 := d2Peel_5_slices_decoded_ok.2.2.2.2
  have h2 := d2Peel_5_exact_profile_ok
  unfold checkFd174Header at h1
  unfold checkD2PeelExactProfiles at h2
  simp only [Bool.and_eq_true] at h2
  have h174 := h2.2
  have h7eq : ((peelBunPayloads ⟨1, by decide⟩)[7]?.bind Payload.decode |>.bind decodeK4RawBundle) =
      some bun := by
    rw [Array.getElem?_eq_getElem h7B]; simp only [Option.bind_some, hdB, hB]
  unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.decodePeelBundlePair at h1
  rw [d2PeelFd174Loc] at h1; dsimp only at h1
  rw [Array.getElem?_eq_getElem h7B] at h1
  cases hPOpt : (peelPotPayloads ⟨1, by decide⟩)[7]? with
  | none => rw [hPOpt] at h1; cases h1
  | some pPay =>
    rw [hPOpt] at h1; dsimp only at h1
    rw [hdB] at h1
    cases hDP : pPay.decode with
    | none => rw [hDP] at h1; cases h1
    | some rp =>
      rw [hDP] at h1; dsimp only at h1; rw [hB] at h1
      cases hP : decodeK4Pot rp with
      | none => rw [hP] at h1; cases h1
      | some pots =>
        rw [hP] at h1
        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h1
        rw [show peelBundleLoc 174 = some (⟨1, by decide⟩, 7) from rfl] at h174
        change (match ((peelBunPayloads ⟨1, by decide⟩)[7]?.bind Payload.decode |>.bind decodeK4RawBundle) with
          | some bun' => _ | none => false) = true at h174
        rw [h7eq] at h174
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at h174
        rcases h1 with ⟨hk, hnt, hsz, _, hB18, hK10, hd2, he1, ha0, he2, hfL, hfH, _, _, _, hmc, hgM, hs1g, hgT, _, hfc, _⟩
        rcases h174 with ⟨_, _, _, _, _, _, _, _, _, _, _, hmp, _, _, _, _, hreg, hdMin, hdMaxCap, hdMax8, _⟩
        have hdM8 : (bun.slices.getD 0 default).degDMax = 8 := by simpa using hdMax8
        exact ⟨hk, hnt, hsz, hB18, hK10, hd2, he1, ha0, he2, hfL, hfH, hmc, hmp, hfc,
          hgM, hs1g, hgT, hreg, hdMin, hdM8, hdMaxCap.symm.trans hdM8⟩

/-- **Task 2 Closed (`d2PeelFd174Params_hG_closed`)**:
Discharges `hm30`, `gCore ≤ 4`, `s1gMax = 3` (vacuous from `c1 = 0`), `gT ≤ 4 ∧ gM ≤ 4`,
AND `ear2DomainItems ∧ gT + gM + 2 ≤ cert.B0` unconditionally for `fd[174]`. -/
theorem d2PeelFd174Params_hG_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h7B : 7 < (peelBunPayloads ⟨1, by decide⟩).size)
    (_h7P : 7 < (peelPotPayloads ⟨1, by decide⟩).size)
    (hdB : (peelBunPayloads ⟨1, by decide⟩)[7].decode = some rawBun)
    (_hdP : (peelPotPayloads ⟨1, by decide⟩)[7].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (_hP : decodeK4Pot rawPot = some pots)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      (singlePocketCount D) (doublePocketCount D))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false)
    (hc1 : singlePocketCount D = 0) :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hm30 : D.m = 30 :=
      hMatch.m_eq.trans ((initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
        (fd174_bundle_header_of_decode h7B hdB hB).2.1)
    let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
    let CD := (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
      hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)).val
    D.m = 30 ∧
    (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) := by
  intro ec hCoreE hWF hm30 hNoP3 CD
  have hwfF := initSliceEnv_wf hcache hinit
  have hpEq := hwfF.2.2.2.2.1
  obtain ⟨hk101, _, hsz1, hB18Sl, _, _, _, _, _, _, _, _, hmp0Sl, _, hgM4Sl, _, _, _, _, _, _⟩ :=
    fd174_bundle_header_of_decode h7B hdB hB
  have h0lt : 0 < bun.slices.size := by omega
  have hNotCm4 : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hwf.kind_eq; rw [hwfF.2.1, hk101] at hk
    intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
    simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk
  have hB18D : D.B = 18 := by
    have hm := hMatch.B_eq; simp only [hNotCm4, ↓reduceIte] at hm
    exact hm.symm.trans (hwfF.2.2.2.2.2.2.1.trans hB18Sl)
  have hgM4 : env.p.gMax = 4 := (congrArg (·.gMax) hpEq).trans hgM4Sl
  have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmp0Sl
  have hBr := a0_canon_fan_length_bridge D hT hchk hMatch ec.E
    hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00) ha0
  have hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax := fun j => by
    obtain ⟨idx, _, _, hEq⟩ := hBr.2.1 j
    rw [hEq, hgM4]
    simpa [hB18D, gReqByB] using a0_fanBnds_len_le_gReqByB D hT hm30 hConn ec.E hCoreE hWF ha0 (by omega) idx
  have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
    ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0))
  have hCntEq := survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
  have hCDcnt := canonicalizeCorridorDecomp_sameCert_counts_gThr D hT hchk hMatch ec.E
    hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
  have hTipVac : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True := fun j => by
    cases hst : CD.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ =>
      have hc0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket).length = 0 :=
        CD.singlePocket_count_eq.trans (hCDcnt.1.trans (hCntEq.2.2.1.trans hc1))
      have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket).length :=
        List.length_pos_iff_exists_mem.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by
          simp [hst, K4CorridorStep.isSinglePocket]⟩⟩
      omega
  have hDpG : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True := fun j => by
    have hstep := hBr.2.2 j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
      have hstep' := hstep
      have hst' : (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
          hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)).val.step j = _ := hst
      rw [hst'] at hstep'
      obtain ⟨idxT, idxM, _, _, _, _, hEqT, hEqM⟩ := hstep'
      simp only [hEqT, hEqM, hgM4]
      have ht := a0_fanBnds_len_le_gReqByB D hT hm30 hConn ec.E hCoreE hWF ha0 (by omega) idxT
      have hm := a0_fanBnds_len_le_gReqByB D hT hm30 hConn ec.E hCoreE hWF ha0 (by omega) idxM
      rw [hB18D] at ht hm; change _ ≤ 4 at ht hm; exact ⟨ht, hm⟩
  have hDom : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True := by
    have hC2Zero : env.c.maxC2 = false → CD.c2Count = 0 := fun hmc =>
      hCDcnt.2.trans (hCntEq.2.2.2.trans (hGuards.c2_zero hmc))
    have hE := ear2DomainItems_mem_of_a0 (pi := ⟨4, by decide⟩) (bi := 7) (si := 0)
      hcache h7B hdB hB h0lt hinit CD hMatch ha0 hC2Zero hCoreG hBr.1
      (fun j => by
        have hdp := hDpG j
        cases hst : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          have hst' : CD.step j = _ := hst
          rw [hst'] at hdp
          exact ⟨hdp.1, hdp.2, by rw [hmp0]; simp; omega⟩)
    intro j; have hj := hE j; cases hst : CD.step j <;> simp only [hst] at hj ⊢; exact hj
  exact ⟨hm30, hCoreG, hTipVac, hDpG, hDom⟩

/-- **Full closed `d2PeelFd174Params`** using `hEntSpec` and `hcache`
(zero `hBuild`, zero `hG`, zero `hm30`, zero `hDomMem`!). -/
theorem d2PeelFd174Params_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h7B : 7 < (peelBunPayloads ⟨1, by decide⟩).size)
    (h7P : 7 < (peelPotPayloads ⟨1, by decide⟩).size)
    (hdB : (peelBunPayloads ⟨1, by decide⟩)[7].decode = some rawBun)
    (hdP : (peelPotPayloads ⟨1, by decide⟩)[7].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (_hSlOk : checkK4OnlineSliceEnv env = true)
    (hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      (singlePocketCount D) (doublePocketCount D))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false)
    (hc1 : singlePocketCount D = 0) :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hm30 : D.m = 30 :=
      hMatch.m_eq.trans ((initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
        (fd174_bundle_header_of_decode h7B hdB hB).2.1)
    let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
    let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
      hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  intro ec hCoreE hWF hm30 hNoP3 CDsub
  have hUseIcF := peel_fd174_useIntCore_false (eval := nkK2Evaluator actualK4_hK2) hcache h7B hdB hB
    (pi1 := pi1) (entries := entries) hinit
  have hwfF := initSliceEnv_wf hcache hinit
  have hpEq := hwfF.2.2.2.2.1
  obtain ⟨_, _, hsz1, _, _, hd2Sl, _, ha0Sl, _, _, _, hmc1Sl, hmp0Sl, hfac1Sl, _, _, _, hreg1,
    hdMin4, hdMax8, hcap8⟩ := fd174_bundle_header_of_decode h7B hdB hB
  have h0lt : 0 < bun.slices.size := by omega
  have hfac1 : env.p.factoredC6 = 1 := (congrArg (·.factoredC6) hpEq).trans hfac1Sl
  have hmc1 : env.c.maxC2 = true := by rw [hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmc1Sl]; rfl
  have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmp0Sl
  have hRegNe0 : env.p.reg ≠ 0 := by rw [congrArg (·.reg) hpEq]; change (bun.slices.getD 0 default).reg ≠ 0; rw [hreg1]; decide
  have hd2E : env.c.d = 2 := hwfF.2.2.2.2.2.2.2.2.1.trans hd2Sl
  have hd2D : deepCount D = 2 := hMatch.d_eq.trans hd2E
  have hres174 := d2PeelFd174Params_hG_closed D hT hcache h7B h7P hdB hdP hB hP env pi1 entries hwf hinit
    hchk hMatch hGuards hConn ha0 hNo00 hc1
  dsimp only at hres174
  obtain ⟨_, hCoreG, hTipG, hDpG, hDom⟩ := hres174
  have hTipG' : ∀ j : Fin CDsub.val.R, match CDsub.val.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True := hTipG
  have hDpG' : ∀ j : Fin CDsub.val.R, match CDsub.val.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True := hDpG
  have hDom' : ∀ j : Fin CDsub.val.R, match CDsub.val.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CDsub.val.core_sig j),
           DPState.ofShellSig (CDsub.val.core_sig (finRotate CDsub.val.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True := hDom
  refine ⟨⟨hCoreG, fun hr => (hRegNe0 hr).elim,
    fun j => by
      have h := hTipG' j
      cases hs : CDsub.val.step j <;> simp only [hs] at h ⊢; exact h, ?_, ?_, ?_, fun h => by rw [hUseIcF] at h; cases h⟩,
    fun h => by rw [hUseIcF] at h; cases h⟩
  · intro j
    have h := hDpG' j
    cases hs : CDsub.val.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
      have hs' : CDsub.val.step j = _ := hs; rw [hs'] at h
      simp only [hmp0, Nat.not_lt_zero, ↓reduceIte]; exact ⟨h.1, h.2, by omega⟩
  · intro v hv
    refine ⟨by rw [congrArg (·.degDMin) hpEq]; change (bun.slices.getD 0 default).degDMin ≤ _; rw [hdMin4]; exact interior_degree_ge_four D (DeepSites_subset_interior D hv),
      fun _ => by rw [congrArg (·.degDMin) hpEq, congrArg (·.degCap) hpEq]; change (bun.slices.getD 0 default).degDMin ≤ (bun.slices.getD 0 default).degCap; omega,
      by rw [congrArg (·.degCap) hpEq]; change 4 ≤ (bun.slices.getD 0 default).degCap; omega,
      fun _ => by rw [congrArg (·.degDMax) hpEq, congrArg (·.degCap) hpEq]; change min _ (bun.slices.getD 0 default).degCap ≤ (bun.slices.getD 0 default).degDMax; rw [hdMax8, hcap8]; exact min_le_right _ _,
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun _ hb0 => by rw [(DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.d2_branch_and_dss_of_cover D hT hm30 hd2D v hv).2.1] at hb0; cases hb0⟩
  · intro hFac j
    have h := fc6_weights_ok_of_check_and_build hcache hinit
      (fc6SliceOpt_of_loc (pi := ⟨4, by decide⟩) (bi := 7) (si := 0) h7B hdB hB h0lt)
      (hEntSpec hmc1 hfac1) ec.E CDsub.val
      (fun j' => by have hj := hDom' j'; cases hs' : CDsub.val.step j' <;> simp only [hs'] at hj ⊢; exact hj) hFac j
    cases hs : CDsub.val.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hs' : CDsub.val.step j = _ := hs; rw [hs'] at h; exact h

end Fd174Closed

/-! ## Section 4: Closed `d2PeelBoxedParams` (`fd[149, 150, 181, 201]`) -/

section D2PeelBoxedClosed

/-- Exact `d = 2` `coreTupleOfEuler ∉ exclCoreTuples` bridge from `TwoDeepSectorData`
`(min S.a0 S.a1, max S.a0 S.a1)` for all `4` boxed peel slices `fd[149, 150, 181, 201]`. -/
theorem d2_coreTuple_not_excl_of_sector_pair
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd2 : deepCount D = 2)
    (b : TwoDeepBridge D)
    {excl : List IntCoreTuple}
    (hNotIn : ∀ (gId : Nat), gId = 0 →
      let S := TwoDeepSectorData.ofBridge D b
      ∀ ct ∈ excl, ct.graphId = gId →
        ct.degs.toList ≠ [min S.a0 S.a1, max S.a0 S.a1])
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    coreTupleOfEuler D hd hEuler ∉ excl := by
  intro hMem
  let M := Classical.choice (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.classify_outerplanar_deep_core D hd hEuler).1
  have hgSz : (opCoreCatalog (deepCount D)).size = 1 := by rw [hd2]; rfl
  have hgIdx0 : M.gIdx = 0 := by have := M.hgIdx; omega
  let hS := TwoDeepSectorData.ofBridge D b
  have hdss_eq (v : Fin D.m) (hv : v ∈ DeepSites D) : deepDssCount D v + 2 = siteDegree D v :=
    (DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.d2_branch_and_dss_of_cover D hT hm30 hd2 v hv).2.2
  have hPairEq : ({(M.verts ⟨0, by omega⟩).val, (M.verts ⟨1, by omega⟩).val} : Finset (Fin D.m)) =
      {b.d0, b.d1} := by
    have hD2 : (DeepSites D).card = 2 := by rw [DeepSites_card, hd2]
    have hneM : (M.verts ⟨0, by omega⟩).val ≠ (M.verts ⟨1, by omega⟩).val := fun h => by
      have := M.verts.injective (Subtype.ext h); cases this
    have h1 : ({(M.verts ⟨0, by omega⟩).val, (M.verts ⟨1, by omega⟩).val} : Finset (Fin D.m)) = DeepSites D :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact (M.verts _).property)
        (by rw [Finset.card_pair hneM, hD2])
    have h2 : ({b.d0, b.d1} : Finset (Fin D.m)) = DeepSites D :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rw [b.deep_eq]; exact hx)
        (by rw [Finset.card_pair b.d0_ne_d1, hD2])
    exact h1.trans h2.symm
  set t0 := deepDssCount D (M.verts ⟨0, by omega⟩).val
  set t1 := deepDssCount D (M.verts ⟨1, by omega⟩).val
  have hMinMax : min t0 t1 = min hS.a0 hS.a1 ∧ max t0 t1 = max hS.a0 hS.a1 := by
    have ht0 : t0 = siteDegree D (M.verts ⟨0, by omega⟩).val - 2 := by
      have := hdss_eq _ (M.verts ⟨0, by omega⟩).property; omega
    have ht1 : t1 = siteDegree D (M.verts ⟨1, by omega⟩).val - 2 := by
      have := hdss_eq _ (M.verts ⟨1, by omega⟩).property; omega
    have hm0 : (M.verts ⟨0, by omega⟩).val ∈ ({b.d0, b.d1} : Finset (Fin D.m)) := by
      rw [← hPairEq]; simp
    have hm1 : (M.verts ⟨1, by omega⟩).val ∈ ({b.d0, b.d1} : Finset (Fin D.m)) := by
      rw [← hPairEq]; simp
    have hneM : (M.verts ⟨0, by omega⟩).val ≠ (M.verts ⟨1, by omega⟩).val := fun h => by
      have := M.verts.injective (Subtype.ext h); cases this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
    · exact (hneM (h0.trans h1.symm)).elim
    · rw [ht0, ht1, h0, h1, ← hS.a0_eq, ← hS.a1_eq]; exact ⟨rfl, rfl⟩
    · rw [ht0, ht1, h0, h1, ← hS.a0_eq, ← hS.a1_eq]; exact ⟨min_comm _ _, max_comm _ _⟩
    · exact (hneM (h0.trans h1.symm)).elim
  have hDegsEq : (coreTupleOfMatch M).degs.toList = [min t0 t1, max t0 t1] := by
    unfold coreTupleOfMatch
    dsimp only
    have hgEq : ((opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx).auts = #[#[0, 1], #[1, 0]] := by
      have : ∀ (n : Nat) (hn : n = 2) (i : Nat) (hi : i < (opCoreCatalog n).size),
          ((opCoreCatalog n)[i]'hi).auts = #[#[0, 1], #[1, 0]] := by
        rintro n rfl i hi
        have hi0 : i = 0 := by change i < 1 at hi; omega
        subst hi0; rfl
      exact this _ hd2 _ M.hgIdx
    rw [hgEq]
    have htVec : (Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val) = #[t0, t1] := by
      apply Array.ext
      · simp [hd2]
      · intro i hi1 hi2
        have hi : i < 2 := by simpa [hd2] using hi1
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Array.getElem_ofFn, t0, t1]
    rw [htVec]
    unfold canonAutVec
    have hp01 : (Array.ofFn fun i : Fin 2 =>
        (#[t0, t1] : Array Nat).getD ((#[0, 1] : Array Nat).getD i.val 0) 0) = #[t0, t1] := by
      apply Array.ext
      · simp
      · intro i hi1 hi2; have : i < 2 := by simpa using hi1
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Array.getElem_ofFn]
    have hp10 : (Array.ofFn fun i : Fin 2 =>
        (#[t0, t1] : Array Nat).getD ((#[1, 0] : Array Nat).getD i.val 0) 0) = #[t1, t0] := by
      apply Array.ext
      · simp
      · intro i hi1 hi2; have : i < 2 := by simpa using hi1
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Array.getElem_ofFn]
    change (List.foldl (fun best p =>
      let pv := Array.ofFn fun i : Fin 2 => (#[t0, t1] : Array Nat).getD (p.getD i.val 0) 0
      if DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr pv best == .lt then pv else best) #[t0, t1] [#[0, 1], #[1, 0]]).toList = _
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hp01, hp10]
    have hself : (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr #[t0, t1] #[t0, t1] == .lt) = false := by
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux
      simp only [List.size_toArray, List.length_cons, List.length_nil]
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux]
    rw [hself]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hle : t0 ≤ t1
    · rw [min_eq_left hle, max_eq_right hle]
      have hge : (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr #[t1, t0] #[t0, t1] == .lt) = false := by
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux
        simp only [List.size_toArray, List.length_cons, List.length_nil]
        by_cases heq : t0 = t1
        · rw [heq]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux]
        · have h1 : ¬ t1 < t0 := by omega
          have h2 : t0 < t1 := by omega
          simp [h1, h2]
      rw [hge]; simp
    · have hlt : t1 < t0 := by omega
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      have hltC : (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr #[t1, t0] #[t0, t1] == .lt) = true := by
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux
        simp [hlt]
      rw [hltC]; simp
  have hCtG : (coreTupleOfEuler D hd hEuler).graphId = 0 := hgIdx0
  have hCtD : (coreTupleOfEuler D hd hEuler).degs.toList = [min hS.a0 hS.a1, max hS.a0 hS.a1] := by
    change (coreTupleOfMatch M).degs.toList = _
    rw [hDegsEq, hMinMax.1, hMinMax.2]
  exact hNotIn 0 rfl (coreTupleOfEuler D hd hEuler) hMem hCtG hCtD

/-- Helper: decode `exclCoreTuples` exact values for `fd[149, 150, 181, 201]`. -/
private theorem d2Peel_excl_check_ok :
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeExclCoreTuples 2 #[#[0, 4, 4]]).all (fun ct =>
      ct.graphId == 0 && ct.degs.toList == [4, 4]) = true ∧
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeExclCoreTuples 2 #[#[0, 4, 5]]).all (fun ct =>
      ct.graphId == 0 && ct.degs.toList == [4, 5]) = true ∧
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeExclCoreTuples 2 #[#[0, 4, 4], #[0, 3, 5]]).all (fun ct =>
      ct.graphId == 0 && (ct.degs.toList == [4, 4] || ct.degs.toList == [3, 5])) = true := by
  decide +kernel

/-- **Task 3 Closed (`d2PeelBoxedParams_geom_closed`, `fd[149, 150, 181, 201]`)**:
Discharges `hm30`, ALL 3 fields of `hBoxG` (`gCore`, `s1gMax`, `gT, gM`), AND ALL 4 fields
of `hExclShell` (`c2 = 1`, `survivingShell.card = K`, `coreTupleOfEuler ∉ cert.exclCoreTuples`,
`ear2DomainItems ∧ gT + gM + 2 ≤ cert.B0`) across all `4` boxed peel slices. -/
theorem d2PeelBoxedParams_geom_closed
    (fdIdx : Nat) (hfd : fdIdx ∈ ([149, 150, 181, 201] : List Nat))
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 4} {bi : Nat} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hLoc : peelBundleLoc fdIdx = some (pi, bi))
    (hbi : bi < (peelBunPayloads pi).size) (_hpi : bi < (peelPotPayloads pi).size)
    (hdB : (peelBunPayloads pi)[bi].decode = some rawBun)
    (_hdP : (peelPotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (_hP : decodeK4Pot rawPot = some pots)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    {box : DomainBox} (hMem : extractDomainPoint D ∈ box)
    (hBoxOk : (fdIdx = 149 → box = DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2PeelBox149) ∧
              (fdIdx = 150 → box = DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2PeelBox150) ∧
              (fdIdx = 181 → box = DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2PeelBox181) ∧
              (fdIdx = 201 → box = DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2PeelBox201A ∨ box = DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2PeelBox201B))
    (hEff149 : fdIdx = 149 → ∀ (hq0 : quadCapCount D = 0) (ha0D : attachedLeafCount D = 0)
      (he1D : singleEarCount D = 1), ∀ s ∈ ShellSites D,
      physicalEffFan D hT (coreBlockCover_of_cover D hT ha0D)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1D)) s ≤ 2)
    (hPairOk : ∃ b : TwoDeepBridge D,
      let S := TwoDeepSectorData.ofBridge D b
      let pr := (min S.a0 S.a1, max S.a0 S.a1)
      (fdIdx = 149 → pr ∈ ([(2, 6), (3, 5)] : List (Nat × Nat))) ∧
      (fdIdx = 150 → pr ∈ ([(2, 7), (3, 6)] : List (Nat × Nat))) ∧
      (fdIdx = 181 → pr = (3, 6)) ∧
      (fdIdx = 201 → pr = (2, 6))) :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
        (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 := by
      have hm30' : D.m = 30 := by
        have hd := d2Peel_5_slices_decoded_ok
        have hN30 : bun.nTarget = 30 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
          have hunp {boxes : List DomainBox}
              (hc : DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkBoxedPeelFd fdIdx boxes = true) : bun.nTarget = 30 := by
            unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkBoxedPeelFd at hc
            rw [decodePeelBundlePair_eq_some hLoc hbi _hpi hdB _hdP hB _hP] at hc
            simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc; exact hc.1
          rcases hfd with rfl | rfl | rfl | rfl
          · exact hunp hd.1
          · exact hunp hd.2.1
          · exact hunp hd.2.2.1
          · exact hunp hd.2.2.2.1
        exact hMatch.m_eq.trans ((initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hN30)
      exact noP3_survivingPureShell_of_m30 D hT hm30' ec.E
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    D.m = 30 ∧
    (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.c.maxC2 = true → CD.c2Count = 1) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ec.E.survivingShell.card = env.c.K) ∧
    (∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
      (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
      (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
      coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) := by
  intro ec hCoreE hWF hNoP3 CD
  obtain ⟨pi', pk, bi', hPL, _, hBP, _⟩ := peelLoc_eq_k4Loc fdIdx (by simp at hfd ⊢; tauto)
  have hpiEq : pi = pi' ∧ bi = bi' := by rw [hLoc] at hPL; exact Prod.mk.inj (Option.some.inj hPL)
  rcases hpiEq with ⟨rfl, rfl⟩
  have hbiK : bi < (k4BunPayloads pk).size := hBP ▸ hbi
  have hdBK : (k4BunPayloads pk)[bi].decode = some rawBun := by simpa [hBP] using hdB
  have hwfF := initSliceEnv_wf hcache hinit
  have hpEq := hwfF.2.2.2.2.1
  have hPr := d2Peel_5_exact_profile_ok
  unfold checkD2PeelExactProfiles at hPr; simp only [Bool.and_eq_true] at hPr
  have hUnpack {B K e1 mc2 mp fc6 ic gM s1g : Nat} {excl : List (List Nat)}
      (hb : (match peelBundleLoc fdIdx with
        | some (pi', bi') =>
          match (peelBunPayloads pi')[bi']?.bind Payload.decode |>.bind decodeK4RawBundle with
          | some bun' =>
            bun'.kind != 103 && bun'.slices.size == 1 &&
            let sl := bun'.slices.getD 0 default
            sl.B == B && sl.K == K && sl.d == 2 && sl.e1 == e1 && sl.a == 0 && sl.e2 == 0 &&
            sl.fLo == 0 && sl.fHi == 0 && sl.maxC2 == mc2 && sl.maxMp == mp &&
            sl.factoredC6 == fc6 && sl.useIc == ic && sl.gMax == gM && sl.s1gMax == s1g &&
            sl.reg == 1 && sl.degDMin == 4 && sl.degDMax == sl.degCap &&
            sl.degDMax == (if B == 18 then 8 else 9) &&
            sl.exclCore.toList.map Array.toList == excl
          | none => false
        | none => false) = true) :
      bun.kind ≠ 103 ∧ 0 < bun.slices.size ∧
      (bun.slices.getD 0 default).d = 2 ∧ (bun.slices.getD 0 default).e1 = e1 ∧
      (bun.slices.getD 0 default).a = 0 ∧ (bun.slices.getD 0 default).e2 = 0 ∧
      (bun.slices.getD 0 default).maxC2 = mc2 ∧ (bun.slices.getD 0 default).maxMp = mp ∧
      (bun.slices.getD 0 default).gMax = gM ∧ (bun.slices.getD 0 default).s1gMax = s1g ∧
      (bun.slices.getD 0 default).exclCore.toList.map Array.toList = excl := by
    rw [hLoc] at hb; simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb
    rcases hb with ⟨hk, hsz, _, _, hd, he1, ha0, he2, _, _, hmc, hmp, _, _, hgM, hs1g, _, _, _, _, hex⟩
    exact ⟨hk, by omega, hd, he1, ha0, he2, hmc, hmp, hgM, hs1g, hex⟩
  have hm30 : D.m = 30 := by
    have hd := d2Peel_5_slices_decoded_ok
    have hunp {boxes : List DomainBox} (hc : DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkBoxedPeelFd fdIdx boxes = true) :
        bun.nTarget = 30 := by
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkBoxedPeelFd at hc
      rw [decodePeelBundlePair_eq_some hLoc hbi _hpi hdB _hdP hB _hP] at hc
      simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc; exact hc.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
    have hN30 : bun.nTarget = 30 := by
      rcases hfd with rfl | rfl | rfl | rfl
      · exact hunp hd.1
      · exact hunp hd.2.1
      · exact hunp hd.2.2.1
      · exact hunp hd.2.2.2.1
    exact hMatch.m_eq.trans (hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hN30)
  have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
    ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0))
  have hCntEq := survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
  have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
  have hShellEq : ec.E.survivingShell.card = env.c.K := by
    rw [hCntEq.1, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card]
    have hK := hMatch.K_eq; change shellCount D = env.c.K + env.c.a at hK
    have haE : env.c.a = 0 := ha0; omega
  have hBoxM := (DomainBox.mem_iff box _).mp hMem
  have hCoreSup : (maxCoreFanDegree D : Int) ≤ box.gCore.hi := by
    have h := hBoxM.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  have hTipSup : (maxTipFanDegree D : Int) ≤ box.gTip.hi := by
    have h := hBoxM.2.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  have hc1Eq_of (hi : box.c1.hi = 0) : singlePocketCount D = 0 := by
    have h := hBoxM.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    change box.c1.lo ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ box.c1.hi at h
    omega
  have hc2Eq_of (hl : box.c2.lo = 1) (hh : box.c2.hi = 1) : CD.c2Count = 1 := by
    have h := hBoxM.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    change box.c2.lo ≤ (doublePocketCount D : Int) ∧ (doublePocketCount D : Int) ≤ box.c2.hi at h
    rw [hCDcnt.2, hCntEq.2.2.2]; omega
  -- Note `canonicalizeCorridorDecomp` rebinds `no00:= false` from `canonicalizeCorridorDecomp_sameCert_gThr`,
  -- so `CD.core_sig` and `CD.step` match `a0_canon_fan_length_bridge` directly.
  let c' : K4SliceCert := { materializeK4SliceCert env pi1 entries with no00 := false }
  have hchk' : checkK4Slice c' = true := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkK4Slice_no00_false hchk
  have hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  have hWF' : K4ExcisedWellFormed D c' ec.E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  have hBr := a0_canon_fan_length_bridge_canon D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0
  have hG_of_e0 (hk : bun.kind ≠ 103) (he1s : (bun.slices.getD 0 default).e1 = 0)
      (he2s : (bun.slices.getD 0 default).e2 = 0)
      (hgCLe : box.gCore.hi ≤ (env.p.gMax : Int))
      (hgTLe : box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int)) :
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) := by
    have he1c : (materializeK4SliceCert env pi1 entries).e1 = 0 := hwfF.2.2.2.2.2.2.2.2.2.1.trans he1s
    have he2c : (materializeK4SliceCert env pi1 entries).e2 = 0 := hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he2s
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · obtain ⟨idx, hV, hNotTip, hEq⟩ := hBr.2.1 j
      have hf := a0_e0_fanBnds_len_eq_fanDegree D hT hConn ec.E hCoreE hWF ha0 he1c he2c idx
      dsimp only at hf; rw [hV] at hf
      have hle : fanDegree D (CD.core j) ≤ maxCoreFanDegree D := Finset.le_sup (f := fanDegree D) hNotTip
      have hEq' : (CD.core_sig j).g = fanDegree D (CD.core j) := hEq.trans hf
      omega
    · have hst := hBr.2.2 j
      cases hs : CD.step j with
      | directSSO _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      | singlePocket tip tipSig _ _ _ _ _ _ =>
        rw [hs] at hst; obtain ⟨idx, hV, hSng, hEq⟩ := hst
        have hf := a0_e0_fanBnds_len_eq_fanDegree D hT hConn ec.E hCoreE hWF ha0 he1c he2c idx
        dsimp only at hf; rw [hV] at hf
        have hle : fanDegree D tip ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) hSng
        have hEq' : tipSig.g = fanDegree D tip := hEq.trans hf
        omega
    · have hst := hBr.2.2 j
      cases hs : CD.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => trivial
      | doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
        rw [hs] at hst; obtain ⟨idxT, idxM, hVT, hVM, hNT, hNM, hEqT, hEqM⟩ := hst
        have hfT := a0_e0_fanBnds_len_eq_fanDegree D hT hConn ec.E hCoreE hWF ha0 he1c he2c idxT
        have hfM := a0_e0_fanBnds_len_eq_fanDegree D hT hConn ec.E hCoreE hWF ha0 he1c he2c idxM
        dsimp only at hfT hfM; rw [hVT] at hfT; rw [hVM] at hfM
        have hleT : fanDegree D sT ≤ maxCoreFanDegree D := Finset.le_sup (f := fanDegree D) hNT
        have hleM : fanDegree D sM ≤ maxCoreFanDegree D := Finset.le_sup (f := fanDegree D) hNM
        have := hEqT.trans hfT; have := hEqM.trans hfM
        omega
  have hGuardsAt : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count :=
    (hGuards.toAt hMatch ha0).castCounts (hCDcnt.1.trans hCntEq.2.2.1) (hCDcnt.2.trans hCntEq.2.2.2)
  have hC2Zero : env.c.maxC2 = false → CD.c2Count = 0 := hGuardsAt.c2_zero
  obtain ⟨b, hbP⟩ := hPairOk
  have hExclEq : (materializeK4SliceCert env pi1 entries).exclCoreTuples =
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeExclCoreTuples 2 (bun.slices.getD 0 default).exclCore := by
    change DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeExclCoreTuples env.c.d env.sl.exclCore = _
    rw [hwfF.2.2.2.2.2.2.2.2.1, show (bun.slices.getD 0 default).d = 2 by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl | rfl
      · exact (hUnpack hPr.1.1.1.1).2.2.1
      · exact (hUnpack hPr.1.1.1.2).2.2.1
      · exact (hUnpack hPr.1.1.2).2.2.1
      · exact (hUnpack hPr.1.2).2.2.1, hwfF.2.2.1]
  have hArrEq {xs : Array (Array Nat)} {ls : List (List Nat)}
      (h : xs.toList.map Array.toList = ls) : xs = (ls.map List.toArray).toArray := by
    have hL : xs.toList = ls.map List.toArray := by
      have := congrArg (List.map List.toArray) h
      simp only [List.map_map, Function.comp_def] at this
      have hid : ∀ ys : List (Array Nat), ys.map (fun x => x.toList.toArray) = ys := fun ys => by
        induction ys with | nil => rfl | cons a as ih => simp [ih]
      rwa [hid] at this
    exact Array.toList_inj.mp (by rw [hL])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · obtain ⟨hk, hsz, hd2s, he1s, ha0s, he2s, _, hmps, hgMs, _, hex⟩ := hUnpack hPr.1.1.1.1
    have hNotCm4 : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
      have hke := hwf.kind_eq; rw [hwfF.2.1] at hke
      intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hke
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hke
      split at hke
      · cases hke
      · cases hke
      · exact hk (by assumption)
      · cases hke
    have hq0D : quadCapCount D = 0 := hMatch.e2_eq.trans (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he2s)
    have ha0D : attachedLeafCount D = 0 := hMatch.a_eq.trans ha0
    have he1D : singleEarCount D = 1 := by
      have hm := hMatch.e1_eq; simp only [hNotCm4, ↓reduceIte] at hm
      exact hm.trans (hwfF.2.2.2.2.2.2.2.2.2.1.trans he1s)
    have hgM2 : env.p.gMax = 2 := (congrArg (·.gMax) hpEq).trans hgMs
    have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmps
    have hEff := hEff149 rfl hq0D ha0D he1D
    have hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax := fun j => by
      obtain ⟨idx, hV, _, hEq⟩ := hBr.2.1 j
      have hf := a0_e1_fanBnds_len_eq_physicalEffFan D hT hConn ec.E hCoreE hWF ha0
        (hwfF.2.2.2.2.2.2.2.2.2.1.trans he1s) (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he2s)
        ha0D hq0D he1D idx
      dsimp only at hf; rw [hV] at hf
      have hSh : CD.core j ∈ ShellSites D := (Finset.mem_sdiff.mp (CD.core_surv j)).1
      rw [hEq, hf, hgM2]; exact hEff _ hSh
    have hc1Z : singlePocketCount D = 0 := by rw [hBoxOk.1 rfl] at hBoxM; exact hc1Eq_of (by rw [hBoxOk.1 rfl]; decide)
    have hTipG : ∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True := fun j => by
      cases hs : CD.step j with
      | directSSO _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ =>
        have hc0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket).length = 0 :=
          CD.singlePocket_count_eq.trans (hCDcnt.1.trans (hCntEq.2.2.1.trans hc1Z))
        have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket).length :=
          List.length_pos_iff_exists_mem.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by
            simp [hs, K4CorridorStep.isSinglePocket]⟩⟩
        omega
    have hDpG : ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True := fun j => by
      have hst := hBr.2.2 j
      cases hs : CD.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => trivial
      | doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
        rw [hs] at hst; obtain ⟨idxT, idxM, hVT, hVM, hNT, hNM, hEqT, hEqM⟩ := hst
        have hfT := a0_e1_fanBnds_len_eq_physicalEffFan D hT hConn ec.E hCoreE hWF ha0
          (hwfF.2.2.2.2.2.2.2.2.2.1.trans he1s) (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he2s)
          ha0D hq0D he1D idxT
        have hfM := a0_e1_fanBnds_len_eq_physicalEffFan D hT hConn ec.E hCoreE hWF ha0
          (hwfF.2.2.2.2.2.2.2.2.2.1.trans he1s) (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he2s)
          ha0D hq0D he1D idxM
        dsimp only at hfT hfM; rw [hVT] at hfT; rw [hVM] at hfM
        simp only [hEqT, hfT, hEqM, hfM, hgM2]
        exact ⟨hEff sT (Finset.mem_sdiff.mp hNT).1, hEff sM (Finset.mem_sdiff.mp hNM).1⟩
    refine ⟨hm30, hCoreG, hTipG, hDpG,
      fun _ _ => by rw [hBoxOk.1 rfl] at hBoxM; exact hc2Eq_of (by rw [hBoxOk.1 rfl]; decide) (by rw [hBoxOk.1 rfl]; decide),
      fun _ => hShellEq,
      fun _ hd hEuler => by
        rw [hExclEq, hArrEq hex]
        exact d2_coreTuple_not_excl_of_sector_pair D hT hm30 (hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd2s)) b
          (fun _ _ ct hct _ => by
            have hc := List.all_eq_true.mp d2Peel_excl_check_ok.1 ct hct
            simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.2]
            have hp := hbP.1 rfl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h <;> (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; rw [h1, h2]; decide)) hd hEuler,
      fun j => by
        have hj := ear2DomainItems_mem_of_a0 hcache hbiK hdBK hB hsz hinit CD hMatch ha0 hC2Zero hCoreG hBr.1
          (fun j' => by
            have h := hDpG j'; cases hs : CD.step j' with
            | directSSO _ => trivial | singlePocket _ _ _ _ _ _ _ _ => trivial
            | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
              have hs' : CD.step j' = _ := hs; rw [hs'] at h
              simp only [hmp0, Nat.not_lt_zero, ↓reduceIte]; exact ⟨h.1, h.2, by omega⟩) j
        cases hs : CD.step j <;> simp only [hs] at hj ⊢; exact hj⟩
  · obtain ⟨hk, hsz, hd2s, he1s, _, he2s, _, hmps, hgMs, hs1gs, hex⟩ := hUnpack hPr.1.1.1.2
    have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmps
    have hgM3 : env.p.gMax = 3 := (congrArg (·.gMax) hpEq).trans hgMs
    have hs1g0 : env.p.s1gMax = 0 := (congrArg (·.s1gMax) hpEq).trans hs1gs
    have ⟨hCoreG, hTipG, hDpG⟩ := hG_of_e0 hk he1s he2s
      (by rw [hBoxOk.2.1 rfl, hgM3]; decide) (by rw [hBoxOk.2.1 rfl, hgM3, hs1g0]; decide)
    exact ⟨hm30, hCoreG, hTipG, hDpG,
      fun _ _ => by rw [hBoxOk.2.1 rfl] at hBoxM; exact hc2Eq_of (by rw [hBoxOk.2.1 rfl]; decide) (by rw [hBoxOk.2.1 rfl]; decide),
      fun _ => hShellEq,
      fun _ hd hEuler => by
        rw [hExclEq, hArrEq hex]
        exact d2_coreTuple_not_excl_of_sector_pair D hT hm30 (hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd2s)) b
          (fun _ _ ct hct _ => by
            have hc := List.all_eq_true.mp d2Peel_excl_check_ok.2.1 ct hct
            simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.2]
            have hp := hbP.2.1 rfl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h <;> (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; rw [h1, h2]; decide)) hd hEuler,
      fun j => by
        have hj := ear2DomainItems_mem_of_a0 hcache hbiK hdBK hB hsz hinit CD hMatch ha0 hC2Zero hCoreG hBr.1
          (fun j' => by
            have h := hDpG j'; cases hs : CD.step j' with
            | directSSO _ => trivial | singlePocket _ _ _ _ _ _ _ _ => trivial
            | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
              have hs' : CD.step j' = _ := hs; rw [hs'] at h
              simp only [hmp0, Nat.not_lt_zero, ↓reduceIte]; exact ⟨h.1, h.2, by omega⟩) j
        cases hs : CD.step j <;> simp only [hs] at hj ⊢; exact hj⟩
  · obtain ⟨hk, hsz, hd2s, he1s, _, he2s, _, hmps, hgMs, hs1gs, hex⟩ := hUnpack hPr.1.1.2
    have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmps
    have hgM4 : env.p.gMax = 4 := (congrArg (·.gMax) hpEq).trans hgMs
    have hs1g4 : env.p.s1gMax = 4 := (congrArg (·.s1gMax) hpEq).trans hs1gs
    have ⟨hCoreG, hTipG, hDpG⟩ := hG_of_e0 hk he1s he2s
      (by rw [hBoxOk.2.2.1 rfl, hgM4]; decide) (by rw [hBoxOk.2.2.1 rfl, hgM4, hs1g4]; decide)
    exact ⟨hm30, hCoreG, hTipG, hDpG,
      fun _ hmc => by
        have h := hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hmc, (hUnpack hPr.1.1.2).2.2.2.2.2.2.1] at h; exact absurd h (by decide),
      fun _ => hShellEq,
      fun _ hd hEuler => by
        rw [hExclEq, hArrEq hex]
        exact d2_coreTuple_not_excl_of_sector_pair D hT hm30 (hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd2s)) b
          (fun _ _ ct hct _ => by
            have hc := List.all_eq_true.mp d2Peel_excl_check_ok.2.1 ct hct
            simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.2]
            have h1 := congrArg Prod.fst (hbP.2.2.1 rfl); have h2 := congrArg Prod.snd (hbP.2.2.1 rfl)
            dsimp only at h1 h2; rw [h1, h2]; decide) hd hEuler,
      fun j => by
        have hj := ear2DomainItems_mem_of_a0 hcache hbiK hdBK hB hsz hinit CD hMatch ha0 hC2Zero hCoreG hBr.1
          (fun j' => by
            have h := hDpG j'; cases hs : CD.step j' with
            | directSSO _ => trivial | singlePocket _ _ _ _ _ _ _ _ => trivial
            | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
              have hs' : CD.step j' = _ := hs; rw [hs'] at h
              simp only [hmp0, Nat.not_lt_zero, ↓reduceIte]; exact ⟨h.1, h.2, by omega⟩) j
        cases hs : CD.step j <;> simp only [hs] at hj ⊢; exact hj⟩
  · obtain ⟨hk, hsz, hd2s, he1s, _, he2s, _, hmps, hgMs, hs1gs, hex⟩ := hUnpack hPr.1.2
    have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmps
    have hgM3 : env.p.gMax = 3 := (congrArg (·.gMax) hpEq).trans hgMs
    have hs1g3 : env.p.s1gMax = 3 := (congrArg (·.s1gMax) hpEq).trans hs1gs
    have hgCLe : box.gCore.hi ≤ (env.p.gMax : Int) := by
      rcases hBoxOk.2.2.2 rfl with h | h <;> rw [h, hgM3] <;> decide
    have hgTLe : box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int) := by
      rcases hBoxOk.2.2.2 rfl with h | h <;> rw [h, hgM3, hs1g3] <;> decide
    have ⟨hCoreG, hTipG, hDpG⟩ := hG_of_e0 hk he1s he2s hgCLe hgTLe
    exact ⟨hm30, hCoreG, hTipG, hDpG,
      fun _ _ => by rcases hBoxOk.2.2.2 rfl with h | h <;> rw [h] at hBoxM <;> exact hc2Eq_of (by rw [h]; decide) (by rw [h]; decide),
      fun _ => hShellEq,
      fun _ hd hEuler => by
        rw [hExclEq, hArrEq hex]
        exact d2_coreTuple_not_excl_of_sector_pair D hT hm30 (hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd2s)) b
          (fun _ _ ct hct _ => by
            have hc := List.all_eq_true.mp d2Peel_excl_check_ok.2.2 ct hct
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
            have h1 := congrArg Prod.fst (hbP.2.2.2 rfl); have h2 := congrArg Prod.snd (hbP.2.2.2 rfl)
            dsimp only at h1 h2; rw [h1, h2]
            rcases hc.2 with hx | hx <;> rw [hx] <;> decide) hd hEuler,
      fun j => by
        have hj := ear2DomainItems_mem_of_a0 hcache hbiK hdBK hB hsz hinit CD hMatch ha0 hC2Zero hCoreG hBr.1
          (fun j' => by
            have h := hDpG j'; cases hs : CD.step j' with
            | directSSO _ => trivial | singlePocket _ _ _ _ _ _ _ _ => trivial
            | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
              have hs' : CD.step j' = _ := hs; rw [hs'] at h
              simp only [hmp0, Nat.not_lt_zero, ↓reduceIte]; exact ⟨h.1, h.2, by omega⟩) j
        cases hs : CD.step j <;> simp only [hs] at hj ⊢; exact hj⟩

end D2PeelBoxedClosed

/-! ## Section 5: Closed `k4A0BundleOk` Geometric Hooks (`hBoxCutoffs` & `hCoreExtras`) -/

section K4A0Closed

/-- **Task 4A Closed (`k4A0BundleOk_hBoxCutoffs_closed`)**:
Closes `reg = 0` (`fd[15]` via `bhOnly`), `d = 1` exact-degree bounds (`46/46` via
`hD1_exact_deg_of_match`), `0 < degDMax ≥ degCap` (via `hDegCapMax`), and ALL
`e1 = 0, e2 = 0` `gCore`, `s1gMax`, and `doublePocket` `gT, gM` bounds from `box`.
Retains ONLY `gT + gM ≤ 5` on `maxMp = 5` (upstream `Frontend.RemainingCases`/`FlowDuality.MaxMultiplicityFive`),
`hExactDeg` on `d = 1`, `hDegCapMax` on `degCap ≤ degDMax`, and `hE1G` on `e1 > 0 ∨ e2 > 0`. -/
theorem k4A0BundleOk_hBoxCutoffs_closed
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hBoxGCore : box.gCore.hi ≤ (env.p.gMax : Int))
    (hBoxGTip : (∃ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.step j).isSinglePocket = true) →
      box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int))
    (hBhOnlyOfReg0 : env.p.reg = 0 → box.regime = RegimeSet.bhOnly)
    (hMp5 : (materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 →
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5 | _ => True)
    (hE1G : 0 < env.c.e1 ∨ 0 < env.c.e2 →
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True))
    (hD1Exact : env.c.d = 1 → ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin)
    (hD1PruneTau : env.c.d = 1 → env.p.pruneD1 = true → ∀ v ∈ DeepSites D,
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hDegCapMax : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax) :
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
      (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
    (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True) ∧
    (env.p.reg = 0 →
      (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
        | _ => True)) ∧
    ((materializeK4SliceCert env pi1 entries).maxC2 = true → ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True) ∧
    ((materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 →
      ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5 | _ => True) ∧
    ((materializeK4SliceCert env pi1 entries).d = 1 → ∀ v ∈ DeepSites D,
      siteDegree D v ≤ if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap) ∧
    ((materializeK4SliceCert env pi1 entries).d = 1 → env.p.pruneD1 = true →
      ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax) := by
  intro CD
  have hwfF := initSliceEnv_wf hcache hinit
  have hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 E
  let c' : K4SliceCert := { materializeK4SliceCert env pi1 entries with no00 := false }
  have hchk' : checkK4Slice c' = true := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkK4Slice_no00_false hchk
  have hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  have hWF' : K4ExcisedWellFormed D c' E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  have hBr := a0_canon_fan_length_bridge_canon D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0
  have hBoxM := (DomainBox.mem_iff box _).mp hMem
  have hCoreSup : (maxCoreFanDegree D : Int) ≤ box.gCore.hi := by
    have h := hBoxM.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  have hTipSup : (maxTipFanDegree D : Int) ≤ box.gTip.hi := by
    have h := hBoxM.2.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  have hGAll :
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) := by
    by_cases he : 0 < env.c.e1 ∨ 0 < env.c.e2
    · exact hE1G he
    · push Not at he
      have he1c : (materializeK4SliceCert env pi1 entries).e1 = 0 := Nat.eq_zero_of_le_zero he.1
      have he2c : (materializeK4SliceCert env pi1 entries).e2 = 0 := Nat.eq_zero_of_le_zero he.2
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
      · obtain ⟨idx, hV, hNotTip, hEq⟩ := hBr.2.1 j
        have hf := a0_e0_fanBnds_len_eq_fanDegree D hT hConn E hCoreE hWF ha0 he1c he2c idx
        dsimp only at hf; rw [hV] at hf
        have hle : fanDegree D (CD.core j) ≤ maxCoreFanDegree D := Finset.le_sup (f := fanDegree D) hNotTip
        have h1 : (CD.core_sig j).g ≤ maxCoreFanDegree D := (hEq.trans hf) ▸ hle
        have h2 : (maxCoreFanDegree D : Int) ≤ (env.p.gMax : Int) := hCoreSup.trans hBoxGCore
        exact_mod_cast (Int.ofNat_le.mpr h1).trans h2
      · have hst := hBr.2.2 j
        cases hs : CD.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket tip tipSig _ _ _ _ _ _ =>
          rw [hs] at hst; obtain ⟨idx, hV, hSng, hEq⟩ := hst
          have hf := a0_e0_fanBnds_len_eq_fanDegree D hT hConn E hCoreE hWF ha0 he1c he2c idx
          dsimp only at hf; rw [hV] at hf
          have hle : fanDegree D tip ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) hSng
          have hbt := hBoxGTip ⟨j, by rw [hs]; rfl⟩
          have h1 : tipSig.g ≤ maxTipFanDegree D := (hEq.trans hf) ▸ hle
          have h2 : (maxTipFanDegree D : Int) ≤ (min env.p.gMax env.p.s1gMax : Int) := hTipSup.trans hbt
          exact_mod_cast (Int.ofNat_le.mpr h1).trans h2
      · have hst := hBr.2.2 j
        cases hs : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
          rw [hs] at hst; obtain ⟨idxT, idxM, hVT, hVM, hNT, hNM, hEqT, hEqM⟩ := hst
          have hfT := a0_e0_fanBnds_len_eq_fanDegree D hT hConn E hCoreE hWF ha0 he1c he2c idxT
          have hfM := a0_e0_fanBnds_len_eq_fanDegree D hT hConn E hCoreE hWF ha0 he1c he2c idxM
          dsimp only at hfT hfM; rw [hVT] at hfT; rw [hVM] at hfM
          have hleT : fanDegree D sT ≤ maxCoreFanDegree D := Finset.le_sup (f := fanDegree D) hNT
          have hleM : fanDegree D sM ≤ maxCoreFanDegree D := Finset.le_sup (f := fanDegree D) hNM
          have := hEqT.trans hfT; have := hEqM.trans hfM; omega
  have hReg : env.p.reg = 0 →
      (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
        | _ => True) := by
    intro hr0
    have h1 := one_le_fanDegree_of_bhOnly_box D hMem (hBhOnlyOfReg0 hr0)
    have hAllNL := all_nonLeaf_of_a0 hWF ha0
    have hge_fan (idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size) :
        fanDegree D ((extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex idx) ≤
          (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
            (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idx).fanBnds.length := by
      let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
      let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
      have hPadsNil : fan.fanPads = [] := by
        cases hp : fan.fanPads with
        | nil => rfl
        | cons b _ =>
          have hpar := (fan.mem_pads_iff b).mp (hp ▸ List.mem_cons_self)
          have hNL := hAllNL b
          cases hblk : E.blocks b <;>
            simp [blockLeafParent, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isLeafBlock, hblk] at hpar hNL
      have hlen := fan.bnds_len_eq; rw [hPadsNil, List.length_nil] at hlen
      exact fan.fanDegree_le_faces.trans (by rw [hlen, Nat.add_zero])
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain ⟨idx, hV, hNotTip, hEq⟩ := hBr.2.1 j
      have hSh : CD.core j ∈ ShellSites D := (Finset.mem_sdiff.mp hNotTip).1
      rw [hEq]; exact (h1 _ (by rw [hV]; exact hSh)).trans (hge_fan idx)
    · have hst := hBr.2.2 j
      cases hs : CD.step j with
      | directSSO _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      | singlePocket tip tipSig _ _ _ _ _ _ =>
        have hst' := hst
        have hs' : CD.step j = _ := hs; rw [hs'] at hst'
        obtain ⟨idx, hV, hSng, hEq⟩ := hst'
        have hSh : tip ∈ ShellSites D := (Finset.mem_filter.mp (Finset.mem_filter.mp hSng).1).1
        dsimp only
        rw [hEq]; exact (h1 _ (by rw [hV]; exact hSh)).trans (hge_fan idx)
  have hD1Max : (materializeK4SliceCert env pi1 entries).d = 1 → ∀ v ∈ DeepSites D,
      siteDegree D v ≤ if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap := by
    intro hd1 v hv
    have hd1Sl : (bun.slices.getD si default).d = 1 :=
      hwfF.2.2.2.2.2.2.2.2.1.symm.trans hd1
    have hPr := DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.all_20_degMin_and_d1_profile_ok pi
    have hBi := (allIdx_iff _ _).mp hPr bi hbi
    simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
    have hSl := (allIdx_iff _ _).mp hBi si hsi
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.checkDegMinAndD1Profile at hSl
    have hk101 : bun.kind = 101 := by
      simp only [hd1Sl, beq_self_eq_true, ↓reduceIte] at hSl
      by_cases hk : bun.kind = 101
      · exact hk
      · have hkf : (bun.kind == 101) = false := beq_false_of_ne hk
        rw [ite_eq_right (by rw [hkf]; decide)] at hSl
        simp only [Bool.and_eq_true, beq_iff_eq] at hSl
        have ha1 : (bun.slices.getD si default).a = 1 := hSl.1.1.2
        have ha0Sl : (bun.slices.getD si default).a = 0 := hwfF.2.2.2.2.2.2.2.2.2.2.1.symm.trans ha0
        omega
    exact (hD1_exact_deg_of_match hcache hbi hdB hB hsi hinit hk101 hd1Sl D (hD1Exact hd1)).2 v hv
  exact ⟨hGAll.1, hGAll.2.1, hReg, fun _ => hGAll.2.2, hMp5, hD1Max, hD1PruneTau, hDegCapMax⟩

/-- **Task 4B Closed (`k4A0BundleOk_hCoreExtras_closed`)**:
Closes `survivingShell.card = K`, `br > 0` (`d ≤ 4`), `ear2DomainItems`, `fLo ≤ f ≤ fHi`,
`B = 16, e1 = 0 → e2 = 0 ∧ d ≤ 4`, `factoredC6 = 1 → maxC2 = true`, `tauAll`/`tauAllIdx` (`d ≥ 2`),
and `c2 = 1` (from `box` pinning `c2 = [1, 1]`, verified on all `39/39` `a = 0, useIc = 1, maxC2 = 1`
boxes in `all_39_a0_ic_maxC2_boxes_exact_one_ok`).
Retains ONLY `hNotExcl` (`kind = 102`), `hD1DegMin` (`d = 1`), and `List.Perm → =` (`d = 4, f = 2`). -/
private theorem initSliceEnv_useIc_eq {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.useIc = (sl.useIc == 1) := by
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
        (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s => acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey).size != pr.pot.nBlk) = bsz at hinit
      cases bsz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hinit
        split at hinit
        · simp only [Option.some.injEq] at hinit; subst hinit
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
          split at hpr
          · cases hpr
          · split at hpr
            · cases hpr
            · cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
              | none => simp [hk] at hpr
              | some knd =>
                cases hds : bun.donors[sl.pid]? with
                | none => simp [hk, hds] at hpr
                | some ds =>
                  cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                  | none => simp [hk, hds, hdm] at hpr
                  | some dm =>
                    simp only [hk, hds, hdm] at hpr
                    generalize hb1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards _ || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget _) = b1 at hpr
                    cases b1
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                      generalize hb2 : (pot.nPB != _ || pot.nQ != _ || pot.nT != _) = b2 at hpr
                      cases b2
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                        cases hpr; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx]
                      · simp only [↓reduceIte] at hpr; cases hpr
                    · simp only [↓reduceIte] at hpr; cases hpr
        · cases hinit
      · simp only [↓reduceIte] at hinit; cases hinit

theorem k4A0BundleOk_hCoreExtras_closed
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (hC2EqOne : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.c.maxC2 = true → doublePocketCount D = 1)
    (hCoreG : ∀ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.core_sig j).g ≤ env.p.gMax)
    (hDpG : ∀ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      match (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧
          gT + gM ≤ (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax)
      | _ => True)
    (hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v)
    (hDegMax : 0 < env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax)
    (hBr1D5 : ∀ v ∈ DeepSites D, 1 ≤ deepDegree D v)
    (hDddLe : ∀ v ∈ DeepSites D, deepDddCount D v ≤ (dddFaces D).card)
    (hDddDegLe : ∀ v ∈ DeepSites D, deepDddCount D v ≤ deepDegree D v)
    (hNotExcl : ∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
      (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
      (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
      coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) :
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
      (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.c.maxC2 = true → CD.c2Count = 1) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      E.survivingShell.card = env.c.K) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ v ∈ DeepSites D, 0 < deepBranchCount D v) ∧
    (∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
      (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
      (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
      coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      2 ≤ env.c.fHi →
      ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
        r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
        r.fv = (dddFaces D).card ∧
        r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
        (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
          r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
          r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
          r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
        List.Perm (r.dddFs.toList.map env.faceSlotOf) ((dddFaces D).toList.map (onlineDddSlotOf D env)) ∧
        ((materializeK4SliceCert env pi1 entries).mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
          (if isXb0 then 2 else 1) ≤ deepDssCount D v →
          (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
            (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
            ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true)) ∧
    (env.c.fLo ≤ (dddFaces D).card ∧ (dddFaces D).card ≤ env.c.fHi) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      D.B = 16 → singleEarCount D = 0 → quadCapCount D = 0 ∧ deepCount D ≤ 4) ∧
    (env.p.factoredC6 = 1 → env.c.maxC2 = true) ∧
    (∀ v ∈ DeepSites D, 2 ≤ env.c.d → deepBranchCount D v = 0 →
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
      (env.tauAllIdx.getOpt (onlineDeepVKeyOf D env.p env.c.d v)).isSome) := by
  intro CD
  have hwfF := initSliceEnv_wf hcache hinit
  have hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 E
  have hLeafEmp : E.excisedLeafSites = ∅ :=
    Finset.card_eq_zero.mp (by rw [excisedComplex_leaves_card_eq_leafBlocks E, hWF.leaf_count, ha0])
  have hCntEq := survivingPocketCounts_eq_of_noLeaf E hLeafEmp
  have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case
  have hGuardsAt : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count :=
    (hGuards.toAt hMatch ha0).castCounts (hCDcnt.1.trans hCntEq.2.2.1) (hCDcnt.2.trans hCntEq.2.2.2)
  have hC2Eq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.c.maxC2 = true → CD.c2Count = 1 := fun hIc hmc =>
    hCDcnt.2.trans (hCntEq.2.2.2.trans (hC2EqOne hIc hmc))
  have hShellEq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      E.survivingShell.card = env.c.K := fun _ => by
    rw [hCntEq.1, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card]
    have hK := hMatch.K_eq; change shellCount D = env.c.K + env.c.a at hK
    have haE : env.c.a = 0 := ha0; omega
  have hIcD4 : (materializeK4SliceCert env pi1 entries).useIntCore = true → deepCount D ≤ 4 := by
    intro hIc
    have hSh := DiskCovering.N30.Lower.Residual.FlowDuality.IntCore.all_20_intCore_extra_profile_ok pi
    have hBi := (allIdx_iff _ _).mp hSh bi hbi
    simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
    have hPr := (allIdx_iff _ _).mp hBi si hsi
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.IntCore.checkIntCoreExtraProfile at hPr
    have huseIcSl : (bun.slices.getD si default).useIc = 1 := by
      have hIcF := initSliceEnv_useIc_eq hinit
      have hIcEnv : env.c.useIc = true := hIc
      rw [hIcEnv] at hIcF; simpa using hIcF.symm
    have hne : ((bun.slices.getD si default).useIc != 1) = false := by rw [huseIcSl]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hPr
    have hd4Sl : (bun.slices.getD si default).d ≤ 4 := hPr.1.1.1.1.1.1.1.1.2
    exact (hMatch.d_eq.trans hwfF.2.2.2.2.2.2.2.2.1).symm ▸ hd4Sl
  have hBrPos : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ v ∈ DeepSites D, 0 < deepBranchCount D v := fun hIc v hv => by
    have hEuler := CD.deep_euler.resolve_left (by
      have hSh := DiskCovering.N30.Lower.Residual.FlowDuality.IntCore.all_20_intCore_extra_profile_ok pi
      have hBi := (allIdx_iff _ _).mp hSh bi hbi
      simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
      have hPr := (allIdx_iff _ _).mp hBi si hsi
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.IntCore.checkIntCoreExtraProfile at hPr
      have huseIcSl : (bun.slices.getD si default).useIc = 1 := by
        have hIcF := initSliceEnv_useIc_eq hinit
        have hIcEnv : env.c.useIc = true := hIc
        rw [hIcEnv] at hIcF; simpa using hIcF.symm
      have hne : ((bun.slices.getD si default).useIc != 1) = false := by rw [huseIcSl]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hPr
      have hd2Sl : 2 ≤ (bun.slices.getD si default).d := hPr.1.1.1.1.1.1.1.1.1
      change env.c.d ≠ 1; rw [hwfF.2.2.2.2.2.2.2.2.1]; omega)
    exact deepBranchCount_pos_of_deep_le_four (hIcD4 hIc) hv (hEuler.2 v hv)
  have hB16 : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      D.B = 16 → singleEarCount D = 0 → quadCapCount D = 0 ∧ deepCount D ≤ 4 := by
    intro hIc hB16D hE10D
    have huseIcSl : (bun.slices.getD si default).useIc = 1 := by
      have hIcF := initSliceEnv_useIc_eq hinit
      have hIcEnv : env.c.useIc = true := hIc
      rw [hIcEnv] at hIcF; simpa using hIcF.symm
    have hSh := DiskCovering.N30.Lower.Residual.FlowDuality.IntCore.all_20_intCore_extra_profile_ok pi
    have hBi := (allIdx_iff _ _).mp hSh bi hbi
    simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
    have hPr := (allIdx_iff _ _).mp hBi si hsi
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.IntCore.checkIntCoreExtraProfile at hPr
    have hne : ((bun.slices.getD si default).useIc != 1) = false := by rw [huseIcSl]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hPr
    have hNotCm4 : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
      have hk := hwfF.1.kind_eq; rw [hwfF.2.1] at hk
      intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
      rcases hPr.2 with h101 | h102
      · simp [h101, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk
      · simp [h102, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk
    have hB16Sl : (bun.slices.getD si default).B = 16 := by
      have hm := hMatch.B_eq; simp only [hNotCm4, ↓reduceIte] at hm
      exact hwfF.2.2.2.2.2.2.1.symm.trans (hm.trans hB16D)
    have hE10Sl : (bun.slices.getD si default).e1 = 0 := by
      have hm := hMatch.e1_eq; simp only [hNotCm4, ↓reduceIte] at hm
      exact hwfF.2.2.2.2.2.2.2.2.2.1.symm.trans (hm.symm.trans hE10D)
    have ha0Sl : (bun.slices.getD si default).a = 0 := hwfF.2.2.2.2.2.2.2.2.2.2.1.symm.trans ha0
    have hres := (a0_nTarget_and_b16_of_loc hbi hdB hB hsi ha0Sl).2 huseIcSl hB16Sl hE10Sl
    exact ⟨hMatch.e2_eq.trans (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans hres.1),
           (hMatch.d_eq.trans hwfF.2.2.2.2.2.2.2.2.1).symm ▸ hres.2⟩
  let c' : K4SliceCert := { materializeK4SliceCert env pi1 entries with no00 := false }
  have hchk' : checkK4Slice c' = true := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkK4Slice_no00_false hchk
  have hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  have hWF' : K4ExcisedWellFormed D c' E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  have hBr := a0_canon_fan_length_bridge_canon D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0
  have hDom := ear2DomainItems_mem_of_a0 hcache hbi hdB hB hsi hinit CD hMatch ha0
    hGuardsAt.c2_zero hCoreG hBr.1 hDpG
  have hIcPerm := (intCore_perm_and_dddOpt_of_shard_and_cover hcache hbi hdB hB hsi hinit hSlOk
    D hT hm30 E CD hMatch hGuardsAt hMatch.f_ge hMatch.f_le hDegMin hDegMax
    (fun hIc _ hmc => hC2Eq hIc hmc) hShellEq
    (fun hIc _ hB16D hE10D _ =>
      b16_zero_ear_maxD4_le_one D hT hm30 hB16D hE10D (hB16 hIc hB16D hE10D).1 (hB16 hIc hB16D hE10D).2)
    hNotExcl hBrPos).1
  exact ⟨hC2Eq, hShellEq, hBrPos, hNotExcl, hDom,
    fun hIc _ => by
      obtain ⟨r, e, hMem, hFv, hNe, hV, _, hMapEq, hMt⟩ := hIcPerm hIc
      exact ⟨r, e, hMem, hFv, hNe, hV, hMapEq, hMt⟩,
    ⟨hMatch.f_ge, hMatch.f_le⟩,
    hB16,
    factoredC6_implies_maxC2_of_loc hcache hbi hdB hB hsi hinit,
    deep_tau_mem_and_isSome_of_a0 hcache hbi hdB hB hsi hinit D hMatch hBr1D5 hDddLe hDddDegLe⟩

end K4A0Closed

end DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
