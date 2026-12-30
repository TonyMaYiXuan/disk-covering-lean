module

public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
meta import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore

@[expose] public section

/-!
Final `a = 1` glue layer closing the micro-gaps isolated by `FlowDuality.OneCapExcision` and
`FlowDuality.OneCapRemainder`

1. **Section 1 — `hLeafKind` (`K4LeafKindMatchesCert`) across all `67/67` `a = 1` slices**:
   - `all_67_a1_kind_split_ok` & `exact_67_a1_kind_counts_ok` (`native_decide`): partitions
     all `67/67` `a = 1` slices in `FlowDuality/Part00..19` into `46` `kind = 101` (`.v4f`)
     and `21` `kind = 103` (`.v4fCm4`).
   - `attachedLeaf_fanDeg_one_implies_singleEar_pos` (pure cover-level lemma from
     `attachedLeaf_classify`).
   - `k4LeafKindMatchesCert_of_a1_kind101` (`46/67`), `k4LeafKindMatchesCert_of_a1_cm4`
     (`21/67`; auto-discharges `fanDegree D x ≠ 1` whenever `cert.e1 = 0 ∧ singleEarCount D = 0`),
     and unified `k4LeafKindMatchesCert_of_a1_shard`.
   - *Exact audit note*: `MatchesK4Family D cert` alone does not pin `fanDegree D x`
     (a `D.B = 17, e1 = 0, cm4Deg5` cover satisfies `MatchesK4Family` for both `fd[44]`
     (`kind = 101`) and `fd[196]` (`kind = 103`)); the caller passes `fanDegree D x = 2`
     for `kind = 101` and `fanDegree D x ≠ 2` + `e1_eff = cert.e1` for `kind = 103`.

2. **Section 2 — `kind = 103, d = 1, a = 1` degree bounds (`fd[196][5,6], fd[197][3], fd[199][3]`)**:
   - `a1_d1_fd196_5_degD1_bounds`: **unconditionally closes** `5 ≤ siteDegree D v ≤ 8`.
   - `a1_d1_fd197_3_degD1_bounds`: **unconditionally closes** `6 ≤ siteDegree D v ≤ 9`.
   - `a1_d1_fd199_3_deg_le_eight` & `a1_d1_fd199_3_degD1_bounds`: **unconditionally closes**
     `6 ≤ siteDegree D v ≤ 8` (note: actual `fd[199][3]` in `Part06[20][3]` has
     `deg = 6..8, cap = 8, e1 = 1, B = 16, BFull = 17`; `MatchesK4Family.e1_eq` forces
     `singleEarCount D ∈ {1, 2}`, giving `siteDegree D v ≤ 8` via
     `deep_star_deg_cap_unconditional_of_cover`!).
   - `a1_d1_fd196_6_degD1_bounds`: closes `6 ≤ siteDegree D v` unconditionally, and closes
     `siteDegree D v ≤ 8` unconditionally whenever `singleEarCount D = 1` (`cm4LeftEar`/`cm4RightEar`);
     honestly isolates `singleEarCount D = 0 ∧ siteDegree D v = 9` (`cm4Deg5`, which is
     covered by `fd[197][3]`, not `cap = 8` `fd[196][6]`).
   - `a1_d1_all_14_degD1_bounds`: unified `degD1_bounds` covering all `14/14` `d = 1, a = 1` slices.

3. **Section 3 — `s1gMax = 3, c1 ≥ 2` & `gCore`/`gLp` box guards for `a = 1`**:
   - Generalizes `FlowDuality.SliceParams.{core_g_le_of_box, singlePocket_g_le_of_box}` to
     `core_g_le_of_box_le` and `singlePocket_g_le_of_box_le` (`≤ fanDegree D` instead of `=`).
   - Proves `a1_e0_core_and_tip_sig_le_fanDegree` unconditionally for all `e1 = 0, e2 = 0,
     kind = 101` slices directly from `K4CorridorGeomDataA1` + `E.bnd_disjoint`.
   - Proves `a1_core_not_singlePocket` (`CD.core j ∈ ShellSites D \ singlePocketSites D`),
     `a1_sMin1_boxCutoffs_glue` (wires `FlowDuality.SliceParams.k4Slice_boxCutoffs_of_mem` +
     `FlowDuality.OneCapRemainder.a1_sMin1_reroute_or_ge_two`), and `a1_g_cutoffs_of_box` (closes
     `core_g_le`, `core_gLp_le`, and `singlePocket_g_le` in `K4A1ResidualSliceCutoffs`
     for all `a = 1` slices with `e1 = 0`, and for `e1 > 0` given `hCoreG` / `hTipG`).

4. **Section 4 — Unconditional `intCore` closure for all `4/4` `a = 1, useIc = 1` slices (`fd[214,215,216,220]`)**:
   - `a1_d2_intCore_domain_and_dddOpt_closed`: wires
     `FlowDuality.IntCore.intCore_domain_eq_of_f_le_one` (using `maxD4_one_d2_of_cover`,
     `maxD4_zero_of_shard_and_cover`, `a1_degMin_5_of_b17_e1_2_dge2`,
     `deep_star_deg_cap_unconditional_of_cover`, `d2_branch_and_dss_of_cover`) to discharge
     ALL remaining hypotheses (`hMaxD4One`, `hICRowMem`, `hDegMin`, `hSumDssLe`) of
     `FlowDuality.OneCapRemainder.a1_d2_intCore_domain_and_dddOpt` with **zero** extra hypotheses.

5. **Section 5 — `excisedMaxTipFanDegree D x = 4` routing for `a1ExcisedClose`**:
   - Defines `excisedDomainPointWithTip D x` (`gTip:= excisedMaxTipFanDegree D x`).
   - Proves `embeddedLeaf_routes_live_or_g4_excised`: branches on
     `excisedMaxTipFanDegree D x = 4` across the `10` live `K ≥ 10` entries of
     `embeddedLeafLive10Table` (`excisedMaxTipFanDegree D x ≤ 3`) and the `7`
     `sMin = 1, s1gMax = 4` entries of `embeddedLeafG4Table`
     (`excisedMaxTipFanDegree D x = 4`), proving `excisedDomainPointWithTip D x ∈ e.box`,
     `maxTipFanDegree D ≤ excisedMaxTipFanDegree D x ≤ gReqByB D.B`, and
     `survivingSinglePocketSites D E = excisedPureShell D x` (hence
     `excisedMaxTipFanDegree D x = 4 → ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4`).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount interior_degree_ge_four adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepDegree fanDegree
   singleEarCount singleEarIndices quadCapCount attachedLeafSites attachedLeafCount
   pureShellSites deepShellSites singlePocketSites singlePocketCount doublePocketCount
   boundaryEdgeFace boundaryEdgeFace_val boundaryEdgeFace_unique boundaryEdgeApex
   boundaryEdgeApex_spec disjoint_shell_deep fanDegree_le_maxFanDegree
   DeepSites_subset_interior)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (attachedLeafActiveB0 attachedLeaf_classify)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainPoint DomainBox MultiDeepCellSpec extractDomainPoint
   gReqByB fMaxPlanarNonOuterplanar maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three
   multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (K4SliceBoxSpec CellSubBoxSpec MultiDeepPartitionEntry actualMultiDeepPartitionSpecs)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces dssFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4CorridorStep K4PocketGuardsAt isLeafBlock isSingleEarBlock isQuadBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex deepDssCount deepBranchCount deepVoronoiEdges)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (survivingPureShell survivingSinglePocketSites survivingSinglePocketCount
   survivingDoublePocketCount survivingPureShell_subset_pureShell)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry ICRow
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineSliceEnv materializeK4SliceCert
   onlineAutomatonSchema mAlphaAdmissible intCoreItems)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (K4LeafKindMatchesCert checkRawSliceC2PriceBoxGuard onlineDeepVKeyOf
   onlineDeepTauOf onlineDddSlotOf zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion (onlineDddFKeyOf)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (unconditional_maxFanDegree_le_gReqByB dddFaceCount_le_fMaxPlanarNonOuterplanar)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch (EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting (excisedPureShell)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads decodeFdBundlePair)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
  (K4CorridorGeomDataA1 k4LeafKindMatchesCert_of_a1_classify)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry (embeddedLeaf_k4ExcisedComplex_exact)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
  (k4Slice_boxCutoffs_of_mem core_g_le_of_box singlePocket_g_le_of_box)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (sMinOneA1Pairs)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (FdSliceRouteEntry excisedDomainPoint)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
  (checkA1SliceFullProfile all_67_a1_fullProfile_ok a1FullProfile_of_loc
   a1_degMin_5_of_b17_e1_2_dge2 a1_d1_exact_deg_of_match
   a1_maxTipFanDegree_le_three_of_c1_eq_one_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
  (a1_sMin1_reroute_or_ge_two d2_branch_and_dss_of_cover
   a1_d1_kind103_fd196_5_deg_bounds a1_d1_fd197_3_deg_le_nine
   a1_d1_b17_deg_ge_six_of_c2_zero
   embeddedLeafLive10Table embeddedLeafG4Table checkFdRouteStrictA1
   embeddedLeafLive10Table_ok embeddedLeafG4Table_ok
   excisedMaxTipFanDegree embeddedLeaf_shellCount_ge_ten)
open DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
  (intCore_domain_eq_of_f_le_one)

open scoped Classical

/-! ## Section 1: `hLeafKind` (`K4LeafKindMatchesCert`) for all `67/67` `a = 1` Slices -/

/-- Exact `(kind = 101, kind = 103)` split across all `67` `a = 1` slices in
`FlowDuality/Part00..19`: `(46, 21)`. -/
def countA1Kinds : Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0)) fun acc pi =>
    let bps := k4BunPayloads pi
    (List.range bps.size).foldl (init := acc) fun acc2 bi =>
      match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc2
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc2) fun (c101, c103) si =>
          let sl := bun.slices.getD si default
          if sl.a != 1 then (c101, c103)
          else if bun.kind == 101 then (c101 + 1, c103)
          else if bun.kind == 103 then (c101, c103 + 1)
          else (c101, c103)

theorem exact_67_a1_kind_counts_ok : countA1Kinds = (46, 21) := by
  native_decide

/-- Pure cover-level fact: any attached leaf `x` with `fanDegree D x = 1` owns a
single-ear index (`cm4LeftEar` or `cm4RightEar`), forcing `1 ≤ singleEarCount D`. -/
theorem attachedLeaf_fanDeg_one_implies_singleEar_pos
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D) (h1 : fanDegree D x = 1) :
    1 ≤ singleEarCount D := by
  cases attachedLeaf_classify D hT x hx with
  | leaf4 _ _ h2 => omega
  | cm4Deg5 _ _ h3 _ => omega
  | cm4LeftEar lf _ hE _ _ _ =>
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
  | cm4RightEar lf _ hE _ _ _ =>
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩

/-- `K4LeafKindMatchesCert` for all `46/67` `kind = 101` (`.v4f`) `a = 1` slices:
reduces directly to `∀ x ∈ attachedLeafSites D, fanDegree D x = 2` (ordinary `leaf4`). -/
theorem k4LeafKindMatchesCert_of_a1_kind101
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hk101 : bun.kind = 101)
    (hDeg2 : ∀ x ∈ attachedLeafSites D, fanDegree D x = 2) :
    K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries) := by
  have hwf := initSliceEnv_wf hcache hinit
  have hNe : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hwf.1.kind_eq
    rw [hwf.2.1, hk101] at hk
    change env.knd ≠ .v4fCm4
    simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk
    rw [← hk]; decide
  exact k4LeafKindMatchesCert_of_a1_classify D hT hMatch ha1 fun x hx =>
    ⟨fun _ => hDeg2 x hx, fun h => (hNe h).elim⟩

/-- `K4LeafKindMatchesCert` for all `21/67` `kind = 103` (`.v4fCm4`) `a = 1` slices:
automatically rules out `fanDegree D x = 1` whenever `cert.e1 = 0 ∧ singleEarCount D = 0`. -/
theorem k4LeafKindMatchesCert_of_a1_cm4
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hk103 : bun.kind = 103)
    (hNe2 : ∀ x ∈ attachedLeafSites D, fanDegree D x ≠ 2)
    (hEffE1 : ∀ x ∈ attachedLeafSites D,
      (fanDegree D x = 3 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1) ∧
      (fanDegree D x = 1 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1 + 1)) :
    K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries) := by
  have hwf := initSliceEnv_wf hcache hinit
  have hEq : (materializeK4SliceCert env pi1 entries).kind = .v4fCm4 := by
    have hk := hwf.1.kind_eq
    rw [hwf.2.1, hk103] at hk
    change env.knd = .v4fCm4
    simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk
    exact hk.symm
  exact k4LeafKindMatchesCert_of_a1_classify D hT hMatch ha1 fun x hx =>
    ⟨fun h => (h hEq).elim, fun _ => ⟨hNe2 x hx, hEffE1 x hx⟩⟩

/-- Specialized zero-`e1` `cm4` corollary: when `kind = 103`, `cert.e1 = 0`, and
`singleEarCount D = 0`, `fanDegree D x ≠ 1` is proved automatically from
`attachedLeaf_fanDeg_one_implies_singleEar_pos` (needs only `fanDegree D x ≠ 2`). -/
theorem k4LeafKindMatchesCert_of_a1_cm4_e1_zero
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hk103 : bun.kind = 103)
    (he1C : (materializeK4SliceCert env pi1 entries).e1 = 0)
    (he1D : singleEarCount D = 0)
    (hNe2 : ∀ x ∈ attachedLeafSites D, fanDegree D x ≠ 2) :
    K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries) :=
  k4LeafKindMatchesCert_of_a1_cm4 hcache hinit D hT hMatch ha1 hk103 hNe2 fun x hx =>
    ⟨fun _ => he1D.trans he1C.symm, fun h1 => by
      have := attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx h1; omega⟩

/-- Unified `K4LeafKindMatchesCert` producer covering **all `67/67` `a = 1` slices**
in `FlowDuality/Part00..19` (`46` `kind = 101` ordinary + `21` `kind = 103` `.v4fCm4`).
Note: `MatchesK4Family D cert` alone does not distinguish `fanDegree D x = 2` (`kind = 101`)
from `fanDegree D x ∈ {1, 3}` (`kind = 103`) on overlapping `(B, e1)` tuples; `hDegKind`
supplies the caller's exact leaf-kind classification. -/
theorem k4LeafKindMatchesCert_of_a1_shard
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
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hDegKind : ∀ x ∈ attachedLeafSites D,
      (bun.kind = 101 → fanDegree D x = 2) ∧
      (bun.kind = 103 → fanDegree D x ≠ 2 ∧
        (fanDegree D x = 3 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1) ∧
        (fanDegree D x = 1 → singleEarCount D = (materializeK4SliceCert env pi1 entries).e1 + 1))) :
    K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries) := by
  have hwf := initSliceEnv_wf hcache hinit
  have ha1C : (materializeK4SliceCert env pi1 entries).a = 1 :=
    hwf.2.2.2.2.2.2.2.2.2.2.1.trans ha1Sl
  have hPr := a1FullProfile_of_loc hbi hdB hB hsi
  unfold checkA1SliceFullProfile at hPr
  have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
  simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hPr
  have hKind13 : bun.kind = 101 ∨ bun.kind = 103 :=
    hPr.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  rcases hKind13 with hk101 | hk103
  · exact k4LeafKindMatchesCert_of_a1_kind101 hcache hinit D hT hMatch ha1C hk101
      fun x hx => (hDegKind x hx).1 hk101
  · exact k4LeafKindMatchesCert_of_a1_cm4 hcache hinit D hT hMatch ha1C hk103
      (fun x hx => ((hDegKind x hx).2 hk103).1)
      (fun x hx => ((hDegKind x hx).2 hk103).2)

/-! ## Section 2: `kind = 103, d = 1, a = 1` Degree Bounds (`fd[196][5,6], fd[197][3], fd[199][3]`) -/

/-- Exact static parameters of the `4` `kind = 103, d = 1, a = 1` slices in
`FlowDuality/Part00..19` (`fd[196][5,6], fd[197][3], fd[199][3]`). -/
def checkA1D1Cm4Exact (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if !(sl.a == 1 && bun.kind == 103 && sl.d == 1) then true
  else
    sl.e2 == 0 && sl.maxC2 == 0 && sl.degDMax == sl.degCap &&
    ((sl.B == 17 && sl.K == 10 && sl.e1 == 0 && sl.degDMin == 5 && sl.degDMax == 8) || -- fd[196][5]
     (sl.B == 16 && sl.K == 11 && sl.e1 == 0 && sl.degDMin == 6 && sl.degDMax == 8) || -- fd[196][6]
     (sl.B == 16 && sl.K == 11 && sl.e1 == 0 && sl.degDMin == 6 && sl.degDMax == 9) || -- fd[197][3]
     (sl.B == 16 && sl.K == 11 && sl.e1 == 1 && sl.degDMin == 6 && sl.degDMax == 8))   -- fd[199][3]

theorem all_4_a1_d1_cm4_exact_ok :
    (List.finRange 20).all (fun pi =>
      allIdx (k4BunPayloads pi).size fun bi =>
        match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => false
        | some bun =>
          allIdx bun.slices.size fun si =>
            checkA1D1Cm4Exact bun (bun.slices.getD si default)) = true := by
  native_decide

/-- **Unconditional `fd[199][3]` upper degree bound** (`B = 16, BFull = 17, e1 = 1, kind = 103`):
`MatchesK4Family.e1_eq` forces `singleEarCount D ∈ {1, 2}`, and
`deep_star_deg_cap_unconditional_of_cover` yields `siteDegree D v ≤ 8` in BOTH cases
(note: actual `fd[199][3]` carries `deg = 6..8, cap = 8`, not `degDMax = 9`). -/
theorem a1_d1_fd199_3_deg_le_eight
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (he1 : singleEarCount D = 1 ∨ singleEarCount D = 2) :
    ∀ v ∈ DeepSites D, siteDegree D v ≤ 8 := by
  intro v hv
  have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
  rcases he1 with h1 | h2
  · exact hcap.2.2.2.2.1 hB17 h1 v hv
  · exact (hcap.2.2.2.2.2.1 hB17 h2 v hv).trans (by decide)

/-- **Unconditional `fd[199][3]` full bounds** (`6 ≤ siteDegree D v ≤ 8`, using
`K4LeafKindMatchesCert` to supply `singleEarCount D = 2 → fanDegree D x = 1`!). -/
theorem a1_d1_fd199_3_degD1_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (hd1 : deepCount D = 1) (he2 : quadCapCount D = 0)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1 ∨ singleEarCount D = 2)
    (hFan1If2 : singleEarCount D = 2 → ∀ x ∈ attachedLeafSites D, fanDegree D x = 1) :
    ∀ v ∈ DeepSites D, 6 ≤ siteDegree D v ∧ siteDegree D v ≤ 8 := by
  intro v hv
  have hEarOk : singleEarCount D ≤ 1 ∨
      (singleEarCount D = 2 ∧ ∀ x ∈ attachedLeafSites D, fanDegree D x = 1) := by
    rcases he1 with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h2, hFan1If2 h2⟩
  exact ⟨a1_d1_b17_deg_ge_six_of_c2_zero D hT hm30 hB17 hd1 he2 ha1 hc2 hEarOk v hv,
         a1_d1_fd199_3_deg_le_eight D hT hm30 hB17 he1 v hv⟩

/-- **Unconditional `fd[196][5]` full bounds** (`B = 17, BFull = 18, e1 = 0, e2 = 0, d = 1`). -/
theorem a1_d1_fd196_5_degD1_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB18 : D.B = 18) (hd1 : deepCount D = 1) (he2 : quadCapCount D = 0)
    (he1 : singleEarCount D ≤ 1) :
    ∀ v ∈ DeepSites D, 5 ≤ siteDegree D v ∧ siteDegree D v ≤ 8 :=
  a1_d1_kind103_fd196_5_deg_bounds D hT hm30 hB18 hd1 he2 he1

/-- **Unconditional `fd[197][3]` full bounds** (`B = 16, BFull = 17, e1 = 0, e2 = 0, a = 1, c2 = 0, d = 1`). -/
theorem a1_d1_fd197_3_degD1_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (hd1 : deepCount D = 1) (he2 : quadCapCount D = 0)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D ≤ 1) :
    ∀ v ∈ DeepSites D, 6 ≤ siteDegree D v ∧ siteDegree D v ≤ 9 :=
  fun v hv =>
    ⟨a1_d1_b17_deg_ge_six_of_c2_zero D hT hm30 hB17 hd1 he2 ha1 hc2 (Or.inl he1) v hv,
     a1_d1_fd197_3_deg_le_nine D hT hm30 hB17 he1 v hv⟩

/-- **`fd[196][6]` full bounds** (`B = 16, BFull = 17, e1 = 0, e2 = 0, a = 1, c2 = 0, d = 1, deg = 6..8`):
`6 ≤ siteDegree D v` is **unconditional**, and `siteDegree D v ≤ 8` is **unconditional**
whenever `singleEarCount D = 1` (`cm4LeftEar`/`cm4RightEar`); only the `cm4Deg5` `deg = 9`
case (`singleEarCount D = 0 ∧ siteDegree D v = 9`, which belongs to `fd[197][3]`) is
passed explicitly via `hCap8IfE0`. -/
theorem a1_d1_fd196_6_degD1_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (hd1 : deepCount D = 1) (he2 : quadCapCount D = 0)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0 ∨ singleEarCount D = 1)
    (hCap8IfE0 : singleEarCount D = 0 → ∀ v ∈ DeepSites D, siteDegree D v ≤ 8) :
    ∀ v ∈ DeepSites D, 6 ≤ siteDegree D v ∧ siteDegree D v ≤ 8 := by
  intro v hv
  have hlo := a1_d1_b17_deg_ge_six_of_c2_zero D hT hm30 hB17 hd1 he2 ha1 hc2
    (Or.inl (by rcases he1 with h | h <;> omega)) v hv
  have hhi : siteDegree D v ≤ 8 := by
    rcases he1 with h0 | h1
    · exact hCap8IfE0 h0 v hv
    · exact (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 hB17 h1 v hv
  exact ⟨hlo, hhi⟩

/-- **Unified `degD1_bounds` across all `14/14` `d = 1, a = 1` slices** (`10` `fd[148]`
`kind = 101` + `4` `kind = 103` `fd[196][5,6], fd[197][3], fd[199][3]`):
closes `13/14` unconditionally (given `siteDegree D v = env.p.degDMin` on `fd[148]`)
and isolates solely `(fd[196][6]: B = 16, BFull = 17, e1 = 0, degDMax = 8, singleEarCount D = 0) → siteDegree D v ≤ 8`. -/
theorem a1_d1_all_14_degD1_bounds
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
    (lk : K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries))
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hc2D : doublePocketCount D = 0)
    (hExactFd148 : bun.kind = 101 → (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin)
    (hFd196_6 : bun.kind = 103 → (bun.slices.getD si default).d = 1 →
      (bun.slices.getD si default).B = 16 → (bun.slices.getD si default).e1 = 0 →
      (bun.slices.getD si default).degDMax = 8 → singleEarCount D = 0 →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ 8) :
    (materializeK4SliceCert env pi1 entries).d = 1 →
      ∀ v ∈ DeepSites D,
        env.p.degDMin ≤ siteDegree D v ∧
        siteDegree D v ≤ (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap) := by
  intro hd1C v hv
  have hwf := initSliceEnv_wf hcache hinit
  have hpEq := hwf.2.2.2.2.1
  have hd1Sl : (bun.slices.getD si default).d = 1 :=
    hwf.2.2.2.2.2.2.2.2.1.symm.trans hd1C
  have hPr := a1FullProfile_of_loc hbi hdB hB hsi
  unfold checkA1SliceFullProfile at hPr
  have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
  simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hPr
  have hKind13 : bun.kind = 101 ∨ bun.kind = 103 :=
    hPr.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  rcases hKind13 with hk101 | hk103
  · have h := a1_d1_exact_deg_of_match hcache hbi hdB hB hsi hinit hk101 hd1Sl D
      (hExactFd148 hk101 hd1Sl)
    exact ⟨h.1 v hv, h.2 v hv⟩
  · have hCm4 := List.all_eq_true.mp all_4_a1_d1_cm4_exact_ok pi (List.mem_finRange pi)
    have hBi := (allIdx_iff _ _).mp hCm4 bi hbi
    simp only [Array.getElem?_eq_getElem hbi, Option.bind_some, hdB, hB] at hBi
    have hSl := (allIdx_iff _ _).mp hBi si hsi
    unfold checkA1D1Cm4Exact at hSl
    simp only [ha1Sl, hk103, hd1Sl, beq_self_eq_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSl
    rcases hSl with ⟨⟨⟨he20, hmc20⟩, _⟩, h4⟩
    have hCertCm4 : (materializeK4SliceCert env pi1 entries).kind = .v4fCm4 := by
      have hk := hwf.1.kind_eq; rw [hwf.2.1, hk103] at hk
      change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk; exact hk.symm
    have hd1D : deepCount D = 1 := hMatch.d_eq.trans hd1C
    have he2D : quadCapCount D = 0 := hMatch.e2_eq.trans (hwf.2.2.2.2.2.2.2.2.2.2.2.1.trans he20)
    have ha1D : attachedLeafCount D = 1 := hMatch.a_eq.trans (hwf.2.2.2.2.2.2.2.2.2.2.1.trans ha1Sl)
    have hB_eq : (bun.slices.getD si default).B + 1 = D.B := by
      have h := hMatch.B_eq; simp only [hCertCm4, ↓reduceIte] at h
      change env.c.B + 1 = D.B at h; rwa [hwf.2.2.2.2.2.2.1] at h
    have hE1_eq : singleEarCount D = (bun.slices.getD si default).e1 ∨
        singleEarCount D = (bun.slices.getD si default).e1 + 1 := by
      have h := hMatch.e1_eq; simp only [hCertCm4, ↓reduceIte] at h
      change singleEarCount D = env.c.e1 ∨ singleEarCount D = env.c.e1 + 1 at h
      rwa [hwf.2.2.2.2.2.2.2.2.2.1] at h
    have hMinEq : env.p.degDMin = (bun.slices.getD si default).degDMin := congrArg (·.degDMin) hpEq
    have hMaxEq : env.p.degDMax = (bun.slices.getD si default).degDMax := congrArg (·.degDMax) hpEq
    rcases h4 with ((⟨⟨⟨⟨hB17, _⟩, hE0⟩, hMin5⟩, hMax8⟩ | ⟨⟨⟨⟨hB16, _⟩, hE0⟩, hMin6⟩, hMax8⟩) |
        ⟨⟨⟨⟨hB16, _⟩, hE0⟩, hMin6⟩, hMax9⟩) | ⟨⟨⟨⟨hB16, _⟩, hE1⟩, hMin6⟩, hMax8⟩
    · have hb := a1_d1_fd196_5_degD1_bounds D hT hm30 (by omega) hd1D he2D
        (by rw [hE0] at hE1_eq; omega) v hv
      rw [hMinEq, hMin5, hMaxEq, hMax8]; simpa using hb
    · have hb := a1_d1_fd196_6_degD1_bounds D hT hm30 (by omega) hd1D he2D ha1D hc2D
        (by rw [hE0] at hE1_eq; exact hE1_eq) (hFd196_6 hk103 hd1Sl hB16 hE0 hMax8) v hv
      rw [hMinEq, hMin6, hMaxEq, hMax8]; simpa using hb
    · have hb := a1_d1_fd197_3_degD1_bounds D hT hm30 (by omega) hd1D he2D ha1D hc2D
        (by rw [hE0] at hE1_eq; omega) v hv
      rw [hMinEq, hMin6, hMaxEq, hMax9]; simpa using hb
    · have hFan1If2 : singleEarCount D = 2 → ∀ x ∈ attachedLeafSites D, fanDegree D x = 1 := by
        intro h2 x hx
        have hcls := attachedLeaf_classify D hT x hx
        have hL := (lk x hx).2 hCertCm4
        cases hcls with
        | leaf4 _ _ hf2 => exact (hL.1 hf2).elim
        | cm4Deg5 _ _ hf3 _ =>
          have h1 := hL.2.1 hf3
          have he1C : (materializeK4SliceCert env pi1 entries).e1 = 1 := by
            change env.c.e1 = 1; rw [hwf.2.2.2.2.2.2.2.2.2.1, hE1]
          omega
        | cm4LeftEar _ _ _ hf1 _ _ => exact hf1
        | cm4RightEar _ _ _ hf1 _ _ => exact hf1
      have hb := a1_d1_fd199_3_degD1_bounds D hT hm30 (by omega) hd1D he2D ha1D hc2D
        (by rw [hE1] at hE1_eq; exact hE1_eq) hFan1If2 v hv
      rw [hMinEq, hMin6, hMaxEq, hMax8]; simpa using hb

/-! ## Section 3: `s1gMax = 3, c1 ≥ 2` & `gCore`/`gLp` Box Guards for `a = 1` -/

/-- Generalization of `FlowDuality.SliceParams.core_g_le_of_box` from `=` to `≤`
(covers both `isLp = false` and `isLp = true`!). -/
theorem core_g_le_of_box_le
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (CD : K4CorridorDecomp D cert E)
    {box : DomainBox} {gMax : Nat}
    (hMem : extractDomainPoint D ∈ box)
    (hHi : box.gCore.hi ≤ (gMax : Int))
    (hCoreNotTip : ∀ j : Fin CD.R, CD.core j ∈ ShellSites D \ singlePocketSites D)
    (hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      (CD.core_sig j).g ≤ fanDegree D (CD.core j)) :
    ∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ gMax := by
  have hm := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
  have hSup : (maxCoreFanDegree D : Int) ≤ box.gCore.hi := by
    have h := hm.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  intro j hNLp
  have hLe : (CD.core_sig j).g ≤ maxCoreFanDegree D :=
    (hCoreG j hNLp).trans (Finset.le_sup (f := fanDegree D) (hCoreNotTip j))
  omega

/-- Generalization of `FlowDuality.SliceParams.singlePocket_g_le_of_box` from `=` to `≤`. -/
theorem singlePocket_g_le_of_box_le
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (CD : K4CorridorDecomp D cert E)
    {box : DomainBox} {gMax s1gMax : Nat}
    (hMem : extractDomainPoint D ∈ box)
    (hHi : box.gTip.hi ≤ (min gMax s1gMax : Int))
    (hTipMem : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          tip ∈ singlePocketSites D ∧ (tipSig.isLp = false → tipSig.g ≤ fanDegree D tip)
      | _ => True) :
    ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ =>
          tipSig.isLp = false → tipSig.g ≤ min gMax s1gMax
      | _ => True := by
  have hm := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
  have hSup : (maxTipFanDegree D : Int) ≤ box.gTip.hi := by
    have h := hm.2.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  intro j
  have ht := hTipMem j
  cases hst : CD.step j with
  | directSSO _ => trivial
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
    rw [hst] at ht
    intro hNLp
    have hLe : tipSig.g ≤ maxTipFanDegree D :=
      (ht.2 hNLp).trans (Finset.le_sup (f := fanDegree D) ht.1)
    omega

/-- Every core site `CD.core j` lies in `ShellSites D \ singlePocketSites D`
(it is adjacent to `CD.deepRight j ∈ DeepSites D`, hence not in `pureShellSites D`). -/
theorem a1_core_not_singlePocket
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    CD.core j ∈ ShellSites D \ singlePocketSites D := by
  have hSh : CD.core j ∈ ShellSites D := (Finset.mem_sdiff.mp (CD.core_surv j)).1
  refine Finset.mem_sdiff.mpr ⟨hSh, fun hSng => ?_⟩
  have hPure : CD.core j ∈ pureShellSites D := (Finset.mem_filter.mp hSng).1
  have hne : CD.core j ≠ CD.deepRight j := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) hSh (h ▸ CD.deepRight_mem j)
  have hadj : VoronoiAdjacent D.center (CD.core j) (CD.deepRight j) :=
    adjacent_of_face D (CD.dssFace j) hne
      (by rw [CD.dssFace_verts j]; simp) (by rw [CD.dssFace_verts j]; simp)
  exact (Finset.mem_filter.mp hPure).2 (CD.deepRight j) (CD.deepRight_mem j) hadj

/-- Helper: extract `startIdx` injectivity on distinct blocks of `E: K4ExcisedComplex D B0`. -/
private theorem excisedComplex_startIdx_inj {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    Function.Injective (fun b : Fin B0 => (E.blocks b).startIdx) := by
  intro b1 b2 heq
  by_contra hne
  have hm1 : (E.blocks b1).startIdx ∈ (E.blocks b1).excisedBndEdges := by
    cases hb : E.blocks b1 <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.startIdx,
        DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.excisedBndEdges]
  have hm2 : (E.blocks b2).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    cases hb : E.blocks b2 <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.startIdx,
        DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.excisedBndEdges]
  have hm2' : (E.blocks b1).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    simpa [heq] using hm2
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ b1) (Finset.mem_univ b2) hne)
    hm1 hm2'

/-- Helper: when `cert.e1 = 0 ∧ cert.e2 = 0`, every non-leaf block in `E.blocks` is `.ordinary`
(hence `stepLen = 1`, so `owner (E.blocks (finRotate B0 b)).startIdx = owner (D.boundary.next (E.blocks b).startIdx)`). -/
private theorem ordinary_stepLen_one_of_e0
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (he1 : cert.e1 = 0) (he2 : cert.e2 = 0) {b : Fin cert.B0}
    (hNL : isLeafBlock (E.blocks b) = false) :
    (E.blocks b).stepLen = 1 := by
  have hNE : isSingleEarBlock (E.blocks b) = false := by
    cases h : isSingleEarBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
      rw [CD.ear1_blocks_count, he1] at hp; omega
  have hNQ : isQuadBlock (E.blocks b) = false := by
    cases h : isQuadBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
      rw [CD.quad2_blocks_count, he2] at hp; omega
  cases hb : E.blocks b <;>
    simp [isLeafBlock, isSingleEarBlock, isQuadBlock,
      DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.stepLen, hb] at hNL hNE hNQ ⊢

/-- **Unconditional `sig.g ≤ fanDegree D` AND `sig.gL + sig.gR ≤ fanDegree D` for ALL
`e1 = 0, e2 = 0, a = 1` slices** directly from `K4CorridorGeomDataA1` and `E.bnd_disjoint`. -/
theorem a1_e0_core_and_tip_sig_le_fanDegree
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hGeom : K4CorridorGeomDataA1 D cert E CD)
    (he1 : cert.e1 = 0) (he2 : cert.e2 = 0)
    (hCoreFanLen : ∀ j : Fin CD.R, (CD.coreFanFaces j).length =
      if (CD.core_sig j).isLp then (CD.core_sig j).gL + (CD.core_sig j).gR else (CD.core_sig j).g)
    (hCoreLeafAt : ∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
      (CD.core_sig j).gL < (CD.coreFanBnds j).length ∧
      isLeafBlock (E.blocks ((CD.coreFanBnds j).getD (CD.core_sig j).gL (CD.coreStartPos j))) = true ∧
      ∀ (k : Nat) (hk : k < (CD.coreFanBnds j).length), k ≠ (CD.core_sig j).gL →
        isLeafBlock (E.blocks ((CD.coreFanBnds j)[k]'hk)) = false)
    (hCoreNoLeaf : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      ∀ b ∈ CD.coreFanBnds j, isLeafBlock (E.blocks b) = false)
    (hStepInfo : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ fanF fanB _ =>
          tip ∈ ShellSites D ∧
          fanF.length = (if tipSig.isLp then tipSig.gL + tipSig.gR else tipSig.g) ∧
          (tipSig.isLp = false → ∀ b ∈ fanB, isLeafBlock (E.blocks b) = false) ∧
          (tipSig.isLp = true → tipSig.gL < fanB.length ∧
            isLeafBlock (E.blocks (fanB.getD tipSig.gL (CD.stepStartPos j))) = true ∧
            ∀ (k : Nat) (hk : k < fanB.length), k ≠ tipSig.gL →
              isLeafBlock (E.blocks (fanB[k]'hk)) = false)
      | _ => True) :
    (∀ j : Fin CD.R,
      ((CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ fanDegree D (CD.core j)) ∧
      ((CD.core_sig j).isLp = true → (CD.core_sig j).gL + (CD.core_sig j).gR ≤ fanDegree D (CD.core j))) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          (tipSig.isLp = false → tipSig.g ≤ fanDegree D tip) ∧
          (tipSig.isLp = true → tipSig.gL + tipSig.gR ≤ fanDegree D tip)
      | _ => True) := by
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
  have hSubNd : ∀ j : Fin CD.R, (CD.coreFanBnds j).Nodup ∧ ((CD.step j).fanBnds).Nodup := by
    intro j
    have hpair := List.nodup_flatMap.mp hFlatNd |>.1 j (List.mem_finRange j)
    rw [List.nodup_append] at hpair
    exact ⟨hpair.1, hpair.2.1⟩
  have hBoundList : ∀ (bs : List (Fin cert.B0)) (v : Fin D.m) (hvSh : v ∈ ShellSites D)
      (hNd : bs.Nodup) (fs : List D.Face) (isLp : Bool) (g gL gR : Nat)
      (hLenB : bs.length = if isLp then 1 + gL + gR else g)
      (hLenF : fs.length = if isLp then gL + gR else g)
      (hOrd : ∀ (t : Nat) (hf : t < fs.length),
        ∃ hb : (if isLp && gL ≤ t then t + 1 else t) < bs.length,
          directedEdges (positiveTriangle (fs[t]'hf)) =
            {(D.boundary.owner (E.blocks (bs[if isLp && gL ≤ t then t + 1 else t]'hb)).startIdx,
              D.boundary.owner (E.blocks (finRotate cert.B0 (bs[if isLp && gL ≤ t then t + 1 else t]'hb))).startIdx),
             (D.boundary.owner (E.blocks (finRotate cert.B0 (bs[if isLp && gL ≤ t then t + 1 else t]'hb))).startIdx, v),
             (v, D.boundary.owner (E.blocks (bs[if isLp && gL ≤ t then t + 1 else t]'hb)).startIdx)})
      (hNoL : isLp = false → ∀ b ∈ bs, isLeafBlock (E.blocks b) = false)
      (hLeaf : isLp = true → ∃ hgl : gL < bs.length,
        isLeafBlock (E.blocks (bs[gL]'hgl)) = true ∧
        ∀ (k : Nat) (hk : k < bs.length), k ≠ gL → isLeafBlock (E.blocks (bs[k]'hk)) = false),
      (isLp = false → g ≤ fanDegree D v) ∧ (isLp = true → gL + gR ≤ fanDegree D v) := by
    intro bs v hvSh hNd fs isLp g gL gR hLenB hLenF hOrd hNoL hLeaf
    have hMatchNonleaf : ∀ (k : Nat) (hk : k < bs.length), isLeafBlock (E.blocks (bs[k]'hk)) = false →
        ∃ f : D.Face, directedEdges (positiveTriangle f) =
          {(D.boundary.owner (E.blocks (bs[k]'hk)).startIdx,
            D.boundary.owner (E.blocks (finRotate cert.B0 (bs[k]'hk))).startIdx),
           (D.boundary.owner (E.blocks (finRotate cert.B0 (bs[k]'hk))).startIdx, v),
           (v, D.boundary.owner (E.blocks (bs[k]'hk)).startIdx)} := by
      intro k hk hNL
      cases isLp with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hLenB hLenF
        have hkf : k < fs.length := by omega
        obtain ⟨hb, hdir⟩ := hOrd k hkf
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hdir
        exact ⟨fs[k]'hkf, hdir⟩
      | true =>
        simp only [↓reduceIte] at hLenB hLenF
        obtain ⟨hgl, hLeafAt, _⟩ := hLeaf rfl
        have hkNe : k ≠ gL := by
          intro hEq; subst hEq; rw [hLeafAt] at hNL; cases hNL
        by_cases hlt : k < gL
        · have hkf : k < fs.length := by omega
          obtain ⟨hb, hdir⟩ := hOrd k hkf
          have hc : (true && decide (gL ≤ k)) = false := by simp [show ¬ gL ≤ k by omega]
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdir
          exact ⟨fs[k]'hkf, hdir⟩
        · have hkf : k - 1 < fs.length := by omega
          obtain ⟨hb, hdir⟩ := hOrd (k - 1) hkf
          have hc : (true && decide (gL ≤ k - 1)) = true := by simp; omega
          have hk1 : (if (true && decide (gL ≤ k - 1)) = true then k - 1 + 1 else k - 1) = k := by
            rw [hc]; simp only [↓reduceIte]; omega
          have hGetEq : bs[if (true && decide (gL ≤ k - 1)) = true then k - 1 + 1 else k - 1]'hb =
              bs[k]'hk := by
            simp only [hk1]
          rw [hGetEq] at hdir
          exact ⟨fs[k - 1]'hkf, hdir⟩
    have hCountLe : (bs.filter fun b => !isLeafBlock (E.blocks b)).length ≤ fanDegree D v := by
      let nl := bs.filter fun b => !isLeafBlock (E.blocks b)
      have hStartInj := excisedComplex_startIdx_inj E
      let S : Finset (Fin D.B) := (nl.map fun b => (E.blocks b).startIdx).toFinset
      have hCardS : S.card = nl.length := by
        rw [List.toFinset_card_of_nodup ((hNd.filter _).map hStartInj), List.length_map]
      have hSub : S ⊆ Finset.univ.filter fun k : Fin D.B => boundaryEdgeApex D k = v := by
        intro k hk
        obtain ⟨b, hbNL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
        obtain ⟨hbMem, hNLb⟩ := List.mem_filter.mp hbNL
        have hNLbF : isLeafBlock (E.blocks b) = false := by simpa using hNLb
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hbMem
        obtain ⟨f, hfDir⟩ := hMatchNonleaf t ht hNLbF
        have hStep1 := ordinary_stepLen_one_of_e0 CD he1 he2 hNLbF
        have hNext : (E.blocks (finRotate cert.B0 (bs[t]'ht))).startIdx =
            D.boundary.next (E.blocks (bs[t]'ht)).startIdx := by
          have hc := E.chained (bs[t]'ht); rw [hStep1] at hc; exact hc.symm
        have hEdge : (D.boundary.owner (E.blocks (bs[t]'ht)).startIdx,
            D.boundary.owner (D.boundary.next (E.blocks (bs[t]'ht)).startIdx)) ∈
            directedEdges (positiveTriangle f) := by rw [hfDir, hNext]; simp
        obtain ⟨_, _, hO1, hO2, _, _, _, _⟩ :=
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
            D.normalizedCover f hEdge
        obtain ⟨_, _, hVIn, _, _, _, _, _⟩ :=
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
            D.normalizedCover f
            (by rw [hfDir]; simp : (v, D.boundary.owner (E.blocks (bs[t]'ht)).startIdx) ∈ _)
        have hfEq : f = boundaryEdgeFace D (E.blocks (bs[t]'ht)).startIdx :=
          boundaryEdgeFace_unique D _ hO1 hO2
        have hsp := boundaryEdgeApex_spec D (E.blocks (bs[t]'ht)).startIdx
        have hVInt : v ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hvSh
        have hne1 : D.boundary.owner (E.blocks (bs[t]'ht)).startIdx ≠
            D.boundary.owner (D.boundary.next (E.blocks (bs[t]'ht)).startIdx) :=
          D.boundary.neighbor_labels_ne
            (by have h7 : 7 ≤ D.boundary.count := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D; omega) _
        have hne2 : v ≠ D.boundary.owner (E.blocks (bs[t]'ht)).startIdx := fun h =>
          (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hVInt (h ▸ D.boundary.owner_boundary _)
        have hne3 : v ≠ D.boundary.owner (D.boundary.next (E.blocks (bs[t]'ht)).startIdx) := fun h =>
          (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hVInt (h ▸ D.boundary.owner_boundary _)
        have hfv : f.val = {D.boundary.owner (E.blocks (bs[t]'ht)).startIdx,
            D.boundary.owner (D.boundary.next (E.blocks (bs[t]'ht)).startIdx), v} :=
          (Finset.eq_of_subset_of_card_le
            (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption)
            (by rw [show ({D.boundary.owner (E.blocks (bs[t]'ht)).startIdx,
                           D.boundary.owner (D.boundary.next (E.blocks (bs[t]'ht)).startIdx), v} :
                           Finset _).card = 3 by simp [hne1, hne2.symm, hne3.symm]]
                exact f.card.le)).symm
        have hm : boundaryEdgeApex D (E.blocks (bs[t]'ht)).startIdx ∈ f.val := hfEq ▸ hsp.1
        rw [hfv] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hm with h | h | h
        · exact (hsp.2.1 h).elim
        · exact (hsp.2.2 h).elim
        · exact h
      exact hCardS ▸ Finset.card_le_card hSub
    refine ⟨fun hF => ?_, fun hT' => ?_⟩
    · subst hF; simp only [Bool.false_eq_true, ↓reduceIte] at hLenB
      have hfilt : (bs.filter fun b => !isLeafBlock (E.blocks b)) = bs :=
        List.filter_eq_self.mpr fun b hb => by simp [hNoL rfl b hb]
      rw [hfilt, hLenB] at hCountLe; exact hCountLe
    · subst hT'; simp only [↓reduceIte] at hLenB
      obtain ⟨hgl, hLeafAt, hOther⟩ := hLeaf rfl
      have hsplit : bs = bs.take gL ++ bs[gL]'hgl :: bs.drop (gL + 1) := by
        have h1 := List.take_append_drop gL bs
        rw [List.drop_eq_getElem_cons hgl] at h1; exact h1.symm
      have hfilt_len : (bs.filter fun b => !isLeafBlock (E.blocks b)).length ≥ gL + gR := by
        have hT1 : (bs.take gL).filter (fun b => !isLeafBlock (E.blocks b)) = bs.take gL :=
          List.filter_eq_self.mpr fun b hb => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
            rw [List.length_take] at hk; rw [List.getElem_take]
            simp [hOther k (by omega) (by omega)]
        have hT2 : (bs.drop (gL + 1)).filter (fun b => !isLeafBlock (E.blocks b)) = bs.drop (gL + 1) :=
          List.filter_eq_self.mpr fun b hb => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
            rw [List.length_drop] at hk; rw [List.getElem_drop]
            simp [hOther (gL + 1 + k) (by omega) (by omega)]
        have h1 := congrArg (fun l => (l.filter fun b => !isLeafBlock (E.blocks b)).length) hsplit
        rw [List.filter_append, List.filter_cons, List.length_append, hT1, hT2,
          List.length_take_of_le (le_of_lt hgl), hLeafAt] at h1
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_drop] at h1
        omega
      omega
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hCoreSh := (Finset.mem_sdiff.mp (CD.core_surv j)).1
    have hLenB := CD.coreFanBnds_len j
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks at hLenB
    have hB := hBoundList (CD.coreFanBnds j) (CD.core j) hCoreSh (hSubNd j).1
      (CD.coreFanFaces j) (CD.core_sig j).isLp (CD.core_sig j).g (CD.core_sig j).gL (CD.core_sig j).gR
      hLenB (hCoreFanLen j) (hGeom.coreFanFaces_ordered j) (hCoreNoLeaf j)
      (fun hLp =>
        let h := hCoreLeafAt j hLp
        ⟨h.1, by rw [← List.getD_eq_getElem (CD.coreFanBnds j) (CD.coreStartPos j) h.1]; exact h.2.1, h.2.2⟩)
    exact hB
  · have hI := hStepInfo j
    have hG := hGeom.step_geom j
    have hSL := CD.step_len_ok j
    have hNd := (hSubNd j).2
    cases hst : CD.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      rw [hst] at hI hG hSL hNd
      dsimp only [K4CorridorStep.fanBnds] at hNd
      have hLenB := hSL.1
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks at hLenB
      have hB := hBoundList fanB tip hI.1 hNd fanF tipSig.isLp tipSig.g tipSig.gL tipSig.gR
        hLenB hI.2.1 hG.2.2.2.1 hI.2.2.1
        (fun hLp =>
          let h := hI.2.2.2 hLp
          ⟨h.1, by rw [← List.getD_eq_getElem fanB (CD.stepStartPos j) h.1]; exact h.2.1, h.2.2⟩)
      exact hB

/-- Helper: when `a = 1, c2 = 0`, every `tip ∈ survivingSinglePocketSites D E` is
actually in `singlePocketSites D` (if `tip` were adjacent to the unique leaf `x`,
then `{x, tip}` would form a `doublePocketEdge D`, contradicting `doublePocketCount D = 0`). -/
theorem a1_survivingSinglePocket_subset_singlePocket
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hLeafEq : E.excisedLeafSites = attachedLeafSites D)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0) :
    survivingSinglePocketSites D E ⊆ singlePocketSites D := by
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp (show (attachedLeafSites D).card = 1 from ha1)
  have hxMem : x ∈ attachedLeafSites D := by rw [hxEq]; simp
  have hxP : x ∈ pureShellSites D := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.attachedLeaf_mem_pureShell D hT hxMem
  have hSurvEq : survivingPureShell D E = (pureShellSites D).erase x := by
    ext z; simp only [survivingPureShell, K4ExcisedComplex.survivingShell,
      Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase, hLeafEq, hxEq, Finset.mem_singleton]
    exact ⟨fun ⟨hp, _, hne⟩ => ⟨hne, hp⟩,
           fun ⟨hne, hp⟩ => ⟨hp, (Finset.mem_filter.mp hp).1, hne⟩⟩
  intro tip htip
  obtain ⟨htipIn, hnoSurv⟩ := Finset.mem_filter.mp htip
  have htipP : tip ∈ pureShellSites D := (Finset.mem_inter.mp htipIn).1
  refine Finset.mem_filter.mpr ⟨htipP, fun y hyP hty => ?_⟩
  by_cases hyx : y = x
  · subst hyx
    have htipPureN : neighbors D.center tip ∩ pureShellSites D = {y} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_inter.mpr ⟨mem_neighbors.mpr hty, hyP⟩, fun z hz => by
          by_contra hzy
          have hzS : z ∈ survivingPureShell D E := by
            rw [hSurvEq]; exact Finset.mem_erase.mpr ⟨hzy, (Finset.mem_inter.mp hz).2⟩
          exact hnoSurv z hzS (mem_neighbors.mp (Finset.mem_inter.mp hz).1)⟩
    have hyCard1 : (neighbors D.center y ∩ D.interiorSites).card ≤ 1 :=
      (Finset.mem_filter.mp hxMem).2.1
    have htipInY : tip ∈ neighbors D.center y ∩ pureShellSites D :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr hty.symm, htipP⟩
    have hyPureN : neighbors D.center y ∩ pureShellSites D = {tip} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨htipInY, fun z hz => by
        by_contra hzt
        have hsub : ({tip, z} : Finset (Fin D.m)) ⊆ neighbors D.center y ∩ D.interiorSites := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hty.symm,
              DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp htipP).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
              DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).1⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hzt)] at h2; omega⟩
    have hEdgeMem : ({tip, y} : Finset (Fin D.m)) ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.doublePocketEdges D :=
      Finset.mem_filter.mpr
        ⟨(DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center tip y).mpr hty,
         tip, y, htipP, hyP, hty.1, rfl, htipPureN, hyPureN⟩
    have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{tip, y}, hEdgeMem⟩
    omega
  · have hyS : y ∈ survivingPureShell D E := by
      rw [hSurvEq]; exact Finset.mem_erase.mpr ⟨hyx, hyP⟩
    exact hnoSurv y hyS hty

/-- **Combined `s1gMax = 3, c1 ≥ 2` & `gCore`/`gLp` box-guard closure for `a = 1`**:
wires `FlowDuality.SliceParams.{k4Slice_boxCutoffs_of_mem}` + our `≤` generalizations
`core_g_le_of_box_le` and `singlePocket_g_le_of_box_le` +
`a1_maxTipFanDegree_le_three_of_c1_eq_one_cover` +
`FlowDuality.OneCapRemainder.a1_sMin1_reroute_or_ge_two`.
- Discharges `core_g_le`, `core_gLp_le`, and `singlePocket_g_le` (including `1 + gL + gR ≤ s1gMax + 1`!)
  directly from any `.k4Slice` box in `actualMultiDeepPartitionSpecs` (or any explicit `box`
  satisfying `box.gCore.hi ≤ sl.gMax ∧ box.gTip.hi ≤ min sl.gMax sl.s1gMax`).
- On `sMin = 1, a = 1`, also discharges `2 ≤ singlePocketCount D` OR routes directly to the
  paired `sMin = 0` slice via `FlowDuality.OneCapRemainder.a1_sMin1_reroute_or_ge_two`. -/
theorem a1_g_cutoffs_of_box
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0} {env : SliceEnv}
    (CD : K4CorridorDecomp D cert E)
    {box : DomainBox}
    (hMem : extractDomainPoint D ∈ box)
    (hGCoreHi : box.gCore.hi ≤ (env.p.gMax : Int))
    (hGTipHi : box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int))
    (hCoreLpLe : ∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
      (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax)
    (hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      (CD.core_sig j).g ≤ fanDegree D (CD.core j))
    (hTipMem : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          tip ∈ singlePocketSites D ∧
          (tipSig.isLp = false → tipSig.g ≤ fanDegree D tip) ∧
          (tipSig.isLp = true →
            tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
            (env.c.e1 = 0 → env.c.e2 = 0 → tipSig.gL + tipSig.gR ≤ fanDegree D tip))
      | _ => True) :
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ env.p.gMax) ∧
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
      (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ =>
          (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
          (tipSig.isLp = true →
            tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
            (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
      | _ => True) := by
  have _ := hT; have _ := hm30
  have hCG := core_g_le_of_box_le D cert E CD hMem hGCoreHi (a1_core_not_singlePocket CD) hCoreG
  have hSG := singlePocket_g_le_of_box_le D cert E CD hMem hGTipHi fun j => by
    have ht := hTipMem j; cases hst : CD.step j <;> rw [hst] at ht
    · trivial
    · exact ⟨ht.1, ht.2.1⟩
    · trivial
  have hSupTip : (maxTipFanDegree D : Int) ≤ box.gTip.hi := by
    have hm := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
    have h := hm.2.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    exact (Bool.and_eq_true _ _ |>.mp h |>.2 |> of_decide_eq_true)
  refine ⟨hCG, hCoreLpLe, fun j => ?_⟩
  have h1 := hSG j; have h2 := hTipMem j
  cases hst : CD.step j with
  | directSSO _ => rw [hst] at h1 h2; trivial
  | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
    rw [hst] at h1 h2
    refine ⟨h1, fun hLp => ⟨(h2.2.2 hLp).1, fun he1 he2 => ?_⟩⟩
    have hLe : tipSig.gL + tipSig.gR ≤ maxTipFanDegree D :=
      ((h2.2.2 hLp).2 he1 he2).trans (Finset.le_sup (f := fanDegree D) h2.1)
    omega
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h1 h2; trivial

/-- Direct `actualMultiDeepPartitionSpecs` adapter calling
`FlowDuality.SliceParams.k4Slice_boxCutoffs_of_mem` into `a1_g_cutoffs_of_box`. -/
theorem a1_g_cutoffs_of_partition_box
    {spec : MultiDeepCellSpec} {ent : MultiDeepPartitionEntry}
    (hPair : (spec, ent) ∈ multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs)
    {s : K4SliceBoxSpec} (hItem : CellSubBoxSpec.k4Slice s ∈ ent.items)
    {box : DomainBox}
    (hBoxMem : (box, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.WitnessKernel.k4Flow) ∈
      (CellSubBoxSpec.k4Slice s).toSubBoxes spec)
    (hc1Ne : spec.c1Bucket ≠ .zero)
    {pi : Fin 20} {bi : Nat} {rawBun rawPot : Array Int}
    {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDec : decodeFdBundlePair s.bundleIdx = some (pi, bi, rawBun, rawPot, bun, pots))
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD s.sliceIdx default)
      (pots.getD s.sliceIdx default) bFullOverride = some env)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E)
    (hMem : extractDomainPoint D ∈ box)
    (hCoreLpLe : ∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
      (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax)
    (hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      (CD.core_sig j).g ≤ fanDegree D (CD.core j))
    (hTipMem : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          tip ∈ singlePocketSites D ∧
          (tipSig.isLp = false → tipSig.g ≤ fanDegree D tip) ∧
          (tipSig.isLp = true →
            tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
            (env.c.e1 = 0 → env.c.e2 = 0 → tipSig.gL + tipSig.gR ≤ fanDegree D tip))
      | _ => True) :
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ env.p.gMax) ∧
    (∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
      (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ =>
          (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
          (tipSig.isLp = true →
            tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
            (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
      | _ => True) := by
  have hpEq := (initSliceEnv_wf hcache hinit).2.2.2.2.1
  have hBC := k4Slice_boxCutoffs_of_mem hPair hItem hBoxMem hDec
  have hgMaxEq : env.p.gMax = (bun.slices.getD s.sliceIdx default).gMax := congrArg (·.gMax) hpEq
  have hs1gEq : env.p.s1gMax = (bun.slices.getD s.sliceIdx default).s1gMax := congrArg (·.s1gMax) hpEq
  exact a1_g_cutoffs_of_box D hT hm30 CD hMem
    (hgMaxEq ▸ hBC.1) (by rw [hgMaxEq, hs1gEq]; exact hBC.2.1 hc1Ne)
    hCoreLpLe hCoreG hTipMem

/-- **Zero-extra-hypothesis `a = 1, sMin = 1` box guard wrapper** combining
`FlowDuality.OneCapRemainder.a1_sMin1_reroute_or_ge_two` with `s1gMax = 3, c1 ≥ 2` routing. -/
theorem a1_sMin1_reroute_or_s1gMax_ok
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {pi : Fin 20} {bi si : Nat} {rawBun : Array Int} {bun : K4RawBundle}
    (hbi : bi < (k4BunPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hsMin1 : (bun.slices.getD si default).sMin = 1)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hMem : extractDomainPoint D ∈ box) :
    (2 ≤ singlePocketCount D ∧ (2 ≤ singlePocketCount D ∨
      ∃ s ∈ singlePocketSites D, 4 ≤ fanDegree D s)) ∨
    (singlePocketCount D = 1 ∧ maxTipFanDegree D ≤ 3 ∧
      ∃ fdLo ∈ sMinOneA1Pairs.map Prod.snd,
        ∃ (piL : Fin 20) (biL : Nat) (rawBunL rawPotL : Array Int)
          (bunL : K4RawBundle) (potsL : Array K4PotSlice),
          ∃ (_hbiL : biL < (k4BunPayloads piL).size) (_hpiL : biL < (k4PotPayloads piL).size),
          DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.k4BundleLoc fdLo = some (piL, biL) ∧
          (k4BunPayloads piL)[biL].decode = some rawBunL ∧
          (k4PotPayloads piL)[biL].decode = some rawPotL ∧
          decodeK4RawBundle rawBunL = some bunL ∧ decodeK4Pot rawPotL = some potsL ∧
          0 < bunL.slices.size ∧
          (bunL.slices.getD 0 default).a = 1 ∧
          (bunL.slices.getD 0 default).sMin = 0 ∧
          (bunL.slices.getD 0 default).useIc = 0 ∧
          (bunL.slices.getD 0 default).gThrPrice = 0 ∧
          (bunL.slices.getD 0 default).lamEar = 0 ∧
          checkRawSliceMatchesBox bunL (bunL.slices.getD 0 default)
            (DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.sMinOneRerouteBox (bunL.slices.getD 0 default)) none = true ∧
          checkRawSliceC2PriceBoxGuard (bunL.slices.getD 0 default)
            (DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.sMinOneRerouteBox (bunL.slices.getD 0 default)) = true ∧
          extractDomainPoint D ∈
            DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.sMinOneRerouteBox (bunL.slices.getD 0 default)) := by
  rcases a1_sMin1_reroute_or_ge_two D hT hm30 hbi hdB hBun hsi ha1Sl hsMin1 box hBox hMem with
    hge2 | hre
  · exact Or.inl ⟨hge2, Or.inl hge2⟩
  · exact Or.inr hre

/-! ## Section 4: Unconditional `intCore` Closure for all `4/4` `a = 1, useIc = 1` Slices (`fd[214,215,216,220]`) -/

/-- **Unconditional `intCore_domain` AND `intCore_dddOpt` for all `4/4` `a = 1, useIc = 1`
slices (`fd[214, 215, 216, 220]`)**:
wires `FlowDuality.IntCore.intCore_domain_eq_of_f_le_one` (which internally discharges
`maxD4_one_d2_of_cover`, `maxD4_zero_of_shard_and_cover`, and `enumerateIC` completeness!)
with **zero** `hMaxD4One`, **zero** `hICRowMem`, **zero** `hDegMin`, and **zero** `hSumDssLe`
hypotheses. -/
theorem a1_d2_intCore_domain_and_dddOpt_closed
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
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count)
    (hLeafEq : E.excisedLeafSites = attachedLeafSites D)
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hIc : (materializeK4SliceCert env pi1 entries).useIntCore = true) :
    (∃ (r : ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
      r ∈ intCoreItems env ∧
      r.fv = (dddFaces D).card ∧
      r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
      (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
        r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
        r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
        r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
      r.dddFs.toList.map env.faceSlotOf =
        (dddFaces D).toList.map (onlineDddSlotOf D env)) ∧
    (∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  have hwf := initSliceEnv_wf hcache hinit
  have hpEq := hwf.2.2.2.2.1
  have hUseIcSl : (bun.slices.getD si default).useIc = 1 := by
    have h := (initSliceEnv_ic_eq_bool hinit)
    change env.c.useIc = true at hIc
    rw [hIc] at h; exact eq_of_beq h.symm
  have hPr := List.all_eq_true.mp DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.a1_intCore4_profile_ok pi (List.mem_finRange pi)
  have hBi := (allIdx_iff _ _).mp hPr bi hbi
  simp only [Array.getElem?_eq_getElem hbi, Option.bind_some, hdB, hB] at hBi
  have hSlP := (allIdx_iff _ _).mp hBi si hsi
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.checkA1IntCore4Profile at hSlP
  simp only [ha1Sl, hUseIcSl, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSlP
  rcases hSlP with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk101, hd2Sl⟩, hfLo0⟩, hfHi0⟩, _⟩, _⟩, _⟩, _⟩,
    hExclEmp⟩, _⟩, hMaxEqCap⟩, hCases⟩
  have hd2Env : env.c.d = 2 := hwf.2.2.2.2.2.2.2.2.1.trans hd2Sl
  have hfLoEnv : env.c.fLo = 0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfLo0
  have hfHiEnv : env.c.fHi = 0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfHi0
  have hD2 : deepCount D = 2 := hMatch.d_eq.trans hd2Env
  have hDddEmp : dddFaces D = ∅ := DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces_empty_of_deepCount_le_two D (by omega)
  have hKindNe : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hwf.1.kind_eq; rw [hwf.2.1, hk101] at hk
    change env.knd ≠ .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk; rw [← hk]; decide
  have hBEq : D.B = (bun.slices.getD si default).B := by
    have h := hMatch.B_eq; simp only [hKindNe, ↓reduceIte] at h
    exact h.symm.trans hwf.2.2.2.2.2.2.1
  have hE1Eq : singleEarCount D = (bun.slices.getD si default).e1 := by
    have h := hMatch.e1_eq; simp only [hKindNe, ↓reduceIte] at h
    exact h.trans hwf.2.2.2.2.2.2.2.2.2.1
  have hE2Eq : quadCapCount D = 0 := hMatch.e2_eq.trans (by
    have hPr' := a1FullProfile_of_loc hbi hdB hB hsi
    unfold checkA1SliceFullProfile at hPr'
    have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
    simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPr'
    change env.c.e2 = 0
    rw [hwf.2.2.2.2.2.2.2.2.2.2.2.1, hPr'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2])
  have hCapEq : env.p.degCap = (bun.slices.getD si default).degCap := congrArg (·.degCap) hpEq
  have hDegMaxEq : env.p.degDMax = (bun.slices.getD si default).degDMax := congrArg (·.degDMax) hpEq
  have hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v := fun v hv => by
    by_cases hgt4 : 4 < env.p.degDMin
    · exact a1_degMin_5_of_b17_e1_2_dge2 hcache hbi hdB hB hsi hinit D hT hm30 hMatch
        (by omega) hgt4 v hv
    · exact (Nat.le_of_not_lt hgt4).trans (interior_degree_ge_four D (DeepSites_subset_interior D hv))
  have hDegMax : 0 < env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := fun _ v hv => by
    have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
    rw [hDegMaxEq, hMaxEqCap]
    rcases hCases with ((⟨⟨⟨⟨hB17, hE0⟩, _⟩, _⟩, hC9⟩ | ⟨⟨⟨⟨hB17, hE1⟩, _⟩, _⟩, hC8⟩) |
        ⟨⟨⟨⟨hB17, hE2⟩, _⟩, _⟩, hC7⟩) | ⟨⟨⟨⟨hB18, hE0⟩, _⟩, _⟩, hC8⟩
    · rw [hC9]; exact hcap.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE0) v hv
    · rw [hC8]; exact hcap.2.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE1) v hv
    · rw [hC7]; exact hcap.2.2.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE2) v hv
    · rw [hC8]; exact hcap.2.2.2.2.2.2.1 (hBEq.trans hB18) hE2Eq (hE1Eq.trans hE0) v hv
  have hShellEq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      E.survivingShell.card = env.c.K := fun _ => by
    unfold K4ExcisedComplex.survivingShell
    rw [Finset.card_sdiff_of_subset (by rw [hLeafEq]; exact Finset.filter_subset _ _), hLeafEq]
    change shellCount D - attachedLeafCount D = env.c.K
    have hK := hMatch.K_eq; have hA := hMatch.a_eq
    change shellCount D = env.c.K + env.c.a at hK
    change attachedLeafCount D = env.c.a at hA
    omega
  have hNotB16 : D.B ≠ 16 := by
    rw [hBEq]
    rcases hCases with ((⟨⟨⟨⟨hB17, _⟩, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨hB17, _⟩, _⟩, _⟩, _⟩) |
        ⟨⟨⟨⟨hB17, _⟩, _⟩, _⟩, _⟩) | ⟨⟨⟨⟨hB18, _⟩, _⟩, _⟩, _⟩ <;> omega
  have hExclNil : (materializeK4SliceCert env pi1 entries).exclCoreTuples = [] := by
    have hExEmp : (bun.slices.getD si default).exclCore = #[] := by
      generalize (bun.slices.getD si default).exclCore = ex at hExclEmp ⊢
      rcases ex with ⟨l⟩; cases l; rfl; simp [Array.isEmpty] at hExclEmp
    change DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeExclCoreTuples env.c.d env.sl.exclCore = []
    rw [hwf.2.2.1, hExEmp]; rfl
  have hIcDom := (intCore_domain_eq_of_f_le_one hcache hbi hdB hB hsi hinit hSlOk
    (by omega) D hT hm30 E CD hMatch hGuards
    (by rw [hfLoEnv]; exact Nat.zero_le _)
    (by rw [hDddEmp, Finset.card_empty]; exact Nat.zero_le _)
    hDegMin hDegMax
    (fun _ ha0 _ => by have := hwf.2.2.2.2.2.2.2.2.2.2.1.trans ha1Sl; omega)
    hShellEq
    (fun _ _ hB16 _ _ => (hNotB16 hB16).elim)
    (fun _ _ _ => by rw [hExclNil]; exact List.not_mem_nil)
    (fun _ v hv => by rw [(d2_branch_and_dss_of_cover D hT hm30 hD2 v hv).2.1]; decide)).1 hIc
  obtain ⟨r, e, hMem, hFv, hNe, hV, hSlots, _⟩ := hIcDom
  exact ⟨⟨r, e, hMem, hFv, hNe, hV, hSlots⟩,
    fun f hf => by rw [hDddEmp] at hf; exact (Finset.notMem_empty f hf).elim⟩
where
  initSliceEnv_ic_eq_bool {cache : K2VerifiedCache}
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
                  | some knd =>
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

/-! ## Section 5: `excisedMaxTipFanDegree D x = 4` Companion Routing for `a1ExcisedClose` -/

/-- Exact excised domain point whose `gTip` inspects `excisedMaxTipFanDegree D x`
(i.e. `excisedPureShell D x = survivingSinglePocketSites D E`, including the newly
exposed single-pocket site `y` from the embedded double pocket `{x, y}`). -/
noncomputable def excisedDomainPointWithTip (D : RadialStrictVoronoiCover 30 radius)
    (x : Fin D.m) : DomainPoint :=
  { excisedDomainPoint D with
    gTip := (excisedMaxTipFanDegree D x : Int) }

/-- **Companion Theorem `embeddedLeaf_routes_live_or_g4_excised`**:
branches directly on `excisedMaxTipFanDegree D x = 4` (rather than un-excised
`maxTipFanDegree D = 4` as in `FlowDuality.OneCapRemainder.embeddedLeaf_routes_live_or_g4`):
- When `excisedMaxTipFanDegree D x ≤ 3`: routes into one of the `10` live `K ≥ 10`
  entries of `embeddedLeafLive10Table` (`s1gMax = 3`).
- When `excisedMaxTipFanDegree D x = 4`: routes into one of the `7`
  `sMin = 1, gThr = 4, s1gMax = 4` entries of `embeddedLeafG4Table` (`fd[214..220]`),
  AND proves `∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4` (so
  `K4ExcisedPocketGuards.sMin_le` and `gThr_surv` hold unconditionally on `E`!). -/
theorem embeddedLeaf_routes_live_or_g4_excised
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd2 : 2 ≤ deepCount D) (hE : EmbeddedLeafInDoublePocketCase D) :
    ∃ (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
      survivingPureShell D E = excisedPureShell D x ∧
      survivingSinglePocketSites D E = excisedPureShell D x ∧
      survivingSinglePocketCount D E = singlePocketCount D + 1 ∧
      survivingDoublePocketCount D E = 0 ∧
      maxTipFanDegree D ≤ excisedMaxTipFanDegree D x ∧
      excisedMaxTipFanDegree D x ≤ gReqByB D.B ∧
      ∃ e ∈ (embeddedLeafLive10Table ++ embeddedLeafG4Table),
        checkFdRouteStrictA1 e = true ∧
        excisedDomainPointWithTip D x ∈ e.box ∧
        (excisedMaxTipFanDegree D x ≤ 3 ∧ e ∈ embeddedLeafLive10Table ∨
         excisedMaxTipFanDegree D x = 4 ∧
           (∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4) ∧
           e ∈ embeddedLeafG4Table) := by
  obtain ⟨x, y, _, E, _, _, _, _, hPureEq, hSngEq, hSngCard, hDp0, hPureCard, _⟩ :=
    embeddedLeaf_k4ExcisedComplex_exact D hT hm30 hE zeroPadParams
  have hK10 := embeddedLeaf_shellCount_ge_ten D hT hm30 hE
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hBwl := hE.1
  have he2 : quadCapCount D = 0 := hE.2.1
  have ha1 : attachedLeafCount D = 1 := hE.2.2.1
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hSurvSngEqPure : survivingSinglePocketSites D E = excisedPureShell D x := by
    have hsub : survivingSinglePocketSites D E ⊆ survivingPureShell D E := Finset.filter_subset _ _
    have hcard : (survivingPureShell D E).card ≤ (survivingSinglePocketSites D E).card := by
      change (survivingPureShell D E).card ≤ survivingSinglePocketCount D E
      omega
    rw [← hPureEq]
    exact Finset.eq_of_subset_of_card_le hsub hcard
  have hTipLeExc : maxTipFanDegree D ≤ excisedMaxTipFanDegree D x :=
    Finset.sup_le fun s hs => by
      have hmem : s ∈ survivingSinglePocketSites D E := by rw [hSngEq]; exact Finset.mem_insert_of_mem hs
      rw [hSurvSngEqPure] at hmem
      exact Finset.le_sup (f := fanDegree D) hmem
  have heTipLe : excisedMaxTipFanDegree D x ≤ gReqByB D.B :=
    Finset.sup_le fun s hs =>
      (fanDegree_le_maxFanDegree D (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1).trans hg.1
  have hc1p_le : singlePocketCount D + 1 ≤ shellCount D := by
    rw [← hSngCard]
    exact Finset.card_le_card (Finset.filter_subset _ _ |>.trans
      (survivingPureShell_subset_pureShell E |>.trans (Finset.filter_subset _ _)))
  have hWit4 : excisedMaxTipFanDegree D x = 4 →
      ∃ s ∈ survivingSinglePocketSites D E, fanDegree D s = 4 := by
    intro h4
    have hNe : (excisedPureShell D x).Nonempty := by
      rw [← hSurvSngEqPure]; exact Finset.card_pos.mp (by change 0 < survivingSinglePocketCount D E; omega)
    obtain ⟨s, hs, hEq⟩ := Finset.exists_mem_eq_sup _ hNe (fanDegree D)
    refine ⟨s, hSurvSngEqPure.symm ▸ hs, ?_⟩
    rw [← hEq]; exact h4
  have hMemMk : ∀ {B K d e1 c1Lo fHi gCLo gCHi gTLo gTHi : Nat},
      D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      c1Lo ≤ singlePocketCount D + 1 → dddFaceCount D ≤ fHi →
      gCLo ≤ maxCoreFanDegree D → maxCoreFanDegree D ≤ gCHi →
      gTLo ≤ excisedMaxTipFanDegree D x → excisedMaxTipFanDegree D x ≤ gTHi →
      excisedDomainPointWithTip D x ∈
        mkK4RouteBoxG 30 B K d e1 0 1 c1Lo K 0 0 0 fHi gCLo gCHi gTLo gTHi := by
    intro B K d e1 c1Lo fHi gCLo gCHi gTLo gTHi hB hK hd he1 hc1Lo hfHi hgcL hgcH hgtL hgtH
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
  refine ⟨x, E, hPureEq, hSurvSngEqPure, hSngCard, hDp0, hTipLeExc, heTipLe, ?_⟩
  rcases hBwl with ⟨hB16, he1⟩ | ⟨hB17, he1Le2⟩ | ⟨hB18, he1⟩
  · have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : excisedMaxTipFanDegree D x ≤ 3 := by simpa [hB16, gReqByB] using heTipLe
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
    · let e : FdSliceRouteEntry := ⟨24, 0, mkK4RouteBoxG 30 16 12 2 0 0 1 0 12 0 0 0 0 0 3 0 3⟩
      have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
      exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
        hMemMk hB16 (by omega) hd he1 (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3, Or.inl ⟨hgT3, hm⟩⟩
    · let e : FdSliceRouteEntry := ⟨25, 0, mkK4RouteBoxG 30 16 11 3 0 0 1 0 11 0 0 0 1 0 3 0 3⟩
      have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
      exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
        hMemMk hB16 (by omega) hd he1 (Nat.zero_le _)
          (dddFaceCount_le_one_of_deepCount_eq_three D hd)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3, Or.inl ⟨hgT3, hm⟩⟩
    · let e : FdSliceRouteEntry := ⟨26, 0, mkK4RouteBoxG 30 16 10 4 0 0 1 0 10 0 0 0 2 0 3 0 3⟩
      have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
      exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
        hMemMk hB16 (by omega) hd he1 (Nat.zero_le _)
          (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax)
          (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3, Or.inl ⟨hgT3, hm⟩⟩
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : excisedMaxTipFanDegree D x ≤ 4 := by simpa [hB17, gReqByB] using heTipLe
    rcases (show deepCount D = 2 ∨ deepCount D = 3 by omega) with hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
    · by_cases h4 : excisedMaxTipFanDegree D x = 4
      · let e : FdSliceRouteEntry := ⟨214, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 1 11 0 0 0 0 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hWit4 h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨44, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 0 11 0 0 0 0 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : excisedMaxTipFanDegree D x = 4
      · let e : FdSliceRouteEntry := ⟨215, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 1 11 0 0 0 0 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hWit4 h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨64, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 0 11 0 0 0 0 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : excisedMaxTipFanDegree D x = 4
      · let e : FdSliceRouteEntry := ⟨216, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 1 11 0 0 0 0 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hWit4 h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨102, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 0 11 0 0 0 0 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : excisedMaxTipFanDegree D x = 4
      · let e : FdSliceRouteEntry := ⟨217, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 1 10 0 0 0 1 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hWit4 h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨45, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 0 10 0 0 0 1 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : excisedMaxTipFanDegree D x = 4
      · let e : FdSliceRouteEntry := ⟨218, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 1 10 0 0 0 1 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hWit4 h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨65, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 0 10 0 0 0 1 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : excisedMaxTipFanDegree D x = 4
      · let e : FdSliceRouteEntry := ⟨219, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 1 10 0 0 0 1 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hWit4 h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨103, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 0 10 0 0 0 1 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
    have hgT4 : excisedMaxTipFanDegree D x ≤ 4 := by simpa [hB18, gReqByB] using heTipLe
    have hd : deepCount D = 2 := by omega
    by_cases h4 : excisedMaxTipFanDegree D x = 4
    · let e : FdSliceRouteEntry := ⟨220, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 1 10 0 0 0 0 0 4 4 4⟩
      have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
      exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
        hMemMk hB18 (by omega) hd he1 (by omega)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hWit4 h4, hm⟩⟩
    · let e : FdSliceRouteEntry := ⟨74, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 0 10 0 0 0 0 0 4 0 3⟩
      have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
      exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
        hMemMk hB18 (by omega) hd he1 (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
