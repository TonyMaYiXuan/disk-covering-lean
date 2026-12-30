module

public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.FlowDuality.EffFanBound
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public meta import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.EffFanBound

@[expose] public section

/-!
Unified `a = 0` `K4` bundle closure (`FlowDuality.ZeroCapExclusion`):

1. `checkA0BoxExtraGuardNoExcl`: box-side extra guards (`gCoreOk`, `gTipOk`, `allowS1Ok`,
   `gMax2Ok`, `reg0Ok`, `icC2Ok`).
2. `checkA0BoxExtraGuard`: extends `checkA0BoxExtraGuardNoExcl` with the sound `exclOk` guard
   summing `t.extract 1 t.size` (`ct.degs`, excluding `t[0] = graphId`).
3. `k4A0BundleOk_guarded_noExcl`: closes `@K4A0ParamsAt` across BOTH `D.m = 30` and `D.m = 29`
   and ALL `a = 0` slices (including `gMax = 2` via `fd[165]`/`fd[174]`, the 8 uncovered
   `B = 18, e1 ∈ {2, 3}` deep-star degree-cap slices, all 15 `d = 1, maxMp = 5` slices via
   `hMp5_of_b19` + `d1_maxMp5_dpCap_m_le_five`, and all 22 `nTarget = 29` slices), given
   `hD1Exact` for `sl.d = 1` and `hNotExcl` for `sl.useIc = 1`.
4. `k4A0BundleOk_guarded`: derives `hNotExcl` directly from `checkA0BoxExtraGuard`'s `exclOk`
   clause via `CD.dss_perm`, `sum_deepDssCount_eq_dssFaces`, `CD.shell_perm`, and catalog
   automorphism bijectivity.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion

open scoped BigOperators Classical

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_or_swap_iff)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount interior_degree_ge_four face_count_euler)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites DeepSites_subset_interior ShellSites_subset_interior
   DeepSites_card ShellSites_card disjoint_boundary_shell siteDegree fanDegree maxFanDegree
   singleEarCount quadCapCount attachedLeafCount singlePocketSites singlePocketCount
   doublePocketCount deepShellSites pureShellSites boundaryEdgeFace boundaryEdgeFace_val
   boundaryEdgeApex boundaryEdgeApex_spec shellBoundaryEdges seven_le_boundary)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox RegimeSet gReqByB extractDomainPoint maxCoreFanDegree maxTipFanDegree)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces dssFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4PocketAndFanGuards K4PocketGuardsAt coreTupleOfEuler coreTupleOfMatch
   opCoreCatalog canonAutVec isSingleEarBlock isQuadBlock isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex K4ExcisionBlock deepDssCount deepBranchCount deepVoronoiEdges
   sum_deepDssCount_eq_dssFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingPocketCounts_eq_of_noLeaf
   K4No00Guard K4ExcisedWellFormed ExcisedCoreBlockCover
   extractExcisedPatchData excised_outer_fan_structure
   blockBackingFace blockBackingFace_spec blockBackingApex)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   decodeExclCoreTuples materializeK4SliceCert checkK4OnlineSliceEnv
   checkK4OnlineShardPayloads checkRawSliceMatchesBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (K4LeafKindMatchesCert K4LeafExcisionStable k4ExcisedClosureData_of_cover
   k4ExcisedClosureData_core_and_wf sliceEnv_a_le_one zeroPadParams
   onlineDeepVKeyOf onlineDeepTauOf onlineDddSlotOf checkRawSliceC2PriceBoxGuard)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge (excisedCoreBlockCover_of_excised)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion (onlineDddFKeyOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (K4SliceParamBoundsA0 hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp
   canonicalizeCorridorDecomp_counts)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep chainPolarSpan)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (innerAreaDeficit innerAreaDeficit_le_of_singleTangentRow deep_star_deg_cap_of_innerAreaDeficit_le
   unconditional_maxFanDegree_le_gReqByB shell_fan_arc_hull
   angle_dlen4_two_edge_cap_excluded short_sep_single_cap_excluded_on_cover)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (cleanSingleEarLayout_of_cover m29_polish_unconditional_of_cover)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (directedBoundaryOf)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (doublePocketCount_le_one_of_m30 d1_maxMp5_dpCap_m_le_five)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload K4A0ParamsAt)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
  (actualK4_hK2 k4A0ParamsAt_of_reduced)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams (a0SliceParamGuard_of_loc)
open DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
  (hDegMax_of_shard_and_cover hDegMin_dge2_of_shard_and_cover
   doublePocket_g_le_of_maxC2_false doublePocket_g_le_of_maxMp_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
  (fc6SliceOpt_of_loc fc6_weights_ok_of_check_and_build)
open DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
  (intCore_perm_and_dddOpt_of_shard_and_cover intCore_domain_eq_of_f_le_one)
open DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
  (b16_zero_ear_maxD4_le_one k4A0BundleOk_of_remaining)
open DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
  (deep_tau_mem_and_isSome_of_a0 ear2DomainItems_mem_of_a0
   a0_e0_fanBnds_len_eq_fanDegree k4A0BundleOk_hCoreExtras_closed)
open DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder
  (one_le_deepDegree_of_connected deepDddCount_le_dddFaces_card deepDddCount_le_deepDegree
   a0_d1_exact_bounds_of_match a0_d1_pruneD1_tauAll
   isCoveredByDeepStarDegCap8 a0_degCap_le_degDMax_covered8_of_shard_and_cover
   hMp5_of_b19)
open DiskCovering.N30.Lower.Residual.FlowDuality.EffFanBound
  (a0_all_159_e1e2_hE1G_fully_closed k4A0BundleOk_hBoxCutoffs_e1e2_fully_closed)

/-! ## Section 1: Exact Public Box-Extra Guards -/

/-- Box-side extra guard for `a = 0` `K4` slices (without `exclCore`). -/
def checkA0BoxExtraGuardNoExcl (sl : K4RawSlice) (box : DomainBox) : Bool :=
  if sl.a != 0 then true
  else
    let gReq := gReqByB sl.B
    let gCoreOk := (decide (sl.e1 > 0 || sl.e2 > 0) && decide (sl.gMax != 2)) ||
                   decide (gReq ≤ sl.gMax) || decide (box.gCore.hi ≤ (sl.gMax : Int))
    let gTipOk := decide (box.c1.hi == 0) ||
                  decide (gReq ≤ min sl.gMax sl.s1gMax) ||
                  decide (box.gTip.hi ≤ (min sl.gMax sl.s1gMax : Int))
    let allowS1Ok := sl.allowS1 != 0 || box.c1.hi == 0
    let gMax2Ok := !(sl.e1 > 0 || sl.e2 > 0) || sl.gMax != 2 ||
                   (box.c2.lo == 1 && box.c2.hi == 1 && (box.c1.hi == 0 || decide (box.gTip.hi ≤ 2)))
    let reg0Ok := sl.reg != 0 || box.regime == RegimeSet.bhOnly
    let icC2Ok := !(sl.useIc == 1 && sl.maxC2 == 1) || decide (1 ≤ box.c2.lo)
    gCoreOk && gTipOk && allowS1Ok && gMax2Ok && reg0Ok && icC2Ok

/-- Full box-side extra guard for `a = 0` `K4` slices, including `exclOk` summing
`t.extract 1 t.size` (`ct.degs`, excluding `t[0] = graphId`). -/
def checkA0BoxExtraGuard (sl : K4RawSlice) (box : DomainBox) : Bool :=
  checkA0BoxExtraGuardNoExcl sl box &&
  (if sl.a != 0 then true
   else !(sl.useIc == 1 && !sl.exclCore.isEmpty) ||
        sl.exclCore.all fun t =>
          decide ((sl.K : Int) - box.c1.lo - 2 * box.c2.lo <
            Int.ofNat ((t.extract 1 t.size).foldl (fun x y => x + y) 0)))

/-! ## Section 2: Verified Shard Profile Checks -/

/-- Exact profile for ALL `a = 0, useIc = 1, nTarget = 30, 0 < degDMax, degCap ≤ degDMax`
slices: either in `isCoveredByDeepStarDegCap8` (`93` slices) or in the `8` uncovered
`B = 18, e1 ∈ {2, 3}, e2 = 0` slices. -/
private def checkShardA0DegCapFull (pi : Fin 20) : Bool :=
  allIdx (k4BunPayloads pi).size fun bi =>
    match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && sl.useIc == 1 && bun.nTarget == 30 &&
           decide (0 < sl.degDMax) && decide (sl.degCap ≤ sl.degDMax) then
          bun.kind != 103 &&
          (isCoveredByDeepStarDegCap8 bun sl ||
           (sl.B == 18 && sl.e1 == 2 && sl.e2 == 0 && sl.degDMax == 8) ||
           (sl.B == 18 && sl.e1 == 3 && sl.e2 == 0 && sl.degDMax == 7))
        else true

private theorem all_20_a0_degCap_full_ok :
    (List.finRange 20).all checkShardA0DegCapFull = true := by
  native_decide

/-- Exact profile for all `15` `a = 0, maxMp = 5` slices across all `20/20` shards. -/
private def checkShardA0MaxMp5Profile (pi : Fin 20) : Bool :=
  allIdx (k4BunPayloads pi).size fun bi =>
    match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && sl.maxMp == 5 then
          bun.kind == 101 && bun.nTarget == 30 && sl.d == 1 && sl.e2 == 0 &&
          decide (sl.e1 ≤ 2) && (sl.B == 17 || sl.B == 18 || sl.B == 19)
        else true

private theorem all_20_a0_maxMp5_profile_ok :
    (List.finRange 20).all checkShardA0MaxMp5Profile = true := by
  native_decide

/-- Exact profile for all `22` `a = 0, nTarget = 29` slices across all `20/20` shards. -/
private def checkShardA0M29Profile (pi : Fin 20) : Bool :=
  allIdx (k4BunPayloads pi).size fun bi =>
    match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && bun.nTarget == 29 then
          bun.kind == 101 && sl.useIc == 0 && sl.maxC2 == 0 && sl.reg == 1 &&
          sl.factoredC6 == 0 && sl.maxMp == 0 && sl.e2 == 0 &&
          (sl.B == 16 || sl.B == 17 || sl.B == 18) &&
          (sl.e1 == 0 || sl.e1 == 1) &&
          (sl.e1 == 1 || (sl.gMax == gReqByB sl.B &&
            (sl.allowS1 == 0 || sl.s1gMax == gReqByB sl.B))) &&
          (decide (sl.d ≤ sl.degCap + 1)) &&
          ((sl.d == 1 && sl.degDMin == sl.degDMax && decide (0 < sl.degDMax)) ||
           (decide (2 ≤ sl.d) && sl.degDMin == 4 &&
            (sl.degDMax == 0 || sl.degDMax == sl.degCap)))
        else true

private theorem all_20_a0_m29_profile_ok :
    (List.finRange 20).all checkShardA0M29Profile = true := by
  native_decide

/-- Every automorphism in `opCoreCatalog d` (`d ∈ {2, 3, 4}`) is a permutation of `Fin d`. -/
private def checkOpCoreAutsPerm : Bool :=
  ([2, 3, 4] : List Nat).all fun d =>
    (opCoreCatalog d).toList.all fun g =>
      g.auts.toList.all fun p =>
        p.size == d && (List.range d).all (fun i => p.toList.count i == 1)

private theorem opCoreAutsPerm_ok : checkOpCoreAutsPerm = true := by
  decide +kernel

/-! ## Section 3: Helper Lemmas -/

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

private theorem kind_ne_v4fCm4_of_a0_chk {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true) (ha0 : cert.a = 0) : cert.kind ≠ .v4fCm4 := by
  intro hcm4
  unfold checkK4Slice at hchk
  simp only [hcm4, ha0, Bool.and_eq_true, beq_iff_eq, and_assoc] at hchk
  rcases hchk with ⟨_, _, _, _, _, _, _, h01, _⟩
  exact absurd h01 (by decide)

private theorem kind_ne_v4fCm4_of_ne_103 {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice} {env : SliceEnv}
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hinit : initSliceEnv cache bun sl pot none = some env)
    (hNot103 : bun.kind ≠ 103) :
    (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
  have hwf := initSliceEnv_wf hcache hinit
  have hk := hwf.1.kind_eq; rw [hwf.2.1] at hk
  intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hk
  split at hk
  · cases hk
  · cases hk
  · exact hNot103 (by assumption)
  · cases hk

/-- Closes `siteDegree D v ≤ env.p.degDMax` on all `101` `a = 0, useIc = 1, nTarget = 30,
0 < degDMax, degCap ≤ degDMax` slices (including the `8` `B = 18, e1 ∈ {2, 3}` slices). -/
private theorem a0_degCap_le_degDMax_full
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
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hIc : (materializeK4SliceCert env pi1 entries).useIntCore = true)
    (hPos : 0 < env.p.degDMax) (hLe : env.p.degCap ≤ env.p.degDMax) :
    ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := by
  have hwf := initSliceEnv_wf hcache hinit
  have hpEq := hwf.2.2.2.2.1
  have ha0Sl : (bun.slices.getD si default).a = 0 := hwf.2.2.2.2.2.2.2.2.2.2.1.symm.trans ha0
  have hIcSl : (bun.slices.getD si default).useIc = 1 := by
    have h := initSliceEnv_useIc_eq hinit
    have hEnv : env.c.useIc = true := hIc
    rw [hEnv] at h; simpa using h.symm
  have hN30 : bun.nTarget = 30 := by
    have h := hMatch.m_eq.symm.trans hm30
    exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm.trans h
  have hdMaxEq : env.p.degDMax = (bun.slices.getD si default).degDMax := by rw [hpEq]; rfl
  have hdCapEq : env.p.degCap = (bun.slices.getD si default).degCap := by rw [hpEq]; rfl
  have hPosSl : 0 < (bun.slices.getD si default).degDMax := by omega
  have hLeSl : (bun.slices.getD si default).degCap ≤ (bun.slices.getD si default).degDMax := by omega
  have hPr := List.all_eq_true.mp all_20_a0_degCap_full_ok pi (List.mem_finRange pi)
  have hBi := (allIdx_iff _ _).mp hPr bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  simp only [ha0Sl, hIcSl, hN30, beq_self_eq_true, decide_eq_true hPosSl, decide_eq_true hLeSl,
    Bool.and_self, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hSl
  have hNot103 : bun.kind ≠ 103 := hSl.1
  rcases hSl.2 with (hCov | hE2) | hE3
  · exact a0_degCap_le_degDMax_covered8_of_shard_and_cover hcache hinit D hT hm30 hMatch hNot103 hCov
  · have hNC := kind_ne_v4fCm4_of_ne_103 hcache (pi1 := pi1) (entries := entries) hinit hNot103
    have hBD : D.B = 18 := by
      have hm := hMatch.B_eq; simp only [hNC, ↓reduceIte] at hm
      exact hm.symm.trans (hwf.2.2.2.2.2.2.1.trans hE2.1.1.1)
    have hE1D : singleEarCount D = 2 := by
      have hm := hMatch.e1_eq; simp only [hNC, ↓reduceIte] at hm
      exact hm.trans (hwf.2.2.2.2.2.2.2.2.2.1.trans hE2.1.1.2)
    have hQ0D : quadCapCount D = 0 :=
      hMatch.e2_eq.trans (hwf.2.2.2.2.2.2.2.2.2.2.2.1.trans hE2.1.2)
    have hdef := innerAreaDeficit_le_of_singleTangentRow D hT (cleanSingleEarLayout_of_cover D hT hQ0D)
      (B := 18) (e := 2) (zrN := 233) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 371) (d0D := 1000) (d1N := 530) (d1D := 1000) (duN := 3) (duD := 2)
      (by simp [DiskCovering.N30.Lower.Residual.Frontend.Realization.outerDeficitSingleTangentRows]) hBD hE1D
    simp only [hm30] at hdef
    have hdef' : innerAreaDeficit D ≤ ((47 : ℝ) / (20 : ℝ)) * D.rho ^ 2 :=
      hdef.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 18) (e := 1)
      (duN := 47) (duD := 20) (exDeg := 9) (by simp [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.deepStarRowsU30])
      (by decide) (by decide) hdef'
    intro v hv
    rw [hdMaxEq]; have := hlt v hv; rw [hE2.2]; omega
  · have hNC := kind_ne_v4fCm4_of_ne_103 hcache (pi1 := pi1) (entries := entries) hinit hNot103
    have hBD : D.B = 18 := by
      have hm := hMatch.B_eq; simp only [hNC, ↓reduceIte] at hm
      exact hm.symm.trans (hwf.2.2.2.2.2.2.1.trans hE3.1.1.1)
    have hE1D : singleEarCount D = 3 := by
      have hm := hMatch.e1_eq; simp only [hNC, ↓reduceIte] at hm
      exact hm.trans (hwf.2.2.2.2.2.2.2.2.2.1.trans hE3.1.1.2)
    have hQ0D : quadCapCount D = 0 :=
      hMatch.e2_eq.trans (hwf.2.2.2.2.2.2.2.2.2.2.2.1.trans hE3.1.2)
    have hdef := innerAreaDeficit_le_of_singleTangentRow D hT (cleanSingleEarLayout_of_cover D hT hQ0D)
      (B := 18) (e := 3) (zrN := 255) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 386) (d0D := 1000) (d1N := 565) (d1D := 1000) (duN := 3) (duD := 5)
      (by simp [DiskCovering.N30.Lower.Residual.Frontend.Realization.outerDeficitSingleTangentRows]) hBD hE1D
    simp only [hm30] at hdef
    have hdef' : innerAreaDeficit D ≤ ((73 : ℝ) / (50 : ℝ)) * D.rho ^ 2 :=
      hdef.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 17) (e := 2)
      (duN := 73) (duD := 50) (exDeg := 8) (by simp [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.deepStarRowsU30])
      (by decide) (by decide) hdef'
    intro v hv
    rw [hdMaxEq]; have := hlt v hv; rw [hE3.2]; omega

/-- Unconditional `maxFanDegree D ≤ gReqByB D.B` for `D.m = 29, D.B ∈ {16, 17, 18}`. -/
private theorem maxFanDegree_le_gReqByB_m29
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm29 : D.m = 29) (hB : D.B = 16 ∨ D.B = 17 ∨ D.B = 18) :
    maxFanDegree D ≤ gReqByB D.B := by
  unfold maxFanDegree
  refine Finset.sup_le fun s hs => ?_
  by_contra hgt; push Not at hgt
  have hg1 : 1 ≤ fanDegree D s := by
    have : 2 ≤ gReqByB D.B := by rcases hB with h | h | h <;> simp [h, gReqByB]
    omega
  obtain ⟨a, L, hg_le_L, hLB, ha_adj, hb_adj, hshort, hsub⟩ := shell_fan_arc_hull D hT hg1
  by_cases hn12 : D.B - L ≤ 12
  · exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hLB ha_adj hb_adj hshort hn12
  have h18 : D.B = 18 ∧ fanDegree D s = 5 ∧ L = 5 := by
    rcases hB with h | h | h <;> simp [h, gReqByB] at hgt hn12 hg_le_L ⊢ <;> omega
  have hownerStep_eq (t : ℕ) (x : Fin D.B) :
      ownerStep D t x = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D x t := by
    induction t with
    | zero => simp [ownerStep, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero]
    | succ m ih =>
      have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
        (Function.iterate_succ_apply' D.boundary.next m x).symm
      rw [← hstep, ih, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add,
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one]
  have hinj_arc : Set.InjOn (fun t : Fin L => ownerStep D t.val a)
      ((Finset.univ : Finset (Fin L)) : Set (Fin L)) := fun i _ j _ h => by
    dsimp only at h; rw [hownerStep_eq, hownerStep_eq] at h
    exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff
      D a (by omega) (by omega)).mp h)
  have harc_card : (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)).card = L := by
    rw [Finset.card_image_of_injOn hinj_arc]; simp
  have hset_eq : shellBoundaryEdges D s = Finset.univ.image (fun t : Fin L => ownerStep D t.val a) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [harc_card]; change L ≤ fanDegree D s; omega)
  have hall : ∀ j : Fin L, boundaryEdgeApex D (ownerStep D j.val a) = s := fun j => by
    have hmem : ownerStep D j.val a ∈ shellBoundaryEdges D s := by
      rw [hset_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_filter.mp hmem).2
  have heul := face_count_euler D
  exact short_sep_single_cap_excluded_on_cover D hT (a := a) (g := L) (n := 13) (fRem := 35)
    (tauN := 1146511781) (gN := 7) (gD := 10)
    (by omega) hLB (by omega) (by omega) hall hshort (by simp)

/-- Injectivity of `E.blocks · |>.startIdx` on any `K4ExcisedComplex`. -/
private theorem startIdx_inj_local {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Function.Injective (fun b : Fin B0 => (E.blocks b).startIdx) := by
  intro b1 b2 heq
  by_contra hne
  have hm1 : (E.blocks b1).startIdx ∈ (E.blocks b1).excisedBndEdges := by
    cases h : E.blocks b1 <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.startIdx,
        DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.excisedBndEdges]
  have hm2 : (E.blocks b1).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    rw [show (E.blocks b1).startIdx = (E.blocks b2).startIdx from heq]
    cases h : E.blocks b2 <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.startIdx,
        DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.excisedBndEdges]
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ b1) (Finset.mem_univ b2) hne) hm1 hm2

/-- In any `d = 1, B ∈ {17, 18}, a = 0, e2 = 0, e1 ≤ 2, c2 = 1` slice, every `.doublePocket`
step of `CD` has `gT + gM ≤ 5` (via `d1_maxMp5_dpCap_m_le_five` and block-to-arc injection). -/
private theorem d1_maxMp5_gT_add_gM_le_five
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB : D.B = 17 ∨ D.B = 18) (hd1 : deepCount D = 1)
    (ha0D : attachedLeafCount D = 0) (he2D : quadCapCount D = 0)
    (he1D : singleEarCount D ≤ 2) (hc2D : doublePocketCount D = 1)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (ha0 : cert.a = 0) (he2 : cert.e2 = 0) :
    let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 E
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5
      | _ => True := by
  intro hNoP3 CD j
  have hLeafEmp : E.excisedLeafSites = ∅ :=
    Finset.card_eq_zero.mp (by rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedComplex_leaves_card_eq_leafBlocks E, hWF.leaf_count, ha0])
  have hCntEq := survivingPocketCounts_eq_of_noLeaf E hLeafEmp
  have hAllNL : ∀ b : Fin cert.B0, isLeafBlock (E.blocks b) = false := fun b => by
    by_contra h
    have ht : isLeafBlock (E.blocks b) = true := by cases hx : isLeafBlock (E.blocks b) <;> simp_all
    have hpos : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    rw [hWF.leaf_count, ha0] at hpos; omega
  have hNoQuad : ∀ b : Fin cert.B0, isQuadBlock (E.blocks b) = false := fun b => by
    by_contra h
    have ht : isQuadBlock (E.blocks b) = true := by cases hx : isQuadBlock (E.blocks b) <;> simp_all
    have hpos : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    rw [hWF.quad2_count, he2] at hpos; omega
  have hB1 := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).property
  cases hs : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
    -- Use `a0_canon_fan_length_bridge` style extraction directly from `extractExcisedCorridorDecomp`
    let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
    let hNoDoubleLeaf : ∀ i : Fin cert.B0, ∀ p, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockLeafParent (E.blocks i) = some p →
        p ∉ DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketSites D E :=
      fun i _ hi => by
        have hNL := hAllNL i
        cases hblk : E.blocks i <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockLeafParent, isLeafBlock, hblk] at hi hNL
    let st := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep D hT hConn E hWF.no_surviving_ooo
      hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3 hNoDoubleLeaf P CR
    have hR : CD.R = CR.R := rfl
    let j0 : Fin CR.R := ⟨j.val, hR ▸ j.isLt⟩
    -- Obtain `sT, sM` membership in `doublePocketEdges D` and `fan` lengths via `st j0`
    have hds_ex : ∃ (fanF0 : List D.Face),
        (st j0).step = DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF0 fanB := by
      have hEq0 : DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j0).step =
          .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB := hs
      cases h0 : (st j0).step with
      | directSSO _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
      | singlePocket _ _ _ _ _ _ _ _ => rw [h0] at hEq0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf] at hEq0
      | doublePocket o' sT' sM' gT' gM' hgT' f1' f2' s1' s2' s3' fF' fB' =>
        rw [h0] at hEq0; unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf at hEq0
        injection hEq0 with ho hsT hsM hgTe hgMe hf1 hf2 hs1 hs2 hs3 _ hfB
        subst ho hsT hsM hgTe hgMe hf1 hf2 hs1 hs2 hs3 hfB
        exact ⟨fF', rfl⟩
    obtain ⟨fanF0, hStEq⟩ := hds_ex
    have hds := (st j0).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hStEq
    have heDP : ({sT, sM} : Finset (Fin D.m)) ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.doublePocketEdges D := by
      have hm := hds.2.1
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges, Finset.mem_filter] at hm
      obtain ⟨hE, u, v, hu, hv, huv, heq, hnu, hnv⟩ := hm
      rw [hCntEq.2.1] at hu hv hnu hnv
      exact Finset.mem_filter.mpr ⟨hE, u, v, hu, hv, huv, heq, hnu, hnv⟩
    obtain ⟨hAdjE, u0, v0, hu0P, hv0P, hne0, heq0, _, _⟩ := Finset.mem_filter.mp heDP
    have hpair_mem : sT ∈ ({u0, v0} : Finset (Fin D.m)) ∧ sM ∈ ({u0, v0} : Finset (Fin D.m)) := by
      rw [← heq0]; simp
    have hne_s : sT ≠ sM := by
      have hc : ({sT, sM} : Finset (Fin D.m)).card = 2 := by rw [heq0, Finset.card_pair hne0]
      exact fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    have hsT_pure : sT ∈ pureShellSites D := by
      rcases Finset.mem_insert.mp hpair_mem.1 with rfl | h
      · exact hu0P
      · rw [Finset.mem_singleton.mp h]; exact hv0P
    have hsM_pure : sM ∈ pureShellSites D := by
      rcases Finset.mem_insert.mp hpair_mem.2 with rfl | h
      · exact hu0P
      · rw [Finset.mem_singleton.mp h]; exact hv0P
    have hadj_s : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center sT sM :=
      (DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.pair_mem_voronoiEdges_iff_adj D sT sM).mp hAdjE
    obtain ⟨u, v, a0, m, arc, faces, hu_ds, hv_ds, hmB, hm5, hArc, hCard, hOut, hEnc, hDir⟩ :=
      d1_maxMp5_dpCap_m_le_five D hT hm30 hB hd1 ha0D he2D he1D hc2D hsT_pure hsM_pure hne_s hadj_s
    -- Map every `b ∈ fanB` injectively into `arc` via `startIdx`.
    have hFanB_nodup : fanB.Nodup ∧
        ∀ b ∈ fanB, blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∈
          ({sT, sM} : Finset (Fin D.m)) := by
      have hAdv3 : (st j0).stepAdv = 3 := by
        have := (st j0).stepAdv_eq; rw [hStEq] at this; exact this
      let i1 := finRotate P.size (st j0).idxCore
      let i2 := finRotate P.size i1
      have hB1 := (st j0).fanBnds_eq
      rw [hStEq, hAdv3, List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hB1
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ] at hB1
      have hEqFanB : fanB = (fan i1).fanBnds ++ (fan i2).fanBnds := List.append_cancel_left hB1
      have hV12 : ({P.vertex i1, P.vertex i2} : Finset (Fin D.m)) = {sT, sM} := by
        have hP := (st j0).shellSites_perm
        rw [hStEq, hAdv3, List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hP
        simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.shellSites, List.map_cons, List.map_nil, Fin.val_zero,
          Fin.val_succ, Function.iterate_zero_apply, Function.iterate_succ_apply',
          (st j0).idxCore_eq] at hP
        have hperm2 := hP.cons_inv
        ext x
        have hm := hperm2.mem_iff (a := x)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        simpa [i1, i2, Finset.mem_insert, Finset.mem_singleton] using hm.symm
      have hMemApex (idx : Fin P.size) (b : Fin cert.B0) (hb : b ∈ (fan idx).fanBnds) :
          blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) = P.vertex idx := by
        rcases ((fan idx).mem_bnds_iff b).mp hb with ⟨_, hap⟩ | hpar
        · exact hap
        · have hNL := hAllNL b
          cases hblk : E.blocks b <;>
            simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockLeafParent, isLeafBlock, hblk] at hpar hNL
      have hDisj : ∀ a ∈ (fan i1).fanBnds, ∀ b ∈ (fan i2).fanBnds, a ≠ b := fun a ha b hb hEq => by
        subst hEq
        have ha1 := hMemApex i1 a ha
        have ha2 := hMemApex i2 a hb
        have heqv : P.vertex i1 = P.vertex i2 := ha1.symm.trans ha2
        have hcard2 : ({P.vertex i1, P.vertex i2} : Finset (Fin D.m)).card = 2 := by
          rw [hV12, Finset.card_pair hne_s]
        rw [heqv, Finset.pair_eq_singleton, Finset.card_singleton] at hcard2; omega
      rw [hEqFanB]
      refine ⟨(List.nodup_append).mpr ⟨(fan i1).bnds_nodup, (fan i2).bnds_nodup, hDisj⟩, fun b hb => ?_⟩
      rw [← hV12]
      rcases List.mem_append.mp hb with hb1 | hb2
      · simp [hMemApex i1 b hb1]
      · simp [hMemApex i2 b hb2]
    have hownerStep_val (t : ℕ) (x : Fin D.B) : (ownerStep D t x).val = (x.val + t) % D.B :=
      DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_val D t x
    have hIcl : ∀ z ∈ ({sT, sM} : Finset (Fin D.m)), ∀ f : D.Face, z ∈ f.val → f ∈ faces := by
      intro z hzS f hzf
      have hzP : z ∈ pureShellSites D := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl <;> assumption
      have hzEnc : z ∈ DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.enclosedInterior D u v faces := hEnc.symm ▸ hzS
      have hnot_bdry : ∀ e ∈ directedBoundaryOf D faces, e.1 ≠ z ∧ e.2 ≠ z := by
        intro e he; rw [hDir] at he
        have hzSh : z ∈ ShellSites D := (Finset.mem_filter.mp hzP).1
        have hnotB (k : Fin D.B) : D.boundary.owner k ≠ z := fun hk =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D) (hk ▸ D.boundary.owner_boundary k) hzSh
        have hne_ds (w : Fin D.m) (hw : w ∈ deepShellSites D) : w ≠ z := fun hEq => by
          obtain ⟨_, d0, hdD, hadj⟩ := Finset.mem_filter.mp hw
          exact (Finset.mem_filter.mp hzP).2 d0 hdD (hEq ▸ hadj)
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with ⟨t, rfl⟩ | rfl | rfl | rfl
        · exact ⟨hnotB _, hnotB _⟩
        · exact ⟨hnotB _, hne_ds v hv_ds⟩
        · exact ⟨hne_ds v hv_ds, hne_ds u hu_ds⟩
        · exact ⟨hne_ds u hu_ds, hnotB _⟩
      obtain ⟨f0, hf0, hzf0⟩ := (Finset.mem_filter.mp hzEnc).2
      have hzInt := ShellSites_subset_interior D (Finset.mem_filter.mp hzP).1
      have hzNB := (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp hzInt
      let kk := (neighbors D.center z).card
      have hk4 : 4 ≤ kk := interior_degree_ge_four D hzInt
      have hk_pos : 0 < kk := by omega
      obtain ⟨nbr, F, hcyc⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hzNB (k := kk) rfl
      have hnbr_inj : Function.Injective nbr := fun i j h => by
        apply F.injective; rw [(hcyc i).2, (hcyc j).2, h]
      have hF_dir (i : Fin kk) :
          (z, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) ∧
          ((nbr (finRotate kk i)).val, z) ∈ directedEdges (positiveTriangle (F i).val) := by
        let stp := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hzNB (nbr i)
        have hfi : (F i).val = stp.face.val := congrArg Subtype.val (hcyc i).2
        have hrad : (z, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) := by
          rw [hfi]; exact stp.radial_edge
        have hfv : (F i).val.val = {z, (nbr i).val, (nbr (finRotate kk i)).val} := by
          rw [hfi, stp.complete_faces]
          exact congrArg (fun q => ({z, (nbr i).val, q.val} : Finset _)) (hcyc i).1
        have hverts := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices (F i).val
        have hfr_val : (finRotate kk i).val = (i.val + 1) % kk :=
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i
        set T := positiveTriangle (F i).val
        have hmem_b : (nbr (finRotate kk i)).val ∈ ({T.a, T.b, T.c} : Finset (Fin D.m)) := by
          change (nbr (finRotate kk i)).val ∈ T.vertices; rw [hverts, hfv]; simp
        have hne_zb : z ≠ (nbr (finRotate kk i)).val := (nbr (finRotate kk i)).property.1
        have hne_ab : (nbr i).val ≠ (nbr (finRotate kk i)).val := fun h => by
          have hi : i = finRotate kk i := hnbr_inj (Subtype.ext h)
          have hval := congrArg Fin.val hi; rw [hfr_val] at hval
          have hilt := i.isLt
          by_cases hl : i.val + 1 < kk
          · rw [Nat.mod_eq_of_lt hl] at hval; omega
          · rw [show i.val + 1 = kk by omega, Nat.mod_self] at hval; omega
        have hrev : ((nbr (finRotate kk i)).val, z) ∈ directedEdges T := by
          have hc : T.a = z ∧ T.b = (nbr i).val ∧ T.c = (nbr (finRotate kk i)).val ∨
                    T.b = z ∧ T.c = (nbr i).val ∧ T.a = (nbr (finRotate kk i)).val ∨
                    T.c = z ∧ T.a = (nbr i).val ∧ T.b = (nbr (finRotate kk i)).val := by
            unfold directedEdges at hrad
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrad hmem_b
            rcases hrad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmem_b with h3 | h3 | h3
            · exact (hne_zb (h1.trans h3.symm)).elim
            · exact (hne_ab (h2.trans h3.symm)).elim
            · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
            · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
            · exact (hne_zb (h1.trans h3.symm)).elim
            · exact (hne_ab (h2.trans h3.symm)).elim
            · exact (hne_ab (h2.trans h3.symm)).elim
            · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)
            · exact (hne_zb (h1.trans h3.symm)).elim
          unfold directedEdges
          rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
        exact ⟨hrad, hrev⟩
      have hstep_in (i : Fin kk) (hFi : (F i).val ∈ faces) : (F (finRotate kk i)).val ∈ faces := by
        by_contra hnot
        have hbd : ((nbr (finRotate kk i)).val, z) ∈ directedBoundaryOf D faces := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨(F i).val, hFi, (hF_dir i).2⟩, ?_⟩
          intro hrev
          obtain ⟨g, hgF, hgd⟩ := Finset.mem_biUnion.mp hrev
          have hEq := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
            D.normalizedCover g (F (finRotate kk i)).val
            (z, (nbr (finRotate kk i)).val) hgd (hF_dir (finRotate kk i)).1
          exact hnot (hEq ▸ hgF)
        exact (hnot_bdry _ hbd).2 rfl
      obtain ⟨i0, hi0⟩ : ∃ i : Fin kk, (F i).val = f0 := ⟨F.symm ⟨f0, hzf0⟩, by simp⟩
      obtain ⟨i1, hi1⟩ : ∃ i : Fin kk, (F i).val = f := ⟨F.symm ⟨f, hzf⟩, by simp⟩
      have hiter (r : ℕ) : (F ⟨(i0.val + r) % kk, Nat.mod_lt _ hk_pos⟩).val ∈ faces := by
        induction r with
        | zero => simpa [Nat.mod_eq_of_lt i0.isLt, hi0] using hf0
        | succ r ih =>
          have hfin : finRotate kk ⟨(i0.val + r) % kk, Nat.mod_lt _ hk_pos⟩ =
              ⟨(i0.val + (r + 1)) % kk, Nat.mod_lt _ hk_pos⟩ := by
            apply Fin.ext
            rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
            change ((i0.val + r) % kk + 1) % kk = (i0.val + (r + 1)) % kk
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          simpa [hfin] using hstep_in _ ih
      have hreach := hiter ((i1.val + kk - i0.val) % kk)
      have hFeq : (⟨(i0.val + (i1.val + kk - i0.val) % kk) % kk, Nat.mod_lt _ hk_pos⟩ : Fin kk) = i1 :=
        Fin.ext (by
          dsimp only
          have hi0l := i0.isLt; have hi1l := i1.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i0.val + (i1.val + kk - i0.val) = i1.val + kk by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi1l])
      have hreach' := (congrArg (fun q => (F q).val ∈ faces) hFeq).mp hreach
      simpa only [hi1] using hreach'
    have hInArc : ∀ b ∈ fanB, (E.blocks b).startIdx ∈ arc := by
      intro b hb
      have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
      have hap_in : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∈
          (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)).val := by
        rw [hsp.2.2.1]; simp
      have hbf_in : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∈ faces :=
        hIcl _ (hFanB_nodup.2 b hb) _ hap_in
      have hbk_not_out : ∀ k : Fin D.B, boundaryEdgeFace D k ∈ faces → k ∈ arc := fun k hk => by
        by_contra hnk
        rw [hArc] at hnk
        have h7 := seven_le_boundary D
        have hmod : (k.val + D.B - a0.val) % D.B ≥ m := by
          by_contra hlt; push Not at hlt
          apply hnk
          refine Finset.mem_image.mpr ⟨⟨(k.val + D.B - a0.val) % D.B, hlt⟩, Finset.mem_univ _, ?_⟩
          refine Fin.ext ?_
          rw [hownerStep_val]; dsimp only
          have ha0l := a0.isLt; have hkl := k.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show a0.val + (k.val + D.B - a0.val) = k.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hkl]
        let tv := (k.val + D.B - a0.val) % D.B - m
        have htv : tv < D.B - m := by
          have : (k.val + D.B - a0.val) % D.B < D.B := Nat.mod_lt _ (by omega)
          omega
        have hkEq : ownerStep D (m + tv) a0 = k := Fin.ext (by
          rw [hownerStep_val, show m + tv = (k.val + D.B - a0.val) % D.B by omega]
          have ha0l := a0.isLt; have hkl := k.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show a0.val + (k.val + D.B - a0.val) = k.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hkl])
        exact hOut ⟨tv, htv⟩ (hkEq.symm ▸ hk)
      cases hblk : E.blocks b with
      | ordinary k =>
        have hst_k : (E.blocks b).startIdx = k := by simp [hblk, K4ExcisionBlock.startIdx]
        change (K4ExcisionBlock.ordinary k).startIdx ∈ arc
        simp only [K4ExcisionBlock.startIdx]
        have hnext : (E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next k := by
          have hc := E.chained b; rw [hblk] at hc; exact hc.symm
        have hfEq : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) =
            boundaryEdgeFace D k :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D k
            (by rw [hsp.2.2.1, hst_k]; simp) (by rw [hsp.2.2.1, hnext]; simp)
        exact hbk_not_out k (hfEq ▸ hbf_in)
      | singleEar kEar hEar =>
        let k0 := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev D kEar
        have hst_k : (E.blocks b).startIdx = k0 := by simp [hblk, K4ExcisionBlock.startIdx, k0]
        change (K4ExcisionBlock.singleEar kEar hEar).startIdx ∈ arc
        simp only [K4ExcisionBlock.startIdx]
        have hprev_eq : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kEar = k0 :=
          DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev D kEar
        have hEarEq : boundaryEdgeFace D k0 = boundaryEdgeFace D kEar := by
          rw [← hprev_eq]; exact hEar
        have hnext : (E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next kEar := by
          have hc := E.chained b; rw [hblk] at hc
          simp only [K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx] at hc
          rw [show ownerStep D 2 k0 = D.boundary.next kEar from
            DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar] at hc
          exact hc.symm
        have hEarF : boundaryEdgeFace D k0 ∈ faces := by
          by_contra hnEar
          have h7 := seven_le_boundary D
          let eA := D.boundary.owner k0
          let eB := D.boundary.owner (D.boundary.next kEar)
          have hmod_ne_add (x : Fin D.B) (d : ℕ) (hd0 : 0 < d) (hdB : d < D.B) :
              (x.val + d) % D.B ≠ x.val := by
            by_cases hlt : x.val + d < D.B
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · have : (x.val + d) % D.B = x.val + d - D.B := by
                have := Nat.mod_eq_sub_mod (by omega : D.B ≤ x.val + d)
                rw [this, Nat.mod_eq_of_lt (by omega)]
              omega
          have hne_0n : k0 ≠ D.boundary.next kEar := fun heq => by
            have h1 : (ownerStep D 2 k0).val = (k0.val + 2) % D.B := hownerStep_val 2 k0
            rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar, ← heq] at h1
            exact hmod_ne_add k0 2 (by decide) (by omega) h1.symm
          have hne_ab : eA ≠ eB := fun heq => hne_0n (D.owner_injective heq)
          have hdir_of_mem (f0 : D.Face) (hA : eA ∈ f0.val) (hB : eB ∈ f0.val) :
              (eA, eB) ∈ directedEdges (positiveTriangle f0) ∨
              (eB, eA) ∈ directedEdges (positiveTriangle f0) := by
            set T := positiveTriangle f0
            have hv := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f0
            have hA' : eA = T.a ∨ eA = T.b ∨ eA = T.c := by
              have : eA ∈ ({T.a, T.b, T.c} : Finset _) := by change eA ∈ T.vertices; rwa [hv]
              simpa only [Finset.mem_insert, Finset.mem_singleton] using this
            have hB' : eB = T.a ∨ eB = T.b ∨ eB = T.c := by
              have : eB ∈ ({T.a, T.b, T.c} : Finset _) := by change eB ∈ T.vertices; rwa [hv]
              simpa only [Finset.mem_insert, Finset.mem_singleton] using this
            unfold directedEdges
            rcases hA' with h1 | h1 | h1 <;> rcases hB' with h2 | h2 | h2 <;>
              first | exact (hne_ab (h1.trans h2.symm)).elim | simp [h1, h2]
          let fB := blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
          have hor := hdir_of_mem fB
            (by rw [hsp.2.2.1, hst_k]; simp [eA]) (by rw [hsp.2.2.1, hnext]; simp [eB])
          have hEarV : (boundaryEdgeFace D kEar).val = {eA, D.boundary.owner kEar, eB} := by
            have h := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar
            rw [hprev_eq] at h; exact h
          have horE := hdir_of_mem (boundaryEdgeFace D kEar)
            (by rw [hEarV]; simp) (by rw [hEarV]; simp)
          have hcheck (e : Fin D.m × Fin D.m)
              (he_in : e ∈ directedEdges (positiveTriangle fB))
              (he_pair : e = (eA, eB) ∨ e = (eB, eA)) : False := by
            have hdb : e ∈ directedBoundaryOf D faces := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨fB, hbf_in, he_in⟩, ?_⟩
              intro hrev
              obtain ⟨g', hg', hsw⟩ := Finset.mem_biUnion.mp hrev
              have hg'_eq : g' = boundaryEdgeFace D kEar := by
                have hno_self : fB ≠ boundaryEdgeFace D kEar := fun heq => by
                  have := hsp.2.1
                  have hap_notB : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∉ BoundarySites D :=
                    Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp this).1
                  have hap_inE : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∈
                      (boundaryEdgeFace D kEar).val := by rw [← heq, hsp.2.2.1]; simp
                  rw [hEarV] at hap_inE
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hap_inE
                  rcases hap_inE with h | h | h <;> exact hap_notB (h ▸ D.boundary.owner_boundary _)
                have hsw_f (p : Fin D.m × Fin D.m) (h1 : p ∈ directedEdges (positiveTriangle fB))
                    (h2 : p ∈ directedEdges (positiveTriangle (boundaryEdgeFace D kEar))) : False := by
                  exact hno_self (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
                    D.normalizedCover fB (boundaryEdgeFace D kEar) p h1 h2)
                rcases he_pair with rfl | rfl
                · rcases horE with hE | hE
                  · exact (hsw_f (eA, eB) he_in hE).elim
                  · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
                      D.normalizedCover g' (boundaryEdgeFace D kEar) (eB, eA) hsw hE
                · rcases horE with hE | hE
                  · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
                      D.normalizedCover g' (boundaryEdgeFace D kEar) (eA, eB) hsw hE
                  · exact (hsw_f (eB, eA) he_in hE).elim
              exact hnEar (hEarEq.symm ▸ hg'_eq ▸ hg')
            rw [hDir] at hdb
            have hnot_ds (w : Fin D.m) (hw : w ∈ deepShellSites D) (x : Fin D.B) : w ≠ D.boundary.owner x := fun hEq =>
              Finset.disjoint_left.mp (disjoint_boundary_shell D)
                (hEq ▸ D.boundary.owner_boundary x) (Finset.mem_filter.mp hw).1
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton] at hdb
            rcases hdb with ⟨t, ht⟩ | h1 | h2 | h3
            · rcases he_pair with rfl | rfl
              · simp only [Prod.mk.injEq] at ht
                have htk : ownerStep D t.val a0 = k0 := D.owner_injective ht.1
                have htn : D.boundary.next (ownerStep D t.val a0) = D.boundary.next kEar := D.owner_injective ht.2
                have hnx : D.boundary.next k0 = D.boundary.next kEar := htk ▸ htn
                have h1' : (ownerStep D 1 k0).val = (k0.val + 1) % D.B := hownerStep_val 1 k0
                have h2' : (ownerStep D 2 k0).val = (k0.val + 2) % D.B := hownerStep_val 2 k0
                rw [show ownerStep D 1 k0 = D.boundary.next k0 from rfl, hnx,
                  ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar] at h1'
                have hmod : (k0.val + 2) % D.B = (k0.val + 1) % D.B := h2'.symm.trans h1'
                have hstep1 : ((ownerStep D 1 k0).val + 1) % D.B = (ownerStep D 1 k0).val := by
                  rw [hownerStep_val 1 k0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]; exact hmod
                exact hmod_ne_add (ownerStep D 1 k0) 1 (by decide) (by omega) hstep1
              · simp only [Prod.mk.injEq] at ht
                have htk : ownerStep D t.val a0 = D.boundary.next kEar := D.owner_injective ht.1
                have htn : D.boundary.next (ownerStep D t.val a0) = k0 := D.owner_injective ht.2
                have hnx : D.boundary.next (D.boundary.next kEar) = k0 := htk ▸ htn
                have h3' : (ownerStep D 3 k0).val = (k0.val + 3) % D.B := hownerStep_val 3 k0
                have hst3 : ownerStep D 3 k0 = D.boundary.next (D.boundary.next kEar) := by
                  have h2 := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar
                  have h3s : ownerStep D 3 k0 = D.boundary.next (ownerStep D 2 k0) :=
                    Function.iterate_succ_apply' D.boundary.next 2 k0
                  rw [h3s, h2]
                rw [hst3, hnx] at h3'
                exact hmod_ne_add k0 3 (by decide) (by omega) h3'.symm
            · rcases he_pair with rfl | rfl <;> simp only [Prod.mk.injEq] at h1
              · exact hnot_ds v hv_ds _ h1.2.symm
              · exact hnot_ds v hv_ds _ h1.2.symm
            · rcases he_pair with rfl | rfl <;> simp only [Prod.mk.injEq] at h2
              · exact hnot_ds v hv_ds _ h2.1.symm
              · exact hnot_ds v hv_ds _ h2.1.symm
            · rcases he_pair with rfl | rfl <;> simp only [Prod.mk.injEq] at h3
              · exact hnot_ds u hu_ds _ h3.1.symm
              · exact hnot_ds u hu_ds _ h3.1.symm
          rcases hor with h | h
          · exact hcheck (eA, eB) h (Or.inl rfl)
          · exact hcheck (eB, eA) h (Or.inr rfl)
        exact hbk_not_out k0 hEarF
      | forwardQuad _ _ =>
        have hq := hNoQuad b; simp [hblk, isQuadBlock] at hq
      | backwardQuad _ _ =>
        have hq := hNoQuad b; simp [hblk, isQuadBlock] at hq
      | leaf4 _ _ =>
        have hl := hAllNL b; simp [hblk, isLeafBlock] at hl
      | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
        have hl := hAllNL b; simp [hblk, isLeafBlock] at hl
    have hlen_sum : gT + gM = fanB.length := (hds.2.2.1).symm
    calc gT + gM = fanB.length := hlen_sum
      _ = fanB.toFinset.card := (List.toFinset_card_of_nodup hFanB_nodup.1).symm
      _ = (fanB.toFinset.image (fun b => (E.blocks b).startIdx)).card :=
            (Finset.card_image_of_injective _ (startIdx_inj_local E)).symm
      _ ≤ arc.card := Finset.card_le_card (fun k hk => by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
            exact hInArc b (List.mem_toFinset.mp hb))
      _ = m := hCard
      _ ≤ 5 := hm5

/-- Proves `coreTupleOfEuler D hd hEuler ∉ decodeExclCoreTuples sl.d sl.exclCore` from
the sound `exclOk` guard and `CD.dss_perm` + `CD.shell_perm`. -/
private theorem a0_notExcl_of_exclOk
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot none = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hCounts : CD.sCount = singlePocketCount D ∧ CD.c2Count = doublePocketCount D)
    {box : DomainBox} (hMem : extractDomainPoint D ∈ box)
    (hExclOk : !(sl.useIc == 1 && !sl.exclCore.isEmpty) ||
      sl.exclCore.all (fun t =>
        decide ((sl.K : Int) - box.c1.lo - 2 * box.c2.lo <
          Int.ofNat ((t.extract 1 t.size).foldl (fun x y => x + y) 0))) = true)
    (hIc : (materializeK4SliceCert env pi1 entries).useIntCore = true)
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples := by
  have hwf := initSliceEnv_wf hcache hinit
  have hIcSl : sl.useIc = 1 := by
    have h := initSliceEnv_useIc_eq hinit
    have hEnv : env.c.useIc = true := hIc
    rw [hEnv] at h; simpa using h.symm
  have hEqTuples : (materializeK4SliceCert env pi1 entries).exclCoreTuples =
      decodeExclCoreTuples sl.d sl.exclCore := by
    change decodeExclCoreTuples env.c.d env.sl.exclCore = _
    rw [hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.1]
  rw [hEqTuples]
  by_cases hEmp : sl.exclCore.isEmpty = true
  · have hArr : sl.exclCore = #[] := Array.isEmpty_iff.mp hEmp
    simp [hArr, decodeExclCoreTuples]
  · have hExclAll : ∀ t ∈ sl.exclCore.toList,
        (sl.K : Int) - box.c1.lo - 2 * box.c2.lo <
          Int.ofNat ((t.extract 1 t.size).foldl (fun x y => x + y) 0) := by
      simp only [hIcSl, beq_self_eq_true, hEmp] at hExclOk
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hAll := of_decide_eq_true (by
        have h := Array.all_eq_true.mp hExclOk i (by simpa using hi)
        exact h)
      exact hAll
    -- Bound `(coreTupleOfEuler D hd hEuler).degs.toList.sum = CD.R ≤ sl.K - box.c1.lo - 2 * box.c2.lo`
    have hLeafEmp : E.excisedLeafSites = ∅ :=
      Finset.card_eq_zero.mp (by rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedComplex_leaves_card_eq_leafBlocks E, hWF.leaf_count, ha0])
    have hCntEq := survivingPocketCounts_eq_of_noLeaf E hLeafEmp
    have hBoxM := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
    have hc1Lo : box.c1.lo ≤ (singlePocketCount D : Int) := by
      have h := hBoxM.2.2.2.2.2.2.2.1
      unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hc2Lo : box.c2.lo ≤ (doublePocketCount D : Int) := by
      have h := hBoxM.2.2.2.2.2.2.2.2.1
      unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hR_sum : CD.R + singlePocketCount D + 2 * doublePocketCount D = sl.K := by
      have hSh := CD.shell_perm.length_eq
      have hK_eq : E.survivingShell.card = sl.K := by
        rw [hCntEq.1, ShellSites_card]
        have hK := hMatch.K_eq; change shellCount D = env.c.K + env.c.a at hK
        have haE : env.c.a = 0 := ha0
        rw [hwf.2.2.2.2.2.2.2.1] at hK; omega
      have hFlat : ((List.finRange CD.R).flatMap fun j => CD.core j :: (CD.step j).shellSites).length =
          CD.R + CD.sCount + 2 * CD.c2Count := by
        have hstep (j : Fin CD.R) :
            ((CD.core j :: (CD.step j).shellSites).length) =
              1 + (if (CD.step j).isSinglePocket then 1 else 0) +
              2 * (if (CD.step j).isDoublePocket then 1 else 0) := by
          cases CD.step j <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.shellSites,
            DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isSinglePocket,
            DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket]
        rw [List.length_flatMap, List.map_congr_left (fun j _ => hstep j)]
        have hs1 : ((List.finRange CD.R).map fun j =>
            if (CD.step j).isSinglePocket then 1 else 0).sum =
            ((List.finRange CD.R).filter fun j => (CD.step j).isSinglePocket).length := by
          rw [← List.countP_eq_length_filter]
          induction (List.finRange CD.R) with
          | nil => simp
          | cons a l ih => cases h : (CD.step a).isSinglePocket <;> simp [h, ih, Nat.add_comm]
        have hs2 : ((List.finRange CD.R).map fun j =>
            if (CD.step j).isDoublePocket then 1 else 0).sum =
            ((List.finRange CD.R).filter fun j => (CD.step j).isDoublePocket).length := by
          rw [← List.countP_eq_length_filter]
          induction (List.finRange CD.R) with
          | nil => simp
          | cons a l ih => cases h : (CD.step a).isDoublePocket <;> simp [h, ih, Nat.add_comm]
        have hsum_add (l : List (Fin CD.R)) (f g : Fin CD.R → Nat) :
            (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
          induction l with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
        have hsum_mul (l : List (Fin CD.R)) (f : Fin CD.R → Nat) (c : Nat) :
            (l.map fun x => c * f x).sum = c * (l.map f).sum := by
          induction l with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hsum_add, hsum_add, hsum_mul, hs1, hs2,
          CD.singlePocket_count_eq, CD.doublePocket_count_eq]
        have hsum1 : ((List.finRange CD.R).map fun _ => (1 : Nat)).sum = CD.R := by
          simp [List.map_const', List.sum_replicate, List.length_finRange]
        rw [hsum1]
      rw [hFlat, Finset.length_toList, hK_eq, hCounts.1, hCounts.2] at hSh
      exact hSh
    have hDss_eq_R : (dssFaces D).card = CD.R := by
      have hl := CD.dss_perm.length_eq
      simpa [List.length_map, List.length_finRange, Finset.length_toList] using hl.symm
    let M := Classical.choice (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.classify_outerplanar_deep_core D hd hEuler).1
    have hSum_tVec :
        (Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val).toList.sum = CD.R := by
      rw [Array.toList_ofFn, List.sum_ofFn, ← hDss_eq_R, ← sum_deepDssCount_eq_dssFaces D]
      calc (∑ i : Fin (deepCount D), deepDssCount D (M.verts i).val)
          = ∑ x : DeepSites D, deepDssCount D x.val :=
              Equiv.sum_comp M.verts (fun x => deepDssCount D x.val)
        _ = ∑ v ∈ DeepSites D, deepDssCount D v := Finset.sum_coe_sort _ _
    have hSum_canon : (coreTupleOfEuler D hd hEuler).degs.toList.sum = CD.R := by
      change (coreTupleOfMatch M).degs.toList.sum = CD.R
      unfold coreTupleOfMatch; dsimp only
      set g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
      set tVec : Array Nat := Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val
      have hPermSum (p : Array Nat) (hp : p.size = deepCount D ∧
          (List.range (deepCount D)).all (fun i => p.toList.count i == 1) = true) :
          (Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0).toList.sum =
            tVec.toList.sum := by
        have htSz : tVec.size = deepCount D := by simp [tVec]
        have hCnt : ∀ k < deepCount D, p.toList.count k = 1 := fun k hk =>
          beq_iff_eq.mp (List.all_eq_true.mp hp.2 k (List.mem_range.mpr hk))
        have hLt : ∀ i : Fin (deepCount D), p.getD i.val 0 < deepCount D := by
          intro i
          by_contra hge; push Not at hge
          have hSub : ∀ k ∈ p.toList, k < deepCount D := by
            intro k hk
            by_contra hkg
            have hinc : (List.range (deepCount D)).toFinset ⊆ p.toList.toFinset := fun x hx =>
              List.mem_toFinset.mpr (List.count_pos_iff.mp (by rw [hCnt x (List.mem_range.mp (List.mem_toFinset.mp hx))]; decide))
            have hnot : k ∉ (List.range (deepCount D)).toFinset := by
              rw [List.mem_toFinset, List.mem_range]; exact hkg
            have hltC : (List.range (deepCount D)).toFinset.card < p.toList.toFinset.card :=
              Finset.card_lt_card (Finset.ssubset_iff_of_subset hinc |>.mpr ⟨k, List.mem_toFinset.mpr hk, hnot⟩)
            have hle2 : p.toList.toFinset.card ≤ p.toList.length := List.toFinset_card_le _
            rw [List.toFinset_range, Finset.card_range] at hltC
            simp [hp.1] at hle2; omega
          have hi_mem : p.getD i.val 0 ∈ p.toList := by
            have hlti : i.val < p.size := by rw [hp.1]; exact i.isLt
            simp only [Array.getD, hlti, ↓reduceDIte]
            exact Array.getElem_mem_toList hlti
          exact not_lt_of_ge hge (hSub _ hi_mem)
        let f : Fin (deepCount D) → Fin (deepCount D) := fun i => ⟨p.getD i.val 0, hLt i⟩
        have hf_bij : Function.Bijective f := by
          exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun k => by
            have hm : k.val ∈ p.toList := List.count_pos_iff.mp (by rw [hCnt k.val k.isLt]; decide)
            obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hm
            have hi' : i < p.size := by simpa using hi
            refine ⟨⟨i, hp.1 ▸ hi'⟩, Fin.ext ?_⟩
            simpa [f, Array.getD, hi'] using hval, rfl⟩
        have hsum_ofFn' : ∀ {n : ℕ} (g : Fin n → ℕ), (List.ofFn g).sum = ∑ i : Fin n, g i := by
          intro n; induction n with
          | zero => intro g; simp
          | succ n ih => intro g; simp [List.ofFn_succ, Fin.sum_univ_succ, ih]
        rw [Array.toList_ofFn, hsum_ofFn']
        change _ = (Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val).toList.sum
        rw [Array.toList_ofFn, hsum_ofFn']
        have hrew : (∑ i : Fin tVec.size, tVec.getD (p.getD i.val 0) 0) =
            ∑ i : Fin (deepCount D), tVec.getD (f i).val 0 := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, htSz ▸ i.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, htSz.symm ▸ j.isLt⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hrew]
        calc (∑ i : Fin (deepCount D), tVec.getD (f i).val 0)
            = ∑ j : Fin (deepCount D), tVec.getD j.val 0 :=
                Equiv.sum_comp (Equiv.ofBijective f hf_bij) (fun j => tVec.getD j.val 0)
          _ = ∑ j : Fin (deepCount D), deepDssCount D (M.verts j).val := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [tVec, Array.getD, j.isLt]
      have hAutsOk : g.auts.toList.all (fun p =>
          p.size == deepCount D && (List.range (deepCount D)).all (fun i => p.toList.count i == 1)) = true := by
        have hcat := opCoreAutsPerm_ok; unfold checkOpCoreAutsPerm at hcat
        have hdMem : deepCount D ∈ ([2, 3, 4] : List Nat) := by rcases hd with h | h | h <;> simp [h]
        have h1 := List.all_eq_true.mp hcat (deepCount D) hdMem
        exact List.all_eq_true.mp h1 g (by simp [g])
      have hInv : ∀ (l : List (Array Nat)) (best : Array Nat),
          best.toList.sum = CD.R →
          l.all (fun p => p.size == deepCount D &&
            (List.range (deepCount D)).all (fun i => p.toList.count i == 1)) = true →
          (l.foldl (fun best p =>
            let cand := Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0
            if DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr cand best == .lt then cand else best) best).toList.sum = CD.R := by
        intro l; induction l with
        | nil => intro best hb _; exact hb
        | cons p rest ih =>
          intro best hb hall
          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
          apply ih _ _ hall.2
          dsimp only
          split_ifs
          · rw [hPermSum p hall.1, hSum_tVec]
          · exact hb
      unfold canonAutVec
      rw [← Array.foldl_toList]
      exact hInv g.auts.toList tVec hSum_tVec hAutsOk
    intro hmem
    unfold decodeExclCoreTuples at hmem
    obtain ⟨t, htMem, htRes⟩ := List.mem_filterMap.mp hmem
    by_cases hsz : (t.size == 1 + sl.d) = true
    · simp only [hsz, ↓reduceIte] at htRes
      by_cases hgk : t.getD 0 999 < (opCoreCatalog sl.d).size
      · simp only [hgk, ↓reduceDIte, Option.some.injEq] at htRes
        have hDegEq : (coreTupleOfEuler D hd hEuler).degs = t.extract 1 t.size := by
          have := congrArg (·.degs) htRes; exact this.symm
        have hFoldEq : (t.extract 1 t.size).foldl (fun x y => x + y) 0 =
            (coreTupleOfEuler D hd hEuler).degs.toList.sum := by
          rw [← hDegEq, ← Array.foldl_toList]
          generalize (coreTupleOfEuler D hd hEuler).degs.toList = ls
          have hf (a : Nat) : ls.foldl (fun x y => x + y) a = a + ls.sum := by
            induction ls generalizing a with
            | nil => simp
            | cons x xs ih => simp [ih]; omega
          simpa using hf 0
        have hgt := hExclAll t htMem
        have hgt' : (sl.K : Int) - box.c1.lo - 2 * box.c2.lo < (CD.R : Int) := by
          simpa only [hFoldEq, hSum_canon, Int.ofNat_eq_natCast] using hgt
        omega
      · simp only [hgk, ↓reduceDIte] at htRes; cases htRes
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at htRes; cases htRes

private theorem a0_canon_fan_length_bridge_local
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
  have h := DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter.a0_canon_fan_length_bridge D hT hchk' hMatch' E
    (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF'
    hNoP3 (K4No00Guard.of_false rfl) ha0
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  have hj := h.2.2 j
  cases hs : (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ =>
    have hs' : (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT hchk' hMatch' E
        (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF' hNoP3 (K4No00Guard.of_false rfl)).val.step j = _ := hs
    rw [hs'] at hj; exact hj
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs' : (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT hchk' hMatch' E
        (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF' hNoP3 (K4No00Guard.of_false rfl)).val.step j = _ := hs
    rw [hs'] at hj; exact hj

/-! ## Section 4: Core Closed Theorems (`k4A0BundleOk_guarded_noExcl` & `k4A0BundleOk_guarded`) -/

private theorem hdr_d_ge_two_of_useIc {c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceCtx}
    (hh : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards c = true) (hIc : c.useIc = true) : 2 ≤ c.d := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hd1 : 1 ≤ c.d := hh.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h8 := hh.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  by_contra hlt; push Not at hlt
  have heq : c.d = 1 := by omega
  simp [heq, hIc] at h8

private theorem k4A0BundleOk_guarded_m29
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm29 : D.m = 29)
    {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
    {rawBun : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0)
    (box : DomainBox)
    (hBoxM : extractDomainPoint D ∈ box)
    (hAllowS1Zero : (bun.slices.getD si default).allowS1 = 0 → box.c1.hi = 0)
    (hD1Exact : (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = (bun.slices.getD si default).degDMin)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    (hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0E : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (hNoP3M29 : D.m = 29 →
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0E)) zeroPadParams
      ∀ v ∈ survivingPureShell D ec.E,
        (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1) :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0E)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0E)).2
    let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
        (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
      hT.2.2.1.elim hNoP3M29 (fun hm30 => noP3_survivingPureShell_of_m30 D hT hm30 ec.E)
    let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  set sl := bun.slices.getD si default
  have hBoxM := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hBoxM
  refine k4A0ParamsAt_of_reduced D hT hcache hbi hdB hB hsi ha0 ?_
    env pi1 entries hwf hinit hSlOk hcache hEntSpec hchk hMatch hGuards hConn ha0E hNo00Case hNoP3M29
  · intro env pi1 entries hwf hinit hSlOk hcache hEntSpec hchk hMatch hGuards hConn ha0E hNo00Case hNoP3M29
    have hwfF := initSliceEnv_wf hcache hinit
    have hpEq := hwfF.2.2.2.2.1
    have hN29 : bun.nTarget = 29 := by
      have hm := hMatch.m_eq.symm.trans hm29
      exact hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm.trans hm
    have hPr := List.all_eq_true.mp all_20_a0_m29_profile_ok pi (List.mem_finRange pi)
    have hBi := (allIdx_iff _ _).mp hPr bi hbi
    simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
    have hSl := (allIdx_iff _ _).mp hBi si hsi
    change (if sl.a == 0 && bun.nTarget == 29 then _ else true) = true at hSl
    simp only [ha0, hN29, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hSl
    rcases hSl with ⟨hk101, hIc0, hmc0, hreg1, hfc0, hmp0, he20, hB161718, he101, hgOk, hdLeCap, hdOk⟩
    change (sl.B = 16 ∨ sl.B = 17) ∨ sl.B = 18 at hB161718
    change sl.reg = 1 at hreg1; change sl.factoredC6 = 0 at hfc0
    change sl.e2 = 0 at he20; change sl.e1 = 0 ∨ sl.e1 = 1 at he101
    change sl.d ≤ sl.degCap + 1 at hdLeCap
    change (sl.d = 1 ∧ sl.degDMin = sl.degDMax ∧ 0 < sl.degDMax) ∨
      (2 ≤ sl.d ∧ sl.degDMin = 4 ∧ (sl.degDMax = 0 ∨ sl.degDMax = sl.degCap)) at hdOk
    have hm29Pol := m29_polish_unconditional_of_cover D hT hm29
    have hNC : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 :=
      kind_ne_v4fCm4_of_ne_103 hcache hinit (by omega)
    have he10 : sl.e1 = 0 := by
      rcases he101 with h0 | h1
      · exact h0
      · exfalso
        have := hMatch.e1_eq; simp only [hNC, ↓reduceIte] at this
        have h1' : singleEarCount D = 1 := this.trans (hwfF.2.2.2.2.2.2.2.2.2.1.trans h1)
        omega
    have hB_eq : D.B = sl.B := by
      have hm := hMatch.B_eq; simp only [hNC, ↓reduceIte] at hm
      exact hm.symm.trans hwfF.2.2.2.2.2.2.1
    have hBD : D.B = 16 ∨ D.B = 17 ∨ D.B = 18 := by
      rw [hB_eq]
      rcases hB161718 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hgAll := maxFanDegree_le_gReqByB_m29 D hT hm29 hBD
    have hUseIcF : (materializeK4SliceCert env pi1 entries).useIntCore = false := by
      have h := initSliceEnv_useIc_eq hinit; change env.c.useIc = false; rw [h, hIc0]; rfl
    have hMaxC2F : (materializeK4SliceCert env pi1 entries).maxC2 = false := by
      change env.c.maxC2 = false; rw [hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmc0]; rfl
    have hgOk0 : sl.gMax = gReqByB sl.B ∧ (sl.allowS1 = 0 ∨ sl.s1gMax = gReqByB sl.B) := by
      rcases hgOk with h1 | h2
      · rw [he10] at h1; cases h1
      · exact h2
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0E)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0E)).2
    let hNoP3 := hNoP3M29 hm29
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    have hBr := a0_canon_fan_length_bridge_local D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0E
    have he1c : (materializeK4SliceCert env pi1 entries).e1 = 0 :=
      hwfF.2.2.2.2.2.2.2.2.2.1.trans he10
    have he2c : (materializeK4SliceCert env pi1 entries).e2 = 0 :=
      hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he20
    have hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax := fun j => by
      obtain ⟨idx, hV, hNotTip, hEq⟩ := hBr.2.1 j
      have hf := a0_e0_fanBnds_len_eq_fanDegree D hT hConn ec.E hCoreE hWF ha0E he1c he2c idx
      dsimp only at hf; rw [hV] at hf
      have hle : fanDegree D (CD.core j) ≤ maxFanDegree D := Finset.le_sup (f := fanDegree D) (Finset.mem_sdiff.mp hNotTip).1
      rw [hEq, hf, congrArg (·.gMax) hpEq]; change fanDegree D (CD.core j) ≤ sl.gMax
      rw [hgOk0.1, ← hB_eq]; exact hle.trans hgAll
    have hTipG : ∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True := fun j => by
      have hst := hBr.2.2 j
      cases hs : CD.step j with
      | directSSO _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      | singlePocket tip tipSig _ _ _ _ _ _ =>
        have hs' : CD.step j = _ := hs; rw [hs'] at hst
        obtain ⟨idx, hV, hSng, hEq⟩ := hst
        have hf := a0_e0_fanBnds_len_eq_fanDegree D hT hConn ec.E hCoreE hWF ha0E he1c he2c idx
        dsimp only at hf; rw [hV] at hf
        have hSh : tip ∈ ShellSites D := (Finset.mem_filter.mp (Finset.mem_filter.mp hSng).1).1
        have hle : fanDegree D tip ≤ maxFanDegree D := Finset.le_sup (f := fanDegree D) hSh
        rcases hgOk0.2 with hal0 | hs1eq
        · exfalso
          have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
            ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0E))
          have hCntEq := survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
          have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
          have hc10 : singlePocketCount D = 0 := by
            have h1 : box.c1.hi = 0 := hAllowS1Zero hal0
            have hm1 := hBoxM.2.2.2.2.2.2.2.1
            unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hm1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1
            change box.c1.lo ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ box.c1.hi at hm1
            omega
          have hlen0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket).length = 0 := by
            rw [CD.singlePocket_count_eq, hCDcnt.1, hCntEq.2.2.1, hc10]
          have hmem : j ∈ (List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket :=
            List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hs, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isSinglePocket]⟩
          have := List.length_pos_iff_exists_mem.mpr ⟨j, hmem⟩; omega
        · dsimp only
          rw [hEq, hf, congrArg (·.gMax) hpEq, congrArg (·.s1gMax) hpEq]
          change fanDegree D tip ≤ min sl.gMax sl.s1gMax
          rw [hgOk0.1, hs1eq, min_self, ← hB_eq]; exact hle.trans hgAll
    have hregEq : env.p.reg = sl.reg := by rw [hpEq]; rfl
    have hfcEq : env.p.factoredC6 = sl.factoredC6 := by rw [hpEq]; rfl
    have hminEq : env.p.degDMin = sl.degDMin := by rw [hpEq]; rfl
    have hmaxEq : env.p.degDMax = sl.degDMax := by rw [hpEq]; rfl
    have hcapEq : env.p.degCap = sl.degCap := by rw [hpEq]; rfl
    have haEq : env.p.a = sl.a := by rw [hpEq]; rfl
    have he1Eq : env.p.e1 = sl.e1 := by rw [hpEq]; rfl
    have he2Eq : env.p.e2 = sl.e2 := by rw [hpEq]; rfl
    have hdEq : env.p.d = sl.d := by rw [hpEq]; rfl
    have hRegFalse : env.p.reg = 0 →
        (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
        (∀ j : Fin CD.R, match CD.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
          | _ => True) := fun hr => by rw [hregEq] at hr; omega
    have hMc2False : (materializeK4SliceCert env pi1 entries).maxC2 = true →
        ∀ j : Fin CD.R, match CD.step j with
          | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
              gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ (0 < env.p.maxMp → gT + gM ≤ env.p.maxMp)
          | _ => True := fun hmc => by rw [hMaxC2F] at hmc; cases hmc
    have hFc6False : env.p.factoredC6 = 1 → (materializeK4SliceCert env pi1 entries).maxC2 = true →
        ∀ j : Fin CD.R, match CD.step j with
          | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
              let s1 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j)
              let s2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
              let ck := fanB.map fun i => DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.blockCutKind (ec.E.blocks i)
              let pL := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cutPairAt ec.E (CD.stepStartPos j)
              let pR := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cutPairAt ec.E (CD.coreStartPos (finRotate CD.R j))
              let cb := fanB.map fun i => decide (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.blockCutKind (ec.E.blocks i) ≠ .ord)
              ∃ (idx : Nat) (hidx : idx < entries.length),
                let ent := entries[idx]'hidx
                ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
                ent.pLi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL) ∧
                ent.pRi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pR) ∧
                (∀ t < gT + gM,
                  let bp := if t == 0 then (if pL.1 then 1 else 0)
                            else (if cb.getD (t - 1) false then 1 else 0)
                  let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                            else (if pR.2 then 1 else 0)
                  ((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                      (((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
          | _ => True := fun hfc _ => by rw [hfcEq] at hfc; omega
    refine ⟨?_, hCoreG, hTipG, hRegFalse, hMc2False,
      fun h4 => ?_,
      fun hpos hlt => ?_,
      fun hd1 _ v hv => ?_,
      hFc6False,
      fun hIc => (by rw [hUseIcF] at hIc; cases hIc),
      fun hIc => (by rw [hUseIcF] at hIc; cases hIc)⟩
    · exact Or.inr (by rw [hpEq]; exact DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams.tauIntCovers_of_loc hbi hdB hB hsi)
    · rcases hdOk with ⟨hd1, _, _⟩ | ⟨_, hmin4, _⟩
      · intro v hv; rw [hminEq]; exact (hD1Exact hd1 v hv).symm.le
      · rw [hminEq] at h4; omega
    · rcases hdOk with ⟨hd1, _, _⟩ | ⟨_, _, hdM⟩
      · rw [hmaxEq, hcapEq] at hlt
        intro v hv
        have hres := a0_d1_exact_bounds_of_match hcache hbi hdB hB hsi hinit hSlOk ha0E
          (hwfF.2.2.2.2.2.2.2.2.1.trans hd1) D (fun w hw => (hD1Exact hd1 w hw).trans hminEq.symm)
        have hhi := hres.2.1 v hv
        rw [ite_eq_left hpos] at hhi; exact (min_le_left _ _).trans hhi
      · rw [hmaxEq] at hpos hlt; rw [hcapEq] at hlt
        rcases hdM with h0 | heq <;> omega
    · have hd1Sl : sl.d = 1 := hwfF.2.2.2.2.2.2.2.2.1.symm.trans hd1
      have hres := a0_d1_exact_bounds_of_match hcache hbi hdB hB hsi hinit hSlOk ha0E hd1 D
        (fun w hw => (hD1Exact hd1Sl w hw).trans hminEq.symm)
      exact hres.2.1 v hv

private theorem k4A0BundleOk_guarded_core
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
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
    (hBoxExtra : checkA0BoxExtraGuardNoExcl (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hD1Exact : (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = (bun.slices.getD si default).degDMin)
    (hNotExclAt : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
      (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
      (_hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
      (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
      (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
      (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
      (hConn : DeepGraphConnected D)
      (ha0E : (materializeK4SliceCert env pi1 entries).a = 0)
      (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
        D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
      (hm30 : D.m = 30),
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0E)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
        (K4LeafExcisionStable.of_a0 D ec.E ha0E)).2
      let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
      let _CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
      (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
        (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) :
    @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
      (bun.slices.getD si default) (pots.getD si default) := by
  let _ := hBox; let _ := hC2Box; let _ := hpi; let _ := hdP; let _ := hP
  set sl := bun.slices.getD si default
  have hEx : checkA0BoxExtraGuardNoExcl sl box = true := hBoxExtra
  unfold checkA0BoxExtraGuardNoExcl at hEx
  simp only [ha0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hEx
  rcases hEx with ⟨⟨⟨⟨⟨hgCoreOk, hgTipOk⟩, hallowS1Ok⟩, hgMax2Ok⟩, hreg0Ok⟩, hicC2Ok⟩
  have hBoxM := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
  have hAllowS1Zero : sl.allowS1 = 0 → box.c1.hi = 0 := fun h0 => by
    rcases hallowS1Ok with hne | hc1
    · exact (hne h0).elim
    · exact hc1
  intro env pi1 entries hwf hinit hSlOk hcache hEntSpec hchk hMatch hGuards hConn ha0E hNo00Case hNoP3M29
  rcases hT.2.2.1 with hm29 | hm30
  · exact k4A0BundleOk_guarded_m29 D hT hm29 hbi hdB hB hsi ha0 box hMem hAllowS1Zero hD1Exact
      hwf hinit hSlOk hcache hEntSpec hchk hMatch hGuards hConn ha0E hNo00Case hNoP3M29
  · -- Branch A: `D.m = 30` (construct `K4A0ParamsAt` directly, matching `FlowDuality.ZeroEarParams`)
    have hwfF := initSliceEnv_wf hcache hinit
    have hpEq := hwfF.2.2.2.2.1
    have hGuard := a0SliceParamGuard_of_loc hbi hdB hB hsi
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks.checkA0SliceParamGuard at hGuard
    have hGuard' : (if (sl.a != 0) = true then true else
        DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.checkRawSliceFanSpanGuard bun sl &&
        decide (4 ≤ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams bun sl).degCap) &&
        (!decide (2 ≤ sl.d) || decide ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams bun sl).degDMin ≤
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams bun sl).degCap)) &&
        (!sl.d == 1 || sl.useIc == 0)) = true := hGuard
    simp only [ha0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hGuard'
    have hCapGe4 : 4 ≤ env.p.degCap := by
      have := hGuard'.1.1.2; have hEq := congrArg (·.degCap) hpEq
      simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams, hEq] using this
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0E)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0E)).2
    let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
        (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
      hT.2.2.1.elim (fun h29 => by omega) (fun hm30' => noP3_survivingPureShell_of_m30 D hT hm30' ec.E)
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
      ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0E))
    have hCntEq := survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
    have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
    have hGuardsAt : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count :=
      (hGuards.toAt hMatch ha0E).castCounts (hCDcnt.1.trans hCntEq.2.2.1) (hCDcnt.2.trans hCntEq.2.2.2)
    have hMaxFanB := (unconditional_maxFanDegree_le_gReqByB D hT hm30)
    -- Tighten `box` by `gReqByB D.B` on `gCore` and `gTip` (still contains `extractDomainPoint D`!).
    let box' : DomainBox :=
      { box with
        gCore := ⟨box.gCore.lo, min box.gCore.hi (gReqByB D.B : Int)⟩
        gTip := ⟨box.gTip.lo, min box.gTip.hi (gReqByB D.B : Int)⟩ }
    have hMem' : extractDomainPoint D ∈ box' := by
      refine (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box' (extractDomainPoint D)).mpr
        ⟨hBoxM.1, hBoxM.2.1, hBoxM.2.2.1, hBoxM.2.2.2.1, hBoxM.2.2.2.2.1,
        hBoxM.2.2.2.2.2.1, hBoxM.2.2.2.2.2.2.1, hBoxM.2.2.2.2.2.2.2.1,
        hBoxM.2.2.2.2.2.2.2.2.1, ?_, ?_, hBoxM.2.2.2.2.2.2.2.2.2.2.2.1, hBoxM.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · have h := hBoxM.2.2.2.2.2.2.2.2.2.1
        unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨h.1, le_min h.2 (Int.ofNat_le.mpr hMaxFanB.2.1)⟩
      · have h := hBoxM.2.2.2.2.2.2.2.2.2.2.1
        unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨h.1, le_min h.2 (Int.ofNat_le.mpr hMaxFanB.2.2)⟩
    have hNC_of_not103 := fun (h103 : bun.kind ≠ 103) =>
      kind_ne_v4fCm4_of_ne_103 hcache (pi1 := pi1) (entries := entries) hinit h103
    have hB_eq_sl : bun.kind ≠ 103 → D.B = sl.B := fun h103 => by
      have hm := hMatch.B_eq; simp only [hNC_of_not103 h103, ↓reduceIte] at hm
      exact hm.symm.trans hwfF.2.2.2.2.2.2.1
    have hBoxGTip : (∃ j : Fin CD.R, (CD.step j).isSinglePocket = true) →
        box'.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int) := by
      rintro ⟨j, hj⟩
      have hpos_s1 : 0 < singlePocketCount D := by
        have hm : j ∈ (List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket :=
          List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
        have hl := List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩
        rw [CD.singlePocket_count_eq, hCDcnt.1, hCntEq.2.2.1] at hl; exact hl
      have hc1_ne0 : box.c1.hi ≠ 0 := fun h0 => by
        have hm1 := hBoxM.2.2.2.2.2.2.2.1
        unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hm1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1
        change box.c1.lo ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ box.c1.hi at hm1
        omega
      have hgM_eq : env.p.gMax = sl.gMax := congrArg (·.gMax) hpEq
      have hs1_eq : env.p.s1gMax = sl.s1gMax := congrArg (·.s1gMax) hpEq
      rw [hgM_eq, hs1_eq]
      rcases hgTipOk with (h0 | hle) | hble
      · exact (hc1_ne0 h0).elim
      · have hNC : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 :=
          kind_ne_v4fCm4_of_a0_chk hchk ha0E
        have hB_eq : D.B = sl.B := by
          have hm := hMatch.B_eq; simp only [hNC, ↓reduceIte] at hm
          exact hm.symm.trans hwfF.2.2.2.2.2.2.1
        dsimp only [box']
        exact (min_le_right _ _).trans (by
          rw [hB_eq]
          exact le_min (Int.ofNat_le.mpr (hle.trans (Nat.min_le_left _ _)))
                       (Int.ofNat_le.mpr (hle.trans (Nat.min_le_right _ _))))
      · dsimp only [box']
        exact (min_le_left _ _).trans hble
    have hregEqA : env.p.reg = sl.reg := by rw [hpEq]; rfl
    have hmpEqA : env.p.maxMp = sl.maxMp := by rw [hpEq]; rfl
    have hminEqA : env.p.degDMin = sl.degDMin := by rw [hpEq]; rfl
    have hBhOnlyOfReg0 : env.p.reg = 0 → box'.regime = RegimeSet.bhOnly := fun hr => by
      have hrSl : sl.reg = 0 := hregEqA.symm.trans hr
      rcases hreg0Ok with hne | hbh
      · exact (hne hrSl).elim
      · exact hbh
    have hMp5 : (materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 →
        ∀ j : Fin CD.R, match CD.step j with
          | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5 | _ => True := by
      intro _ hmp5
      have hmp5Sl : sl.maxMp = 5 := hmpEqA.symm.trans hmp5
      have hPr := List.all_eq_true.mp all_20_a0_maxMp5_profile_ok pi (List.mem_finRange pi)
      have hBi := (allIdx_iff _ _).mp hPr bi hbi
      simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
      have hSl := (allIdx_iff _ _).mp hBi si hsi
      change (if sl.a == 0 && sl.maxMp == 5 then _ else true) = true at hSl
      simp only [ha0, hmp5Sl, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hSl
      rcases hSl with ⟨hk101, _, hd1Sl, he20, he1le2, hB171819⟩
      change (sl.B = 17 ∨ sl.B = 18) ∨ sl.B = 19 at hB171819
      have hB_eq : D.B = sl.B := hB_eq_sl (by omega)
      have hBD : D.B = 17 ∨ D.B = 18 ∨ D.B = 19 := by
        rw [hB_eq]
        rcases hB171819 with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rcases hBD with h17 | h18 | h19
      · intro j
        by_cases hc20 : doublePocketCount D = 0
        · have hlen0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 := by
            rw [CD.doublePocket_count_eq, hCDcnt.2, hCntEq.2.2.2, hc20]
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            have hm : j ∈ (List.finRange CD.R).filter (fun j' => (CD.step j').isDoublePocket) :=
              List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket]⟩
            have := List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩; omega
        · have hc21 : doublePocketCount D = 1 := by
            have := doublePocketCount_le_one_of_m30 D hT hm30; omega
          have hd1D : deepCount D = 1 := hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd1Sl)
          have ha0D : attachedLeafCount D = 0 := hMatch.a_eq.trans ha0E
          have he2D : quadCapCount D = 0 := hMatch.e2_eq.trans (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he20)
          have he1D : singleEarCount D ≤ 2 := by
            have hm := hMatch.e1_eq
            simp only [hNC_of_not103 (by omega)] at hm
            exact hm.le.trans (le_of_eq_of_le hwfF.2.2.2.2.2.2.2.2.2.1 he1le2)
          have hres := d1_maxMp5_gT_add_gM_le_five D hT hm30 (Or.inl h17) hd1D ha0D he2D he1D hc21
            hchk hMatch ec.E hGuards hConn hCoreE hWF hNo00Case ha0E (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he20) j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
            have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
              (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j = _ := hst
            rw [hst'] at hres; exact hres
      · intro j
        by_cases hc20 : doublePocketCount D = 0
        · have hlen0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 := by
            rw [CD.doublePocket_count_eq, hCDcnt.2, hCntEq.2.2.2, hc20]
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            have hm : j ∈ (List.finRange CD.R).filter (fun j' => (CD.step j').isDoublePocket) :=
              List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket]⟩
            have := List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩; omega
        · have hc21 : doublePocketCount D = 1 := by
            have := doublePocketCount_le_one_of_m30 D hT hm30; omega
          have hd1D : deepCount D = 1 := hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd1Sl)
          have ha0D : attachedLeafCount D = 0 := hMatch.a_eq.trans ha0E
          have he2D : quadCapCount D = 0 := hMatch.e2_eq.trans (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he20)
          have he1D : singleEarCount D ≤ 2 := by
            have hm := hMatch.e1_eq
            simp only [hNC_of_not103 (by omega)] at hm
            exact hm.le.trans (le_of_eq_of_le hwfF.2.2.2.2.2.2.2.2.2.1 he1le2)
          have hres := d1_maxMp5_gT_add_gM_le_five D hT hm30 (Or.inr h18) hd1D ha0D he2D he1D hc21
            hchk hMatch ec.E hGuards hConn hCoreE hWF hNo00Case ha0E (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans he20) j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
            have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
              (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j = _ := hst
            rw [hst'] at hres; exact hres
      · intro j
        have hres := hMp5_of_b19 D hT hm30 h19 CD (env := env) (hCDcnt.2.trans hCntEq.2.2.2) j
        cases hst : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          rw [hst] at hres; exact hres
    have hD1Ex : env.c.d = 1 → ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin := fun hd1 v hv => by
      rw [hminEqA]
      exact hD1Exact (hwfF.2.2.2.2.2.2.2.2.1.symm.trans hd1) v hv
    have hD1PruneTau : env.c.d = 1 → env.p.pruneD1 = true → ∀ v ∈ DeepSites D,
        onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := fun hd1 hp v hv =>
      (a0_d1_exact_bounds_of_match hcache hbi hdB hB hsi hinit hSlOk ha0E hd1 D (hD1Ex hd1)).2.2 hp v hv
    have hDegCapMax : (materializeK4SliceCert env pi1 entries).useIntCore = true →
        0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax →
        ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := fun hIc hpos hle =>
      a0_degCap_le_degDMax_full hcache hbi hdB hB hsi hinit D hT hm30 hMatch ha0E hIc hpos hle
    have hC2EqOne : (materializeK4SliceCert env pi1 entries).useIntCore = true →
        env.c.maxC2 = true → doublePocketCount D = 1 := fun hIc hmc => by
      have hIcSl : sl.useIc = 1 := by
        have h : env.c.useIc = (sl.useIc == 1) := initSliceEnv_useIc_eq hinit
        change env.c.useIc = true at hIc
        rw [hIc] at h; simpa using h.symm
      have hMcSl : sl.maxC2 = 1 := by
        have h : env.c.maxC2 = (sl.maxC2 == 1) := hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hmc] at h; simpa using h.symm
      have hlo1 : 1 ≤ box.c2.lo := by
        rcases hicC2Ok with hne | h1
        · simp [hIcSl, hMcSl] at hne
        · exact h1
      have hm2 := hBoxM.2.2.2.2.2.2.2.2.1
      unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hm2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
      change box.c2.lo ≤ (doublePocketCount D : Int) ∧ (doublePocketCount D : Int) ≤ box.c2.hi at hm2
      have hle1 := doublePocketCount_le_one_of_m30 D hT hm30
      omega
    have hNotExcl := hNotExclAt env pi1 entries hwf hinit hcache hchk hMatch hGuards hConn ha0E hNo00Case hm30
    -- Prove `hBC` splitting `he: 0 < env.c.e1 ∨ 0 < env.c.e2` so `hBoxGCore` is NEVER needed when `he` holds.
    have hGAll :
        (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
        (∀ j : Fin CD.R, match CD.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
          | _ => True) ∧
        (∀ j : Fin CD.R, match CD.step j with
          | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
          | _ => True) := by
      by_cases he : 0 < env.c.e1 ∨ 0 < env.c.e2
      · have heSl : sl.e1 > 0 ∨ sl.e2 > 0 := by
          rcases he with h1 | h2
          · exact Or.inl (hwfF.2.2.2.2.2.2.2.2.2.1 ▸ h1)
          · exact Or.inr (hwfF.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h2)
        have hGM2 : sl.gMax = 2 →
            box'.c2.lo = 1 ∧ box'.c2.hi = 1 ∧ (box'.c1.hi = 0 ∨ box'.gTip.hi ≤ 2) := fun h2 => by
          rcases hgMax2Ok with (hnoE | hne2) | ⟨⟨hlo, hhi⟩, hct⟩
          · rcases heSl with h1 | h2 <;> simp_all
          · exact (hne2 h2).elim
          · exact ⟨hlo, hhi, hct.elim Or.inl (fun hle => Or.inr ((min_le_left _ _).trans hle))⟩
        have h := a0_all_159_e1e2_hE1G_fully_closed hShardOnlineOk4 hcache hbi hdB hB hsi hinit hchk
          D hT hm30 ec.E hCoreE hWF hMatch hGuards hConn ha0E hNo00Case box' hMem' hBoxGTip
          hAllowS1Zero hGM2 he
        dsimp only at h
        exact ⟨h.1,
          fun j => by
            have hj := h.2.1 j
            cases hst : CD.step j with
            | directSSO _ => trivial
            | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
            | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hj; exact hj,
          fun j => by
            have hj := h.2.2 j
            cases hst : CD.step j with
            | directSSO _ => trivial
            | singlePocket _ _ _ _ _ _ _ _ => trivial
            | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at hj; exact hj⟩
      · have hnoE : ¬ (sl.e1 > 0 ∨ sl.e2 > 0) := by
          intro h; apply he; rcases h with h1 | h2
          · exact Or.inl (hwfF.2.2.2.2.2.2.2.2.2.1.symm ▸ h1)
          · exact Or.inr (hwfF.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ h2)
        have hBoxGCore : box'.gCore.hi ≤ (env.p.gMax : Int) := by
          rw [congrArg (·.gMax) hpEq]
          rcases hgCoreOk with (⟨heS, _⟩ | hle) | hble
          · exact (hnoE heS).elim
          · have hNC : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 :=
              kind_ne_v4fCm4_of_a0_chk hchk ha0E
            have hB_eq : D.B = sl.B := by
              have hm := hMatch.B_eq; simp only [hNC, ↓reduceIte] at hm
              exact hm.symm.trans hwfF.2.2.2.2.2.2.1
            dsimp only [box']
            exact (min_le_right _ _).trans (by rw [hB_eq]; exact Int.ofNat_le.mpr hle)
          · dsimp only [box']
            exact (min_le_left _ _).trans hble
        have hbc := DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed hcache hbi hdB hB hsi hinit hchk
          D hT hm30 ec.E hCoreE hWF hMatch hGuards hConn ha0E hNo00Case box' hMem' hBoxGCore hBoxGTip
          hBhOnlyOfReg0
          (fun hc hm j => by
            have h := hMp5 hc hm j
            cases hst : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
              (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j <;>
              (have hst' : CD.step j = _ := hst; rw [hst'] at h; exact h))
          (fun h => (he h).elim)
          hD1Ex hD1PruneTau hDegCapMax
        refine ⟨hbc.1,
          fun j => by
            have hj := hbc.2.1 j
            cases hst : CD.step j with
            | directSSO _ => trivial
            | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
            | singlePocket _ _ _ _ _ _ _ _ =>
              have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
                (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j = _ := hst
              rw [hst'] at hj; exact hj,
          fun j => ?_⟩
        cases hmc : (materializeK4SliceCert env pi1 entries).maxC2 with
        | true =>
          have hj := hbc.2.2.2.1 hmc j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
              (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j = _ := hst
            rw [hst'] at hj; exact hj
        | false =>
          have hlen0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 := by
            rw [CD.doublePocket_count_eq, hGuardsAt.c2_zero hmc]
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            have hm : j ∈ (List.finRange CD.R).filter (fun j' => (CD.step j').isDoublePocket) :=
              List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket]⟩
            have := List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩; omega
    -- Prove `hReg` & `hD1Max` cleanly
    have hBC_reg_d1 :
        (env.p.reg = 0 →
          (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
          (∀ j : Fin CD.R, match CD.step j with
            | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
            | _ => True)) ∧
        ((materializeK4SliceCert env pi1 entries).d = 1 → ∀ v ∈ DeepSites D,
          siteDegree D v ≤ if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap) := by
      refine ⟨fun hr0 => ?_, fun hd1 v hv => ?_⟩
      · have h1 := DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams.one_le_fanDegree_of_bhOnly_box D hMem' (hBhOnlyOfReg0 hr0)
        have hAllNL : ∀ b : Fin (materializeK4SliceCert env pi1 entries).B0, isLeafBlock (ec.E.blocks b) = false := fun b => by
          by_contra h
          have ht : isLeafBlock (ec.E.blocks b) = true := by cases hx : isLeafBlock (ec.E.blocks b) <;> simp_all
          have hpos : 0 < (Finset.univ.filter fun i => isLeafBlock (ec.E.blocks i) = true).card :=
            Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
          rw [hWF.leaf_count, ha0E] at hpos; omega
        have hBr := a0_canon_fan_length_bridge_local D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0E
        have hge_fan (idx : Fin (extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE).size) :
            fanDegree D ((extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE).vertex idx) ≤
              (excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
                (extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE) idx).fanBnds.length := by
          let P := extractExcisedPatchData D hT hConn ec.E hWF.leaf4Cm4_wf hCoreE
          let fan := excised_outer_fan_structure D hT hConn ec.E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
          have hPadsNil : fan.fanPads = [] := by
            cases hp : fan.fanPads with
            | nil => rfl
            | cons b _ =>
              have hpar := (fan.mem_pads_iff b).mp (hp ▸ List.mem_cons_self)
              have hNL := hAllNL b
              cases hblk : ec.E.blocks b <;>
                simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockLeafParent, isLeafBlock, hblk] at hpar hNL
          have hlen := fan.bnds_len_eq; rw [hPadsNil, List.length_nil] at hlen
          exact fan.fanDegree_le_faces.trans (by rw [hlen, Nat.add_zero])
        refine ⟨fun j => ?_, fun j => ?_⟩
        · obtain ⟨idx, hV, hNotTip, hEq⟩ := hBr.2.1 j
          rw [hEq]; exact (h1 _ (by rw [hV]; exact (Finset.mem_sdiff.mp hNotTip).1)).trans (hge_fan idx)
        · have hst := hBr.2.2 j
          cases hs : CD.step j with
          | directSSO _ => trivial
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
          | singlePocket tip tipSig _ _ _ _ _ _ =>
            have hs' : CD.step j = _ := hs; rw [hs'] at hst
            obtain ⟨idx, hV, hSng, hEq⟩ := hst
            dsimp only; rw [hEq]
            exact (h1 _ (by rw [hV]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hSng).1).1)).trans (hge_fan idx)
      · have hres := a0_d1_exact_bounds_of_match hcache hbi hdB hB hsi hinit hSlOk ha0E hd1 D (hD1Ex hd1)
        exact hres.2.1 v hv
    have hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v := fun v hv => by
      by_cases h4 : 4 < env.p.degDMin
      · by_cases hd1 : env.c.d = 1
        · exact (hD1Ex hd1 v hv).symm.le
        · exact hDegMin_dge2_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch
            (by
              have hdEqS : env.c.d = (bun.slices.getD si default).d := hwfF.2.2.2.2.2.2.2.2.1
              have hmd : deepCount D = env.c.d := hMatch.d_eq
              have hcard : (DeepSites D).card = deepCount D := DeepSites_card D
              have hposD : 0 < (DeepSites D).card := Finset.card_pos.mpr ⟨v, hv⟩
              rw [← hdEqS]; omega) h4 v hv
      · have h4d : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv); omega
    have hDegMaxLt : 0 < env.p.degDMax → env.p.degDMax < env.p.degCap →
        ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := fun hpos hlt v hv => by
      have hmin := hDegMax_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch hpos hlt v hv
      have hBi := (allIdx_iff _ _).mp (DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.all_20_degMax_profile_ok pi) bi hbi
      have hg? : (k4BunPayloads pi)[bi]? = some (k4BunPayloads pi)[bi] := Array.getElem?_eq_getElem hbi
      rw [hg?] at hBi; dsimp only at hBi
      rw [hdB] at hBi; dsimp only at hBi
      rw [hB] at hBi; dsimp only at hBi
      have hPr := (allIdx_iff _ _).mp hBi si hsi
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.checkDegMaxSliceProfile at hPr
      have h1 : env.p.degDMax = sl.degDMax := congrArg (·.degDMax) hpEq
      have h2 : env.p.degCap = sl.degCap := congrArg (·.degCap) hpEq
      have hcond : (!(decide (0 < sl.degDMax) && decide (sl.degDMax < sl.degCap))) = false := by
        rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      change (if (!(decide (0 < sl.degDMax) && decide (sl.degDMax < sl.degCap))) = true then true else _) = true at hPr
      rw [hcond] at hPr
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hPr
      have h7 := hPr.2.2.2.1; have h8 := hPr.2.2.2.2.1; omega
    have hDegMaxIc : (materializeK4SliceCert env pi1 entries).useIntCore = true →
        0 < env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := fun hIc hpos v hv => by
      by_cases hlt : env.p.degDMax < env.p.degCap
      · exact hDegMaxLt hpos hlt v hv
      · exact hDegCapMax hIc hpos (by omega) v hv
    have hDpG : ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
            gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧
            gT + gM ≤ (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax)
        | _ => True := fun j => by
      cases hmc : (materializeK4SliceCert env pi1 entries).maxC2 with
      | false =>
        have h := doublePocket_g_le_of_maxC2_false CD (env := env) hGuardsAt.c2_zero hmc j
        cases hst : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          rw [hst] at h; exact ⟨h.1, h.2.1, by split_ifs with hp; exact h.2.2 hp; omega⟩
      | true =>
        by_cases hmp0 : env.p.maxMp = 0
        · have h := doublePocket_g_le_of_maxMp_zero CD hmp0 (fun j' => by
            have hj := hGAll.2.2 j'
            cases hst' : CD.step j' with
            | directSSO _ => trivial
            | singlePocket _ _ _ _ _ _ _ _ => trivial
            | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst'] at hj; exact hj) j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
            rw [hst] at h; simp [hmp0] at h ⊢; exact ⟨h.1, h.2, by omega⟩
        · have hMpPr := DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.maxMp_profile_of_loc hbi hdB hB hsi
          unfold DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.checkMaxMpProfile at hMpPr
          have h1 : env.p.maxMp = sl.maxMp := congrArg (·.maxMp) hpEq
          have hne : (sl.maxMp == 0) = false := beq_false_of_ne (by omega)
          change (if (sl.maxMp == 0) = true then true else _) = true at hMpPr
          rw [hne] at hMpPr
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_assoc] at hMpPr
          have hmp5 : env.p.maxMp = 5 := h1.trans hMpPr.2.2.2.2.2.2.2.2.2.1
          have h := hGAll.2.2 j
          have h5 := hMp5 hmc hmp5 j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
            rw [hst] at h h5; simp only [hmp5, gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte]
            exact ⟨h.1, h.2, h5⟩
    have hBr := a0_canon_fan_length_bridge_local D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0E
    have hDom := ear2DomainItems_mem_of_a0 hcache hbi hdB hB hsi hinit CD hMatch ha0E
      hGuardsAt.c2_zero hGAll.1 hBr.1 (fun j' => by
        have hj := hDpG j'
        cases hst' : CD.step j' with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst'] at hj; exact hj)
    have hFc6 : env.p.factoredC6 = 1 → (materializeK4SliceCert env pi1 entries).maxC2 = true →
        ∀ j : Fin CD.R, match CD.step j with
          | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
              let s1 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j)
              let s2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
              let ck := fanB.map fun i => DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.blockCutKind (ec.E.blocks i)
              let pL := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cutPairAt ec.E (CD.stepStartPos j)
              let pR := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cutPairAt ec.E (CD.coreStartPos (finRotate CD.R j))
              let cb := fanB.map fun i => decide (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.blockCutKind (ec.E.blocks i) ≠ .ord)
              ∃ (idx : Nat) (hidx : idx < entries.length),
                let ent := entries[idx]'hidx
                ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
                ent.pLi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL) ∧
                ent.pRi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pR) ∧
                (∀ t < gT + gM,
                  let bp := if t == 0 then (if pL.1 then 1 else 0)
                            else (if cb.getD (t - 1) false then 1 else 0)
                  let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                            else (if pR.2 then 1 else 0)
                  ((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                      (((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
          | _ => True := fun hfc hmc j => by
      have h := fc6_weights_ok_of_check_and_build hcache hinit
        (fc6SliceOpt_of_loc hbi hdB hB hsi) (hEntSpec hmc hfc) ec.E CD
        (fun j' => by have hd := hDom j'; cases hs' : CD.step j' <;> simp only [hs'] at hd ⊢; exact hd)
        hfc j
      cases hs : CD.step j <;> simp only [hs] at h ⊢; exact h
    have hIcBoth :
        ((materializeK4SliceCert env pi1 entries).useIntCore = true →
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
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
                (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
                ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true)) ∧
        ((materializeK4SliceCert env pi1 entries).useIntCore = true →
          ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
      by_cases hIc : (materializeK4SliceCert env pi1 entries).useIntCore = true
      · have hdGe2 : 2 ≤ deepCount D := by
          have hd2 : 2 ≤ env.c.d := hdr_d_ge_two_of_useIc hwfF.1.hdr_ok hIc
          have hdM : deepCount D = env.c.d := hMatch.d_eq
          omega
        have hBr1D5 : ∀ v ∈ DeepSites D, 1 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D v := fun v hv =>
          one_le_deepDegree_of_connected D hv hdGe2 hConn
        have hCE := k4A0BundleOk_hCoreExtras_closed hcache hbi hdB hB hsi hinit hSlOk hchk
          D hT hm30 ec.E hCoreE hWF hMatch hGuards hConn ha0E hNo00Case hC2EqOne
          hGAll.1
          (fun j => by
            have h := hDpG j
            cases hst : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
              (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j <;>
              (have hst' : CD.step j = _ := hst; rw [hst'] at h; exact h))
          hDegMin (hDegMaxIc hIc) hBr1D5
          (fun v _ => deepDddCount_le_dddFaces_card D v)
          (fun v hv => deepDddCount_le_deepDegree D hv) hNotExcl
        have hPermAll := intCore_perm_and_dddOpt_of_shard_and_cover hcache hbi hdB hB hsi hinit hSlOk
          D hT hm30 ec.E CD hMatch hGuardsAt
          hCE.2.2.2.2.2.2.1.1 hCE.2.2.2.2.2.2.1.2 hDegMin (hDegMaxIc hIc)
          (fun hIc' _ hmc => hCE.1 hIc' hmc) hCE.2.1
          (fun hIc' _ hB16 hE10 _ => b16_zero_ear_maxD4_le_one D hT hm30 hB16 hE10
            (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).1 (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).2)
          hCE.2.2.2.1 hCE.2.2.1
        refine ⟨fun _ => ?_, fun _ => hPermAll.2 hIc⟩
        by_cases hf2 : 2 ≤ env.c.fHi
        · exact hCE.2.2.2.2.2.1 hIc hf2
        · obtain ⟨r, e, hmem, hfv, hne, hv, hddd, hmt⟩ :=
            (intCore_domain_eq_of_f_le_one hcache hbi hdB hB hsi hinit hSlOk (by omega)
              D hT hm30 ec.E CD hMatch hGuardsAt
              hCE.2.2.2.2.2.2.1.1 hCE.2.2.2.2.2.2.1.2 hDegMin (hDegMaxIc hIc)
              (fun hIc' _ hmc => hCE.1 hIc' hmc) hCE.2.1
              (fun hIc' _ hB16 hE10 _ => b16_zero_ear_maxD4_le_one D hT hm30 hB16 hE10
                (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).1 (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).2)
              hCE.2.2.2.1 hCE.2.2.1).1 hIc
          exact ⟨r, e, hmem, hfv, hne, hv, List.Perm.of_eq hddd, hmt⟩
      · exact ⟨fun h => (hIc h).elim, fun h => (hIc h).elim⟩
    have hDddOpt : (materializeK4SliceCert env pi1 entries).useIntCore = true →
        ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val) := hIcBoth.2
    have hBr0Tau : ∀ v ∈ DeepSites D, 2 ≤ env.c.d → deepBranchCount D v = 0 →
        onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
        (env.tauAllIdx.getOpt (onlineDeepVKeyOf D env.p env.c.d v)).isSome := fun v hv hd2 hb0 =>
      deep_tau_mem_and_isSome_of_a0 hcache hbi hdB hB hsi hinit D hMatch
        (fun w hw => one_le_deepDegree_of_connected D hw (by rw [hMatch.d_eq]; exact hd2) hConn)
        (fun w _ => deepDddCount_le_dddFaces_card D w)
        (fun w hw => deepDddCount_le_deepDegree D hw) v hv hd2 hb0
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hDddOpt⟩
    · exact hGAll.1
    · intro hr
      refine ⟨(hBC_reg_d1.1 hr).1, fun j => ?_⟩
      have h := (hBC_reg_d1.1 hr).2 j
      cases hst : CD.step j with
      | directSSO _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    · intro j
      have h := hGAll.2.1 j
      cases hst : CD.step j with
      | directSSO _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    · intro j
      have h := hDpG j
      cases hst : CD.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => trivial
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    · exact fun v hv => ⟨hDegMin v hv,
        fun hd2 => by
          rcases hGuard'.1.2 with hnd2 | hle
          · exfalso; have hdEq : env.c.d = sl.d := hwfF.2.2.2.2.2.2.2.2.1
            change 2 ≤ env.c.d at hd2; exact (of_decide_eq_false hnd2) (by omega)
          · have h1 := congrArg (·.degDMin) hpEq; have h2 := congrArg (·.degCap) hpEq
            simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams, h1, h2] using hle,
        hCapGe4,
        fun hpos => by
          by_cases hlt : env.p.degDMax < env.p.degCap
          · exact (Nat.min_le_left _ _).trans (hDegMaxLt hpos hlt v hv)
          · exact (Nat.min_le_right _ _).trans (by omega),
        fun hd1 => hBC_reg_d1.2 hd1 v hv,
        fun hd1 hp => hD1PruneTau hd1 hp v hv,
        fun hd2 hb0 => hBr0Tau v hv hd2 hb0⟩
    · intro hfc j
      cases hmc : (materializeK4SliceCert env pi1 entries).maxC2 with
      | true =>
        have h := hFc6 hfc hmc j
        cases hst : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
      | false =>
        have hlen0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 := by
          rw [CD.doublePocket_count_eq, hGuardsAt.c2_zero hmc]
        cases hst : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          have hm : j ∈ (List.finRange CD.R).filter (fun j' => (CD.step j').isDoublePocket) :=
            List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket]⟩
          have := List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩; omega
    · exact hIcBoth.1

/-- **Guarded `a = 0` Bundle Closure (without `exclOk`)**: closes `@K4A0ParamsAt` across
BOTH `D.m = 29` and `D.m = 30` and ALL `a = 0` `K4` slices (including `gMax = 2`, the `8`
uncovered `B = 18, e1 ∈ {2, 3}` deep-star degree-cap slices, and all `15` `d = 1, maxMp = 5`
slices), given `hD1Exact` for `sl.d = 1` and `hNotExcl` for `sl.useIc = 1`. -/
theorem k4A0BundleOk_guarded_noExcl
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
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
    (hBoxExtra : checkA0BoxExtraGuardNoExcl (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hD1Exact : (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = (bun.slices.getD si default).degDMin)
    (hNotExcl : (bun.slices.getD si default).useIc = 1 →
      ∀ (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
        (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleOfEuler D hd hEuler ∉
          decodeExclCoreTuples (bun.slices.getD si default).d (bun.slices.getD si default).exclCore) :
    @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
      (bun.slices.getD si default) (pots.getD si default) :=
  k4A0BundleOk_guarded_core hShardOnlineOk4 D hT hbi hpi hdB hdP hB hP hsi box hBox hC2Box
    hBoxExtra hMem ha0 hD1Exact
    (fun env pi1 entries _ hinit hcache _ _ _ _ _ _ _ hIc hd hEuler => by
      have hwfF := initSliceEnv_wf hcache hinit
      have hIcSl : (bun.slices.getD si default).useIc = 1 := by
        have h := initSliceEnv_useIc_eq hinit
        have hE : env.c.useIc = true := hIc
        rw [hE] at h; simpa using h.symm
      have hEq : (materializeK4SliceCert env pi1 entries).exclCoreTuples =
          decodeExclCoreTuples (bun.slices.getD si default).d (bun.slices.getD si default).exclCore := by
        change decodeExclCoreTuples env.c.d env.sl.exclCore = _
        rw [hwfF.2.2.2.2.2.2.2.2.1, hwfF.2.2.1]
      rw [hEq]
      exact hNotExcl hIcSl hd hEuler)

/-- **Fully Guarded `a = 0` Bundle Closure**: identical to `k4A0BundleOk_guarded_noExcl`,
deriving `hNotExcl` directly from `checkA0BoxExtraGuard`'s sound `exclOk` clause. -/
theorem k4A0BundleOk_guarded
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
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
    (hBoxExtra : checkA0BoxExtraGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hD1Exact : (bun.slices.getD si default).d = 1 →
      ∀ v ∈ DeepSites D, siteDegree D v = (bun.slices.getD si default).degDMin) :
    @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
      (bun.slices.getD si default) (pots.getD si default) := by
  have hNoExclBox : checkA0BoxExtraGuardNoExcl (bun.slices.getD si default) box = true := by
    unfold checkA0BoxExtraGuard at hBoxExtra
    exact (Bool.and_eq_true _ _ |>.mp hBoxExtra).1
  have hExclOk : (!((bun.slices.getD si default).useIc == 1 && !(bun.slices.getD si default).exclCore.isEmpty) ||
      (bun.slices.getD si default).exclCore.all fun t =>
        decide (((bun.slices.getD si default).K : Int) - box.c1.lo - 2 * box.c2.lo <
          Int.ofNat ((t.extract 1 t.size).foldl (fun x y => x + y) 0))) = true := by
    unfold checkA0BoxExtraGuard at hBoxExtra
    have h2 := (Bool.and_eq_true _ _ |>.mp hBoxExtra).2
    rw [ite_eq_right (by rw [ha0]; decide)] at h2
    exact h2
  exact k4A0BundleOk_guarded_core hShardOnlineOk4 D hT hbi hpi hdB hdP hB hP hsi box hBox hC2Box
    hNoExclBox hMem ha0 hD1Exact
    (fun env pi1 entries hwf hinit hcache hchk hMatch hGuards hConn ha0E hNo00Case hm30 => by
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0E)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
        (K4LeafExcisionStable.of_a0 D ec.E ha0E)).2
      let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
      have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
        ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0E))
      have hCntEq := survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
      have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
      exact a0_notExcl_of_exclOk hcache hinit D hMatch ec.E hWF CD ha0E
        ⟨hCDcnt.1.trans hCntEq.2.2.1, hCDcnt.2.trans hCntEq.2.2.2⟩ hMem hExclOk)

end DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion
