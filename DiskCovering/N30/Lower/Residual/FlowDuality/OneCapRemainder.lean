module

public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
meta import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting

@[expose] public section

/-!
Closes residual `a = 1` obligations isolated by `FlowDuality.OneCapExcision`


1. **Section 1 — Unconditional `OB3` closures (`hB17D4Tip4`, `hB18D3Tip4`, `EmbeddedLeaf` `K ≥ 10`)**:
   - `outerCoreApex_ne_attachedLeaf` & `attachedLeaf_mem_pureShell`.
   - `a1_shellCount_eq_nine_singlePocket_le_one`: `OB3` + `J.card ≤ |pureShell| - 1`
     forces `(pureShellSites D).card ≤ 1` and `singlePocketCount D ≤ 1` when `K = 9, a = 1`.
   - `hB17D4Tip4_closed` & `hB18D3Tip4_closed`: close both gaps from `FlowDuality.OneCapExcision`
     verbatim (`0` extra hypotheses — doesn't even need `e1 ≤ 2`, `e2 = 0`, or `gTip = 4`!).
   - `b151719A1Res_of_k4A1_closed` & `b18A1Res_of_k4A1_closed`: gap-free routing wrappers.
   - `embeddedLeaf_shellCount_ge_ten`: eliminates `10/25` entries (`K ≤ 9`) of
     `embeddedLeafTargetTable` for `EmbeddedLeafInDoublePocketCase D`.

2. **Section 2 — Complete `sMin = 1, c1 = 1` closure for `fd[214..220]`**:
   - `sMinOneA1Pairs_full_verified_ok` (`native_decide`): verifies all `7` pairs
     `(214,44), (215,64), (216,102), (220,74), (217,45), (218,65), (219,103)` and the
     strict reroute box (`sMin = 0, useIc = 0, lamEar = 0, gThr = 0, gMax = 4, s1gMax = 3`).
   - `a1_sMin1_reroute_or_ge_two`: for ANY cover matching ANY box of `fd[214..220]`,
     either `2 ≤ singlePocketCount D` (`K4A1ResidualSliceCutoffs.sMin_one_ok` holds!), or
     `singlePocketCount D = 1 ∧ maxTipFanDegree D ≤ 3` and `D` lands directly in the paired
     `sMin = 0` slice `fdLo ∈ {44, 64, 102, 74, 45, 65, 103}`.
   - `k4A1SliceClosed_sMin1_of_sMin0`: eliminates `sMin = 1, c1 = 1` even under an arbitrary `box`.

3. **Section 3 — Pure-Lean `intCore` closure for all `4/4` `a = 1, useIc = 1` slices (`fd[214,215,216,220]`)**:
   - `a1_intCore4_profile_ok` (`native_decide`): verifies exact profile of all `4/4`
     `a = 1, useIc = 1` slices (`d = 2, fLo = fHi = 0, icLe = 1, kOff = 1, exclCore = [],
     mTauMode = 0, degDMax = degCap`, `maxD4 = -1` on `fd[214]`, `1` on `fd[215,220]`,
     `0` on `fd[216]`, `twoD4AdjGe8 = 0` on `fd[216]` and `1` on `fd[214,215,220]`).
   - `d2_branch_and_dss_of_cover`: proves `1 ≤ deepDssCount D v`, `deepBranchCount D v = 1`,
     and `deepDssCount D v + 2 = siteDegree D v`.
   - `a1_d2_intCore_domain_and_dddOpt`: pure-Lean proof (zero dependency on
     `FlowDuality.IntCore`!) closing `intCore_domain` and `intCore_dddOpt` on all `4/4`
     `a = 1, useIc = 1` slices (`fd[214]` unconditional; `fd[216]` via
     `FlowDuality.Cutoffs.maxD4_zero_of_shard_and_cover`; `fd[215,220]` parameterized solely
     by `hMaxD4One`, already proved in `FlowDuality.IntCore.maxD4_one_d2_of_cover`).

4. **Section 4 — `d = 1, kind = 103` degree bounds (`fd[196][5,6], fd[197][3], fd[199][3]`)**:
   - `a1_d1_kind103_fd196_5_deg_bounds`: **unconditionally closes** `5 ≤ siteDegree D v ≤ 8`
     on `fd[196][5]` (`BFull = 18, e1 ≤ 1, e2 = 0, d = 1`).
   - `a1_d1_fd197_3_deg_le_nine`: **unconditionally closes** `siteDegree D v ≤ 9` on
     `BFull = 17, singleEarCount D ≤ 1`.
   - `a1_d1_b17_deg_ge_six_of_c2_zero`: **unconditionally closes** `6 ≤ siteDegree D v₀`
     for all `3` `BFull = 17` slices `fd[196][6], fd[197][3], fd[199][3]`
     (covering `e1_orig = 0`, `e1_orig = 1`, AND `cm4LeftEar`/`cm4RightEar` with `e1_orig = 2`!).

5. **Section 5 — `EmbeddedLeafInDoublePocketCase` live-10 + `gTip = 4` routing & micro-patch spec**:
   - `embeddedLeafLive10Table_ok` & `embeddedLeafG4Table_ok` (`native_decide`): strict
     `gCore/gTip` checks (`s1gMax = 3` on the `10` live `K ≥ 10` entries; `s1gMax = 4, sMin = 1`
     on `fd[214..220]`, where `s' = s + 1 ≥ 1` ALWAYS satisfies `sMin = 1`!).
   - `embeddedLeaf_routes_live_or_g4`: routes every `EmbeddedLeafInDoublePocketCase D`
     into either `embeddedLeafLive10Table` (`excisedMaxTip ≤ 3`) or `embeddedLeafG4Table`
     (`excisedMaxTip = 4`).
   - `a1ExcisedClose_of_live_engine`: eliminates the `15` dead `K ≤ 9` entries of
     `embeddedLeafTargetTable` via `OB3` (`embeddedLeaf_shellCount_ge_ten`).
   - *Exact upstream micro-patch to unblock `hExcisedEngine` with zero duplication*:
     Change `FlowAndDPRealization.MatchesK4Family.c2_zero` (`L899`) from
     `cert.maxC2 = false → doublePocketCount D = 0` to
     `cert.maxC2 = false → cert.a = 0 → doublePocketCount D = 0`, pass `ha0` at
     `FlowDuality.FrontendWiring:1234`, and pass `hc2D: doublePocketCount D = 0` (from
     `box.c2.hi ≤ 0` and `hMem`) in `FlowDuality.OneCapFrontend:212,333` and
     `FlowDuality.OneCapExcision:338,741` (and `hSurvDp0: survivingDoublePocketCount D E = 0`
     for the `EmbeddedLeafInDoublePocketCase` branch). None of `k4ExcisedClosureData_of_cover`,
     `k4AutoParamsDomain_a1`, `k4OnlineKeyLabeling_a1`,
     `k4Witness_balance_and_compat_of_keyLabelingDM`, or `k4Online_slice_excluded_of_excised`
     ever read `hMatch.c2_zero`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_owners directed_edge_unique directed_or_swap_iff)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face interior_degree_ge_four
   three_cycle_is_face)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepDegree fanDegree
   singleEarCount quadCapCount attachedLeafSites attachedLeafCount
   pureShellSites deepShellSites singlePocketSites singlePocketCount
   doublePocketEdges doublePocketCount incidentFaces actualDelaunayFaces
   boundaryEdgeFace boundaryEdgeFace_unique boundaryEdgeFace_val boundaryEdgeApex boundaryEdgeApex_spec
   boundaryPrev seven_le_boundary isSingleEar isRawOOOEars
   isQuadCap isForwardQuadCap isBackwardQuadCap singleEarIndices oooBoundaryEdges
   DeepSites_subset_interior ShellSites_subset_interior disjoint_shell_deep
   site_trichotomy mem_ShellSites_iff mem_BoundarySites_iff one_deep_site_degree_ge_five
   fanDegree_le_maxFanDegree)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep ownerPrev_ownerNext ownerNext_ownerPrev)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (boundaryPrev_eq_ownerPrev)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (ownerStep_val boundaryEdgeFace_directedEdges)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (attachedLeafActiveB0 attachedLeaf_classify
   oo_chord_short_span_le oo_chord_insideSites_empty directedBoundaryOf PhysicalLeaf3Step)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainBox extractDomainPoint gReqByB fMaxPlanarNonOuterplanar
   maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces dssFaces ddsFaces dddFaces_empty_of_deepCount_le_two)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec (opCoreCatalog canonAutVec)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex deepDssCount deepBranchCount deepDddCount deep_dss_run_n2_n3_on_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected DeepCoreRing extractDeepCoreRing
   survivingPureShell survivingSinglePocketCount survivingDoublePocketCount
   no_pureShell_path_between_nonconsecutive_core core_consecutive_clique_card_le_two
   pureShell_path_step_contains_outerCoreApex outerCoreApex_distinct_on_pureShell
   CoreConsecutive)
open DiskCovering.N30.Lower.Residual.OneDeep.Realization (deepShellSites_union_pureShellSites)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry ICRow
   FastMap FastSet probeSlotAux allIdx allIdx_iff initSliceEnv initSliceEnv_wf
   decodeK4RawBundle decodeK4Pot decodeExclCoreTuples
   checkRawSliceMatchesBox materializeK4SliceCert
   intCoreItems enumerateIC compositions mkV1 tD)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard onlineDeepVKeyOf initSliceEnv_extra_fields zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion (onlineDddFKeyOf)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (unconditional_maxFanDegree_le_gReqByB dddFaceCount_le_fMaxPlanarNonOuterplanar)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (cleanSingleEarLayout_of_cover deep_star_deg_cap_unconditional_of_cover
   noP3_pureShell_of_cover pureShell_pocket_conservation_of_cover
   d2_deepSites_adjacent_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (TopoB151719K4Residual TopoB18K4Residual)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch (EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
  (TopoB151719ZeroObligation TopoB18ZeroObligation excisedPureShell)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4BundleLoc decodeFdBundlePair)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (sMinOneA1Pairs)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (FdSliceRouteEntry embeddedLeafTargetTable excisedDomainPoint)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry (embeddedLeaf_k4ExcisedComplex_exact)
open DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs (maxD4_zero_of_shard_and_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
  (a1_maxTipFanDegree_le_three_of_c1_eq_one_cover
   b151719A1Res_of_k4A1 b18A1Res_of_k4A1)
open DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
  (ob3_deepCoreRing_winding_bound deepCoreRing_R_add_pureShell_card
   deepCoreRing_R_eq_siteDegree_of_d1 pureShell_eq_empty_of_shellCount_eq_eight_of_conn)

open scoped BigOperators Classical

/-! ## Section 1: Unconditional `OB3` Closures (`hB17D4Tip4`, `hB18D3Tip4`, `EmbeddedLeaf` `K ≥ 10`) -/

/-- No `outerCoreApex j` of `CR: DeepCoreRing D` can equal an attached leaf `x`
(since `CR.outerCoreApex j` has `2` distinct interior neighbors `CR.core j` and
`CR.core (finRotate CR.R j)`, whereas `(neighbors D.center x ∩ D.interiorSites).card ≤ 1`). -/
theorem outerCoreApex_ne_attachedLeaf
    (D : RadialStrictVoronoiCover 30 radius) (CR : DeepCoreRing D)
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D) (j : Fin CR.R) :
    CR.outerCoreApex j ≠ x := by
  intro heq
  have hsp := CR.outerCoreApex_spec j
  have h1 : CR.core j ∈ neighbors D.center x ∩ D.interiorSites := by
    rw [← heq]
    exact Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr (adjacent_of_face D (CR.outerCoreFace j) hsp.2.1
          hsp.1 (by rw [hsp.2.2.2]; simp)),
       ShellSites_subset_interior D (CR.core_mem_shell j)⟩
  have h2 : CR.core (finRotate CR.R j) ∈ neighbors D.center x ∩ D.interiorSites := by
    rw [← heq]
    exact Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr (adjacent_of_face D (CR.outerCoreFace j) hsp.2.2.1
          hsp.1 (by rw [hsp.2.2.2]; simp)),
       ShellSites_subset_interior D (CR.core_mem_shell (finRotate CR.R j))⟩
  have hne : CR.core j ≠ CR.core (finRotate CR.R j) := (CR.core_adj_next j).1
  have hge2 : 2 ≤ (neighbors D.center x ∩ D.interiorSites).card := by
    have hsub : ({CR.core j, CR.core (finRotate CR.R j)} : Finset (Fin D.m)) ⊆
        neighbors D.center x ∩ D.interiorSites := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc 2 = ({CR.core j, CR.core (finRotate CR.R j)} : Finset (Fin D.m)).card :=
            (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hle1 : (neighbors D.center x ∩ D.interiorSites).card ≤ 1 :=
    (Finset.mem_filter.mp hx).2.1
  omega

/-- Every attached leaf `x` on a `ResidualTarget D` belongs to `pureShellSites D`
(its unique interior neighbor `p` lies in `ShellSites D`, not `DeepSites D`). -/
theorem attachedLeaf_mem_pureShell
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D) :
    x ∈ pureShellSites D := by
  have hxSh : x ∈ ShellSites D := (Finset.mem_filter.mp hx).1
  have hK := attachedLeaf_classify D hT x hx
  have hpSpec : hK.pSite ∈ neighbors D.center x ∩ D.interiorSites ∧ hK.pSite ∈ ShellSites D := by
    have hFaceShell : ∀ (y p : Fin D.m) (k0 : Fin D.B) (f1 : D.Face),
        y = x → p ∈ D.interiorSites → p ≠ y → f1.val = {p, D.boundary.owner k0, y} →
        p ∈ neighbors D.center x ∩ D.interiorSites ∧ p ∈ ShellSites D := by
      intro y p k0 f1 hy hpInt hpy hf1
      subst hy
      have hpxAdj : VoronoiAdjacent D.center y p :=
        adjacent_of_face D f1 hpy.symm (by rw [hf1]; simp) (by rw [hf1]; simp)
      have hnePO : p ≠ D.boundary.owner k0 := fun h =>
        (mem_interiorSites_iff D p).mp hpInt (h ▸ D.boundary.owner_boundary k0)
      have hpOAdj : VoronoiAdjacent D.center p (D.boundary.owner k0) :=
        adjacent_of_face D f1 hnePO (by rw [hf1]; simp) (by rw [hf1]; simp)
      have hpSh : p ∈ ShellSites D :=
        (mem_ShellSites_iff D p).mpr ⟨hpInt, D.boundary.owner k0, D.boundary.owner_boundary k0, hpOAdj⟩
      exact ⟨Finset.mem_inter.mpr ⟨mem_neighbors.mpr hpxAdj, hpInt⟩, hpSh⟩
    cases hK with
    | leaf4 lf hx' _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx' lf.p_int lf.p_ne_x lf.hf1_val
    | cm4LeftEar lf hx' _ _ _ _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx' lf.p_int lf.p_ne_x lf.hf1_val
    | cm4RightEar lf hx' _ _ _ _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx' lf.p_int lf.p_ne_x lf.hf1_val
    | cm4Deg5 lf hx' _ _ => exact hFaceShell lf.x lf.p lf.k0 lf.f1 hx' lf.p_int lf.p_ne_x lf.hf1_val
  have hNbrsEq : neighbors D.center x ∩ D.interiorSites = {hK.pSite} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpSpec.1)
      (by rw [Finset.card_singleton]; exact (Finset.mem_filter.mp hx).2.1)).symm
  refine Finset.mem_filter.mpr ⟨hxSh, fun v hvD hxv => ?_⟩
  have hvInt : v ∈ D.interiorSites := DeepSites_subset_interior D hvD
  have hpMem : v ∈ neighbors D.center x ∩ D.interiorSites :=
    Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxv, hvInt⟩
  rw [hNbrsEq] at hpMem
  have hEqP : v = hK.pSite := Finset.mem_singleton.mp hpMem
  exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hEqP ▸ hpSpec.2) hvD

/-- When `x ∈ attachedLeafSites D ⊆ pureShellSites D`, the `OB3` pure-shell apex count `h`
satisfies `h ≤ (pureShellSites D).card - 1` (since `x` is never an `outerCoreApex`). -/
theorem ob3_pureShell_card_sub_one_ge_of_attachedLeaf
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hConn : DeepGraphConnected D) (CR : DeepCoreRing D)
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D) :
    5 ≤ CR.R ∧
    (CR.R = 5 → 6 ≤ (pureShellSites D).card) ∧
    (CR.R = 6 → 5 ≤ (pureShellSites D).card) ∧
    (CR.R = 7 → 3 ≤ (pureShellSites D).card) := by
  have hxP : x ∈ pureShellSites D := attachedLeaf_mem_pureShell D hT hx
  have hOB := ob3_deepCoreRing_winding_bound D hT hConn CR
  set J := Finset.univ.filter fun j : Fin CR.R => CR.outerCoreApex j ∈ pureShellSites D
  have hJ_le : J.card ≤ (pureShellSites D).card - 1 := by
    have hinj : Set.InjOn CR.outerCoreApex (J : Set (Fin CR.R)) :=
      fun j1 hj1 j2 _ heq => outerCoreApex_distinct_on_pureShell hConn CR
        (Finset.mem_filter.mp hj1).2 heq
    have hsub : J.image CR.outerCoreApex ⊆ (pureShellSites D).erase x := by
      intro w hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_erase.mpr
        ⟨outerCoreApex_ne_attachedLeaf D CR hx j, (Finset.mem_filter.mp hj).2⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hxP])
  have hpos : 1 ≤ (pureShellSites D).card := Finset.card_pos.mpr ⟨x, hxP⟩
  exact ⟨hOB.1,
    fun h5 => by have := hOB.2.1 h5; omega,
    fun h6 => by have := hOB.2.2.1 h6; omega,
    fun h7 => by have := hOB.2.2.2 h7; omega⟩

/-- **Unconditional `OB3` Bound at `shellCount D = 9, a = 1`**:
`CR.R + |pureShell| = 9` combined with `h ≤ |pureShell| - 1` and `OB3` forces
`(pureShellSites D).card ≤ 1` and `singlePocketCount D ≤ 1` (NO `e1, e2, c2, gTip` assumptions!). -/
theorem a1_shellCount_eq_nine_singlePocket_le_one
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hK9 : shellCount D = 9) (ha1 : 1 ≤ attachedLeafCount D) :
    (pureShellSites D).card ≤ 1 ∧ singlePocketCount D ≤ 1 := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  obtain ⟨x, hx⟩ := Finset.card_pos.mp ha1
  have hsum := deepCoreRing_R_add_pureShell_card D CR
  have hOB := ob3_pureShell_card_sub_one_ge_of_attachedLeaf D hT hConn CR hx
  have hP1 : (pureShellSites D).card ≤ 1 := by
    by_cases h5 : CR.R = 5
    · have := hOB.2.1 h5; omega
    · by_cases h6 : CR.R = 6
      · have := hOB.2.2.1 h6; omega
      · by_cases h7 : CR.R = 7
        · have := hOB.2.2.2 h7; omega
        · have := hOB.1; omega
  exact ⟨hP1, (Finset.card_le_card (Finset.filter_subset _ _)).trans hP1⟩

/-- **Closed `hB17D4Tip4` (unconditional, `0` extra hypotheses!)**:
matches the exact callback signature of `FlowDuality.OneCapExcision.b151719A1Res_of_k4A1`. -/
theorem hB17D4Tip4_closed
    (hT : ∀ D, TopoB151719ZeroObligation D → ResidualTarget D) :
    ∀ D, TopoB151719ZeroObligation D → attachedLeafCount D = 1 →
      D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D ≤ 2 ∧ quadCapCount D = 0 ∧
      doublePocketCount D = 0 ∧ 2 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 5 ∧
      maxTipFanDegree D = 4 → False := by
  intro D hOb ha1 ⟨hB17, hd4, _, _, _, hc1Ge2, _, _⟩
  have hTD := hT D hOb
  have hm30 : D.m = 30 := hOb.1
  have hsum := (residual_graph_conservation D hTD).1
  have hle1 := (a1_shellCount_eq_nine_singlePocket_le_one D hTD hm30 (by omega) (by omega)).2
  omega

/-- **Closed `hB18D3Tip4` (unconditional, `0` extra hypotheses!)**:
matches the exact callback signature of `FlowDuality.OneCapExcision.b18A1Res_of_k4A1`. -/
theorem hB18D3Tip4_closed
    (hT : ∀ D, TopoB18ZeroObligation D → ResidualTarget D) :
    ∀ D, TopoB18ZeroObligation D → attachedLeafCount D = 1 →
      deepCount D = 3 ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 ∧
      doublePocketCount D = 0 ∧ 2 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 5 ∧
      maxTipFanDegree D = 4 → False := by
  intro D hOb ha1 ⟨hd3, _, _, _, hc1Ge2, _, _⟩
  have hTD := hT D hOb
  have hm30 : D.m = 30 := hOb.1
  have hB18 : D.B = 18 := hOb.2.1
  have hsum := (residual_graph_conservation D hTD).1
  have hle1 := (a1_shellCount_eq_nine_singlePocket_le_one D hTD hm30 (by omega) (by omega)).2
  omega

/-- **Gap-free `b151719A1Res` wrapper** (all `13/13` `(B, d, e1)` keys routed to `k4A1`!). -/
theorem b151719A1Res_of_k4A1_closed
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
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
      False)
    (hT : ∀ D, TopoB151719ZeroObligation D → ResidualTarget D) :
    ∀ D, TopoB151719ZeroObligation D → attachedLeafCount D = 1 →
      TopoB151719K4Residual D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        1 (doublePocketCount D) (singlePocketCount D) → False :=
  b151719A1Res_of_k4A1 hK4A1 (hB17D4Tip4_closed hT) hT

/-- **Gap-free `b18A1Res` wrapper** (all `2/2` `(d = 2, d = 3)` keys routed to `k4A1`!). -/
theorem b18A1Res_of_k4A1_closed
    (hK4A1 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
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
      False)
    (hT : ∀ D, TopoB18ZeroObligation D → ResidualTarget D) :
    ∀ D, TopoB18ZeroObligation D → attachedLeafCount D = 1 →
      TopoB18K4Residual (deepCount D) (singleEarCount D) (quadCapCount D)
        1 (doublePocketCount D) (singlePocketCount D) → False :=
  b18A1Res_of_k4A1 hK4A1 (hB18D3Tip4_closed hT) hT

/-- **Unconditional `OB3` lower bound on `EmbeddedLeafInDoublePocketCase D`**:
`10 ≤ shellCount D`! Eliminates `15/25` entries (`K ≤ 9`) in `embeddedLeafTargetTable`. -/
theorem embeddedLeaf_shellCount_ge_ten
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hE : EmbeddedLeafInDoublePocketCase D) :
    10 ≤ shellCount D := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  obtain ⟨x, y, hxEq, hDpEq, hxy, _, _, _, _, _⟩ := hE.2.2.2.2
  have hxMem : x ∈ attachedLeafSites D := by rw [hxEq]; simp
  have hEdgeMem : ({x, y} : Finset (Fin D.m)) ∈ doublePocketEdges D := by rw [hDpEq]; simp
  obtain ⟨_, s1, s2, hs1P, hs2P, _, hPairEq, _, _⟩ := Finset.mem_filter.mp hEdgeMem
  have hxP : x ∈ pureShellSites D := by
    have hm : x ∈ ({s1, s2} : Finset (Fin D.m)) := by rw [← hPairEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hyP : y ∈ pureShellSites D := by
    have hm : y ∈ ({s1, s2} : Finset (Fin D.m)) := by rw [← hPairEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hPge2 : 2 ≤ (pureShellSites D).card := by
    calc 2 = ({x, y} : Finset (Fin D.m)).card := (Finset.card_pair hxy).symm
      _ ≤ (pureShellSites D).card := Finset.card_le_card fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
  have hsum := deepCoreRing_R_add_pureShell_card D CR
  have hOB := ob3_pureShell_card_sub_one_ge_of_attachedLeaf D hT hConn CR hxMem
  by_contra hlt; push Not at hlt
  have hKcases : shellCount D ≤ 7 ∨ shellCount D = 8 ∨ shellCount D = 9 := by omega
  rcases hKcases with h7 | h8 | h9
  · have := hOB.1; omega
  · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn h8).1; omega
  · by_cases h5 : CR.R = 5
    · have := hOB.2.1 h5; omega
    · by_cases h6 : CR.R = 6
      · have := hOB.2.2.1 h6; omega
      · by_cases h7' : CR.R = 7
        · have := hOB.2.2.2 h7'; omega
        · have := hOB.1; omega

/-! ## Section 2: Complete `sMin = 1, c1 = 1` Closure for `fd[214..220]` -/

/-- Exact `sMin = 0, s1gMax = 3, gThr = 0, lamEar = 0` reroute box for `c1 = 1` covers
matching one of the `7` `sMin = 1, gThr = 4` bundles `fd[214..220]`. -/
def sMinOneRerouteBox (sL : K4RawSlice) : DomainBox :=
  mkK4RouteBoxG 30 sL.B (sL.K + 1) sL.d sL.e1 0 1 1 1 0 0 sL.fLo sL.fHi 0 4 0 3

/-- Strengthened check across all `7` `sMinOneA1Pairs`:
`(214,44), (215,64), (216,102), (220,74), (217,45), (218,65), (219,103)`. -/
def checkSMinOneA1PairsFull : Bool :=
  sMinOneA1Pairs.all fun (fdHi, fdLo) =>
    match decodeFdBundlePair fdHi, decodeFdBundlePair fdLo with
    | some (_, _, _, _, bH, pH), some (_, _, _, _, bL, pL) =>
      decide (bH.slices.size = 1 ∧ pH.size = 1 ∧ bL.slices.size = 1 ∧ pL.size = 1) &&
      let sH := bH.slices.getD 0 default
      let sL := bL.slices.getD 0 default
      bH.nTarget == 30 && bL.nTarget == 30 && bH.kind == 101 && bL.kind == 101 &&
      sH.a == 1 && sL.a == 1 && sH.e2 == 0 && sL.e2 == 0 &&
      sH.maxC2 == 0 && sL.maxC2 == 0 &&
      sH.B == sL.B && sH.K == sL.K && sH.d == sL.d && sH.e1 == sL.e1 &&
      sH.fLo == sL.fLo && sH.fHi == sL.fHi &&
      sH.sMin == 1 && sH.gThrPrice == 4 && sH.gMax == 4 && sH.s1gMax == 4 &&
      sL.sMin == 0 && sL.gThrPrice == 0 && sL.gMax == 4 && sL.s1gMax == 3 &&
      sL.lamEar == 0 && sL.useIc == 0 &&
      checkRawSliceMatchesBox bL sL (sMinOneRerouteBox sL) none &&
      checkRawSliceC2PriceBoxGuard sL (sMinOneRerouteBox sL)
    | _, _ => false

theorem sMinOneA1Pairs_full_verified_ok : checkSMinOneA1PairsFull = true := by
  native_decide

/-- Check whether `(pi, bi)` is one of the `7` `sMin = 1, a = 1` bundles `fd[214..220]`. -/
def isSMinOneA1Loc (pi : Fin 20) (bi : Nat) : Bool :=
  sMinOneA1Pairs.any fun (fdHi, _) => k4BundleLoc fdHi == some (pi, bi)

theorem sMinOneA1_loc_iff_eq_sMin_one :
    (List.finRange 20).all (fun pi =>
      allIdx (k4BunPayloads pi).size fun bi =>
        match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => false
        | some bun =>
          allIdx bun.slices.size fun si =>
            let sl := bun.slices.getD si default
            if sl.a == 1 && sl.sMin == 1 then isSMinOneA1Loc pi bi && decide (si = 0)
            else true) = true := by
  native_decide

private theorem decodeFdBundlePair_sound {fd : Nat}
    {pi : Fin 20} {bi : Nat} {rawB rawP : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h : decodeFdBundlePair fd = some (pi, bi, rawB, rawP, bun, pots)) :
    ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc fd = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawB ∧
      (k4PotPayloads pi)[bi].decode = some rawP ∧
      decodeK4RawBundle rawB = some bun ∧
      decodeK4Pot rawP = some pots := by
  unfold decodeFdBundlePair at h
  cases hL : k4BundleLoc fd with
  | none => rw [hL] at h; cases h
  | some loc =>
    rcases loc with ⟨pi', bi'⟩
    rw [hL] at h; dsimp only at h
    cases hBA : (k4BunPayloads pi')[bi']? with
    | none => rw [hBA] at h; cases h
    | some bPay =>
      cases hPA : (k4PotPayloads pi')[bi']? with
      | none => rw [hBA, hPA] at h; cases h
      | some pPay =>
        rw [hBA, hPA] at h; dsimp only at h
        cases hd1 : bPay.decode with
        | none => rw [hd1] at h; cases h
        | some rb =>
          cases hd2 : pPay.decode with
          | none => rw [hd1, hd2] at h; cases h
          | some rp =>
            rw [hd1, hd2] at h; dsimp only at h
            cases hbn : decodeK4RawBundle rb with
            | none => rw [hbn] at h; cases h
            | some bn =>
              cases hpt : decodeK4Pot rp with
              | none => rw [hbn, hpt] at h; cases h
              | some pt =>
                rw [hbn, hpt] at h; cases h
                obtain ⟨hbi, hBEq⟩ := Array.getElem?_eq_some_iff.mp hBA
                obtain ⟨hpi, hPEq⟩ := Array.getElem?_eq_some_iff.mp hPA
                exact ⟨hbi, hpi, rfl, by rwa [hBEq], by rwa [hPEq], hbn, hpt⟩

private theorem checkRawSliceMatchesBox_k101_extract
    (D : RadialStrictVoronoiCover 30 radius)
    {bun : K4RawBundle} {sl : K4RawSlice} {box : DomainBox}
    (hk101 : bun.kind = 101)
    (hBox : checkRawSliceMatchesBox bun sl box none = true)
    (hMem : extractDomainPoint D ∈ box) :
    D.B = sl.B ∧ shellCount D = sl.K + sl.a ∧ deepCount D = sl.d ∧
    singleEarCount D = sl.e1 ∧ quadCapCount D = sl.e2 ∧
    attachedLeafCount D = sl.a ∧
    sl.sMin ≤ singlePocketCount D ∧
    (sl.maxC2 = 0 → doublePocketCount D = 0) ∧
    sl.fLo ≤ dddFaceCount D ∧ dddFaceCount D ≤ sl.fHi := by
  have hMemI := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
  unfold checkRawSliceMatchesBox at hBox
  rw [hk101] at hBox
  simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat, show (101 == 103) = false by decide,
    Bool.false_eq_true, ↓reduceIte, Option.getD_none, add_zero,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBox
  rcases hBox with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hB⟩, hK⟩, hd⟩, he1⟩, he2⟩, ha⟩, hfL⟩, hfH⟩, hc2⟩, hs1⟩, _⟩, _⟩, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have m := hMemI.2.1; rw [hB] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.1; rw [hK] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.2.1; rw [hd] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.2.2.1; rw [he1] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.2.2.2.1; rw [he2] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.2.2.2.2.1; rw [ha] at m; simp [IntInterval.point, IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.2.2.2.2.2.1; simp [IntInterval.mem_iff, extractDomainPoint] at m; omega
  · intro h0; simp [h0] at hc2
    have m := hMemI.2.2.2.2.2.2.2.2.1; simp [IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.2.2.2.2.2.2.2.2.2.1; simp [IntInterval.mem_iff, extractDomainPoint] at m; omega
  · have m := hMemI.2.2.2.2.2.2.2.2.2.2.2.1; simp [IntInterval.mem_iff, extractDomainPoint] at m; omega

/-- **Core `sMin = 1, c1 = 1` Reroute Lemma**:
for ANY `D: RadialStrictVoronoiCover 30 radius` with `ResidualTarget D`, `D.m = 30`,
and ANY `sMin = 1, a = 1` slice in `FlowDuality/Part00..19` matching `box` with
`extractDomainPoint D ∈ box`, either:
1. `2 ≤ singlePocketCount D` (so `K4A1ResidualSliceCutoffs.sMin_one_ok` holds immediately!), OR
2. `singlePocketCount D = 1 ∧ maxTipFanDegree D ≤ 3`, AND `D` lands directly in the paired
   `sMin = 0, useIc = 0, lamEar = 0, gThr = 0, s1gMax = 3` bundle `fdLo ∈ {44,64,102,74,45,65,103}`. -/
theorem a1_sMin1_reroute_or_ge_two
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {pi : Fin 20} {bi si : Nat}
    {rawBun : Array Int} {bun : K4RawBundle}
    (hbi : bi < (k4BunPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hsMin1 : (bun.slices.getD si default).sMin = 1)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hMem : extractDomainPoint D ∈ box) :
    2 ≤ singlePocketCount D ∨
    (singlePocketCount D = 1 ∧ maxTipFanDegree D ≤ 3 ∧
      ∃ fdLo ∈ sMinOneA1Pairs.map Prod.snd,
        ∃ (piL : Fin 20) (biL : Nat) (rawBunL rawPotL : Array Int)
          (bunL : K4RawBundle) (potsL : Array K4PotSlice),
          ∃ (_hbiL : biL < (k4BunPayloads piL).size) (_hpiL : biL < (k4PotPayloads piL).size),
          k4BundleLoc fdLo = some (piL, biL) ∧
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
            (sMinOneRerouteBox (bunL.slices.getD 0 default)) none = true ∧
          checkRawSliceC2PriceBoxGuard (bunL.slices.getD 0 default)
            (sMinOneRerouteBox (bunL.slices.getD 0 default)) = true ∧
          extractDomainPoint D ∈ sMinOneRerouteBox (bunL.slices.getD 0 default)) := by
  have hLocAll := List.all_eq_true.mp sMinOneA1_loc_iff_eq_sMin_one pi (List.mem_finRange pi)
  have hLocBi := (allIdx_iff _ _).mp hLocAll bi hbi
  simp only [Array.getElem?_eq_getElem hbi, Option.bind_some, hdB, hBun] at hLocBi
  have hLocSi := (allIdx_iff _ _).mp hLocBi si hsi
  simp only [ha1Sl, hsMin1, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at hLocSi
  obtain ⟨hInList, hsi0⟩ := hLocSi
  subst hsi0
  obtain ⟨⟨fdHi, fdLo⟩, hPairMem, hLocEq⟩ := List.any_eq_true.mp hInList
  have hLocHi : k4BundleLoc fdHi = some (pi, bi) := eq_of_beq hLocEq
  have hPairOk := List.all_eq_true.mp sMinOneA1Pairs_full_verified_ok (fdHi, fdLo) hPairMem
  cases hDecHi : decodeFdBundlePair fdHi with
  | none => simp [hDecHi] at hPairOk
  | some tupH =>
    rcases tupH with ⟨piH, biH, rawBH, rawPH, bH, pH⟩
    cases hDecLo : decodeFdBundlePair fdLo with
    | none => simp [hDecHi, hDecLo] at hPairOk
    | some tupL =>
      rcases tupL with ⟨piL, biL, rawBL, rawPL, bL, pL⟩
      simp only [hDecHi, hDecLo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPairOk
      have hSzs := hPairOk.1
      have r := hPairOk.2
      have hC2L : checkRawSliceC2PriceBoxGuard (bL.slices.getD 0 default) (sMinOneRerouteBox (bL.slices.getD 0 default)) = true := r.2
      have hBoxL : checkRawSliceMatchesBox bL (bL.slices.getD 0 default) (sMinOneRerouteBox (bL.slices.getD 0 default)) none = true := r.1.2
      have huseIcL := r.1.1.2
      have hlamL := r.1.1.1.2
      have hgThrL := r.1.1.1.1.1.1.2
      have hsMinL := r.1.1.1.1.1.1.1.2
      have hfHi_eq := r.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hfLo_eq := r.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have he1_eq := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hd_eq := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hK_eq := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hB_eq := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hmc2H := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have he2H := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have haL := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hkH := r.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      obtain ⟨_, _, hLocH', hdBH', _, hBunH', _⟩ := decodeFdBundlePair_sound hDecHi
      have hPiBi : (piH, biH) = (pi, bi) := Option.some.inj (hLocH'.symm.trans hLocHi)
      have hpiEq : piH = pi := congrArg Prod.fst hPiBi
      have hbiEq : biH = bi := congrArg Prod.snd hPiBi
      subst hpiEq; subst hbiEq
      have hrawEq : rawBH = rawBun := Option.some.inj (hdBH'.symm.trans hdB)
      subst hrawEq
      have hbHEq : bH = bun := Option.some.inj (hBunH'.symm.trans hBun)
      subst hbHEq
      obtain ⟨hbiL, hpiL, hLocL, hdBL, hdPL, hBunL, hPotL⟩ := decodeFdBundlePair_sound hDecLo
      obtain ⟨hBEqD, hKEqD, hdEqD, he1EqD, he2EqD, haEqD, hs1, hc2Fn, hfLoD, hfHiD⟩ :=
        checkRawSliceMatchesBox_k101_extract D hkH hBox hMem
      have haEqD1 : attachedLeafCount D = 1 := haEqD.trans ha1Sl
      have hc2EqD : doublePocketCount D = 0 := hc2Fn hmc2H
      have hs1' : 1 ≤ singlePocketCount D := hsMin1 ▸ hs1
      by_cases hc1Ge2 : 2 ≤ singlePocketCount D
      · exact Or.inl hc1Ge2
      · right
        have hc1Eq1 : singlePocketCount D = 1 := by omega
        have hgTip3 : maxTipFanDegree D ≤ 3 :=
          a1_maxTipFanDegree_le_three_of_c1_eq_one_cover D hT hm30 haEqD1 hc2EqD hc1Eq1
        have hgCore4 : maxCoreFanDegree D ≤ 4 := by
          have hPr := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision.a1FullProfile_of_loc hbi hdB hBun hsi
          unfold DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision.checkA1SliceFullProfile at hPr
          have hna : ((bH.slices.getD 0 default).a != 1) = false := by rw [ha1Sl]; rfl
          simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hPr
          have hB1618 : 16 ≤ (bH.slices.getD 0 default).B ∧ (bH.slices.getD 0 default).B ≤ 18 :=
            hPr.1.1.1.1.2
          have hBD : 16 ≤ D.B ∧ D.B ≤ 18 := by rw [hBEqD]; exact hB1618
          have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
          rcases (show D.B = 16 ∨ D.B = 17 ∨ D.B = 18 by omega) with hB | hB | hB <;>
            (have := hg.2.1; simp [hB, gReqByB] at this; omega)
        have hMemL : extractDomainPoint D ∈ sMinOneRerouteBox (bL.slices.getD 0 default) := by
          rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
          have hB_D : D.B = (bL.slices.getD 0 default).B := hBEqD.trans hB_eq
          have hK_D : shellCount D = (bL.slices.getD 0 default).K + 1 := by
            rw [hKEqD, ha1Sl, hK_eq]
          have hd_D : deepCount D = (bL.slices.getD 0 default).d := hdEqD.trans hd_eq
          have he1_D : singleEarCount D = (bL.slices.getD 0 default).e1 := he1EqD.trans he1_eq
          have hfL_D : (bL.slices.getD 0 default).fLo ≤ dddFaceCount D := hfLo_eq ▸ hfLoD
          have hfH_D : dddFaceCount D ≤ (bL.slices.getD 0 default).fHi := hfHi_eq ▸ hfHiD
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm30]
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB_D]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hK_D]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd_D]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he1_D]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2EqD, he2H]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, haEqD1]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint, hc1Eq1]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint, hc2EqD]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
          · simp only [sMinOneRerouteBox, mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
          · cases (extractDomainPoint D).regime <;> rfl
        exact ⟨hc1Eq1, hgTip3, fdLo, List.mem_map.mpr ⟨(fdHi, fdLo), hPairMem, rfl⟩,
          piL, biL, rawBL, rawPL, bL, pL, hbiL, hpiL, hLocL, hdBL, hdPL, hBunL, hPotL,
          by omega, haL, hsMinL, huseIcL, hgThrL, hlamL, hBoxL, hC2L, hMemL⟩

/-- Unconditional elimination of `sMin = 1, c1 = 1` under
`k4A1SliceClosed`'s arbitrary-`box` quantifier:
given `hSMin0` (`fd[44,64,102,74,45,65,103]`) and `hSMin1Ge2` (`fd[214..220]` with `2 ≤ c1`),
all `7` `sMin = 1` slices close for EVERY `box`. -/
theorem k4A1SliceClosed_sMin1_of_sMin0
    (hSMin0 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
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
      (_ha1 : (bun.slices.getD si default).a = 1)
      (_hs0 : (bun.slices.getD si default).sMin = 0),
      False)
    (hSMin1Ge2 : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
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
      (_ha1 : (bun.slices.getD si default).a = 1)
      (_hs1 : (bun.slices.getD si default).sMin = 1)
      (_hc1 : 2 ≤ singlePocketCount D),
      False)
    (hm30 : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D → D.m = 30) :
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
      (_ha1 : (bun.slices.getD si default).a = 1)
      (_hs1 : (bun.slices.getD si default).sMin = 1),
      False := by
  intro D hT pi bi si rawBun rawPot bun pots hbi hpi hdB hdP hBun hPot hsi box hBox hC2 hMem ha1 hs1
  rcases a1_sMin1_reroute_or_ge_two D hT (hm30 D hT) hbi hdB hBun hsi ha1 hs1 box hBox hMem with
    hc1Ge2 | ⟨_, _, _, _, piL, biL, rawBL, rawPL, bL, pL, hbiL, hpiL, _, hdBL, hdPL, hBunL, hPotL,
      hsiL, ha1L, hs0L, _, _, _, hBoxL, hC2L, hMemL⟩
  · exact hSMin1Ge2 D hT hbi hpi hdB hdP hBun hPot hsi box hBox hC2 hMem ha1 hs1 hc1Ge2
  · exact hSMin0 D hT hbiL hpiL hdBL hdPL hBunL hPotL hsiL _ hBoxL hC2L hMemL ha1L hs0L

/-! ## Section 3: Pure-Lean `intCore` Closure for all `4/4` `a = 1, useIc = 1` Slices (`fd[214,215,216,220]`) -/

/-- Exact static profile of all `4/4` `a = 1, useIc = 1` slices (`fd[214, 215, 216, 220]`). -/
@[inline] def checkA1IntCore4Profile (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if !(sl.a == 1 && sl.useIc == 1) then true
  else
    bun.kind == 101 && sl.d == 2 && sl.fLo == 0 && sl.fHi == 0 &&
    sl.icLe == 1 && sl.kOff == 1 && sl.sMin == 1 && sl.maxC2 == 0 &&
    sl.exclCore.isEmpty && sl.mTauMode == 0 && sl.degDMax == sl.degCap &&
    ((sl.B == 17 && sl.e1 == 0 && sl.maxD4 == -1 && sl.twoD4AdjGe8 == 1 && sl.degCap == 9) ||
     (sl.B == 17 && sl.e1 == 1 && sl.maxD4 == 1 && sl.twoD4AdjGe8 == 1 && sl.degCap == 8) ||
     (sl.B == 17 && sl.e1 == 2 && sl.maxD4 == 0 && sl.twoD4AdjGe8 == 0 && sl.degCap == 7) ||
     (sl.B == 18 && sl.e1 == 0 && sl.maxD4 == 1 && sl.twoD4AdjGe8 == 1 && sl.degCap == 8))

theorem a1_intCore4_profile_ok :
    (List.finRange 20).all (fun pi =>
      allIdx (k4BunPayloads pi).size fun bi =>
        match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => false
        | some bun =>
          allIdx bun.slices.size fun si =>
            checkA1IntCore4Profile bun (bun.slices.getD si default)) = true := by
  native_decide

/-- Recover `(env.c.useIc, env.c.kOff)` directly from `initSliceEnv = some env`. -/
private theorem initSliceEnv_ic_fields {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.useIc = (sl.useIc == 1) ∧
    env.c.kOff = sl.kOff := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      set psiSigs : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap svKeys = optSK at hinit
        generalize Array.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
            (fun t => do
              let v ← tb.tauAllIdx.getOpt t
              if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
            (fun f => do
              let v ← tb.faceIdxMap.getOpt f
              if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
            psiSigs svKeys) (List.range svKeys.size).toArray = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some _ =>
          cases optPsi with
          | none => cases hinit
          | some _ =>
            simp only [Option.some.injEq] at hinit; subst hinit
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
            by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
            · simp only [h1, ↓reduceIte] at hpr; cases hpr
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
              by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
              · simp only [h2, ↓reduceIte] at hpr; cases hpr
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
                cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => rw [hk] at hpr; cases hpr
                | some _ =>
                  cases hd : bun.donors[sl.pid]? with
                  | none => rw [hk, hd] at hpr; cases hpr
                  | some ds =>
                    rw [hk, hd] at hpr; dsimp only at hpr
                    cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                    | none => rw [hdm] at hpr; cases hpr
                    | some dm =>
                      rw [hdm] at hpr; dsimp only at hpr
                      set p0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams bun sl
                      set pairs0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs sl.e1 sl.e2 sl.a
                      set tauBnd0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd p0
                      set isD10 := sl.d == 1 && p0.pruneD1
                      set activeTaus0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf p0
                      set keptQBs0 : Array (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey × Nat) :=
                        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas p0).foldl (init := #[]) fun a1 s =>
                          if isD10 && s.xb != 0 then a1
                          else tauBnd0.foldl (init := a1) fun a2 t =>
                            if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau p0 activeTaus0 t then a2
                            else (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs p0).foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
                      set nQ0 := keptQBs0.size * pairs0.size
                      set nPB0 := if sl.useN3 == 1 then 2 else 1
                      set nT0 := if isD10 then (tauBnd0.filter (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau p0 activeTaus0)).size else tauBnd0.size
                      set c0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx bun sl dm bFullOverride nQ0 nPB0 nT0
                      by_cases hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards c0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget c0) = true
                      · rw [ite_eq_left hg1] at hpr; cases hpr
                      · rw [ite_eq_right hg1] at hpr
                        by_cases hg2 : (pot.nPB != nPB0 || pot.nQ != nQ0 || pot.nT != nT0) = true
                        · rw [ite_eq_left hg2] at hpr; cases hpr
                        · rw [ite_eq_right hg2] at hpr
                          simp only [Option.some.injEq] at hpr; subst hpr
                          exact ⟨rfl, rfl⟩

/-! #### Tiny Self-Contained `d = 2` `opCoreCatalog` & `compositions` Lemmas -/

private theorem opCoreCatalog_2_eq :
    (opCoreCatalog 2).size = 1 ∧
    let g := (opCoreCatalog 2).getD 0 default
    g.ddd = #[] ∧ g.bVec = #[1, 1] ∧ g.jVec = #[0, 0] ∧ g.auts = #[#[0, 1], #[1, 0]] := by
  decide

private theorem compositions_2_mem (rem x y : Nat) (hsum : x + y = rem) :
    #[x, y] ∈ (compositions rem 2).toList := by
  have hx : x ∈ List.range (rem + 1) := List.mem_range.mpr (by omega)
  have h1 : ∀ n : Nat, compositions n 1 = #[#[n]] := fun n => by
    unfold compositions; rfl
  have hStep1 : ∀ (init : Array (Array Nat)) (z : Nat),
      (compositions (rem - z) 1).foldl (fun acc2 s => acc2.push (#[z] ++ s)) init =
        init.push #[z, rem - z] := fun init z => by
    rw [h1]; rfl
  have hAux : ∀ (l : List Nat) (init : Array (Array Nat)) (a : Array Nat),
      a ∈ init.toList →
      a ∈ (l.foldl (fun acc z =>
        (compositions (rem - z) 1).foldl (fun acc2 s => acc2.push (#[z] ++ s)) acc) init).toList := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons z rest ih =>
      intro init a ha
      rw [List.foldl_cons, hStep1]
      exact ih (init.push #[z, rem - z]) a (by rw [Array.toList_push]; exact List.mem_append_left _ ha)
  have hStep : ∀ (l : List Nat) (init : Array (Array Nat)),
      x ∈ l →
      #[x, y] ∈ (l.foldl (fun acc z =>
        (compositions (rem - z) 1).foldl (fun acc2 s => acc2.push (#[z] ++ s)) acc) init).toList := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons z rest ih =>
      intro init hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · refine hAux rest _ #[x, y] ?_
        rw [h1]
        have hy : rem - x = y := by omega
        simp [hy]
      · exact ih _ hrest
  unfold compositions
  exact hStep (List.range (rem + 1)) #[] hx

/-- Exact `d = 2` deep-site combinatorics on any `ResidualTarget D` with `m = 30, d = 2`:
both deep sites are adjacent, `1 ≤ deepDssCount D v`, `deepBranchCount D v = 1`, and
`deepDssCount D v + 2 = siteDegree D v`. -/
theorem d2_branch_and_dss_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : deepCount D = 2) :
    ∀ v ∈ DeepSites D, 1 ≤ deepDssCount D v ∧ deepBranchCount D v = 1 ∧
      deepDssCount D v + 2 = siteDegree D v := by
  intro v hv
  have hne_ex : ∃ w ∈ DeepSites D, w ≠ v := by
    have h2 : 1 < (DeepSites D).card := by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hd2]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    by_cases h : a = v
    · exact ⟨b, hb, fun hb' => hab (h.trans hb'.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨w, hw, hwv⟩ := hne_ex
  have hadj := d2_deepSites_adjacent_of_cover D hT hm30 hd2 hv hw hwv.symm
  have hdeepEq : DeepSites D = {v, w} :=
    (Finset.eq_of_subset_of_card_le
      (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hwv.symm, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hd2])).symm
  have hPart := deep_dss_run_n2_n3_on_cover D hv
  have hDdd0 : deepDddCount D v = 0 := by
    have hEmp := dddFaces_empty_of_deepCount_le_two D (by omega)
    unfold deepDddCount
    rw [hEmp, Finset.inter_empty, Finset.card_empty]
  have hBr1 : deepBranchCount D v = 1 := by
    have hpair_card : (Finset.univ.filter (fun f : D.Face => v ∈ f.val ∧ w ∈ f.val)).card = 2 :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
        D.normalizedCover
        ((mem_interiorSites_iff D v).mp (DeepSites_subset_interior D hv)) hadj
    have hEq : incidentFaces D v ∩ ddsFaces D =
        Finset.univ.filter (fun f : D.Face => v ∈ f.val ∧ w ∈ f.val) := by
      ext f; simp only [Finset.mem_inter, incidentFaces, actualDelaunayFaces, ddsFaces,
        Finset.mem_filter, Finset.mem_univ, true_and, hdeepEq]
      constructor
      · rintro ⟨hvf, hcard2⟩
        have hsub : f.val ∩ ({v, w} : Finset (Fin D.m)) ⊆ {v, w} := Finset.inter_subset_right
        have heq2 := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwv.symm, hcard2])
        have hwf : w ∈ f.val := (Finset.mem_inter.mp (by rw [heq2]; simp : w ∈ _)).1
        exact ⟨hvf, hwf⟩
      · rintro ⟨hvf, hwf⟩
        refine ⟨hvf, ?_⟩
        have heq2 : f.val ∩ ({v, w} : Finset (Fin D.m)) = {v, w} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [heq2, Finset.card_pair hwv.symm]
    have h2 : 2 * deepBranchCount D v = 2 := by
      have h1 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D v = 2 * deepBranchCount D v := hPart.1
      rw [← h1]; unfold DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount; rw [hEq, hpair_card]
    omega
  have hDegEq : deepDssCount D v + 2 = siteDegree D v := by
    have h := hPart.2.2.1; rw [hBr1, hDdd0] at h; omega
  have hTge1 : 1 ≤ deepDssCount D v := by
    have hdeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
    omega
  exact ⟨hTge1, hBr1, hDegEq⟩

/-- **Pure-Lean `intCore_domain` and `intCore_dddOpt` closure for all `4/4` `a = 1, useIc = 1` slices**
(`fd[214, 215, 216, 220]` — zero dependency on `FlowDuality.IntCore`!).
- `fd[214]` (`maxD4 = -1`): `hMaxD4One` is vacuous.
- `fd[216]` (`maxD4 = 0`): `hMaxD4One` is vacuous (`maxD4_zero_of_shard_and_cover` handles it).
- `fd[215, 220]` (`maxD4 = 1`): takes only `hMaxD4One` (already proved in
  `FlowDuality.IntCore.maxD4_one_d2_of_cover`). -/
theorem a1_d2_intCore_domain_and_dddOpt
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
    (ha1Sl : (bun.slices.getD si default).a = 1)
    (hIc : (materializeK4SliceCert env pi1 entries).useIntCore = true)
    (hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v)
    (hSumDssLe : ∀ (v0 v1 : Fin D.m), v0 ∈ DeepSites D → v1 ∈ DeepSites D → v0 ≠ v1 →
      deepDssCount D v0 + deepDssCount D v1 ≤ env.c.K - 1)
    (hMaxD4One : env.p.maxD4 = 1 → ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1)
    (hICRowMem : ∀ (t0 t1 : Nat),
      t0 ≤ t1 → t0 + t1 ≤ env.c.K - 1 →
      env.p.degDMin ≤ t0 + 2 → env.p.degDMin ≤ t1 + 2 →
      t0 + 2 ≤ env.p.degCap → t1 + 2 ≤ env.p.degCap →
      (env.p.maxD4 < 0 ∨ ((if t0 + 2 == 4 then 1 else 0) + (if t1 + 2 == 4 then 1 else 0) : Int) ≤ env.p.maxD4) →
      (⟨0, 0, #[t0, t1], #[1, 1], #[t0 + 2, t1 + 2],
        #[mkV1 tD (min (t0 + 2) env.p.degCap), mkV1 tD (min (t1 + 2) env.p.degCap)], #[]⟩ : ICRow)
        ∈ (enumerateIC env.p 0 (t0 + t1)).toList) :
    (∃ (r : ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
      r ∈ intCoreItems env ∧
      r.fv = (dddFaces D).card ∧
      r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
      (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
        r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
        r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
        r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
      r.dddFs.toList.map env.faceSlotOf =
        (dddFaces D).toList.map (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDddSlotOf D env)) ∧
    (∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  have hwfP := initSliceEnv_wf hcache hinit
  have hpEq := hwfP.2.2.2.2.1
  have hIcFields := initSliceEnv_ic_fields hinit
  have hUseIcSl : (bun.slices.getD si default).useIc = 1 := by
    have hIcEnv : env.c.useIc = true := hIc
    rw [hIcFields.1] at hIcEnv
    exact eq_of_beq hIcEnv
  have hPr := List.all_eq_true.mp a1_intCore4_profile_ok pi (List.mem_finRange pi)
  have hBi := (allIdx_iff _ _).mp hPr bi hbi
  simp only [Array.getElem?_eq_getElem hbi, Option.bind_some, hdB, hB] at hBi
  have hSlP := (allIdx_iff _ _).mp hBi si hsi
  unfold checkA1IntCore4Profile at hSlP
  simp only [ha1Sl, hUseIcSl, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSlP
  rcases hSlP with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk101, hd2Sl⟩, hfLo0⟩, hfHi0⟩, hicLe1⟩, hkOff1⟩, hsMin1Sl⟩, _⟩,
    hExclEmp⟩, _⟩, _⟩, hCases⟩
  have hd2Env : env.c.d = 2 := hwfP.2.2.2.2.2.2.2.2.1.trans hd2Sl
  have hfLoEnv : env.c.fLo = 0 := hwfP.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfLo0
  have hfHiEnv : env.c.fHi = 0 := hwfP.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfHi0
  have hDddEmp : dddFaces D = ∅ := dddFaces_empty_of_deepCount_le_two D (by
    rw [hMatch.d_eq]; change env.c.d ≤ 2; omega)
  have hD2 : deepCount D = 2 := hMatch.d_eq.trans hd2Env
  obtain ⟨u, v, huv, hDeepEq⟩ := Finset.card_eq_two.mp (by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD2])
  have huD : u ∈ DeepSites D := by rw [hDeepEq]; simp
  have hvD : v ∈ DeepSites D := by rw [hDeepEq]; simp
  let v0 := if deepDssCount D u ≤ deepDssCount D v then u else v
  let v1 := if deepDssCount D u ≤ deepDssCount D v then v else u
  have hv0D : v0 ∈ DeepSites D := by dsimp [v0]; split_ifs <;> assumption
  have hv1D : v1 ∈ DeepSites D := by dsimp [v1]; split_ifs <;> assumption
  have h01 : v0 ≠ v1 := by dsimp [v0, v1]; split_ifs; exact huv; exact huv.symm
  have htLe : deepDssCount D v0 ≤ deepDssCount D v1 := by dsimp [v0, v1]; split_ifs <;> omega
  have hInfo0 := d2_branch_and_dss_of_cover D hT hm30 hD2 v0 hv0D
  have hInfo1 := d2_branch_and_dss_of_cover D hT hm30 hD2 v1 hv1D
  have hMin0 : env.p.degDMin ≤ siteDegree D v0 := hDegMin v0 hv0D
  have hMin1 : env.p.degDMin ≤ siteDegree D v1 := hDegMin v1 hv1D
  have hSumLe : deepDssCount D v0 + deepDssCount D v1 ≤ env.c.K - 1 := hSumDssLe v0 v1 hv0D hv1D h01
  set t0 := deepDssCount D v0
  set t1 := deepDssCount D v1
  have hm0Eq : t0 + 2 = siteDegree D v0 := hInfo0.2.2
  have hm1Eq : t1 + 2 = siteDegree D v1 := hInfo1.2.2
  have hMdEq : env.p.maxD4 = (bun.slices.getD si default).maxD4 := congrArg (·.maxD4) hpEq
  have hD4Ok : env.p.maxD4 < 0 ∨
      ((if t0 + 2 == 4 then 1 else 0) + (if t1 + 2 == 4 then 1 else 0) : Int) ≤ env.p.maxD4 := by
    have hMdCases : (bun.slices.getD si default).maxD4 = -1 ∨
        (bun.slices.getD si default).maxD4 = 1 ∨
        (bun.slices.getD si default).maxD4 = 0 := by
      rcases hCases with ((⟨⟨⟨⟨_, _⟩, h⟩, _⟩, _⟩ | ⟨⟨⟨⟨_, _⟩, h⟩, _⟩, _⟩) | ⟨⟨⟨⟨_, _⟩, h⟩, _⟩, _⟩) | ⟨⟨⟨⟨_, _⟩, h⟩, _⟩, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    rcases hMdCases with hM | hM | hM
    · left; omega
    · right
      have hcnt := hMaxD4One (hMdEq.trans hM)
      have hEqD : DeepSites D = {v0, v1} := by
        dsimp [v0, v1]; split_ifs; exact hDeepEq; rw [hDeepEq, Finset.pair_comm]
      have hfilt : ((DeepSites D).filter fun w => siteDegree D w = 4).card =
          (if t0 + 2 == 4 then 1 else 0) + (if t1 + 2 == 4 then 1 else 0) := by
        rw [hEqD, Finset.filter_insert, Finset.filter_singleton]
        by_cases ha : siteDegree D v0 = 4 <;> by_cases hb : siteDegree D v1 = 4 <;>
          simp only [ha, hb, ↓reduceIte, Finset.card_insert_of_notMem, Finset.mem_singleton,
            h01, Finset.card_singleton, Finset.card_empty, not_false_eq_true] <;>
          (split_ifs <;> simp_all)
      rw [hMdEq, hM]
      exact_mod_cast (show (if t0 + 2 == 4 then 1 else 0) + (if t1 + 2 == 4 then 1 else 0) ≤ 1 by omega)
    · right
      have hcnt := maxD4_zero_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch
        hUseIcSl hM
      have hne0 : siteDegree D v0 ≠ 4 := fun h => by
        have hm : v0 ∈ (DeepSites D).filter fun w => siteDegree D w = 4 := Finset.mem_filter.mpr ⟨hv0D, h⟩
        rw [Finset.card_eq_zero.mp hcnt] at hm; exact Finset.notMem_empty v0 hm
      have hne1 : siteDegree D v1 ≠ 4 := fun h => by
        have hm : v1 ∈ (DeepSites D).filter fun w => siteDegree D w = 4 := Finset.mem_filter.mpr ⟨hv1D, h⟩
        rw [Finset.card_eq_zero.mp hcnt] at hm; exact Finset.notMem_empty v1 hm
      rw [hMdEq, hM]; simp [hm0Eq, hm1Eq, hne0, hne1]
  have hDegHi : siteDegree D v0 ≤ env.p.degCap ∧ siteDegree D v1 ≤ env.p.degCap := by
    have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
    have hne : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
      have hk := hwfP.1.kind_eq; rw [hwfP.2.1, hk101] at hk
      change env.knd ≠ .v4fCm4
      intro heq; rw [heq] at hk; cases hk
    have hBEq : D.B = (bun.slices.getD si default).B := by
      have h := hMatch.B_eq; simp only [hne, ↓reduceIte] at h
      exact h.symm.trans hwfP.2.2.2.2.2.2.1
    have hE1Eq : singleEarCount D = (bun.slices.getD si default).e1 := by
      have h := hMatch.e1_eq; simp only [hne, ↓reduceIte] at h
      exact h.trans hwfP.2.2.2.2.2.2.2.2.2.1
    have hE2Eq : quadCapCount D = 0 := hMatch.e2_eq.trans (by
      have hPr' := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision.a1FullProfile_of_loc hbi hdB hB hsi
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision.checkA1SliceFullProfile at hPr'
      have hna : ((bun.slices.getD si default).a != 1) = false := by rw [ha1Sl]; rfl
      simp only [hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPr'
      have hE20 : (bun.slices.getD si default).e2 = 0 :=
        hPr'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      change env.c.e2 = 0
      rw [hwfP.2.2.2.2.2.2.2.2.2.2.2.1, hE20])
    have hCapEq : env.p.degCap = (bun.slices.getD si default).degCap := congrArg (·.degCap) hpEq
    rcases hCases with ((⟨⟨⟨⟨hB17, hE0⟩, _⟩, _⟩, hC9⟩ | ⟨⟨⟨⟨hB17, hE1⟩, _⟩, _⟩, hC8⟩) |
        ⟨⟨⟨⟨hB17, hE2⟩, _⟩, _⟩, hC7⟩) | ⟨⟨⟨⟨hB18, hE0⟩, _⟩, _⟩, hC8⟩
    · rw [hCapEq, hC9]; exact ⟨hcap.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE0) v0 hv0D,
                               hcap.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE0) v1 hv1D⟩
    · rw [hCapEq, hC8]; exact ⟨hcap.2.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE1) v0 hv0D,
                               hcap.2.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE1) v1 hv1D⟩
    · rw [hCapEq, hC7]; exact ⟨hcap.2.2.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE2) v0 hv0D,
                               hcap.2.2.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE2) v1 hv1D⟩
    · rw [hCapEq, hC8]; exact ⟨hcap.2.2.2.2.2.2.1 (hBEq.trans hB18) hE2Eq (hE1Eq.trans hE0) v0 hv0D,
                               hcap.2.2.2.2.2.2.1 (hBEq.trans hB18) hE2Eq (hE1Eq.trans hE0) v1 hv1D⟩
  let r : ICRow :=
    ⟨0, 0, #[t0, t1], #[1, 1], #[t0 + 2, t1 + 2],
     #[mkV1 tD (min (t0 + 2) env.p.degCap), mkV1 tD (min (t1 + 2) env.p.degCap)], #[]⟩
  have hrMem : r ∈ intCoreItems env := by
    have hIcEnv : env.c.useIc = true := hIc
    have hpIcLe : env.p.icLe = 1 := by rw [hpEq]; exact hicLe1
    have hcKOff : env.c.kOff = 1 := hIcFields.2.trans hkOff1
    unfold intCoreItems
    simp only [hIcEnv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hfLoEnv, hfHiEnv, hpIcLe, beq_self_eq_true, List.mem_flatMap, List.mem_range]
    refine ⟨0, by omega, t0 + t1, by simp [hcKOff]; omega, ?_⟩
    exact hICRowMem t0 t1 htLe hSumLe (hm0Eq ▸ hMin0) (hm1Eq ▸ hMin1)
      (hm0Eq ▸ hDegHi.1) (hm1Eq ▸ hDegHi.2) hD4Ok
  have hEqDv : DeepSites D = {v0, v1} := by
    dsimp [v0, v1]; split_ifs; exact hDeepEq; rw [hDeepEq, Finset.pair_comm]
  let eFin2 : Fin 2 ≃ DeepSites D := {
    toFun := fun i => if i.val = 0 then ⟨v0, hv0D⟩ else ⟨v1, hv1D⟩
    invFun := fun w => if w.val = v0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    left_inv := fun i => by fin_cases i <;> simp [h01.symm]
    right_inv := fun w => by
      have hw' : w.val = v0 ∨ w.val = v1 := by
        have hwM : w.val ∈ ({v0, v1} : Finset (Fin D.m)) := hEqDv ▸ w.property
        exact (Finset.mem_insert.mp hwM).imp id Finset.mem_singleton.mp
      rcases hw' with h | h
      · apply Subtype.ext; simp [h]
      · apply Subtype.ext; simp [h, h01.symm]
  }
  let eCast : Fin (materializeK4SliceCert env pi1 entries).d ≃ Fin 2 := {
    toFun := fun i => ⟨i.val, by have := i.isLt; change i.val < env.c.d at this; omega⟩
    invFun := fun i => ⟨i.val, by have := i.isLt; change i.val < env.c.d; omega⟩
    left_inv := fun _ => Fin.ext rfl
    right_inv := fun _ => Fin.ext rfl
  }
  refine ⟨⟨r, eCast.trans eFin2, hrMem, ?_, ?_, ?_, ?_⟩,
    fun f hf => by rw [hDddEmp] at hf; exact (Finset.notMem_empty f hf).elim⟩
  · change 0 = (dddFaces D).card; rw [hDddEmp, Finset.card_empty]
  · have hExEmp : (bun.slices.getD si default).exclCore = #[] := by
      generalize (bun.slices.getD si default).exclCore = ex at hExclEmp ⊢
      rcases ex with ⟨l⟩
      cases l
      · rfl
      · simp [Array.isEmpty] at hExclEmp
    have : (materializeK4SliceCert env pi1 entries).exclCoreTuples = [] := by
      change decodeExclCoreTuples env.c.d env.sl.exclCore = []
      rw [hwfP.2.2.1, hExEmp]; rfl
    rw [this]; exact List.not_mem_nil
  · intro i
    have hi : i.val = 0 ∨ i.val = 1 := by
      have hlt : i.val < (materializeK4SliceCert env pi1 entries).d := i.isLt
      change i.val < env.c.d at hlt; omega
    have hVk : ∀ w ∈ DeepSites D,
        onlineDeepVKeyOf D env.p env.c.d w = mkV1 tD (min (siteDegree D w) env.p.degCap) := by
      intro w hw
      have hpart := deep_dss_run_n2_n3_on_cover D hw
      have hb1 : 0 < deepBranchCount D w := by
        rw [(d2_branch_and_dss_of_cover D hT hm30 hD2 w hw).2.1]; decide
      unfold onlineDeepVKeyOf
      rw [ite_eq_left (Or.inr hb1), ← hpart.2.2.1]
    rcases hi with h0 | h1
    · have hei : ((eCast.trans eFin2) i).val = v0 := by simp [eCast, eFin2, h0]
      rw [hei, hVk v0 hv0D, ← hm0Eq]; simp [r, h0, t0, hInfo0.2.1]
    · have hei : ((eCast.trans eFin2) i).val = v1 := by simp [eCast, eFin2, h1]
      rw [hei, hVk v1 hv1D, ← hm1Eq]; simp [r, h1, t1, hInfo1.2.1]
  · change (#[] : Array _).toList.map env.faceSlotOf = (dddFaces D).toList.map _
    rw [hDddEmp]; simp

/-! ## Section 4: `d = 1, kind = 103` Degree Bounds (`fd[196][5,6], fd[197][3], fd[199][3]`) -/

/-- **Unconditional `fd[196][5]` (`BFull = 18, e1 ≤ 1, e2 = 0, d = 1`) degree bounds**:
`5 ≤ siteDegree D v ≤ 8` for every `v ∈ DeepSites D`. -/
theorem a1_d1_kind103_fd196_5_deg_bounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB18 : D.B = 18) (hd1 : deepCount D = 1) (he2 : quadCapCount D = 0)
    (he1 : singleEarCount D ≤ 1) :
    ∀ v ∈ DeepSites D, 5 ≤ siteDegree D v ∧ siteDegree D v ≤ 8 := by
  intro v hv
  have hlo := one_deep_site_degree_ge_five D hT hd1 hv
  have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
  have hhi : siteDegree D v ≤ 8 := by
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 by omega) with h0 | h1
    · exact hcap.2.2.2.2.2.2.1 hB18 he2 h0 v hv
    · exact hcap.2.2.2.2.2.2.2 hB18 he2 h1 v hv
  exact ⟨hlo, hhi⟩

/-- **Unconditional `siteDegree D v ≤ 9` on `fd[197][3]`** (`BFull = 17, singleEarCount D ≤ 1`). -/
theorem a1_d1_fd197_3_deg_le_nine
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (he1 : singleEarCount D ≤ 1) :
    ∀ v ∈ DeepSites D, siteDegree D v ≤ 9 := by
  intro v hv
  have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
  rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 by omega) with h0 | h1
  · exact hcap.2.2.2.1 hB17 h0 v hv
  · exact (hcap.2.2.2.2.1 hB17 h1 v hv).trans (by decide)

/-- Helper: `ownerStep D i a ≠ ownerStep D j a` whenever `i ≠ j` and `i, j < D.B`. -/
private lemma ownerStep_ne_of_lt {D : RadialStrictVoronoiCover 30 radius}
    (a : Fin D.B) {i j : ℕ} (hi : i < D.B) (hj : j < D.B) (hij : i ≠ j) :
    ownerStep D i a ≠ ownerStep D j a := by
  intro h
  have hv := congrArg Fin.val h; simp only [ownerStep_val] at hv
  have hmod : ∀ x < D.B, (a.val + x) % D.B = if a.val + x < D.B then a.val + x else a.val + x - D.B := by
    intro x hx; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hmodEq : (a.val + x) % D.B = a.val + x - D.B := by
        calc (a.val + x) % D.B
            = ((a.val + x - D.B) + D.B) % D.B := by congr 1; omega
          _ = (a.val + x - D.B) % D.B := Nat.add_mod_right _ _
          _ = a.val + x - D.B := Nat.mod_eq_of_lt (by omega)
      exact hmodEq
  rw [hmod i hi, hmod j hj] at hv; split_ifs at hv <;> omega

/-- Helper: on a `B = 17, e2 = 0` cover with `singleEarCount D ≤ 1` (or `singleEarCount D = 2`
where one ear `kL` has both `boundaryPrev kL` and `next kL` incident to non-boundary faces),
any non-edge `OO` Voronoi chord `{o_{k1}, o_{k2}}` is the exact chord of a single ear `ke`. -/
private theorem b17_oo_chord_is_singleEar
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hB17 : D.B = 17) (he2 : quadCapCount D = 0)
    (hEarGuard : singleEarCount D ≤ 1 ∨
      ∃ kL ∈ singleEarIndices D,
        (∃ f : D.Face, D.boundary.owner (boundaryPrev D kL) ∈ f.val ∧ ¬ f.val ⊆ BoundarySites D) ∧
        (∃ f : D.Face, D.boundary.owner (D.boundary.next kL) ∈ f.val ∧ ¬ f.val ⊆ BoundarySites D) ∧
        singleEarCount D ≤ 2)
    {k1 k2 : Fin D.B}
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k1) (D.boundary.owner k2))
    (hNotNext : k2 ≠ D.boundary.next k1 ∧ k1 ≠ D.boundary.next k2) :
    ∃ ke : Fin D.B, isSingleEar D ke ∧
      ({D.boundary.owner k1, D.boundary.owner k2} : Finset (Fin D.m)) =
        {D.boundary.owner (boundaryPrev D ke), D.boundary.owner (D.boundary.next ke)} := by
  have hClean := cleanSingleEarLayout_of_cover D hT he2
  have h7 := seven_le_boundary D
  have hne : k1 ≠ k2 := fun h => hadj.1 (congrArg D.boundary.owner h)
  let r := (k2.val + D.B - k1.val) % D.B
  have hr_lt : r < D.B := Nat.mod_lt _ D.boundary.count_pos
  have hstep_r : ownerStep D r k1 = k2 := by
    apply Fin.ext; rw [ownerStep_val]
    have ha := k1.isLt; have hb := k2.isLt
    dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k1.val + (k2.val + D.B - k1.val) = k2.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hr_ne0 : r ≠ 0 := fun h0 => hne (by rw [h0] at hstep_r; exact hstep_r)
  have hr_ne1 : r ≠ 1 := fun h1 => hNotNext.1 (by rw [h1] at hstep_r; exact hstep_r.symm)
  have hr_neB1 : r ≠ D.B - 1 := fun hB1 => by
    apply hNotNext.2
    have hnext : D.boundary.next k2 = ownerStep D D.B k1 := by
      rw [← hstep_r, hB1]
      have hs := (Function.iterate_succ_apply' D.boundary.next (D.B - 1) k1).symm
      rwa [show (D.B - 1).succ = D.B by omega] at hs
    rw [hnext]; apply Fin.ext
    rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
  have hadj_r : VoronoiAdjacent D.center (D.boundary.owner k1) (D.boundary.owner (ownerStep D r k1)) := by
    rwa [hstep_r]
  have hsp := oo_chord_short_span_le D hT k1 (by omega) hr_lt hadj_r
  have hNoQuad : ∀ k : Fin D.B, ¬ isQuadCap D k := fun k hk => by
    have := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    change 0 < quadCapCount D at this; omega
  have hSpan2 : ∀ (a : Fin D.B) (rr : ℕ), 2 ≤ rr → rr ≤ 3 →
      VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D rr a)) →
      ∃ ke : Fin D.B, isSingleEar D ke ∧
        ({D.boundary.owner a, D.boundary.owner (ownerStep D rr a)} : Finset (Fin D.m)) =
          {D.boundary.owner (boundaryPrev D ke), D.boundary.owner (D.boundary.next ke)} := by
    intro a rr h2 h3 hAdjA
    obtain ⟨S, hPure, hArcIn, _, hIncMid, _, _⟩ :=
      oo_chord_insideSites_empty D hT a h2 (by omega) hAdjA
    rcases (show rr = 2 ∨ rr = 3 by omega) with rfl | rfl
    · let ke := ownerStep D 1 a
      have hprev : boundaryPrev D ke = a := by
        rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D a
      have hnext : D.boundary.next ke = ownerStep D 2 a := rfl
      have hF0 : boundaryEdgeFace D a ∈ S := hArcIn ⟨0, by decide⟩
      have hF1 : boundaryEdgeFace D ke ∈ S := hArcIn ⟨1, by decide⟩
      have hraw : isRawOOOEars D ke := by
        unfold isRawOOOEars; rw [hprev]
        have hB7 : 7 ≤ D.boundary.count := h7
        have hne_1 : D.boundary.owner a ≠ D.boundary.owner ke :=
          D.boundary.neighbor_labels_ne (by omega) a
        have hne_12 : D.boundary.owner ke ≠ D.boundary.owner (ownerStep D 2 a) :=
          D.boundary.neighbor_labels_ne (by omega) ke
        have hke_next : D.boundary.next a = ke := rfl
        have hke2_next : D.boundary.next ke = ownerStep D 2 a := rfl
        obtain ⟨fT, hfT⟩ := three_cycle_is_face D
          (adjacent_of_face D (boundaryEdgeFace D a) hne_1
            (by rw [boundaryEdgeFace_val]; simp)
            (by rw [boundaryEdgeFace_val, hke_next]; simp))
          (adjacent_of_face D (boundaryEdgeFace D ke) hne_12
            (by rw [boundaryEdgeFace_val]; simp)
            (by rw [boundaryEdgeFace_val, hke2_next]; simp))
          hAdjA.symm
        have hEq0 : fT = boundaryEdgeFace D a :=
          boundaryEdgeFace_unique D a (by rw [hfT]; simp) (by rw [hfT, hke_next]; simp)
        have hEq1 : fT = boundaryEdgeFace D ke :=
          boundaryEdgeFace_unique D ke (by rw [hfT]; simp) (by rw [hfT, hke2_next]; simp)
        exact hEq0.symm.trans hEq1
      exact ⟨ke, ⟨hraw, hNoQuad ke⟩, by rw [hprev, hnext]⟩
    · -- `rr = 3`: `a, a+1, a+2` are 3 distinct elements of `oooBoundaryEdges D = biUnion earOwnedEdges`.
      exfalso
      have hB7 : 7 ≤ D.B := h7
      have hInOOO : ∀ t : Fin 3, ownerStep D t.val a ∈ oooBoundaryEdges D := fun t => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact hPure _ (hArcIn t) (boundaryEdgeApex_spec D (ownerStep D t.val a)).1
      have h3Distinct : ({a, ownerStep D 1 a, ownerStep D 2 a} : Finset (Fin D.B)).card = 3 := by
        have h01 : a ≠ ownerStep D 1 a := ownerStep_ne_of_lt a (i := 0) (j := 1) (by omega) (by omega) (by decide)
        have h02 : a ≠ ownerStep D 2 a := ownerStep_ne_of_lt a (i := 0) (j := 2) (by omega) (by omega) (by decide)
        have h12 : ownerStep D 1 a ≠ ownerStep D 2 a := ownerStep_ne_of_lt a (i := 1) (j := 2) (by omega) (by omega) (by decide)
        simp [h01, h02, h12]
      have hSubOOO : ({a, ownerStep D 1 a, ownerStep D 2 a} : Finset (Fin D.B)) ⊆ oooBoundaryEdges D := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hInOOO ⟨0, by decide⟩
        · exact hInOOO ⟨1, by decide⟩
        · exact hInOOO ⟨2, by decide⟩
      rcases hEarGuard with hle1 | ⟨kL, hkLMem, ⟨fLP, hfLPm, hfLPn⟩, ⟨fLN, hfLNm, hfLNn⟩, hCard2⟩
      · have hCardOOO : (oooBoundaryEdges D).card ≤ 2 * singleEarCount D := by
          rw [hClean.1]
          calc ((singleEarIndices D).biUnion (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D)).card
              ≤ ∑ k ∈ singleEarIndices D, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D k).card :=
                Finset.card_biUnion_le
            _ = ∑ _ ∈ singleEarIndices D, 2 := Finset.sum_congr rfl fun k hk => by
                rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges_card,
                  ite_eq_right (Finset.mem_filter.mp hk).2.2]
            _ = 2 * singleEarCount D := by simp [singleEarCount, mul_comm]
        have := Finset.card_le_card hSubOOO; omega
      · -- `kL`'s `prev` and `next` both touch non-boundary faces, so neither lies in `{a+1, a+2}`.
        have hNotMid : ∀ z : Fin D.B,
            (∃ f : D.Face, D.boundary.owner z ∈ f.val ∧ ¬ f.val ⊆ BoundarySites D) →
            z ≠ ownerStep D 1 a ∧ z ≠ ownerStep D 2 a := by
          rintro z ⟨f, hfM, hfN⟩
          exact ⟨fun h => hfN (hPure f (hIncMid ⟨0, by decide⟩ f (h ▸ hfM))),
                 fun h => hfN (hPure f (hIncMid ⟨1, by decide⟩ f (h ▸ hfM)))⟩
        have hPNot := hNotMid (boundaryPrev D kL) ⟨fLP, hfLPm, hfLPn⟩
        have hNNot := hNotMid (D.boundary.next kL) ⟨fLN, hfLNm, hfLNn⟩
        have hOwnL : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D kL = {boundaryPrev D kL, kL} := by
          have hnQ : ¬ isQuadCap D kL := (Finset.mem_filter.mp hkLMem).2.2
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges isQuadCap at *
          have h1 : ¬ isForwardQuadCap D kL := fun h => hnQ (Or.inl h)
          have h2 : ¬ isBackwardQuadCap D kL := fun h => hnQ (Or.inr h)
          simp [h1, h2]
        have hNextOfPrev : ∀ z : Fin D.B, D.boundary.next (boundaryPrev D z) = z := fun z => by
          rw [boundaryPrev_eq_ownerPrev]; exact ownerNext_ownerPrev D z
        -- Check whether `prev kL` or `kL` lies in `{a, a+1, a+2}`: EVERY case contradicts `hPNot`/`hNNot`.
        have hLDisj : Disjoint (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D kL)
            {a, ownerStep D 1 a, ownerStep D 2 a} := by
          rw [hOwnL, Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with hzP | hzK
          · rw [hzP] at hz2
            rcases hz2 with hpA | hp1 | hp2
            · have hn2 : D.boundary.next kL = ownerStep D 2 a := by
                have h1 := hNextOfPrev kL; rw [hpA] at h1
                rw [← h1]; rfl
              exact hNNot.2 hn2
            · exact hPNot.1 hp1
            · exact hPNot.2 hp2
          · rw [hzK] at hz2
            rcases hz2 with hkA | hk1 | hk2
            · have hn1 : D.boundary.next kL = ownerStep D 1 a := by rw [hkA]; rfl
              exact hNNot.1 hn1
            · have hn2 : D.boundary.next kL = ownerStep D 2 a := by rw [hk1]; rfl
              exact hNNot.2 hn2
            · have hp1 : boundaryPrev D kL = ownerStep D 1 a := by
                rw [hk2, boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D (ownerStep D 1 a)
              exact hPNot.1 hp1
        -- So `{a, a+1, a+2}` is covered solely by `(singleEarIndices D).erase kL`, which has card `≤ 1`.
        have hSubEr : ({a, ownerStep D 1 a, ownerStep D 2 a} : Finset (Fin D.B)) ⊆
            ((singleEarIndices D).erase kL).biUnion (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D) := by
          intro z hz
          have hm := hClean.1 ▸ hSubOOO hz
          obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hm
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨fun hEq => ?_, hk⟩, hzk⟩
          subst hEq; exact Finset.disjoint_left.mp hLDisj hzk hz
        have hLe2 : (((singleEarIndices D).erase kL).biUnion (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D)).card ≤ 2 := by
          calc _ ≤ ∑ k ∈ (singleEarIndices D).erase kL, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D k).card :=
                Finset.card_biUnion_le
            _ = ∑ _ ∈ (singleEarIndices D).erase kL, 2 := Finset.sum_congr rfl fun k hk => by
                rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges_card,
                  ite_eq_right (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2.2]
            _ = 2 * ((singleEarIndices D).erase kL).card := by simp [mul_comm]
            _ ≤ 2 := by rw [Finset.card_erase_of_mem hkLMem]; change 2 * (singleEarCount D - 1) ≤ 2; omega
        have := Finset.card_le_card hSubEr; omega
  by_cases hle : r ≤ D.B - r
  · obtain ⟨ke, hkeE, hEq⟩ := hSpan2 k1 r (by omega) (by omega) hadj_r
    exact ⟨ke, hkeE, by rwa [hstep_r] at hEq⟩
  · have hstep_b : ownerStep D (D.B - r) k2 = k1 := by
      rw [← hstep_r]; apply Fin.ext
      rw [ownerStep_val, ownerStep_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k1.val + r + (D.B - r) = k1.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
    have hadj_rev : VoronoiAdjacent D.center (D.boundary.owner k2)
        (D.boundary.owner (ownerStep D (D.B - r) k2)) := by rw [hstep_b]; exact hadj.symm
    obtain ⟨ke, hkeE, hEq⟩ := hSpan2 k2 (D.B - r) (by omega) (by omega) hadj_rev
    rw [hstep_b, Finset.pair_comm] at hEq
    exact ⟨ke, hkeE, hEq⟩

/-- Helper: in `PhysicalLeaf3Step lf`, no `w ∉ {lf.p, lf.x, o0..o3}` is adjacent to both endpoints
of an internal ear chord `{prev, next}` whose `boundaryEdgeFace D kL ∈ lf.faces`. -/
private theorem leaf3Step_ear_chord_no_ext_nbr
    (D : RadialStrictVoronoiCover 30 radius)
    (lf : PhysicalLeaf3Step D) (kL : Fin D.B) (hkLEar : isSingleEar D kL)
    (hEP : (boundaryPrev D kL = lf.k0 ∧ D.boundary.next kL = ownerStep D 2 lf.k0) ∨
           (boundaryPrev D kL = ownerStep D 1 lf.k0 ∧ D.boundary.next kL = ownerStep D 3 lf.k0))
    (hfMem : boundaryEdgeFace D kL ∈ lf.faces)
    {w : Fin D.m} (hwInt : w ∈ D.interiorSites) (hwNeP : w ≠ lf.p) (hwNeX : w ≠ lf.x)
    (hP1 : VoronoiAdjacent D.center w (D.boundary.owner (boundaryPrev D kL)))
    (hP2 : VoronoiAdjacent D.center w (D.boundary.owner (D.boundary.next kL))) : False := by
  have h7 : 7 ≤ D.B := seven_le_boundary D
  have h7c : 7 ≤ D.boundary.count := h7
  let oP := D.boundary.owner (boundaryPrev D kL)
  let oN := D.boundary.owner (D.boundary.next kL)
  let oK := D.boundary.owner kL
  have hnePN : oP ≠ oN := fun heq => by
    have hi := D.owner_injective heq
    rcases hEP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hi
      exact ownerStep_ne_of_lt lf.k0 (i := 0) (j := 2) (by omega) (by omega) (by decide) hi
    · rw [h1, h2] at hi
      exact ownerStep_ne_of_lt lf.k0 (i := 1) (j := 3) (by omega) (by omega) (by decide) hi
  have hraw := hkLEar.1
  unfold isRawOOOEars at hraw
  have hfE_val : (boundaryEdgeFace D kL).val = {oK, oN, oP} := by
    have hmP : oP ∈ (boundaryEdgeFace D kL).val := by
      rw [← hraw, boundaryEdgeFace_val]; simp [oP]
    have hmK : oK ∈ (boundaryEdgeFace D kL).val := by
      rw [boundaryEdgeFace_val]; simp [oK]
    have hmN : oN ∈ (boundaryEdgeFace D kL).val := by
      rw [boundaryEdgeFace_val]; simp [oN]
    have hneKP : oK ≠ oP := fun h => by
      have hi := D.owner_injective h
      rw [boundaryPrev_eq_ownerPrev] at hi
      have h1 := congrArg D.boundary.next hi
      rw [ownerNext_ownerPrev D kL] at h1
      exact D.boundary.neighbor_labels_ne (by omega) kL (congrArg D.boundary.owner h1.symm)
    have hneKN : oK ≠ oN := D.boundary.neighbor_labels_ne (by omega) kL
    have hsub : ({oK, oN, oP} : Finset (Fin D.m)) ⊆ (boundaryEdgeFace D kL).val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [show ({oK, oN, oP} : Finset _).card = 3 by simp [hneKN, hneKP, hnePN.symm]]
      exact (boundaryEdgeFace D kL).card.le)).symm
  have hChordAdj : VoronoiAdjacent D.center oP oN :=
    adjacent_of_face D (boundaryEdgeFace D kL) hnePN
      (by rw [hfE_val]; simp) (by rw [hfE_val]; simp)
  obtain ⟨fW, hfW⟩ := three_cycle_is_face D hP1 hChordAdj hP2.symm
  have hfW_ne : fW ≠ boundaryEdgeFace D kL := fun heq => by
    have hwIn : w ∈ (boundaryEdgeFace D kL).val := by rw [← heq, hfW]; simp
    rw [hfE_val] at hwIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hwIn
    rcases hwIn with h | h | h <;> exact (mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)
  -- In `boundaryEdgeFace D kL`, the boundary edge `(oK, oN)` determines `(oN, oP) ∈ directedEdges`,
  -- so `(oP, oN)` cannot be in `directedBoundaryOf D lf.faces` (by `lf.hDir`), forcing a face `fO ∈ lf.faces`
  -- with `(oP, oN) ∈ directedEdges fO` — hence `fW = fO ∈ lf.faces`.
  have hDirE : (oN, oP) ∈ directedEdges (positiveTriangle (boundaryEdgeFace D kL)) := by
    have hDirKN : (oK, oN) ∈ directedEdges (positiveTriangle (boundaryEdgeFace D kL)) := by
      rw [boundaryEdgeFace_directedEdges D kL]; simp [oK, oN]
    have hnePK : oP ≠ oK := fun h => by
      have hi := D.owner_injective h
      rw [boundaryPrev_eq_ownerPrev] at hi
      have h1 := congrArg D.boundary.next hi
      rw [ownerNext_ownerPrev D kL] at h1
      exact D.boundary.neighbor_labels_ne (by omega) kL (congrArg D.boundary.owner h1)
    have hAll := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge
      hnePK hnePN hfE_val hDirKN
    rw [hAll]; simp
  have hNotBnd : (oN, oP) ∉ directedBoundaryOf D lf.faces := by
    rw [lf.hDir]
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    have hPneP : oP ≠ lf.p := fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary _)
    have hNneP : oN ≠ lf.p := fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary _)
    rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · rcases hEP with ⟨_, ep2⟩ | ⟨_, ep2⟩
      · exact ownerStep_ne_of_lt lf.k0 (i := 2) (j := 0) (by omega) (by omega) (by decide) (ep2 ▸ D.owner_injective h1)
      · exact ownerStep_ne_of_lt lf.k0 (i := 3) (j := 0) (by omega) (by omega) (by decide) (ep2 ▸ D.owner_injective h1)
    · rcases hEP with ⟨_, ep2⟩ | ⟨_, ep2⟩
      · exact ownerStep_ne_of_lt lf.k0 (i := 2) (j := 1) (by omega) (by omega) (by decide) (ep2 ▸ D.owner_injective h1)
      · exact ownerStep_ne_of_lt lf.k0 (i := 3) (j := 1) (by omega) (by omega) (by decide) (ep2 ▸ D.owner_injective h1)
    · rcases hEP with ⟨ep1, _⟩ | ⟨ep1, _⟩
      · have hi := D.owner_injective h2; rw [ep1] at hi
        exact ownerStep_ne_of_lt lf.k0 (i := 0) (j := 3) (by omega) (by omega) (by decide) hi
      · have hi := D.owner_injective h2; rw [ep1] at hi
        exact ownerStep_ne_of_lt lf.k0 (i := 1) (j := 3) (by omega) (by omega) (by decide) hi
    · exact hPneP h2
    · exact hNneP h1
  -- Since `(oN, oP) ∈ directedEdges (boundaryEdgeFace D kL)` with `boundaryEdgeFace D kL ∈ lf.faces`
  -- and `(oN, oP) ∉ directedBoundaryOf D lf.faces`, there exists `fO ∈ lf.faces` with `(oP, oN) ∈ directedEdges fO`.
  have hExO : ∃ fO ∈ lf.faces, (oP, oN) ∈ directedEdges (positiveTriangle fO) := by
    by_contra hno; push Not at hno
    apply hNotBnd
    unfold directedBoundaryOf DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D kL, hfMem, hDirE⟩, ?_⟩
    intro hrev
    obtain ⟨fO, hfO, hdirO⟩ := Finset.mem_biUnion.mp hrev
    exact hno fO hfO hdirO
  obtain ⟨fO, hfOMem, hfODir⟩ := hExO
  have hfW_rev : (oP, oN) ∈ directedEdges (positiveTriangle fW) := by
    have hvW : (positiveTriangle fW).vertices = fW.val :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices fW
    have hDirW : (oP, oN) ∈ directedEdges (positiveTriangle fW) ∨
        (oN, oP) ∈ directedEdges (positiveTriangle fW) :=
      (directed_or_swap_iff _ (positiveTriangle fW)
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover fW)
        oP oN).mpr ⟨hnePN, by rw [hvW, hfW]; simp [oP], by rw [hvW, hfW]; simp [oN]⟩
    rcases hDirW with h1 | h2
    · exact h1
    · exact (hfW_ne (directed_edge_unique D.normalizedCover fW (boundaryEdgeFace D kL) (oN, oP) h2 hDirE)).elim
  have hfW_eq : fW = fO := directed_edge_unique D.normalizedCover fW fO (oP, oN) hfW_rev hfODir
  have hwIn := lf.hSub fW (hfW_eq ▸ hfOMem) (show w ∈ fW.val by rw [hfW]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwIn
  rcases hwIn with h | h | h | h | h | h
  · exact hwNeP h
  · exact hwNeX h
  · exact (mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)
  · exact (mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)
  · exact (mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)
  · exact (mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)

/-- Helper: on a `B = 17, e2 = 0, a = 1` cover with at most `1` non-leaf single ear,
every `w ∈ pureShellSites D \ {x}` has at least `2` interior neighbors. -/
private theorem pureShell_ne_leaf_neighbors_interior_ge_two_of_le_one_other_ear
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hB17 : D.B = 17) (he2 : quadCapCount D = 0)
    (hEarGuard : singleEarCount D ≤ 1 ∨
      ∃ kL ∈ singleEarIndices D,
        (∃ f : D.Face, D.boundary.owner (boundaryPrev D kL) ∈ f.val ∧ ¬ f.val ⊆ BoundarySites D) ∧
        (∃ f : D.Face, D.boundary.owner (D.boundary.next kL) ∈ f.val ∧ ¬ f.val ⊆ BoundarySites D) ∧
        singleEarCount D ≤ 2)
    {x : Fin D.m} (hxEq : attachedLeafSites D = {x})
    (hAtMostOneOther : ∃ kOpt : Option (Fin D.B),
      ∀ k : Fin D.B, isSingleEar D k →
        ∀ w ∈ pureShellSites D, w ≠ x →
        D.boundary.owner (boundaryPrev D k) ∈ neighbors D.center w →
        D.boundary.owner (D.boundary.next k) ∈ neighbors D.center w →
        kOpt = some k)
    {w : Fin D.m} (hw : w ∈ pureShellSites D) (hwx : w ≠ x) :
    2 ≤ (neighbors D.center w ∩ D.interiorSites).card := by
  have hwSh : w ∈ ShellSites D := (Finset.mem_filter.mp hw).1
  have hwInt : w ∈ D.interiorSites := ShellSites_subset_interior D hwSh
  by_contra hlt2; push Not at hlt2
  by_cases hf0 : fanDegree D w = 0
  · have hwNb := (mem_interiorSites_iff D w).mp hwInt
    let k := (neighbors D.center w).card
    have hk4 : 4 ≤ k := interior_degree_ge_four D hwInt
    obtain ⟨nbr, F, hcyc⟩ :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hwNb (k := k) rfl
    have hverts (i : Fin k) :
        (F i).val.val = {w, (nbr i).val, (nbr (finRotate k i)).val} := by
      rw [(hcyc i).2,
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
          D.normalizedCover hwNb (nbr i)).complete_faces, (hcyc i).1]
    have hnbr_inj : Function.Injective nbr := fun i j hij =>
      F.injective (by rw [(hcyc i).2, (hcyc j).2, hij])
    have hnbr_surj : Function.Surjective nbr := by
      have hcard : Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center w) = k := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_neighbors.symm)),
          Fintype.card_coe]
      exact ((Fintype.bijective_iff_injective_and_card nbr).mpr
        ⟨hnbr_inj, by rw [Fintype.card_fin, hcard]⟩).2
    have hrot_step : ∀ a : Fin k, (finRotate k a).val = (a.val + 1) % k := by
      intro a
      match k, a with
      | 0, a => exact a.elim0
      | n + 1, a =>
        rw [finRotate_apply]
        change (a + 1).val = (a.val + 1) % (n + 1)
        rw [Fin.val_add]; simp
    -- Since `(neighbors w ∩ interior).card ≤ 1` and `k ≥ 4`, at most 1 index `i` is non-boundary,
    -- so at least `k - 2 ≥ 2` indices `a` have BOTH `nbr a, nbr (finRotate k a) ∈ BoundarySites D`.
    let ISet := Finset.univ.filter fun i : Fin k => (nbr i).val ∈ D.interiorSites
    have hIcard : ISet.card ≤ 1 := by
      have hEqI : ISet.image (fun i => (nbr i).val) = neighbors D.center w ∩ D.interiorSites := by
        ext u; simp only [ISet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, mem_neighbors]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨(nbr i).property, hi⟩
        · rintro ⟨hadj, huI⟩; obtain ⟨i, hi⟩ := hnbr_surj ⟨u, hadj⟩
          exact ⟨i, by rw [congrArg Subtype.val hi]; exact huI, congrArg Subtype.val hi⟩
      rw [← hEqI, Finset.card_image_of_injective _ (fun i j h => hnbr_inj (Subtype.ext h))] at hlt2
      omega
    let Bad := ISet ∪ ISet.image (finRotate k).symm
    have hBadCard : Bad.card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by rw [Finset.card_image_of_injective _ (finRotate k).symm.injective]; omega)
    have hGoodCard : 2 ≤ (Finset.univ \ Bad).card := by
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad)
      rw [Finset.card_fin] at hcard; omega
    obtain ⟨a1, ha1, a2, ha2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ Bad).card)
    have hBndOfNotBad : ∀ a ∈ Finset.univ \ Bad,
        (nbr a).val ∈ BoundarySites D ∧ (nbr (finRotate k a)).val ∈ BoundarySites D := by
      intro a ha
      have hna : a ∉ Bad := (Finset.mem_sdiff.mp ha).2
      have h1 : (nbr a).val ∉ D.interiorSites := fun hi =>
        hna (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hi⟩))
      have h2 : (nbr (finRotate k a)).val ∉ D.interiorSites := fun hi =>
        hna (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨finRotate k a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, (finRotate k).symm_apply_apply a⟩))
      constructor
      · rcases site_trichotomy D (nbr a).val with hb | hs | hd
        · exact hb
        · exact (h1 (ShellSites_subset_interior D hs)).elim
        · exact (h1 (DeepSites_subset_interior D hd)).elim
      · rcases site_trichotomy D (nbr (finRotate k a)).val with hb | hs | hd
        · exact hb
        · exact (h2 (ShellSites_subset_interior D hs)).elim
        · exact (h2 (DeepSites_subset_interior D hd)).elim
    obtain ⟨hb1, hb1'⟩ := hBndOfNotBad a1 ha1
    obtain ⟨hb2, hb2'⟩ := hBndOfNotBad a2 ha2
    have hChordOfBndPair : ∀ (a : Fin k),
        (nbr a).val ∈ BoundarySites D → (nbr (finRotate k a)).val ∈ BoundarySites D →
        ∃ ke : Fin D.B, isSingleEar D ke ∧
          ({(nbr a).val, (nbr (finRotate k a)).val} : Finset (Fin D.m)) =
            {D.boundary.owner (boundaryPrev D ke), D.boundary.owner (D.boundary.next ke)} := by
      intro a hbA hbB
      obtain ⟨k1, hk1⟩ := (mem_BoundarySites_iff D _).mp hbA
      obtain ⟨k2, hk2⟩ := (mem_BoundarySites_iff D _).mp hbB
      have hne12' : (nbr a).val ≠ (nbr (finRotate k a)).val := fun h => by
        have hEq := hnbr_inj (Subtype.ext h)
        have hv := hrot_step a; rw [← hEq] at hv
        have := a.isLt
        by_cases h1 : a.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show a.val + 1 = k by omega, Nat.mod_self] at hv; omega
      have h1f : (nbr a).val ∈ (F a).val.val := by rw [hverts a]; simp
      have h2f : (nbr (finRotate k a)).val ∈ (F a).val.val := by rw [hverts a]; simp
      have hadjO : VoronoiAdjacent D.center (D.boundary.owner k1) (D.boundary.owner k2) := by
        rw [hk1, hk2]; exact adjacent_of_face D (F a).val hne12' h1f h2f
      have hNoEdge : ∀ (m : Fin D.B),
          D.boundary.owner m ∈ (F a).val.val →
          D.boundary.owner (D.boundary.next m) ∈ (F a).val.val → False := by
        intro m hm1 hm2
        have hfEq : (F a).val = boundaryEdgeFace D m := boundaryEdgeFace_unique D m hm1 hm2
        have hsp := boundaryEdgeApex_spec D m
        have hmEq : ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) =
            {(nbr a).val, (nbr (finRotate k a)).val} :=
          Finset.eq_of_subset_of_card_le (fun z hz => by
            have hzF : z ∈ (F a).val.val := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
            have hzW : z ≠ w := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact fun h => (mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)
            rw [hverts a] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
            rcases hzF with rfl | rfl | rfl
            · exact (hzW rfl).elim
            · simp
            · simp)
          (by rw [Finset.card_pair hne12', Finset.card_pair (D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; omega) m)])
        have hAp : boundaryEdgeApex D m = w := by
          have hm : boundaryEdgeApex D m ∈ (F a).val.val := by rw [hfEq]; exact hsp.1
          rw [hverts a] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h' | h'
          · exact h'
          · have : (nbr a).val ∈ ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) := by rw [hmEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hs | hs
            · exact (hsp.2.1 (h'.trans hs)).elim
            · exact (hsp.2.2 (h'.trans hs)).elim
          · have : (nbr (finRotate k a)).val ∈ ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) := by rw [hmEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hs | hs
            · exact (hsp.2.1 (h'.trans hs)).elim
            · exact (hsp.2.2 (h'.trans hs)).elim
        have hpos : 0 < fanDegree D w :=
          Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hAp⟩⟩
        omega
      have hNotNext : k2 ≠ D.boundary.next k1 ∧ k1 ≠ D.boundary.next k2 :=
        ⟨fun h => hNoEdge k1 (hk1 ▸ h1f) (h ▸ hk2 ▸ h2f),
         fun h => hNoEdge k2 (hk2 ▸ h2f) (h ▸ hk1 ▸ h1f)⟩
      obtain ⟨ke, hkeE, hP⟩ := b17_oo_chord_is_singleEar D hT hB17 he2 hEarGuard hadjO hNotNext
      exact ⟨ke, hkeE, by rw [hk1, hk2] at hP; exact hP⟩
    obtain ⟨k1, hk1E, hk1P⟩ := hChordOfBndPair a1 hb1 hb1'
    obtain ⟨k2, hk2E, hk2P⟩ := hChordOfBndPair a2 hb2 hb2'
    obtain ⟨kOpt, hkOpt⟩ := hAtMostOneOther
    have hNbrOf : ∀ (a : Fin k) (ke : Fin D.B),
        ({(nbr a).val, (nbr (finRotate k a)).val} : Finset _) =
          {D.boundary.owner (boundaryPrev D ke), D.boundary.owner (D.boundary.next ke)} →
        D.boundary.owner (boundaryPrev D ke) ∈ neighbors D.center w ∧
        D.boundary.owner (D.boundary.next ke) ∈ neighbors D.center w := fun a ke hP => by
      constructor
      · have hm : D.boundary.owner (boundaryPrev D ke) ∈ ({(nbr a).val, (nbr (finRotate k a)).val} : Finset _) := by rw [hP]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> (rw [h]; exact mem_neighbors.mpr (nbr _).property)
      · have hm : D.boundary.owner (D.boundary.next ke) ∈ ({(nbr a).val, (nbr (finRotate k a)).val} : Finset _) := by rw [hP]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> (rw [h]; exact mem_neighbors.mpr (nbr _).property)
    have hkeq : k1 = k2 := by
      have e1 := hkOpt k1 hk1E w hw hwx (hNbrOf a1 k1 hk1P).1 (hNbrOf a1 k1 hk1P).2
      have e2 := hkOpt k2 hk2E w hw hwx (hNbrOf a2 k2 hk2P).1 (hNbrOf a2 k2 hk2P).2
      rw [e1] at e2; exact Option.some.inj e2
    rw [← hkeq, ← hk1P] at hk2P
    have ha2In : (nbr a2).val ∈ ({(nbr a1).val, (nbr (finRotate k a1)).val} : Finset _) := by rw [← hk2P]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2In
    rcases ha2In with h | h
    · exact hne12 (hnbr_inj (Subtype.ext h)).symm
    · have ha2Eq : a2 = finRotate k a1 := hnbr_inj (Subtype.ext h)
      have hrIn : (nbr (finRotate k a2)).val ∈ ({(nbr a1).val, (nbr (finRotate k a1)).val} : Finset _) := by rw [← hk2P]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrIn
      rcases hrIn with h' | h'
      · have h2 : finRotate k (finRotate k a1) = a1 := ha2Eq ▸ hnbr_inj (Subtype.ext h')
        have hv1 := hrot_step a1; have hv2 := hrot_step (finRotate k a1); rw [h2] at hv2
        rw [hv1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv2
        have hiLt := a1.isLt
        by_cases hlt : a1.val + 2 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv2; omega
        · have hmod : (a1.val + 1 + 1) % k = a1.val + 2 - k := by
            calc (a1.val + 1 + 1) % k
                = ((a1.val + 2 - k) + k) % k := by congr 1; omega
              _ = (a1.val + 2 - k) % k := Nat.add_mod_right _ _
              _ = a1.val + 2 - k := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hv2; omega
      · have h2 : finRotate k a2 = a2 := (hnbr_inj (Subtype.ext h')).trans ha2Eq.symm
        have hv := hrot_step a2; rw [h2] at hv
        have hiLt := a2.isLt
        by_cases h1 : a2.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show a2.val + 1 = k by omega, Nat.mod_self] at hv; omega
  · have hmem : w ∈ attachedLeafSites D := Finset.mem_filter.mpr ⟨hwSh, by omega, by omega⟩
    rw [hxEq, Finset.mem_singleton] at hmem
    exact hwx hmem

/-- **Unconditional `6 ≤ siteDegree D v₀` for `fd[196][6], fd[197][3], fd[199][3]`**
(`m = 30, B = 17, d = 1, e2 = 0, a = 1, c2 = 0`, where `singleEarCount D ≤ 1`,
OR `singleEarCount D = 2` with `x` owning one ear via `cm4LeftEar`/`cm4RightEar`).
Proof: `CR.R = siteDegree D v₀`, `|pureShellSites D| = 12 - siteDegree D v₀`,
`x ∈ pureShellSites D` is NOT an `outerCoreApex`, and every `w ∈ pureShellSites D \ {x}`
is a distinct `outerCoreApex j`, so `11 - k* ≤ k* ⇒ 6 ≤ k*`. -/
theorem a1_d1_b17_deg_ge_six_of_c2_zero
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (hd1 : deepCount D = 1) (he2 : quadCapCount D = 0)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (hEarOk : singleEarCount D ≤ 1 ∨
      (singleEarCount D = 2 ∧ ∀ x ∈ attachedLeafSites D, fanDegree D x = 1)) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  have hR := deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := deepCoreRing_R_add_pureShell_card D CR
  have hsum := (residual_graph_conservation D hT).1
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp (show (attachedLeafSites D).card = 1 from ha1)
  have hxMem : x ∈ attachedLeafSites D := by rw [hxEq]; simp
  have hxP : x ∈ pureShellSites D := attachedLeaf_mem_pureShell D hT hxMem
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hAllSingle : pureShellSites D = singlePocketSites D :=
    (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      change (pureShellSites D).card ≤ singlePocketCount D; omega)).symm
  have hAtMostOneOther : ∃ kOpt : Option (Fin D.B),
      ∀ k : Fin D.B, isSingleEar D k →
        ∀ w ∈ pureShellSites D, w ≠ x →
        D.boundary.owner (boundaryPrev D k) ∈ neighbors D.center w →
        D.boundary.owner (D.boundary.next k) ∈ neighbors D.center w →
        kOpt = some k := by
    rcases hEarOk with hle1 | ⟨he2', hfan1⟩
    · by_cases hz : singleEarCount D = 0
      · exact ⟨none, fun k hk => by
          have := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
          change 0 < singleEarCount D at this; omega⟩
      · obtain ⟨k0, hk0Eq⟩ := Finset.card_eq_one.mp (show (singleEarIndices D).card = 1 by
          change singleEarCount D = 1; omega)
        refine ⟨some k0, fun k hk _ _ _ _ _ => ?_⟩
        have hm : k ∈ ({k0} : Finset (Fin D.B)) := hk0Eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [Finset.mem_singleton.mp hm]
    · have hx1 : fanDegree D x = 1 := hfan1 x hxMem
      obtain ⟨kA, kB, _, hIndEq⟩ := Finset.card_eq_two.mp (show (singleEarIndices D).card = 2 from he2')
      have hK := attachedLeaf_classify D hT x hxMem
      have hNoP_pure : ∀ (lf : PhysicalLeaf3Step D), lf.x = x → ∀ w ∈ pureShellSites D, w ≠ lf.p := by
        intro lf hfx w hwP hEq
        have hpx : VoronoiAdjacent D.center lf.p x :=
          adjacent_of_face D lf.f1 (hfx ▸ lf.p_ne_x) (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val, hfx]; simp)
        have hmemS : lf.p ∈ singlePocketSites D := by rw [← hAllSingle, ← hEq]; exact hwP
        exact (Finset.mem_filter.mp hmemS).2 x hxP hpx
      have hLeafEar : ∃ kL : Fin D.B, isSingleEar D kL ∧
          ∀ w ∈ pureShellSites D, w ≠ x →
          D.boundary.owner (boundaryPrev D kL) ∈ neighbors D.center w →
          D.boundary.owner (D.boundary.next kL) ∈ neighbors D.center w → False := by
        cases hK with
        | leaf4 _ _ h2 => omega
        | cm4Deg5 _ _ h3 _ => omega
        | cm4LeftEar lf hfx hE _ hfE _ =>
          refine ⟨ownerStep D 1 lf.k0, hE, fun w hwP hwx h1 h2 =>
            leaf3Step_ear_chord_no_ext_nbr D lf _ hE
              (Or.inl ⟨by rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D lf.k0, rfl⟩)
              hfE (ShellSites_subset_interior D (Finset.mem_filter.mp hwP).1)
              (hNoP_pure lf hfx w hwP) (hfx ▸ hwx) (mem_neighbors.mp h1) (mem_neighbors.mp h2)⟩
        | cm4RightEar lf hfx hE _ hfE _ =>
          refine ⟨ownerStep D 2 lf.k0, hE, fun w hwP hwx h1 h2 =>
            leaf3Step_ear_chord_no_ext_nbr D lf _ hE
              (Or.inr ⟨by rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D (ownerStep D 1 lf.k0), rfl⟩)
              hfE (ShellSites_subset_interior D (Finset.mem_filter.mp hwP).1)
              (hNoP_pure lf hfx w hwP) (hfx ▸ hwx) (mem_neighbors.mp h1) (mem_neighbors.mp h2)⟩
      obtain ⟨kL, hkLEar, hkLNo⟩ := hLeafEar
      have hkLIn : kL = kA ∨ kL = kB := by
        have hm : kL ∈ ({kA, kB} : Finset (Fin D.B)) := hIndEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ kL, hkLEar⟩
        simpa using hm
      rcases hkLIn with rfl | rfl
      · refine ⟨some kB, fun k hk w hw hwx h1 h2 => ?_⟩
        have hm : k ∈ ({kL, kB} : Finset (Fin D.B)) := hIndEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rcases Finset.mem_insert.mp hm with rfl | hB'
        · exact (hkLNo w hw hwx h1 h2).elim
        · rw [Finset.mem_singleton.mp hB']
      · refine ⟨some kA, fun k hk w hw hwx h1 h2 => ?_⟩
        have hm : k ∈ ({kA, kL} : Finset (Fin D.B)) := hIndEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rcases Finset.mem_insert.mp hm with rfl | hL'
        · rfl
        · rw [Finset.mem_singleton.mp hL'] at h1 h2
          exact (hkLNo w hw hwx h1 h2).elim
  have hEarGuard : singleEarCount D ≤ 1 ∨
      ∃ kL ∈ singleEarIndices D,
        (∃ f : D.Face, D.boundary.owner (boundaryPrev D kL) ∈ f.val ∧ ¬ f.val ⊆ BoundarySites D) ∧
        (∃ f : D.Face, D.boundary.owner (D.boundary.next kL) ∈ f.val ∧ ¬ f.val ⊆ BoundarySites D) ∧
        singleEarCount D ≤ 2 := by
    rcases hEarOk with hle1 | ⟨he2', hfan1⟩
    · exact Or.inl hle1
    · right
      have hx1 : fanDegree D x = 1 := hfan1 x hxMem
      have hK := attachedLeaf_classify D hT x hxMem
      have hxNB : ∀ f : D.Face, x ∈ f.val → ¬ f.val ⊆ BoundarySites D := fun f hxf hsub =>
        (mem_interiorSites_iff D x).mp (ShellSites_subset_interior D (Finset.mem_filter.mp hxMem).1) (hsub hxf)
      cases hK with
      | leaf4 _ _ h2 => omega
      | cm4Deg5 _ _ h3 _ => omega
      | cm4LeftEar lf hfx hE _ hfE hOth =>
        refine ⟨ownerStep D 1 lf.k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩,
          ⟨lf.f1, ?_, hxNB lf.f1 (by rw [lf.hf1_val, hfx]; simp)⟩,
          ⟨boundaryEdgeFace D (ownerStep D 2 lf.k0), ?_, ?_⟩, by omega⟩
        · rw [show boundaryPrev D (ownerStep D 1 lf.k0) = lf.k0 by
            rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D lf.k0, lf.hf1_val]; simp
        · change D.boundary.owner (ownerStep D 2 lf.k0) ∈ _
          rw [boundaryEdgeFace_val]; simp
        · have hneE : boundaryEdgeFace D (ownerStep D 2 lf.k0) ≠ boundaryEdgeFace D (ownerStep D 1 lf.k0) := by
            intro hEq
            exact hE.2 (Or.inl ⟨hE.1, by
              rw [show boundaryPrev D (ownerStep D 1 lf.k0) = lf.k0 by
                rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D lf.k0]
              change D.boundary.owner lf.k0 ∈ (boundaryEdgeFace D (ownerStep D 2 lf.k0)).val
              rw [hEq, ← hE.1, show boundaryPrev D (ownerStep D 1 lf.k0) = lf.k0 by
                rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D lf.k0,
                boundaryEdgeFace_val]; simp⟩)
          have hmemC := lf.hIncC (x := boundaryEdgeFace D (ownerStep D 2 lf.k0)) (by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [boundaryEdgeFace_val]; exact Finset.mem_insert_self _ _)
          exact hxNB _ (hfx ▸ hOth _ hmemC hneE)
      | cm4RightEar lf hfx hE _ hfE hOth =>
        refine ⟨ownerStep D 2 lf.k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩,
          ⟨boundaryEdgeFace D lf.k0, ?_, ?_⟩,
          ⟨lf.f4, ?_, hxNB lf.f4 (by rw [lf.hf4_val, hfx]; simp)⟩, by omega⟩
        · rw [show boundaryPrev D (ownerStep D 2 lf.k0) = ownerStep D 1 lf.k0 by
            rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D (ownerStep D 1 lf.k0),
            boundaryEdgeFace_val]; simp [ownerStep]
        · have hneE : boundaryEdgeFace D lf.k0 ≠ boundaryEdgeFace D (ownerStep D 2 lf.k0) := by
            intro hEq
            exact hE.2 (Or.inr ⟨hE.1, by
              rw [show boundaryPrev D (boundaryPrev D (ownerStep D 2 lf.k0)) = lf.k0 by
                rw [boundaryPrev_eq_ownerPrev, boundaryPrev_eq_ownerPrev]
                change DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev D
                  (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev D
                    (D.boundary.next (D.boundary.next lf.k0))) = lf.k0
                rw [ownerPrev_ownerNext, ownerPrev_ownerNext]]
              rw [hEq, boundaryEdgeFace_val]; simp⟩)
          have hmemB := lf.hIncB (x := boundaryEdgeFace D lf.k0) (by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [boundaryEdgeFace_val]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          exact hxNB _ (hfx ▸ hOth _ hmemB hneE)
        · change D.boundary.owner (ownerStep D 3 lf.k0) ∈ _; rw [lf.hf4_val]; simp
  have hsub : (pureShellSites D).erase x ⊆ Finset.univ.image CR.outerCoreApex := fun w hw => by
    obtain ⟨hwx, hwP⟩ := Finset.mem_erase.mp hw
    have hwS : w ∈ singlePocketSites D := hAllSingle ▸ hwP
    have hnoP : ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center w t := (Finset.mem_filter.mp hwS).2
    have hEqN : neighbors D.center w ∩ D.interiorSites = neighbors D.center w ∩ deepShellSites D := by
      ext u; simp only [Finset.mem_inter, mem_neighbors]
      constructor
      · rintro ⟨hadj, huI⟩
        rcases site_trichotomy D u with hB | hS | hD
        · exact ((mem_interiorSites_iff D u).mp huI hB).elim
        · by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center u z
          · exact ⟨hadj, Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
          · push Not at hDS; exact (hnoP u (Finset.mem_filter.mpr ⟨hS, hDS⟩) hadj).elim
        · exact ((Finset.mem_filter.mp hwP).2 u hD hadj).elim
      · rintro ⟨hadj, huDS⟩
        exact ⟨hadj, ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1⟩
    let NSet := neighbors D.center w ∩ deepShellSites D
    have hge2 : 2 ≤ NSet.card := by
      rw [show NSet = neighbors D.center w ∩ D.interiorSites from hEqN.symm]
      exact pureShell_ne_leaf_neighbors_interior_ge_two_of_le_one_other_ear
        D hT hB17 he2 hEarGuard hxEq hAtMostOneOther hwP hwx
    have hClique : ∀ a ∈ NSet, ∀ b ∈ NSet, a ≠ b → CoreConsecutive CR a b := fun a ha b hb hab =>
      no_pureShell_path_between_nonconsecutive_core hConn CR [a, w, b] (by simp)
        (by simp [hab, (mem_neighbors.mp (Finset.mem_inter.mp ha).1).1.symm,
                  (mem_neighbors.mp (Finset.mem_inter.mp hb).1).1])
        (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2
        (fun i hi h0 hl => by
          have : i = 1 := by simp at hi hl; omega
          subst this; exact hwP)
        (fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact (mem_neighbors.mp (Finset.mem_inter.mp ha).1).symm
          · exact mem_neighbors.mp (Finset.mem_inter.mp hb).1)
    have hle2 := core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
    obtain ⟨a, b, hab, hEqAB⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
    have haE : a ∈ NSet := by dsimp [NSet]; rw [hEqAB]; simp
    have hbE : b ∈ NSet := by dsimp [NSet]; rw [hEqAB]; simp
    obtain ⟨j, hj⟩ := hClique a haE b hbE hab
    have hpa := pureShell_path_step_contains_outerCoreApex hConn CR j [a, w, b] le_rfl
      (by simp [hab, (mem_neighbors.mp (Finset.mem_inter.mp haE).1).1.symm,
                (mem_neighbors.mp (Finset.mem_inter.mp hbE).1).1])
      (by simpa using hj)
      (fun i hi h0 hl => by
        have : i = 1 := by simp at hi hl; omega
        subst this; exact hwP)
      (fun i hi => by
        simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact (mem_neighbors.mp (Finset.mem_inter.mp haE).1).symm
        · exact mem_neighbors.mp (Finset.mem_inter.mp hbE).1)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    have hm := hpa.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp haE).2 (h ▸ hpa.2)).elim
    · exact h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hbE).2 (h ▸ hpa.2)).elim
  have hcardLe : ((pureShellSites D).erase x).card ≤ CR.R :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  rw [Finset.card_erase_of_mem hxP] at hcardLe
  have hposP : 1 ≤ (pureShellSites D).card := Finset.card_pos.mpr ⟨x, hxP⟩
  omega

/-! ## Section 5: `EmbeddedLeafInDoublePocketCase` Live-10 + `gTip = 4` Routing & `a1ExcisedClose` -/

/-- The `10` live `(B, d, e1)` entries of `embeddedLeafTargetTable` after `OB3`
(`embeddedLeaf_shellCount_ge_ten`) eliminates all `15` `K ≤ 9` entries (`s1gMax = 3`). -/
def embeddedLeafLive10Table : List FdSliceRouteEntry := [
  -- B = 16, e1 = 0, d = 2..4 (`gReqByB 16 = 3`, so `s1gMax = 3` covers all `gTip`)
  ⟨ 24, 0, mkK4RouteBoxG 30 16 12 2 0 0 1 0 12 0 0 0 0 0 3 0 3⟩,
  ⟨ 25, 0, mkK4RouteBoxG 30 16 11 3 0 0 1 0 11 0 0 0 1 0 3 0 3⟩,
  ⟨ 26, 0, mkK4RouteBoxG 30 16 10 4 0 0 1 0 10 0 0 0 2 0 3 0 3⟩,
  -- B = 17, e1 ∈ {0, 1, 2}, d = 2..3 (`gTip ≤ 3`)
  ⟨ 44, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 0 11 0 0 0 0 0 4 0 3⟩,
  ⟨ 45, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 0 10 0 0 0 1 0 4 0 3⟩,
  ⟨ 64, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 0 11 0 0 0 0 0 4 0 3⟩,
  ⟨ 65, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 0 10 0 0 0 1 0 4 0 3⟩,
  ⟨102, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 0 11 0 0 0 0 0 4 0 3⟩,
  ⟨103, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 0 10 0 0 0 1 0 4 0 3⟩,
  -- B = 18, e1 = 0, d = 2 (`gTip ≤ 3`)
  ⟨ 74, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 0 10 0 0 0 0 0 4 0 3⟩
]

/-- The `7` `sMin = 1, gThr = 4, s1gMax = 4` companion entries for `EmbeddedLeafInDoublePocketCase`
when the excised cover has `excisedMaxTipFanDegree = 4` on `(B = 17, d ∈ {2, 3}, e1 ≤ 2)`
or `(B = 18, d = 2)`: `s' = s + 1 ≥ 1` ALWAYS satisfies `sMin = 1` unconditionally. -/
def embeddedLeafG4Table : List FdSliceRouteEntry := [
  ⟨214, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 1 11 0 0 0 0 0 4 4 4⟩,
  ⟨215, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 1 11 0 0 0 0 0 4 4 4⟩,
  ⟨216, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 1 11 0 0 0 0 0 4 4 4⟩,
  ⟨217, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 1 10 0 0 0 1 0 4 4 4⟩,
  ⟨218, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 1 10 0 0 0 1 0 4 4 4⟩,
  ⟨219, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 1 10 0 0 0 1 0 4 4 4⟩,
  ⟨220, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 1 10 0 0 0 0 0 4 4 4⟩
]

def checkFdRouteStrictA1 (e : FdSliceRouteEntry) : Bool :=
  match decodeFdBundlePair e.fdIdx with
  | some (_, _, _, _, bun, pots) =>
    decide (e.si < bun.slices.size ∧ bun.slices.size = pots.size) &&
    let sl := bun.slices.getD e.si default
    bun.nTarget == 30 && bun.kind == 101 &&
    sl.a == 1 && sl.e2 == 0 && sl.maxC2 == 0 && sl.reg == 1 && sl.exclCore.isEmpty &&
    checkRawSliceMatchesBox bun sl e.box none &&
    checkRawSliceC2PriceBoxGuard sl e.box &&
    e.box.gCore.hi ≤ (sl.gMax : Int) &&
    (if 1 ≤ e.box.c1.lo then e.box.gTip.hi ≤ (sl.s1gMax : Int) else true)
  | none => false

theorem embeddedLeafLive10Table_ok :
    embeddedLeafLive10Table.all checkFdRouteStrictA1 = true := by
  native_decide

theorem embeddedLeafG4Table_ok :
    embeddedLeafG4Table.all checkFdRouteStrictA1 = true := by
  native_decide

/-- Exact `maxTipFanDegree` on the excised pure-shell tips (`excisedPureShell D x`). -/
noncomputable def excisedMaxTipFanDegree (D : RadialStrictVoronoiCover 30 radius)
    (x : Fin D.m) : ℕ :=
  (excisedPureShell D x).sup (fanDegree D)

/-- **Strict `EmbeddedLeafInDoublePocketCase D` router (`0` dead `K ≤ 9` entries, `gTip` verified!)**:
routes every `EmbeddedLeafInDoublePocketCase D` cover into either the `10` live `K ≥ 10`
entries of `embeddedLeafLive10Table` (when `maxTipFanDegree D ≤ 3`) OR the `7`
`sMin = 1, s1gMax = 4` entries of `embeddedLeafG4Table` (when `maxTipFanDegree D = 4`,
where `survivingSinglePocketCount D E = singlePocketCount D + 1 ≥ 1` ALWAYS satisfies `sMin = 1`!).
Note: also proves `excisedMaxTipFanDegree D x ≤ gReqByB D.B ≤ 4`; when passing `E` to an
excised-slice engine whose `gTip` measures `excisedPureShell D x`, route to `embeddedLeafG4Table`
whenever `excisedMaxTipFanDegree D x = 4`. -/
theorem embeddedLeaf_routes_live_or_g4
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd2 : 2 ≤ deepCount D) (hE : EmbeddedLeafInDoublePocketCase D) :
    ∃ (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
      survivingPureShell D E = excisedPureShell D x ∧
      survivingSinglePocketCount D E = singlePocketCount D + 1 ∧
      survivingDoublePocketCount D E = 0 ∧
      excisedMaxTipFanDegree D x ≤ gReqByB D.B ∧
      ∃ e ∈ (embeddedLeafLive10Table ++ embeddedLeafG4Table),
        checkFdRouteStrictA1 e = true ∧
        excisedDomainPoint D ∈ e.box ∧
        (maxTipFanDegree D ≤ 3 ∧ e ∈ embeddedLeafLive10Table ∨
         maxTipFanDegree D = 4 ∧ e ∈ embeddedLeafG4Table) := by
  obtain ⟨x, _, _, E, _, _, _, _, hPureEq, _, hSngCard, hDp0, _, _⟩ :=
    embeddedLeaf_k4ExcisedComplex_exact D hT hm30 hE zeroPadParams
  have hK10 := embeddedLeaf_shellCount_ge_ten D hT hm30 hE
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hBwl := hE.1
  have he2 : quadCapCount D = 0 := hE.2.1
  have ha1 : attachedLeafCount D = 1 := hE.2.2.1
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have heTipLe : excisedMaxTipFanDegree D x ≤ gReqByB D.B :=
    Finset.sup_le fun s hs =>
      (fanDegree_le_maxFanDegree D (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1).trans hg.1
  have hc1p_le : singlePocketCount D + 1 ≤ shellCount D := by
    rw [← hSngCard]
    exact Finset.card_le_card (Finset.filter_subset _ _ |>.trans
      (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E |>.trans
        (Finset.filter_subset _ _)))
  have hMemMk : ∀ {B K d e1 c1Lo fHi gCLo gCHi gTLo gTHi : Nat},
      D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      c1Lo ≤ singlePocketCount D + 1 → dddFaceCount D ≤ fHi →
      gCLo ≤ maxCoreFanDegree D → maxCoreFanDegree D ≤ gCHi →
      gTLo ≤ maxTipFanDegree D → maxTipFanDegree D ≤ gTHi →
      excisedDomainPoint D ∈ mkK4RouteBoxG 30 B K d e1 0 1 c1Lo K 0 0 0 fHi gCLo gCHi gTLo gTHi := by
    intro B K d e1 c1Lo fHi gCLo gCHi gTLo gTHi hB hK hd he1 hc1Lo hfHi hgcL hgcH hgtL hgtH
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, hm30]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, hB]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, hK]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, hd]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, he1]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, he2]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint, ha1]
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPoint]
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint]; omega
    · cases (excisedDomainPoint D).regime <;> rfl
  refine ⟨x, E, hPureEq, hSngCard, hDp0, heTipLe, ?_⟩
  rcases hBwl with ⟨hB16, he1⟩ | ⟨hB17, he1Le2⟩ | ⟨hB18, he1⟩
  · have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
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
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    rcases (show deepCount D = 2 ∨ deepCount D = 3 by omega) with hd | hd <;>
    rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
    · by_cases h4 : maxTipFanDegree D = 4
      · let e : FdSliceRouteEntry := ⟨214, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 1 11 0 0 0 0 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨44, 0, mkK4RouteBoxG 30 17 11 2 0 0 1 0 11 0 0 0 0 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : maxTipFanDegree D = 4
      · let e : FdSliceRouteEntry := ⟨215, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 1 11 0 0 0 0 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨64, 0, mkK4RouteBoxG 30 17 11 2 1 0 1 0 11 0 0 0 0 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : maxTipFanDegree D = 4
      · let e : FdSliceRouteEntry := ⟨216, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 1 11 0 0 0 0 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨102, 0, mkK4RouteBoxG 30 17 11 2 2 0 1 0 11 0 0 0 0 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : maxTipFanDegree D = 4
      · let e : FdSliceRouteEntry := ⟨217, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 1 10 0 0 0 1 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨45, 0, mkK4RouteBoxG 30 17 10 3 0 0 1 0 10 0 0 0 1 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : maxTipFanDegree D = 4
      · let e : FdSliceRouteEntry := ⟨218, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 1 10 0 0 0 1 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨65, 0, mkK4RouteBoxG 30 17 10 3 1 0 1 0 10 0 0 0 1 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (Nat.zero_le _)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
    · by_cases h4 : maxTipFanDegree D = 4
      · let e : FdSliceRouteEntry := ⟨219, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 1 10 0 0 0 1 0 4 4 4⟩
        have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
        exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hm⟩⟩
      · let e : FdSliceRouteEntry := ⟨103, 0, mkK4RouteBoxG 30 17 10 3 2 0 1 0 10 0 0 0 1 0 4 0 3⟩
        have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
        exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
          hMemMk hB17 (by omega) hd he1 (by omega)
            (dddFaceCount_le_one_of_deepCount_eq_three D hd)
            (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩
  · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB18, gReqByB] using this
    have hd : deepCount D = 2 := by omega
    by_cases h4 : maxTipFanDegree D = 4
    · let e : FdSliceRouteEntry := ⟨220, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 1 10 0 0 0 0 0 4 4 4⟩
      have hm : e ∈ embeddedLeafG4Table := by simp [e, embeddedLeafG4Table]
      exact ⟨e, List.mem_append_right _ hm, List.all_eq_true.mp embeddedLeafG4Table_ok e hm,
        hMemMk hB18 (by omega) hd he1 (by omega)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (by omega) hgT4, Or.inr ⟨h4, hm⟩⟩
    · let e : FdSliceRouteEntry := ⟨74, 0, mkK4RouteBoxG 30 18 10 2 0 0 1 0 10 0 0 0 0 0 4 0 3⟩
      have hm : e ∈ embeddedLeafLive10Table := by simp [e, embeddedLeafLive10Table]
      exact ⟨e, List.mem_append_left _ hm, List.all_eq_true.mp embeddedLeafLive10Table_ok e hm,
        hMemMk hB18 (by omega) hd he1 (Nat.zero_le _)
          (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)])
          (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega), Or.inl ⟨by omega, hm⟩⟩

/-- **Eliminates all `15` dead `K ≤ 9` entries of `embeddedLeafTargetTable` via `OB3`**
(reduces `a1ExcisedClose` strictly to `10 ≤ shellCount D`, i.e., `e.box.K.lo ≥ 10`). -/
theorem a1ExcisedClose_of_live_engine
    (hm30 : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D → D.m = 30)
    (hLiveEngine : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
      (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
        10 ≤ shellCount D →
        survivingPureShell D E = excisedPureShell D x →
        survivingSinglePocketCount D E = singlePocketCount D + 1 →
        survivingDoublePocketCount D E = 0 →
        ∀ e ∈ embeddedLeafTargetTable,
          e.box.K.lo ≥ 10 →
          ∀ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
            (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
            k4BundleLoc e.fdIdx = some (pi, bi) →
            ((k4BunPayloads pi)[bi]'hbi).decode = some rawBun →
            ((k4PotPayloads pi)[bi]'hpi).decode = some rawPot →
            decodeK4RawBundle rawBun = some bun → decodeK4Pot rawPot = some pots →
            e.si < bun.slices.size →
            checkRawSliceMatchesBox bun (bun.slices.getD e.si default) e.box none = true →
            checkRawSliceC2PriceBoxGuard (bun.slices.getD e.si default) e.box = true →
            excisedDomainPoint D ∈ e.box → False) :
    ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D →
      ∀ (x : Fin D.m) (E : K4ExcisedComplex D (attachedLeafActiveB0 D x)),
        x ∈ attachedLeafSites D →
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
            excisedDomainPoint D ∈ e.box → False := by
  intro D hT x E hx hPure hSng hDp e he pi bi rawBun rawPot bun pots hbi hpi hLoc hdB hdP hB hP hsi hBox hC2 hMem
  have hMemI := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff e.box _).mp hMem
  by_cases hK10 : e.box.K.lo ≥ 10
  · exact hLiveEngine D hT x E (by
      have hk := hMemI.2.2.1; simp only [IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint] at hk; omega)
      hPure hSng hDp e he hK10 pi bi rawBun rawPot bun pots hbi hpi hLoc hdB hdP hB hP hsi hBox hC2 hMem
  · have hK9 : shellCount D ≤ 9 := by
      have hPt : embeddedLeafTargetTable.all (fun e' => e'.box.K.lo == e'.box.K.hi) = true := by decide
      have heq : e.box.K.lo = e.box.K.hi := eq_of_beq (List.all_eq_true.mp hPt e he)
      have hk := hMemI.2.2.1; simp only [IntInterval.mem_iff, excisedDomainPoint, extractDomainPoint] at hk; omega
    have hConn := deepGraphConnected_of_m30 D hT (hm30 D hT)
    let CR := extractDeepCoreRing D hT hConn
    have hsum := deepCoreRing_R_add_pureShell_card D CR
    have hOB := ob3_pureShell_card_sub_one_ge_of_attachedLeaf D hT hConn CR hx
    have hxP : x ∈ pureShellSites D := attachedLeaf_mem_pureShell D hT hx
    have hSngSub : survivingPureShell D E ⊆ pureShellSites D :=
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E
    have hxNotSurv : x ∉ survivingPureShell D E := by
      rw [hPure]; simp [excisedPureShell]
    have hPge2 : 2 ≤ (pureShellSites D).card := by
      have h1 : 1 ≤ (survivingPureShell D E).card :=
        (by omega : 1 ≤ survivingSinglePocketCount D E).trans
          (Finset.card_le_card (Finset.filter_subset _ _))
      have h2 : (insert x (survivingPureShell D E)).card = (survivingPureShell D E).card + 1 :=
        Finset.card_insert_of_notMem hxNotSurv
      calc 2 ≤ (insert x (survivingPureShell D E)).card := by omega
        _ ≤ (pureShellSites D).card := Finset.card_le_card (Finset.insert_subset hxP hSngSub)
    by_cases h5 : CR.R = 5
    · have := hOB.2.1 h5; omega
    · by_cases h6 : CR.R = 6
      · have := hOB.2.2.1 h6; omega
      · by_cases h7 : CR.R = 7
        · have := hOB.2.2.2 h7; omega
        · have := hOB.1; omega

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
