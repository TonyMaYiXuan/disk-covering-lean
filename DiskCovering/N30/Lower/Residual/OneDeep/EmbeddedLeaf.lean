module

public import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapShortCut
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapEdgeBounds
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
public import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
public import DiskCovering.N30.Lower.Residual.Frontend.Dispatch
public import DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
public import DiskCovering.N30.Lower.Certificates.FlowDuality.B16Cm4
public meta import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
meta import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
meta import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapShortCut

@[expose] public section

/-!
# Closure of `hB17D1OpenChain` and `d1Nonclean_embeddedLeaf_excluded`

1. **`hB17D1OpenChain_closed`**: closes the `hB17D1OpenChain` hypothesis of
   `FlowDuality.OneCapShortCut.k4A1SliceClosed_all_closed` directly from
   `OneDeep.NoncleanExclusion.d1NoncleanOpenChain17_excised_closed` and
   `m30_b17_d1_kStar_ge_six_of_a1_c2_0_uncond`.
2. **`d1Nonclean_embeddedLeaf_excluded`**: closes the sole remaining
   `EmbeddedLeafInDoublePocketCase D` corner of
   `OneDeep.NoncleanExclusion.d1NoncleanInAll54_excised_closed`:
   - Step A: prune `B = 19`, `e2 = 1`, `(B = 18, e1 ≥ 1)`, `(B = 17, e1 ≥ 3)`;
     split on `N_y:= neighbors D.center y ∩ deepShellSites D`:
     - `N_y.card = 0` impossible by `interior_graph_connected`.
     - `N_y.card = 1` closed outright across ALL `B ∈ {17, 18}, e1 ∈ {0, 1, 2}, k* ≥ 5`
       at regime `m1` via `c2cut_2` (`4,767,751`) and `c2cut_3_d2` (`4,713,625`), both
       strictly exceeding `bgK 18 (-1) 1 1370000 + 1000 = 4,257,892`.
     - `N_y.card = 2` yields `k* ≥ 6` at `B = 17` (`6` distinct pure-shell components
       vs `CR.R = k* = 5`).
   - Step C (`OCCap` pure-potential closures at `B = 17, e1 ∈ {1, 2}`):
     - `B = 17, e1 = 2, k* ∈ {6, 7}` at `m4` (margin `> +843k`).
     - `B = 17, e1 = 1, k* ∈ {6, 7, 8}` with `cm4Deg5` (`a3`, `> +707k`) or
       `cm4LeftEar`/`cm4RightEar` (`a_e1_3`, `> +667k`) at `m4`.
     - `B = 17, e1 = 1, k* ∈ {6, 8}` with `leaf4` via `c2_2`, `c2_3` (`m1` at `k* = 8`),
       and `c2_4_d2` (`m4`, `5,286,150`, `> +1.33M`).
   - Step B (`d = 1` excised-cover K4 closure):
     - `leaf4` (`kind = 101`, `10` `fd[148]` slots): `(18,0,5..8)`, `(17,0,6..9)`, `(17,1,6..7)`.
     - `cm4Deg5` (`kind = 103`, `2` slots): `fd[196][5]` (`B = 18, e1 = 0`) and
       `fd[197][3]` (`B = 17, e1 = 0`).
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.EmbeddedLeaf

open DiskCovering.Geometry.Basic (cross sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (M0 ResidualTarget upperRadius_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount mem_interiorSites_iff interior_degree_ge_four deep_neighbor_mem_interior)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledCenter scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (radialRho)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (alphaMax_Q0_eq scaledFootprintHalfAngle_mem ownerStep)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount attachedLeafSites attachedLeafCount pureShellSites deepShellSites singlePocketSites doublePocketEdges singlePocketCount doublePocketCount boundaryEdgeFace oooBoundaryEdges one_deep_site_degree_ge_five boundaryEdgeApex boundaryEdgeApex_spec)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (CellApplies DomainBox IntInterval extractDomainPoint dddFaceCount dddFaces)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (d1NoncleanOpenChain17)
open DiskCovering.N30.Lower.Residual.Frontend.Realization (unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (ooo_whitelist_all_B_of_cover deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover noP3_pureShell_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases (b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover b19_attachedLeafCount_eq_zero_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (ocK ocAlphaHiK ocBetaHiK deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting (excisedPureShell)
open DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion
  (ncB2 ncD2HiK ocCapCerts_m4 ocCapCerts_m1 ocBTree_m4 ocBTree_m1
   checkBTree_m4_ok checkBTree_m1_ok btreeSplitsLePi_m4 btreeSplitsLePi_m1
   checkCapCerts_m4_ok checkCapCerts_m1_ok checkCapRowsMeta_parts
   checkCapCertRow checkCapRowMeta capRow_lookup capCostOf
   starDeficitK starDeficitK_le bgK ncConsts_sound
   OCCap dp_contradiction_of_caps occap_of_star_sum
   make_dec_cap make_leaf_cap make_single_pocket_cap make_double_pocket_cap
   canonical_ooo_classified dec_cap_faces_no_deep no_singlePocket_deepShell_le_one_of_d1
   m30_b17_d1_kStar_ge_six_of_a1_c2_0_uncond d1NoncleanOpenChain17_excised_closed
   d1NoncleanInAll54_a1_raw_c1_mismatch physicalLeaf4_directedBoundary
   rotPow rotPow_zero rotPow_succ rotPow_self rotPow_inj_lt
   directedEdges_positiveTriangle_of_pos_orient star_arc_area_sum
   interior_adj_boundary_angle_bound pair_bisector_dot_pos_of_adj
   build_star_chord_chain starChordChain_gap_bounds StarChordChain
   EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting (deepCoreRing_R_eq_siteDegree_of_d1)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapShortCut (k4A1SliceClosed_all_closed)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapEdgeBounds (a1_excised_fan_bounds a1_canon_fan_g3_bounds)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry (embeddedLeaf_k4ExcisedComplex_exact deepBranchCount_zero_tauAll_and_idx_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapDispatch
  (a1FullProfile_common_pub a1_match_counts_of_box a1D1SlotList a1FHiOf a1DegMinOf
   checkA1KindSlot a1_d1_slots_ok a1DefaultMatchBox a1MatchBoxFor mem_a1MatchBoxFor
   mem_a1DefaultMatchBox a1_e0_sig_le_fanDegree_auto)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision
  (checkA1SliceFullProfile a1FullProfile_of_loc a1_ddZero_of_fHi_pos
   canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder (a1_d1_kind103_fd196_5_deg_bounds)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter
  (a1_core_not_singlePocket a1_survivingSinglePocket_subset_singlePocket
   a1_d2_intCore_domain_and_dddOpt_closed excisedDomainPointWithTip)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
  (K4SliceParamBoundsA1 k4LeafKindMatchesCert_of_a1_classify
   leaf4Cm4WellFormed_of_excisedClosureData noP3_a1_of_m30 no00_a1_of_false
   k4AutoParamsDomain_a1 k4OnlineKeyLabeling_a1)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc decodeFdBundlePair actualK4AllShardGuards)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (actualK4_hK2 all_20_a1ParamGuards_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams (tauIntCovers_of_loc k4ShardOnlineOk_of_parity)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator FlowShardVerified)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (checkK4BundlePayloadAllGuards_of_shard initSliceEnv_no00_eq)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hdPos_of_cover hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   canonicalizeCorridorDecomp_sameCert_counts_gThr checkK4Slice_no00_false)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec (K4CorridorStep isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex checkK4Slice_full_guards)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingSinglePocketSites
   survivingSinglePocketCount survivingDoublePocketEdges survivingDoublePocketCount
   survivingDoublePocketSites ExcisedCoreBlockCover K4ExcisedWellFormed K4No00Guard
   extractExcisedPatchData extractExcisedCoreStep excised_outer_fan_structure)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2VerifiedCache K2CacheVerified SliceEnv K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineShardPayloads checkK4OnlineSliceEnv_checkK4Slice
   checkK4OnlineSliceEnv_complete materializeK4SliceCert onlineAutomatonSchema)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised k4Online_slice_excluded_of_excised
   checkK4OnlineShardPayloads_bundle_ok excisedComplexWithPad)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (attachedLeafActiveB0)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard checkRawSliceWitnessGuards_of_bundlePayload
   K4LeafKindMatchesCert K4LeafExcisionStable K4ExcisedClosureData
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   corridorDecompWithPad witnessPadParamsOf
   onlineWitnessDualPriceData excisedComplexWithPad_zeroFootprintBalance_of_cm4
   k4Witness_balance_and_compat_of_keyLabelingDM sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Certificates.FlowDuality
open scoped BigOperators Classical

/-! ## Section 1: Deliverable 1 — `hB17D1OpenChain_closed` -/

/-- Closes the exact `hB17D1OpenChain` hypothesis of
`FlowDuality.OneCapShortCut.k4A1SliceClosed_all_closed`. -/
theorem hB17D1OpenChain_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (hq0 : quadCapCount D = 0) (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (hCase : (singleEarCount D = 1 ∧ ∀ v ∈ DeepSites D, siteDegree D v = 8) ∨
             singleEarCount D = 2) : False := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  have hsum := (residual_graph_conservation D hT).1
  have hsh12 : shellCount D = 12 := by rw [hm30, hB17, hd1] at hsum; omega
  have hmis := d1NoncleanInAll54_a1_raw_c1_mismatch D hT hm30 hd1 ha1 hc2 hv₀
  have hdeep_eq : DeepSites D = {v₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
    unfold DeepSites; rw [hw, hvw]
  have hkle : siteDegree D v₀ ≤ 11 := by
    have hle12 : siteDegree D v₀ ≤ 12 := by
      have hsub : neighbors D.center v₀ ⊆ ShellSites D := fun s hs => by
        have hadj := mem_neighbors.mp hs
        have hsInt := deep_neighbor_mem_interior D hv₀ hadj
        rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D s with hb | hsh | hd
        · exact ((mem_interiorSites_iff D s).mp hsInt hb).elim
        · exact hsh
        · rw [hdeep_eq] at hd; exact (hadj.1 (Finset.mem_singleton.mp hd).symm).elim
      have hc := Finset.card_le_card hsub
      rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card] at hc
      change siteDegree D v₀ ≤ shellCount D at hc; omega
    by_contra hgt
    have h12 : siteDegree D v₀ = 12 := by omega
    have hsub : neighbors D.center v₀ ⊆ ShellSites D := fun s hs => by
      have hadj := mem_neighbors.mp hs
      have hsInt := deep_neighbor_mem_interior D hv₀ hadj
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D s with hb | hsh | hd
      · exact ((mem_interiorSites_iff D s).mp hsInt hb).elim
      · exact hsh
      · rw [hdeep_eq] at hd; exact (hadj.1 (Finset.mem_singleton.mp hd).symm).elim
    have heq : neighbors D.center v₀ = ShellSites D :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card]; change shellCount D ≤ siteDegree D v₀; omega)
    have hsp0 : singlePocketCount D = 0 := by
      change (singlePocketSites D).card = 0
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      have hsP := (Finset.mem_filter.mp hs).1
      have hsS : s ∈ ShellSites D := (Finset.mem_filter.mp hsP).1
      exact (Finset.mem_filter.mp hsP).2 v₀ hv₀ (mem_neighbors.mp (heq.symm ▸ hsS)).symm
    have h1 := hmis.1; rw [hsp0, hsh12, h12, ha1] at h1; omega
  have hk6 : 6 ≤ siteDegree D v₀ :=
    m30_b17_d1_kStar_ge_six_of_a1_c2_0_uncond D hT hm30 hB17 hd1 ha1 hc2 v₀ hv₀
  have hCell : CellApplies D (.summary .d1NoncleanB1719All54) :=
    ⟨⟨hm30, hd1, Or.inr (Or.inr (by omega)),
      fun v hv => by
        have hv' : v = v₀ := Finset.mem_singleton.mp (hdeep_eq ▸ hv)
        rw [hv']; exact ⟨by omega, by omega⟩⟩,
     by simp [hB17],
     fun ⟨h18, _, _⟩ => by omega⟩
  have hRef := d1NoncleanOpenChain17_excised_closed D hT hCell
  have hc1_eq : singlePocketCount D - attachedLeafCount D = 11 - siteDegree D v₀ := by
    rw [hmis.1, hsh12, ha1]; omega
  rcases hCase with ⟨he1, hk8⟩ | he2
  · have h8 : siteDegree D v₀ = 8 := hk8 v₀ hv₀
    exact hRef ⟨17, 1, 0, 1, 8, 3, 3, 0⟩ (by decide +kernel)
      ⟨hB17, he1, hq0, ha1, by rw [hc1_eq, h8], hc2⟩
  · rcases (show siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 ∨
        siteDegree D v₀ = 9 ∨ siteDegree D v₀ = 10 ∨ siteDegree D v₀ = 11 by omega) with
      h | h | h | h | h | h
    · exact hRef ⟨17, 2, 0, 1, 6, 5, 5, 0⟩ (by decide +kernel) ⟨hB17, he2, hq0, ha1, by rw [hc1_eq, h], hc2⟩
    · exact hRef ⟨17, 2, 0, 1, 7, 4, 4, 0⟩ (by decide +kernel) ⟨hB17, he2, hq0, ha1, by rw [hc1_eq, h], hc2⟩
    · exact hRef ⟨17, 2, 0, 1, 8, 3, 3, 0⟩ (by decide +kernel) ⟨hB17, he2, hq0, ha1, by rw [hc1_eq, h], hc2⟩
    · exact hRef ⟨17, 2, 0, 1, 9, 2, 2, 0⟩ (by decide +kernel) ⟨hB17, he2, hq0, ha1, by rw [hc1_eq, h], hc2⟩
    · exact hRef ⟨17, 2, 0, 1, 10, 1, 1, 0⟩ (by decide +kernel) ⟨hB17, he2, hq0, ha1, by rw [hc1_eq, h], hc2⟩
    · exact hRef ⟨17, 2, 0, 1, 11, 0, 0, 0⟩ (by decide +kernel) ⟨hB17, he2, hq0, ha1, by rw [hc1_eq, h], hc2⟩

/-! ## Section 2: Two Extra Certified `d ≤ ncD2HiK` Cap Rows -/

/-- `m1` (`ln = -1, ld = 1, bh = 1370000`) `m = 2, s = 2, h ≥ 3, d ≤ ncD2HiK` (`cost = 4,503,264`). -/
private def rowC2Cut3D2M1 :
    String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int :=
  ("c2cut_3_d2", 3, 2, 2, ncD2HiK, ncD2HiK, 0, false, 1, [2750000, 2750000], 1193181, 5500002, 3200000, 4503264)

/-- `m4` (`ln = -4, ld = 1, bh = 2560000`) `m = 3, s = 2, h ≥ 4, d ≤ ncD2HiK` (`cost = 5,286,150`). -/
private def rowC24D2M4 :
    String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int :=
  ("c2_4_d2", 4, 3, 2, ncD2HiK, ncD2HiK, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 10645189, 5286150)

private theorem rowC2Cut3D2M1_ok :
    checkCapCertRow (-1) 1 1370000 rowC2Cut3D2M1 = true ∧
    checkCapRowMeta rowC2Cut3D2M1 = true := by
  native_decide

private theorem rowC24D2M4_ok :
    checkCapCertRow (-4) 1 2560000 rowC24D2M4 = true ∧
    checkCapRowMeta rowC24D2M4 = true := by
  native_decide

private theorem embLeaf_numeric_margins_ok :
    (bgK 17 (-1) 1 1370000 < 4503264 - 1000) ∧
    (bgK 18 (-1) 1 1370000 < 4503264 - 1000) ∧
    (bgK 17 (-1) 1 1370000 < capCostOf ocCapCerts_m1 "c2cut_2" - 1000) ∧
    (bgK 18 (-1) 1 1370000 < capCostOf ocCapCerts_m1 "c2cut_2" - 1000) ∧
    (0 ≤ capCostOf ocCapCerts_m1 "e1") ∧
    (0 ≤ capCostOf ocCapCerts_m4 "e1") ∧
    (0 ≤ capCostOf ocCapCerts_m4 "c1_1" ∧ 0 ≤ capCostOf ocCapCerts_m4 "c1_2" ∧
     0 ≤ capCostOf ocCapCerts_m4 "c1_3" ∧ 0 ≤ capCostOf ocCapCerts_m4 "c1_4") ∧
    (∀ k ∈ ([6, 7] : List Nat),
      let c1 := 10 - k
      let c1m := min (min (capCostOf ocCapCerts_m4 "c1_1") (capCostOf ocCapCerts_m4 "c1_2"))
                     (min (capCostOf ocCapCerts_m4 "c1_3") (capCostOf ocCapCerts_m4 "c1_4"))
      let c1e1 := min (capCostOf ocCapCerts_m4 "c1_e1_2") (min (capCostOf ocCapCerts_m4 "c1_e1_3") (capCostOf ocCapCerts_m4 "c1_4"))
      let e1c := capCostOf ocCapCerts_m4 "e1"
      let s0 := min (e1c + (c1 : Int) * c1m) (c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
      let c2m := min (min (capCostOf ocCapCerts_m4 "c2_1") (capCostOf ocCapCerts_m4 "c2_2"))
                     (min (min (capCostOf ocCapCerts_m4 "c2_3") (capCostOf ocCapCerts_m4 "c2_4"))
                          (min (capCostOf ocCapCerts_m4 "c2_5") (capCostOf ocCapCerts_m4 "c2_6")))
      let c2e1 := min (min (capCostOf ocCapCerts_m4 "c2_e1_2") (capCostOf ocCapCerts_m4 "c2_e1_3"))
                      (min (capCostOf ocCapCerts_m4 "c2_e1_4") (capCostOf ocCapCerts_m4 "c2_e1_5"))
      let c2_2e1 := min (capCostOf ocCapCerts_m4 "c2_2e1_4")
                        (min (capCostOf ocCapCerts_m4 "c2_2e1_5") (capCostOf ocCapCerts_m4 "c2_6"))
      let s1 := min (2 * e1c + (c1 : Int) * c1m)
                    (min (e1c + c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
                         (min (2 * c1e1 + ((c1 - 2 : Nat) : Int) * c1m)
                              (min (capCostOf ocCapCerts_m4 "c1_2e1_4" + ((c1 - 1 : Nat) : Int) * c1m)
                                   (capCostOf ocCapCerts_m4 "c1_2e1_5" + ((c1 - 1 : Nat) : Int) * c1m))))
      bgK 17 (-4) 1 2560000 < c2m + s1 + starDeficitK k ∧
      bgK 17 (-4) 1 2560000 < c2e1 + s0 + starDeficitK k ∧
      bgK 17 (-4) 1 2560000 < c2_2e1 + (c1 : Int) * c1m + starDeficitK k) ∧
    (∀ k ∈ ([6, 7, 8] : List Nat),
      let c1 := 10 - k
      let c1m := min (min (capCostOf ocCapCerts_m4 "c1_1") (capCostOf ocCapCerts_m4 "c1_2"))
                     (min (capCostOf ocCapCerts_m4 "c1_3") (capCostOf ocCapCerts_m4 "c1_4"))
      let c1e1 := min (capCostOf ocCapCerts_m4 "c1_e1_2") (min (capCostOf ocCapCerts_m4 "c1_e1_3") (capCostOf ocCapCerts_m4 "c1_4"))
      let e1c := capCostOf ocCapCerts_m4 "e1"
      let s0 := min (e1c + (c1 : Int) * c1m) (c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
      bgK 17 (-4) 1 2560000 < capCostOf ocCapCerts_m4 "a3" + s0 + starDeficitK k ∧
      bgK 17 (-4) 1 2560000 < capCostOf ocCapCerts_m4 "a_e1_3" + (c1 : Int) * c1m + starDeficitK k) ∧
    (∀ k ∈ ([6, 8] : List Nat),
      let c1 := 10 - k
      let c1m := min (min (capCostOf ocCapCerts_m4 "c1_1") (capCostOf ocCapCerts_m4 "c1_2"))
                     (min (capCostOf ocCapCerts_m4 "c1_3") (capCostOf ocCapCerts_m4 "c1_4"))
      let c1e1 := min (capCostOf ocCapCerts_m4 "c1_e1_2") (min (capCostOf ocCapCerts_m4 "c1_e1_3") (capCostOf ocCapCerts_m4 "c1_4"))
      let e1c := capCostOf ocCapCerts_m4 "e1"
      let s0 := min (e1c + (c1 : Int) * c1m) (c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
      let c1m1 := min (min (capCostOf ocCapCerts_m1 "c1_1") (capCostOf ocCapCerts_m1 "c1_2"))
                      (min (capCostOf ocCapCerts_m1 "c1_3") (capCostOf ocCapCerts_m1 "c1_4"))
      let c1e1m1 := min (capCostOf ocCapCerts_m1 "c1_e1_2") (min (capCostOf ocCapCerts_m1 "c1_e1_3") (capCostOf ocCapCerts_m1 "c1_4"))
      let e1m1 := capCostOf ocCapCerts_m1 "e1"
      let s0m1 := min (e1m1 + (c1 : Int) * c1m1) (c1e1m1 + ((c1 - 1 : Nat) : Int) * c1m1)
      bgK 17 (-4) 1 2560000 < capCostOf ocCapCerts_m4 "c2_2" + s0 + starDeficitK k ∧
      bgK 17 (-4) 1 2560000 < 5286150 + (c1 : Int) * c1m + starDeficitK k ∧
      (k = 6 → bgK 17 (-4) 1 2560000 < capCostOf ocCapCerts_m4 "c2_3" + s0 + starDeficitK k) ∧
      (k = 8 → bgK 17 (-1) 1 1370000 < capCostOf ocCapCerts_m1 "c2_3" + s0m1 + starDeficitK k)) ∧
    ((List.range 25).all fun i => decide (-1000 ≤ starDeficitK (i + 5))) = true := by
  native_decide

/-! ## Section 3: Pure-`OCCap` Geometry for Embedded Leaf in Double Pocket -/

private lemma ownerStep_eq_bs' {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (t : ℕ) (k : Fin D.B) : ownerStep D t k = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k t := by
  induction t with
  | zero => simp [ownerStep, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero]
  | succ t ih =>
    rw [show ownerStep D (t + 1) k = D.boundary.next (ownerStep D t k) from
          Function.iterate_succ_apply' D.boundary.next t k,
        ih, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one]

private lemma rotPow_add' {k a b : ℕ} (s : Fin k) :
    rotPow k a (rotPow k b s) = rotPow k (a + b) s := by
  dsimp only [rotPow]; rw [Function.iterate_add_apply]

private lemma rotPow_mod' {k a : ℕ} (_hk : 0 < k) (s : Fin k) :
    rotPow k (a % k) s = rotPow k a s := by
  apply Fin.ext
  have hval (m : ℕ) : (rotPow k m s).val = (s.val + m) % k := by
    induction m with
    | zero => simp [rotPow, Nat.mod_eq_of_lt s.isLt]
    | succ m ih =>
      rw [rotPow_succ, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s.val + m + 1 = s.val + (m + 1) by omega]
  rw [hval, hval, Nat.add_mod_mod]

private lemma hAbh_nn_m1 : 0 ≤ A0 + ((1370000 : Int) : ℝ) / ocK :=
  add_nonneg A0_pos.le (by norm_num [ocK])

private lemma hAbh_nn_m4 : 0 ≤ A0 + ((2560000 : Int) : ℝ) / ocK :=
  add_nonneg A0_pos.le (by norm_num [ocK])

private lemma hcard_b1_of_2int {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {f : D.Face} {a b : Fin D.m} (ha : a ∈ f.val) (hb : b ∈ f.val) (hab : a ≠ b)
    (haB : a ∉ BoundarySites D) (hbB : b ∉ BoundarySites D) :
    (f.val ∩ BoundarySites D).card ≤ 1 := by
  have hsub : f.val ∩ BoundarySites D ⊆ f.val \ {a, b} := fun u hu => by
    obtain ⟨hf, hB⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_sdiff.mpr ⟨hf, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => haB (h ▸ hB), fun h => hbB (h ▸ hB)⟩⟩
  have h2 : ({a, b} : Finset (Fin D.m)) ⊆ f.val := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  calc (f.val ∩ BoundarySites D).card
      ≤ (f.val \ {a, b}).card := Finset.card_le_card hsub
    _ = f.val.card - ({a, b} : Finset (Fin D.m)).card := Finset.card_sdiff_of_subset h2
    _ = 3 - 2 := by rw [f.card, Finset.card_pair hab]
    _ = 1 := by decide

private lemma boundaryEdgeFace_subset_B' {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {j : Fin D.B} (hj : j ∈ oooBoundaryEdges D) : (boundaryEdgeFace D j).val ⊆ BoundarySites D := by
  have hap : boundaryEdgeApex D j ∈ BoundarySites D := (Finset.mem_filter.mp hj).2
  intro u hu
  rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D j] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact D.boundary.owner_boundary _
  · exact D.boundary.owner_boundary _
  · exact hap

private lemma directed_edge_mem_face' {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {a b : Fin D.m}
    (hab : (a, b) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) :
    a ∈ f.val ∧ b ∈ f.val := by
  obtain ⟨_, _, ha, hb, _, _, _, _⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover f hab
  exact ⟨ha, hb⟩

private lemma faces_scaled_area_eq_dir' {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) :
    (∑ f ∈ S, scaledFaceArea D f) =
      (∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S,
        cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 := by
  have h1 := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.outsideFaces_scaled_area_eq D S
  have h2 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B5_area_telescoping D
  have hpart : (Finset.univ : Finset D.Face) = (Finset.univ \ S) ∪ S :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ S)).symm
  rw [hpart, Finset.sum_union disjoint_sdiff_self_left] at h2
  have hu2 : (0 : ℝ) < upperRadius ^ 2 := sq_pos_of_pos upperRadius_pos
  have hrhs : (∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S,
      cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
      ((∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S,
        cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2) / upperRadius ^ 2 := by
    rw [div_div, Finset.sum_div]
  rw [← Finset.sum_div, ← Finset.sum_div, hrhs, ← sub_div] at h1
  have h1' : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f) =
      (∑ k : Fin D.B, scaledSectorArea D k) -
      (∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S,
        cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 := by
    have := congrArg (· * upperRadius ^ 2) h1
    rwa [div_mul_cancel₀ _ hu2.ne', div_mul_cancel₀ _ hu2.ne'] at this
  linarith only [h1', h2]

private lemma sum_fin_ws_eq {n m : ℕ} (h : n = m) {α : Type*} (l : List α)
    (f : α → α → ℝ) (hl : ∀ i < n, i + 1 < l.length) :
    (∑ i : Fin n, f (l[i.val + 1]'(hl i.val i.isLt)) (l[i.val]'(by have := hl i.val i.isLt; omega))) =
      ∑ i : Fin m, f (l[i.val + 1]'(hl i.val (by omega))) (l[i.val]'(by have := hl i.val (by omega); omega)) := by
  subst h; rfl

private lemma dcap_two_step' (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {a b : Fin D.B} {h : ℕ} (hend : ownerStep D h a = b) {p : Fin D.m}
    (h1 : VoronoiAdjacent D.center (D.boundary.owner a) p)
    (h2 : VoronoiAdjacent D.center p (D.boundary.owner b))
    (hd_lt_pi : (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val a)) < Real.pi) :
    (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val a)) ≤ (ncD2HiK : ℝ) / ocK := by
  have hc := ncConsts_sound
  have hch := (DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_polar_cross_and_angle D hU a hd_lt_pi).1
  have hdist := (DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.scaled_chain_length_lt D
    (fun _ _ ha => DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.scaled_voronoiAdjacent_length_lt' D hU ha)).2.1 p h1 (hend ▸ h2)
  have hM2 : ((2 : ℕ) : ℝ) ≤ M0 := by
    rw [Nat.cast_ofNat]; unfold M0; linarith only [DiskCovering.N30.Lower.Residual.Interface.Q0_gt_four]
  have hle := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.owner_angle_le_two_arcsin_of_dist D hU hdist hM2
  rw [hch] at hle
  exact hle.trans hc.2.2.2.2.2.2.2.2.2.2.1

private lemma d1_unique_deep (D : RadialStrictVoronoiCover 30 radius)
    (hd1 : deepCount D = 1) {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) :
    DeepSites D = {v₀} := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
  have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
  unfold DeepSites; rw [hw, hvw]

private lemma siteDegree_le_29 (D : RadialStrictVoronoiCover 30 radius) (hm30 : D.m = 30)
    (v₀ : Fin D.m) : siteDegree D v₀ ≤ 29 := by
  have hsub : neighbors D.center v₀ ⊆ Finset.univ.erase v₀ := fun s hs =>
    Finset.mem_erase.mpr ⟨(mem_neighbors.mp hs).1.symm, Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin] at hc
  change siteDegree D v₀ ≤ D.m - 1 at hc; omega

/-- Helper: given `dec` with `∀ c, dec.capFaces c = 1`, build `OCCap` for every `c ∈ unabs`. -/
private lemma build_dec_e1_caps (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hall : rows.all (checkCapCertRow ln ld bh) = true)
    (hmeta_all : rows.all checkCapRowMeta = true)
    {rE1 : _} (hfE1 : rows.find? (fun r => r.1 == "e1") = some rE1)
    (hspE1 : rE1.2.1 = 2 ∧ rE1.2.2.1 = 1 ∧ rE1.2.2.2.1 = 0 ∧ rE1.2.2.2.2.1 = ncB2 ∧
      rE1.2.2.2.2.2.1 = ocBetaHiK ∧ rE1.2.2.2.2.2.2.1 = 1 ∧
      rE1.2.2.2.2.2.2.2.1 = false ∧ rE1.2.2.2.2.2.2.2.2.2.1 = [500000])
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1)
    (unabs : Finset (Fin nCut)) :
    ∃ decCaps : List (OCCap D ln ld bh),
      decCaps.length = unabs.card ∧
      (∀ C ∈ decCaps, ∃ c ∈ unabs, C.arc = dec.arcEdges c ∧
        C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧
        C.costK = capCostOf rows "e1") ∧
      (∀ c ∈ unabs, ∃ C ∈ decCaps, C.arc = dec.arcEdges c ∧
        C.faces = insert (dec.backFace c) (dec.excisedFaces c)) ∧
      decCaps.Pairwise (fun a b => Disjoint a.arc b.arc) ∧
      decCaps.Pairwise (fun a b => Disjoint a.faces b.faces) := by
  obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hfE1
  have hmk (c : Fin nCut) : ∃ C : OCCap D ln ld bh,
      C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧
      C.costK = capCostOf rows "e1" := by
    obtain ⟨C, hCa, hCf, hCk⟩ := make_dec_cap D hT hld hAbh_nn dec c (Or.inl (hall1 c)) hrow hmeta
      (by simp [hall1 c, hspE1]) (dec_cap_faces_no_deep D dec hExcB hBackSOO c).1
    exact ⟨C, hCa, hCf, hCk.trans hcost.symm⟩
  let fC (c : Fin nCut) : OCCap D ln ld bh := (hmk c).choose
  have hfC (c : Fin nCut) := (hmk c).choose_spec
  let L := unabs.toList
  have hnd : L.Nodup := unabs.nodup_toList
  refine ⟨L.map fC, by simp [L], ?_, ?_, ?_, ?_⟩
  · intro C hC; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    exact ⟨c, Finset.mem_toList.mp hc, (hfC c).1, (hfC c).2.1, (hfC c).2.2⟩
  · intro c hc; exact ⟨fC c, List.mem_map_of_mem (Finset.mem_toList.mpr hc), (hfC c).1, (hfC c).2.1⟩
  · rw [List.pairwise_map]; exact hnd.imp fun {a b} hab => by
      rw [(hfC a).1, (hfC b).1]; exact dec.arcEdges_disj hab
  · rw [List.pairwise_map]; exact hnd.imp fun {a b} hab => by
      rw [(hfC a).2.1, (hfC b).2.1]
      exact Finset.disjoint_left.mpr fun f h1 h2 => by
        simp only [Finset.mem_insert] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with he | h2
        · exact hab (dec.backFace_inj he)
        · exact dec.backFace_not_excised a b h2
        · exact dec.backFace_not_excised b a (he ▸ h1)
        · exact Finset.disjoint_left.mp (dec.excisedFaces_disj hab) h1 h2

/-- Common structural data for an attached leaf `x` embedded inside `{x, y} ∈ doublePocketEdges D`:
extracts `lf.faces` (4 faces for `leaf4`, 5 faces for `cm4`), endpoints `aL, aR` (`ownerStep h_x k0`),
and exact area + face + boundary properties uniformly for ALL 4 branches of `attachedLeaf_classify`. -/
private structure EmbLeafPatch (D : RadialStrictVoronoiCover 30 radius) (x y : Fin D.m) where
  k0 : Fin D.B
  hxLen : ℕ
  isLeaf4 : Bool
  hxLen_eq : hxLen = if isLeaf4 then 2 else 3
  faces : Finset D.Face
  fL : D.Face
  fR : D.Face
  hfL_mem : fL ∈ faces
  hfR_mem : fR ∈ faces
  hfL_val : fL.val = {y, D.boundary.owner k0, x}
  hfR_val : fR.val = {x, D.boundary.owner (ownerStep D hxLen k0), y}
  hfL_dir : (y, D.boundary.owner k0) ∈
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle fL)
  hfR_dir : (D.boundary.owner (ownerStep D hxLen k0), y) ∈
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle fR)
  hCard : faces.card = if isLeaf4 then 4 else 5
  hIncY : faces.filter (fun f => y ∈ f.val) = {fL, fR}
  hIncX : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D x ⊆ faces
  hNoDeep : ∀ f ∈ faces, ∀ z ∈ DeepSites D, z ∉ f.val
  hNoPureB : isLeaf4 = true → ∀ f ∈ faces, ¬ f.val ⊆ BoundarySites D
  hLeaf4X : isLeaf4 = true → ∀ f ∈ faces, x ∈ f.val
  hLeaf4Apex : isLeaf4 = true → ∀ j ∈ (Finset.univ.image fun r : Fin hxLen => ownerStep D r.val k0),
    boundaryEdgeApex D j = x
  hSubVerts : ∀ f ∈ faces, f.val ⊆ {x, y} ∪ (Finset.univ.image fun j : Fin (hxLen + 1) =>
    D.boundary.owner (ownerStep D j.val k0))
  hArea : (∑ f ∈ faces, scaledFaceArea D f) =
    (∑ j : Fin hxLen, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0)))
      (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) k0))) / 2) +
    cross (scaledCenter D (D.boundary.owner (ownerStep D hxLen k0))) (scaledCenter D y) / 2 +
    cross (scaledCenter D y) (scaledCenter D (D.boundary.owner k0)) / 2
  hArcApex : ∀ j : Fin D.B, j ∈ (Finset.univ.image fun r : Fin hxLen => ownerStep D r.val k0) →
    (boundaryEdgeFace D j ∈ faces)
  hNonArc : ∀ f ∈ faces, ∀ j : Fin D.B, f = boundaryEdgeFace D j →
    j ∈ (Finset.univ.image fun r : Fin hxLen => ownerStep D r.val k0)
  hEarDisj : ∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k →
    (isLeaf4 = true → k ∉ Finset.univ.image (fun r : Fin hxLen => ownerStep D r.val k0) ∧
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∉ Finset.univ.image (fun r : Fin hxLen => ownerStep D r.val k0))
  hBackDisj : ∀ {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum),
    (∀ i, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i) →
    (∀ i, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D) →
    (∀ i, ((dec.backFace i).val ∩ BoundarySites D).card = 2) →
    (∀ i, dec.capFaces i = 1) →
    ∀ c : Fin nCut, dec.backFace c ∈ faces →
      dec.arcEdges c ⊆ Finset.univ.image (fun r : Fin hxLen => ownerStep D r.val k0) ∧
      dec.excisedFaces c ⊆ faces
  hApexAll : ∀ j : Fin D.B, boundaryEdgeApex D j = x →
    j ∈ Finset.univ.image (fun r : Fin hxLen => ownerStep D r.val k0)

private lemma embLeaf_patch_of_leaf4 (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) {x y : Fin D.m} (hx : x ∈ attachedLeafSites D)
    (hxy : VoronoiAdjacent D.center x y) (hyP : y ∈ pureShellSites D)
    (lf : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.PhysicalLeaf4 D) (hlfx : lf.x = x) :
    ∃ pt : EmbLeafPatch D x y, pt.isLeaf4 = true := by
  have hyI : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
  have hp_eq : lf.p = y := by
    have hp_m : lf.p ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hlfx ▸ lf.p_ne_x.symm)
        (by rw [lf.hf1_val, hlfx]; simp) (by rw [lf.hf1_val]; simp)), lf.p_int⟩
    have hy_m : y ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr hxy, hyI⟩
    by_contra hne
    have hpair : ({lf.p, y} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hpair; rw [Finset.card_pair hne] at hc
    have := (Finset.mem_filter.mp hx).2.1; omega
  have hsd := lf.sites_distinct
  have hf_d : lf.f1 ≠ lf.f2 ∧ lf.f1 ≠ lf.f3 ∧ lf.f1 ≠ lf.f4 ∧
      lf.f2 ≠ lf.f3 ∧ lf.f2 ≠ lf.f4 ∧ lf.f3 ≠ lf.f4 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hm : lf.p ∈ lf.f2.val := by rw [← h, lf.hf1_val]; simp
      rw [lf.hf2_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact lf.p_ne_x hm
      · exact hsd.1 hm
      · exact hsd.2.1 hm
    · have hm : lf.p ∈ lf.f3.val := by rw [← h, lf.hf1_val]; simp
      rw [lf.hf3_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact lf.p_ne_x hm
      · exact hsd.2.1 hm
      · exact hsd.2.2.1 hm
    · have hm : D.boundary.owner lf.k0 ∈ lf.f4.val := by rw [← h, lf.hf1_val]; simp
      rw [lf.hf4_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact hsd.2.2.2.1 hm.symm
      · exact hsd.2.2.2.2.2.2.2.2 hm
      · exact hsd.1 hm.symm
    · have hm : D.boundary.owner lf.k0 ∈ lf.f3.val := by rw [← h, lf.hf2_val]; simp
      rw [lf.hf3_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact hsd.2.2.2.1 hm.symm
      · exact hsd.2.2.2.2.2.2.1 hm
      · exact hsd.2.2.2.2.2.2.2.2 hm
    · have hm : lf.p ∈ lf.f2.val := by rw [h, lf.hf4_val]; simp
      rw [lf.hf2_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact lf.p_ne_x hm
      · exact hsd.1 hm
      · exact hsd.2.1 hm
    · have hm : lf.p ∈ lf.f3.val := by rw [h, lf.hf4_val]; simp
      rw [lf.hf3_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact lf.p_ne_x hm
      · exact hsd.2.1 hm
      · exact hsd.2.2.1 hm
  have hnb (v : Fin D.m) (hv : v ∈ D.interiorSites) (k : Fin D.B) : v ≠ D.boundary.owner k :=
    fun h => (mem_interiorSites_iff D v).mp hv (h ▸ D.boundary.owner_boundary k)
  have hxI : x ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1
  have hnotB_x : x ∉ BoundarySites D := (mem_interiorSites_iff D x).mp hxI
  have hnotB_y : y ∉ BoundarySites D := (mem_interiorSites_iff D y).mp hyI
  let F : Finset D.Face := {lf.f1, lf.f2, lf.f3, lf.f4}
  let leafArc : Finset (Fin D.B) := Finset.univ.image fun r : Fin 2 => ownerStep D r.val lf.k0
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hF_area : (∑ f ∈ F, scaledFaceArea D f) =
      (∑ j : Fin 2, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val lf.k0)))
        (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) lf.k0))) / 2) +
      cross (scaledCenter D (D.boundary.owner (ownerStep D 2 lf.k0))) (scaledCenter D y) / 2 +
      cross (scaledCenter D y) (scaledCenter D (D.boundary.owner lf.k0)) / 2 := by
    have hdir := physicalLeaf4_directedBoundary D lf
    rw [show lf.p = y from hp_eq] at hdir
    have hcs : (∑ f ∈ F, scaledFaceArea D f) =
        (∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D F, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 :=
      faces_scaled_area_eq_dir' D F
    rw [hcs, hdir]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => hsd.2.2.2.2.2.2.1 h.1, fun h => hsd.2.2.2.2.2.2.2.2 h.1, fun h => hnb y hyI lf.k0 h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => hsd.2.2.2.2.2.2.2.1 h.1, fun h => hnb y hyI _ h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; exact fun h => hnb y hyI _ h.2),
        Finset.sum_singleton, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, ownerStep,
               Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; ring
  refine ⟨{
    k0 := lf.k0
    hxLen := 2
    isLeaf4 := true
    hxLen_eq := rfl
    faces := F
    fL := lf.f1
    fR := lf.f4
    hfL_mem := by simp [F]
    hfR_mem := by simp [F]
    hfL_val := by rw [lf.hf1_val, hp_eq, hlfx]
    hfR_val := by rw [lf.hf4_val, hp_eq, hlfx]
    hfL_dir := by rw [← hp_eq]; exact lf.hf1_dir
    hfR_dir := by rw [← hp_eq]; exact lf.hf4_dir
    hCard := by simp [F, hf_d.1, hf_d.2.1, hf_d.2.2.1, hf_d.2.2.2.1, hf_d.2.2.2.2.1, hf_d.2.2.2.2.2]
    hIncY := by
      ext f; simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hy⟩
        · exact Or.inl rfl
        · exfalso; rw [lf.hf2_val, hlfx] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy | hy
          · exact hxy.1.symm hy
          · exact hnb y hyI _ hy
          · exact hnb y hyI _ hy
        · exfalso; rw [lf.hf3_val, hlfx] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy | hy
          · exact hxy.1.symm hy
          · exact hnb y hyI _ hy
          · exact hnb y hyI _ hy
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rw [lf.hf1_val, hp_eq]; simp⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rw [lf.hf4_val, hp_eq]; simp⟩
    hIncX := by rw [← hlfx, lf.hIncX]
    hNoDeep := fun f hf z hz hzin => by
      have hbad (k : Fin D.B) (hk : D.boundary.owner k ∈ f.val) : False :=
        have hne : D.boundary.owner k ≠ z := fun h =>
          (mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
            (h ▸ D.boundary.owner_boundary k)
        (mem_interiorSites_iff D (D.boundary.owner k)).mp
          (deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hk hzin).symm)
          (D.boundary.owner_boundary k)
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact hbad lf.k0 (by rw [lf.hf1_val]; simp)
      · exact hbad lf.k0 (by rw [lf.hf2_val]; simp)
      · exact hbad (ownerStep D 2 lf.k0) (by rw [lf.hf3_val]; simp)
      · exact hbad (ownerStep D 2 lf.k0) (by rw [lf.hf4_val]; simp)
    hNoPureB := fun _ f hf hsub => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact hnotB_x (hsub (by rw [lf.hf1_val, hlfx]; simp))
      · exact hnotB_x (hsub (by rw [lf.hf2_val, hlfx]; simp))
      · exact hnotB_x (hsub (by rw [lf.hf3_val, hlfx]; simp))
      · exact hnotB_x (hsub (by rw [lf.hf4_val, hlfx]; simp))
    hLeaf4X := fun _ f hf => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · rw [lf.hf1_val, hlfx]; simp
      · rw [lf.hf2_val, hlfx]; simp
      · rw [lf.hf3_val, hlfx]; simp
      · rw [lf.hf4_val, hlfx]; simp
    hLeaf4Apex := fun _ j hj => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
      obtain ⟨r, rfl⟩ := hj; fin_cases r
      · have heq : lf.f2 = boundaryEdgeFace D lf.k0 :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)
        have hsp := boundaryEdgeApex_spec D lf.k0
        have hm := hsp.1; rw [← heq, lf.hf2_val, hlfx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact h; exact (hsp.2.1 h).elim; exact (hsp.2.2 h).elim
      · have heq : lf.f3 = boundaryEdgeFace D (D.boundary.next lf.k0) :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _ (by rw [lf.hf3_val]; simp)
            (by rw [lf.hf3_val]; simp [show ownerStep D 2 lf.k0 = D.boundary.next (D.boundary.next lf.k0) from rfl])
        have hsp := boundaryEdgeApex_spec D (D.boundary.next lf.k0)
        have hm := hsp.1; simp only [ownerStep, Function.iterate_one] at *; rw [← heq, lf.hf3_val, hlfx] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact h; exact (hsp.2.1 h).elim
        exact (hsp.2.2 (by simpa [ownerStep] using h)).elim
    hSubVerts := fun f hf u hu => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases hf with rfl | rfl | rfl | rfl
      · rw [lf.hf1_val, hp_eq, hlfx] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨⟨0, by decide⟩, rfl⟩
        · exact Or.inl (Or.inl rfl)
      · rw [lf.hf2_val, hlfx] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨⟨0, by decide⟩, rfl⟩
        · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
      · rw [lf.hf3_val, hlfx] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
        · exact Or.inr ⟨⟨2, by decide⟩, rfl⟩
      · rw [lf.hf4_val, hp_eq, hlfx] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨⟨2, by decide⟩, rfl⟩
        · exact Or.inl (Or.inr rfl)
    hArea := hF_area
    hArcApex := fun j hj => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
      obtain ⟨r, rfl⟩ := hj; fin_cases r
      · have heq : lf.f2 = boundaryEdgeFace D lf.k0 :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)
        simp only [ownerStep, Function.iterate_zero, id_eq]; rw [← heq]; simp [F]
      · have heq : lf.f3 = boundaryEdgeFace D (D.boundary.next lf.k0) :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _ (by rw [lf.hf3_val]; simp)
            (by rw [lf.hf3_val]; simp [show ownerStep D 2 lf.k0 = D.boundary.next (D.boundary.next lf.k0) from rfl])
        simp only [ownerStep, Function.iterate_one]; rw [← heq]; simp [F]
    hNonArc := fun f hf j hfj => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      have hsub := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
      have hsubR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
      rw [← hfj] at hsub hsubR
      have hpair_eq (a b : Fin D.B) (hz : Fin D.m) (hz_nb : hz ∉ BoundarySites D)
          (hval : f.val = {hz, D.boundary.owner a, D.boundary.owner b})
          (hnb_ab : D.boundary.next a = b) : j = a := by
        rw [hval] at hsub hsubR; simp only [Finset.mem_insert, Finset.mem_singleton] at hsub hsubR
        have hj_ab : j = a ∨ j = b := by
          rcases hsub with h | h | h
          · exact (hz_nb (h ▸ D.boundary.owner_boundary j)).elim
          · exact Or.inl (D.owner_injective h)
          · exact Or.inr (D.owner_injective h)
        have hnj_ab : D.boundary.next j = a ∨ D.boundary.next j = b := by
          rcases hsubR with h | h | h
          · exact (hz_nb (h ▸ D.boundary.owner_boundary _)).elim
          · exact Or.inl (D.owner_injective h)
          · exact Or.inr (D.owner_injective h)
        rcases hj_ab with rfl | rfl
        · rfl
        · exfalso; rcases hnj_ab with h | h
          · rw [← hnb_ab] at h
            have he := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (r := 2) (s := 0) (by omega) (by omega)).mp
              (by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D a, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                  simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h)
            omega
          · rw [← hnb_ab] at h
            have he := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (r := 2) (s := 1) (by omega) (by omega)).mp
              (by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D a, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                  simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h)
            omega
      rcases hf with rfl | rfl | rfl | rfl
      · exfalso
        have h1 := hcard_b1_of_2int D (a := y) (b := x) (by rw [lf.hf1_val, hp_eq, hlfx]; simp)
          (by rw [lf.hf1_val, hp_eq, hlfx]; simp) hxy.1.symm hnotB_y hnotB_x
        have h2 : 2 ≤ (lf.f1.val ∩ BoundarySites D).card := by
          have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆ lf.f1.val ∩ BoundarySites D :=
            fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, D.boundary.owner_boundary _⟩
          have := Finset.card_le_card hs
          rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
        omega
      · have hj := hpair_eq lf.k0 (D.boundary.next lf.k0) x hnotB_x (by rw [lf.hf2_val, hlfx]) rfl
        exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, by simpa [ownerStep] using hj.symm⟩
      · have hj := hpair_eq (D.boundary.next lf.k0) (ownerStep D 2 lf.k0) x hnotB_x (by rw [lf.hf3_val, hlfx]) rfl
        exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, by simpa [ownerStep] using hj.symm⟩
      · exfalso
        have h1 := hcard_b1_of_2int D (a := y) (b := x) (by rw [lf.hf4_val, hp_eq, hlfx]; simp)
          (by rw [lf.hf4_val, hp_eq, hlfx]; simp) hxy.1.symm hnotB_y hnotB_x
        have h2 : 2 ≤ (lf.f4.val ∩ BoundarySites D).card := by
          have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆ lf.f4.val ∩ BoundarySites D :=
            fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, D.boundary.owner_boundary _⟩
          have := Finset.card_le_card hs
          rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
        omega
    hEarDisj := fun k hk _ => by
      have hsub := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hk
      have hmem_k := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k
      have hmem_nk := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k
      have hno_mid (j : Fin D.B) (_hj : j = lf.k0 ∨ j = D.boundary.next lf.k0) :
          D.boundary.owner (D.boundary.next lf.k0) ∉ (boundaryEdgeFace D k).val := by
        intro hm
        have hfB : (boundaryEdgeFace D k).val ⊆ BoundarySites D := by
          rw [hsub]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
        have hinc : boundaryEdgeFace D k ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D (D.boundary.owner (D.boundary.next lf.k0)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        rw [lf.hIncB] at hinc; simp only [Finset.mem_insert, Finset.mem_singleton] at hinc
        rcases hinc with he | he
        · exact hnotB_x (hfB (by rw [he, lf.hf2_val, hlfx]; simp))
        · exact hnotB_x (hfB (by rw [he, lf.hf3_val, hlfx]; simp))
      constructor
      · intro hm; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
        obtain ⟨r, hr⟩ := hm; fin_cases r
        · exact hno_mid lf.k0 (Or.inl rfl) (by rw [hsub, ← hr]; simp [ownerStep])
        · exact hno_mid (D.boundary.next lf.k0) (Or.inr rfl) (by rw [hsub, ← hr]; simp [ownerStep])
      · intro hm; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
        obtain ⟨r, hr⟩ := hm; fin_cases r
        · have hk' : D.boundary.next lf.k0 = k := by
            have := congrArg D.boundary.next hr; rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] at this
          exact hno_mid lf.k0 (Or.inl rfl) (by rw [hsub, ← hk', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next]; simp)
        · have hk' : D.boundary.next (D.boundary.next lf.k0) = k := by
            have := congrArg D.boundary.next hr; rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] at this
          exact hno_mid (D.boundary.next lf.k0) (Or.inr rfl) (by rw [hsub, ← hk', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next]; simp)
    hBackDisj := fun dec _ _ hBC _ c hbc => by
      exfalso
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hbc
      have hcard := hBC c
      rcases hbc with he | he | he | he
      · rw [he] at hcard
        have := hcard_b1_of_2int D (a := y) (b := x) (by rw [lf.hf1_val, hp_eq, hlfx]; simp)
          (by rw [lf.hf1_val, hp_eq, hlfx]; simp) hxy.1.symm hnotB_y hnotB_x; omega
      · rw [he] at hcard
        have hinc : dec.backFace c ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D (D.boundary.owner (D.boundary.next lf.k0)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he, lf.hf2_val]; simp⟩
        have hB2 := dec.cut_adj c
        have hval := he ▸ lf.hf2_val
        have hL := dec.backFace_left c; have hR := dec.backFace_right c
        rw [hval, hlfx] at hL hR
        have hs : ∀ k, k = lf.k0 ∨ k = D.boundary.next lf.k0 →
            D.boundary.owner (dec.startIdx c) ∈ ({x, D.boundary.owner lf.k0, D.boundary.owner (D.boundary.next lf.k0)} : Finset _) →
            D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) ∈ ({x, D.boundary.owner lf.k0, D.boundary.owner (D.boundary.next lf.k0)} : Finset _) → False := fun _ _ _ _ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL hR
          have h1 : dec.startIdx c = lf.k0 ∨ dec.startIdx c = D.boundary.next lf.k0 := by
            rcases hL with h | h | h; exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
            exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
          have h2 : ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = lf.k0 ∨
              ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = D.boundary.next lf.k0 := by
            rcases hR with h | h | h; exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
            exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
          have hcpos := dec.capFaces_pos c
          have hcle : dec.capFaces c ≤ 2 := by rw [‹∀ i, dec.capFaces i = 1› c]; decide
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · rw [h1, ownerStep_eq_bs'] at h2
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := dec.capFaces c + 1) (s := 0) (by omega) (by omega)).mp
              (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2); omega
          · rw [h1, ownerStep_eq_bs'] at h2
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := dec.capFaces c + 1) (s := 1) (by omega) (by omega)).mp
              (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2); omega
          · rw [h1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 1 + (dec.capFaces c + 1)) (s := 0) (by omega) (by omega)).mp
              (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2); omega
          · rw [h1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 1 + (dec.capFaces c + 1)) (s := 1) (by omega) (by omega)).mp
              (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2); omega
        exact hs lf.k0 (Or.inl rfl) hL hR
      · rw [he] at hcard
        have hval := he ▸ lf.hf3_val
        have hL := dec.backFace_left c; have hR := dec.backFace_right c
        rw [hval, hlfx] at hL hR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL hR
        have h1 : dec.startIdx c = D.boundary.next lf.k0 ∨ dec.startIdx c = ownerStep D 2 lf.k0 := by
          rcases hL with h | h | h; exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
          exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
        have h2 : ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = D.boundary.next lf.k0 ∨
            ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = ownerStep D 2 lf.k0 := by
          rcases hR with h | h | h; exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
          exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
        have hcpos := dec.capFaces_pos c
        have hcle : dec.capFaces c ≤ 2 := by rw [‹∀ i, dec.capFaces i = 1› c]; decide
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 1 + (dec.capFaces c + 1)) (s := 1) (by omega) (by omega)).mp
            (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2); omega
        · rw [h1, ownerStep_eq_bs', ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 1 + (dec.capFaces c + 1)) (s := 2) (by omega) (by omega)).mp h2; omega
        · rw [h1, ownerStep_eq_bs', ownerStep_eq_bs', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 2 + (dec.capFaces c + 1)) (s := 1) (by omega) (by omega)).mp
            (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2); omega
        · rw [h1, ownerStep_eq_bs', ownerStep_eq_bs', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 2 + (dec.capFaces c + 1)) (s := 2) (by omega) (by omega)).mp h2; omega
      · rw [he] at hcard
        have := hcard_b1_of_2int D (a := y) (b := x) (by rw [lf.hf4_val, hp_eq, hlfx]; simp)
          (by rw [lf.hf4_val, hp_eq, hlfx]; simp) hxy.1.symm hnotB_y hnotB_x; omega
    hApexAll := fun j hj => by
      have hf := (boundaryEdgeApex_spec D j).1
      rw [hj] at hf
      have hinc : boundaryEdgeFace D j ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      rw [← hlfx, lf.hIncX] at hinc; simp only [Finset.mem_insert, Finset.mem_singleton] at hinc
      have hpair_eq (a b : Fin D.B) (hval : (boundaryEdgeFace D j).val = {x, D.boundary.owner a, D.boundary.owner b})
          (hnb_ab : D.boundary.next a = b) : j = a := by
        have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
        have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
        rw [hval] at hL hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hL hR
        have h1 : j = a ∨ j = b := by
          rcases hL with h | h | h; exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
          exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
        have h2 : D.boundary.next j = a ∨ D.boundary.next j = b := by
          rcases hR with h | h | h; exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
          exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
        rcases h1 with rfl | rfl
        · rfl
        · exfalso; rcases h2 with h | h
          · rw [← hnb_ab] at h
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (r := 2) (s := 0) (by omega) (by omega)).mp
              (by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D a, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                  simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h); omega
          · rw [← hnb_ab] at h
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (r := 2) (s := 1) (by omega) (by omega)).mp
              (by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D a, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                  simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h); omega
      rcases hinc with he | he | he | he
      · exfalso
        have := hcard_b1_of_2int D (f := boundaryEdgeFace D j) (a := y) (b := x)
          (by rw [he, lf.hf1_val, hp_eq, hlfx]; simp)
          (by rw [he, lf.hf1_val, hp_eq, hlfx]; simp) hxy.1.symm hnotB_y hnotB_x
        have h2 : 2 ≤ ((boundaryEdgeFace D j).val ∩ BoundarySites D).card := by
          have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆
              (boundaryEdgeFace D j).val ∩ BoundarySites D := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j, D.boundary.owner_boundary _⟩
            · exact Finset.mem_inter.mpr ⟨DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
          have := Finset.card_le_card hs
          rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
        omega
      · have hj' := hpair_eq lf.k0 (D.boundary.next lf.k0) (by rw [he, lf.hf2_val, hlfx]) rfl
        exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, by simpa [ownerStep] using hj'.symm⟩
      · have hj' := hpair_eq (D.boundary.next lf.k0) (ownerStep D 2 lf.k0) (by rw [he, lf.hf3_val, hlfx]) rfl
        exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, by simpa [ownerStep] using hj'.symm⟩
      · exfalso
        have := hcard_b1_of_2int D (f := boundaryEdgeFace D j) (a := y) (b := x)
          (by rw [he, lf.hf4_val, hp_eq, hlfx]; simp)
          (by rw [he, lf.hf4_val, hp_eq, hlfx]; simp) hxy.1.symm hnotB_y hnotB_x
        have h2 : 2 ≤ ((boundaryEdgeFace D j).val ∩ BoundarySites D).card := by
          have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆
              (boundaryEdgeFace D j).val ∩ BoundarySites D := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j, D.boundary.owner_boundary _⟩
            · exact Finset.mem_inter.mpr ⟨DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
          have := Finset.card_le_card hs
          rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
        omega
  }, rfl⟩

private lemma embLeaf_patch_of_leaf3 (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) {x y : Fin D.m} (hx : x ∈ attachedLeafSites D)
    (hxy : VoronoiAdjacent D.center x y) (hyP : y ∈ pureShellSites D)
    (lf : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PhysicalLeaf3Step D) (hlfx : lf.x = x) :
    Nonempty (EmbLeafPatch D x y) := by
  have hyI : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
  have hxI : x ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1
  have hnotB_x : x ∉ BoundarySites D := (mem_interiorSites_iff D x).mp hxI
  have hnotB_y : y ∉ BoundarySites D := (mem_interiorSites_iff D y).mp hyI
  have hp_eq : lf.p = y := by
    have hp_m : lf.p ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hlfx ▸ lf.p_ne_x.symm)
        (by rw [lf.hf1_val, hlfx]; simp) (by rw [lf.hf1_val]; simp)), lf.p_int⟩
    have hy_m : y ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr hxy, hyI⟩
    by_contra hne
    have hpair : ({lf.p, y} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hpair; rw [Finset.card_pair hne] at hc
    have := (Finset.mem_filter.mp hx).2.1; omega
  have hsd := lf.sites_distinct
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hF_area : (∑ f ∈ lf.faces, scaledFaceArea D f) =
      (∑ j : Fin 3, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val lf.k0)))
        (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) lf.k0))) / 2) +
      cross (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) (scaledCenter D y) / 2 +
      cross (scaledCenter D y) (scaledCenter D (D.boundary.owner lf.k0)) / 2 := by
    have hcs : (∑ f ∈ lf.faces, scaledFaceArea D f) =
        (∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 :=
      faces_scaled_area_eq_dir' D lf.faces
    have hnb_y (k : Fin D.B) : y ≠ D.boundary.owner k :=
      fun h => (mem_interiorSites_iff D y).mp hyI (h ▸ D.boundary.owner_boundary k)
    rw [hcs, lf.hDir, hp_eq]
    have h01 := hsd.2.2.2.2.2.2.2.2.1; have h02 := hsd.2.2.2.2.2.2.2.2.2.1; have h03 := hsd.2.2.2.2.2.2.2.2.2.2.1
    have h12 := hsd.2.2.2.2.2.2.2.2.2.2.2.1; have h13 := hsd.2.2.2.2.2.2.2.2.2.2.2.2.1; have h23 := hsd.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h01 h.1, fun h => h02 h.1, fun h => h03 h.1, fun h => hnb_y _ h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h12 h.1, fun h => h13 h.1, fun h => hnb_y _ h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h23 h.1, fun h => hnb_y _ h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; exact fun h => hnb_y _ h.2),
        Finset.sum_singleton, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add, Nat.reduceAdd, ownerStep,
               Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; ring
  have hnb_y (k : Fin D.B) : y ≠ D.boundary.owner k :=
    fun h => (mem_interiorSites_iff D y).mp hyI (h ▸ D.boundary.owner_boundary k)
  let leafArc : Finset (Fin D.B) := Finset.univ.image fun r : Fin 3 => ownerStep D r.val lf.k0
  have hbd_in_arc (f : D.Face) (hf : f ∈ lf.faces) (j : Fin D.B) (hfj : f = boundaryEdgeFace D j) :
      j ∈ leafArc := by
    have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
    have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
    rw [← hfj] at hL hR
    have hsubL := lf.hSub f hf hL; have hsubR := lf.hSub f hf hR
    simp only [Finset.mem_insert, Finset.mem_singleton, hp_eq, hlfx] at hsubL hsubR
    have hj_in : ∃ a : Fin 4, j = ownerStep D a.val lf.k0 := by
      rcases hsubL with h | h | h | h | h | h
      · exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
      · exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
      · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
      · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
      · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
      · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
    have hnj_in : ∃ b : Fin 4, D.boundary.next j = ownerStep D b.val lf.k0 := by
      rcases hsubR with h | h | h | h | h | h
      · exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
      · exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
      · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
      · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
      · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
      · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
    obtain ⟨a, ha⟩ := hj_in; obtain ⟨b, hb⟩ := hnj_in
    have ha_lt3 : a.val < 3 := by
      have heq : ownerStep D (a.val + 1) lf.k0 = ownerStep D b.val lf.k0 := by
        rw [show ownerStep D (a.val + 1) lf.k0 = D.boundary.next (ownerStep D a.val lf.k0) from
              Function.iterate_succ_apply' _ _ _, ← ha, hb]
      rw [ownerStep_eq_bs', ownerStep_eq_bs'] at heq
      have hval := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp heq
      omega
    exact Finset.mem_image.mpr ⟨⟨a.val, ha_lt3⟩, Finset.mem_univ _, ha.symm⟩
  refine ⟨{
    k0 := lf.k0
    hxLen := 3
    isLeaf4 := false
    hxLen_eq := rfl
    faces := lf.faces
    fL := lf.f1
    fR := lf.f4
    hfL_mem := lf.hf1_mem
    hfR_mem := lf.hf4_mem
    hfL_val := by rw [lf.hf1_val, hp_eq, hlfx]
    hfR_val := by rw [lf.hf4_val, hp_eq, hlfx]
    hfL_dir := by rw [← hp_eq]; exact lf.hf1_dir
    hfR_dir := by rw [← hp_eq]; exact lf.hf4_dir
    hCard := lf.hCard
    hIncY := by rw [← hp_eq]; exact lf.hIncP
    hIncX := by rw [← hlfx]; exact lf.hIncX
    hNoDeep := fun f hf z hz hzin => by
      have hne_z : z ≠ x ∧ z ≠ y := ⟨fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hx).1 (h ▸ hz),
                                     fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hyP).1 (h ▸ hz)⟩
      have hs := lf.hSub f hf hzin
      simp only [Finset.mem_insert, Finset.mem_singleton, hp_eq, hlfx] at hs
      rcases hs with h | h | h | h | h | h
      · exact hne_z.2 h
      · exact hne_z.1 h
      · exact (mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (h ▸ D.boundary.owner_boundary _)
      · exact (mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (h ▸ D.boundary.owner_boundary _)
      · exact (mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (h ▸ D.boundary.owner_boundary _)
      · exact (mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (h ▸ D.boundary.owner_boundary _)
    hNoPureB := fun h => by cases h
    hLeaf4X := fun h => by cases h
    hLeaf4Apex := fun h => by cases h
    hSubVerts := fun f hf u hu => by
      have hs := lf.hSub f hf hu
      simp only [Finset.mem_insert, Finset.mem_singleton, hp_eq, hlfx] at hs
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨⟨0, by decide⟩, rfl⟩
      · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
      · exact Or.inr ⟨⟨2, by decide⟩, rfl⟩
      · exact Or.inr ⟨⟨3, by decide⟩, rfl⟩
    hArea := hF_area
    hArcApex := fun j hj => by
      -- For `PhysicalLeaf3Step`, each boundary edge `(O_{k0+r}, O_{k0+r+1})` lies in `directedBoundaryOf lf.faces`
      -- and hence its unique positive-side face `boundaryEdgeFace D j` belongs to `lf.faces`.
      have hdirM : (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) ∈
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by
        rw [lf.hDir]; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨r, rfl⟩ := hj; fin_cases r <;> simp [ownerStep]
      have hmemD := Finset.mem_filter.mp hdirM
      obtain ⟨f, hf, hfe⟩ := Finset.mem_biUnion.mp hmemD.1
      have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
      have hf_eq : f = boundaryEdgeFace D j :=
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D j
          (directed_edge_mem_face' D f hfe).1
          (directed_edge_mem_face' D f hfe).2
      rwa [← hf_eq]
    hNonArc := hbd_in_arc
    hEarDisj := fun _ _ h => by cases h
    hBackDisj := fun dec hExcArc hExcB _ hcf c hbc => by
      have hL := dec.backFace_left c; have hR := dec.backFace_right c
      have hsubL := lf.hSub _ hbc hL; have hsubR := lf.hSub _ hbc hR
      simp only [Finset.mem_insert, Finset.mem_singleton, hp_eq, hlfx] at hsubL hsubR
      have ha_ex : ∃ a : Fin 4, dec.startIdx c = ownerStep D a.val lf.k0 := by
        rcases hsubL with h | h | h | h | h | h
        · exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
        · exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
        · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
        · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
        · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
        · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
      have hb_ex : ∃ b : Fin 4, ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = ownerStep D b.val lf.k0 := by
        rcases hsubR with h | h | h | h | h | h
        · exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
        · exact (hnotB_x (h ▸ D.boundary.owner_boundary _)).elim
        · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
        · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
        · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
        · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
      obtain ⟨a, ha⟩ := ha_ex; obtain ⟨b, hb⟩ := hb_ex
      have hadd : ownerStep D (a.val + (dec.capFaces c + 1)) lf.k0 = ownerStep D b.val lf.k0 := by
        rw [show ownerStep D (a.val + (dec.capFaces c + 1)) lf.k0 =
              ownerStep D (dec.capFaces c + 1) (ownerStep D a.val lf.k0) by
              rw [ownerStep, ownerStep, ownerStep, add_comm, Function.iterate_add_apply], ← ha, hb]
      rw [ownerStep_eq_bs', ownerStep_eq_bs'] at hadd
      have hcpos := dec.capFaces_pos c; have hcf1 : dec.capFaces c = 1 := hcf c
      have hba := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp hadd
      have harc : dec.arcEdges c ⊆ leafArc := fun q hq => by
        have hq' := (dec.arcEdges_eq c ▸ hq)
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq'
        obtain ⟨t, rfl⟩ := hq'
        rw [ha]
        exact Finset.mem_image.mpr ⟨⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩, Finset.mem_univ _, by
          dsimp only [ownerStep]; rw [add_comm a.val t.val, Function.iterate_add_apply]⟩
      refine ⟨harc, fun g hg => ?_⟩
      have hbf_mem : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c :=
        hExcArc c ⟨0, by omega⟩
      have hsing : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbf_mem)
          (by rw [dec.excisedFaces_card c, hcf1, Finset.card_singleton])).symm
      rw [hsing, Finset.mem_singleton] at hg; subst hg
      have hqL : dec.startIdx c ∈ leafArc := by
        rw [ha]; exact Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩
      have hdirM : (D.boundary.owner (dec.startIdx c), D.boundary.owner (D.boundary.next (dec.startIdx c))) ∈
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by
        rw [lf.hDir]; simp only [leafArc, Finset.mem_image, Finset.mem_univ, true_and] at hqL
        obtain ⟨r, hr⟩ := hqL; rw [← hr]; fin_cases r
        · exact Finset.mem_insert.mpr (Or.inl (by
            have h0 : ownerStep D 0 lf.k0 = lf.k0 := rfl
            rw [h0]; rfl))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))))
      obtain ⟨f', hf', hfe'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hdirM).1
      have hfeq : f' = boundaryEdgeFace D (dec.startIdx c) :=
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (dec.startIdx c)
          (directed_edge_mem_face' D f' hfe').1
          (directed_edge_mem_face' D f' hfe').2
      rwa [← hfeq]
    hApexAll := fun j hj => by
      have hf := (boundaryEdgeApex_spec D j).1; rw [hj] at hf
      have hinc : boundaryEdgeFace D j ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      exact hbd_in_arc _ (lf.hIncX (by rwa [hlfx])) j rfl
  }⟩

private lemma embLeaf_patch_of_classify (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {x y : Fin D.m} (hx : x ∈ attachedLeafSites D)
    (hxy : VoronoiAdjacent D.center x y) (hyP : y ∈ pureShellSites D) :
    Nonempty (EmbLeafPatch D x y) := by
  cases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
  | leaf4 lf hlfx _ => exact let ⟨pt, _⟩ := embLeaf_patch_of_leaf4 D hT hx hxy hyP lf hlfx; ⟨pt⟩
  | cm4LeftEar lf hlfx _ _ _ _ => exact embLeaf_patch_of_leaf3 D hT hx hxy hyP lf hlfx
  | cm4RightEar lf hlfx _ _ _ _ => exact embLeaf_patch_of_leaf3 D hT hx hxy hyP lf hlfx
  | cm4Deg5 lf hlfx _ _ => exact embLeaf_patch_of_leaf3 D hT hx hxy hyP lf hlfx

set_option maxHeartbeats 2400000 in
/-- Helper: splice `pt: EmbLeafPatch D x y` into `y`'s cyclic star around `y`,
handling BOTH `N_y.card = 1` (`m = 2, s = 2`, `extras = {F 0, F (kw - 1)}`) and
`N_y.card = 2` (`m = 3, s = 2`, `extras = {F 0, F 1, F (kw - 1)}`, using `CR.outerCoreFace j`). -/
private lemma embLeaf_build_y_cap_data (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D)
    {x y : Fin D.m} (hx : x ∈ attachedLeafSites D) (hyP : y ∈ pureShellSites D)
    (hxy : VoronoiAdjacent D.center x y)
    (hIsoY : neighbors D.center y ∩ pureShellSites D = {x})
    (pt : EmbLeafPatch D x y)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1)
    (hN_y_sub : (∃ u ∈ deepShellSites D, neighbors D.center y ∩ deepShellSites D = {u}) ∨
      (∃ j : Fin CR.R, CR.outerCoreApex j = y ∧
        neighbors D.center y ∩ deepShellSites D = {CR.core j, CR.core (finRotate CR.R j)})) :
    ∃ (arc : Finset (Fin D.B)) (F_all : Finset D.Face) (absSet : Finset (Fin nCut))
      (k0_arc : Fin D.B) (hAct : ℕ) (ws : List (Fin D.m)),
      arc = (Finset.univ.image fun j : Fin hAct => ownerStep D j.val k0_arc) ∧
      (F_all.card = hAct + (ws.length - 1) + 2) ∧
      (∀ f ∈ F_all, ∀ z ∈ DeepSites D, z ∉ f.val) ∧
      (∀ f ∈ F_all, x ∈ f.val ∨ y ∈ f.val ∨ (∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∨ f ∈ pt.faces) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ arc ∧ dec.excisedFaces c ⊆ F_all ∧ dec.backFace c ∈ F_all) ∧
      (∀ f ∈ F_all, ∀ c : Fin nCut, dec.backFace c = f →
        c ∈ absSet ∨ dec.arcEdges c ⊆ Finset.univ.image (fun r : Fin pt.hxLen => ownerStep D r.val pt.k0)) ∧
      (∀ c ∈ absSet, y ∈ (dec.backFace c).val) ∧
      (∀ j ∈ arc, (∃ c ∈ absSet, j ∈ dec.arcEdges c) ∨
        j ∈ Finset.univ.image (fun r : Fin pt.hxLen => ownerStep D r.val pt.k0) ∨
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = y) ∧
      (pt.hxLen + 2 * (absSet.filter fun c => dec.capFaces c = 1).card ≤ hAct) ∧
      (Finset.univ.image (fun r : Fin pt.hxLen => ownerStep D r.val pt.k0) ⊆ arc) ∧
      (VoronoiAdjacent D.center (D.boundary.owner k0_arc) y ∧
       VoronoiAdjacent D.center y (D.boundary.owner (ownerStep D hAct k0_arc))) ∧
      (∀ j : Fin D.B, j ∉ arc → boundaryEdgeFace D j ∉ F_all) ∧
      (∀ j : Fin D.B, (boundaryEdgeApex D j = x ∨ boundaryEdgeApex D j = y) → j ∈ arc) ∧
      (ws.head? = some (D.boundary.owner k0_arc)) ∧
      (ws.getLast? = some (D.boundary.owner (ownerStep D hAct k0_arc))) ∧
      (∀ i : ℕ, (hi : i + 1 < ws.length) → VoronoiAdjacent D.center (ws[i]'(by omega)) (ws[i + 1]'hi)) ∧
      (((∃ u, neighbors D.center y ∩ deepShellSites D = {u}) ∧ ws.length = 3) ∨
       ((∃ j : Fin CR.R, neighbors D.center y ∩ deepShellSites D = {CR.core j, CR.core (finRotate CR.R j)}) ∧ ws.length = 4)) ∧
      (hAct ≤ D.B) ∧
      (pt.hxLen ≤ hAct) ∧
      ((∑ f ∈ F_all, scaledFaceArea D f) =
        (∑ j ∈ arc, scaledSectorArea D j) +
        ∑ i : Fin (ws.length - 1),
          cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) ∧
      ((∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) < Real.pi) ∧
      ((∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) ≤ (ncD2HiK : ℝ) / ocK) ∧
      (hAct = 2 → pt.isLeaf4 = true →
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) ≤
          (ncB2 : ℝ) / ocK + scaledFootprintHalfAngle D (D.boundary.owner k0_arc) +
            scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0_arc))) ∧
      (hAct = 3 → pt.isLeaf4 = true → (absSet.filter fun c => dec.capFaces c = 1).card = 0 →
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) ≤
          ((2 * ncB2 : Int) : ℝ) / ocK + scaledFootprintHalfAngle D (D.boundary.owner k0_arc) +
            scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0_arc))) := by
  have hU := hT.1; have hc := ncConsts_sound
  have hxP : x ∈ pureShellSites D := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, fun z hz hadj => ?_⟩
    have hyI : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
    have hzI : z ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz
    have hzy : z ≠ y := fun h =>
      Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D)
        (Finset.mem_filter.mp hyP).1 (h ▸ hz)
    -- Wait: `h` means `z = y`, contradiction with `y ∈ pureShellSites D` (`z ∈ DeepSites D`).
    have hpair : ({y, z} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxy, hyI⟩
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzI⟩
    have hcard := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hzy)] at hcard
    have := (Finset.mem_filter.mp hx).2.1; omega
  have hyInt : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
  have hxInt : x ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1
  have hy_nb := (mem_interiorSites_iff D y).mp hyInt
  have hnotB_x : x ∉ BoundarySites D := (mem_interiorSites_iff D x).mp hxInt
  have hnotB_y : y ∉ BoundarySites D := hy_nb
  let kw := (neighbors D.center y).card
  have hkw4 : 4 ≤ kw := interior_degree_ge_four D hyInt
  obtain ⟨nbr, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hy_nb (k := kw) rfl
  have hnbr_inj : Function.Injective nbr := fun a b hab => F.injective (by rw [(hcyc a).2, (hcyc b).2, hab])
  have hnbr_surj : Function.Surjective nbr :=
    ((Fintype.bijective_iff_injective_and_card nbr).mpr ⟨hnbr_inj, by
      rw [Fintype.card_fin, Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_neighbors.symm)), Fintype.card_coe]⟩).2
  have hv_f (i : Fin kw) : (F i).val.val = {y, (nbr i).val, (nbr (finRotate kw i)).val} := by
    rw [(hcyc i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hy_nb (nbr i)).complete_faces, (hcyc i).1]
  have hF_inj : Function.Injective (fun i : Fin kw => (F i).val) := fun a b h => F.injective (Subtype.ext h)
  have hne_rot (i : Fin kw) : (nbr i).val ≠ (nbr (finRotate kw i)).val := fun h => by
    have he := congrArg Fin.val (hnbr_inj (Subtype.ext h))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at he
    have := i.isLt; by_cases h1 : i.val + 1 < kw
    · rw [Nat.mod_eq_of_lt h1] at he; omega
    · rw [show i.val + 1 = kw by omega, Nat.mod_self] at he; omega
  have hde_f (i : Fin kw) :
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F i).val) =
      {(y, (nbr i).val), ((nbr i).val, (nbr (finRotate kw i)).val), ((nbr (finRotate kw i)).val, y)} := by
    have hp := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hy_nb (nbr i)).positive
    rw [(hcyc i).1] at hp
    exact directedEdges_positiveTriangle_of_pos_orient D (F i).val (nbr i).property.1 (hne_rot i) (nbr _).property.1.symm (hv_f i) hp
  -- Locate `pt.fL` and `pt.fR` inside `F`.
  have hfind_f (f : D.Face) (hyf : y ∈ f.val) : ∃ i : Fin kw, (F i).val = f := by
    obtain ⟨i, hi⟩ := F.surjective ⟨f, hyf⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨iL, hiL⟩ := hfind_f pt.fL (by rw [pt.hfL_val]; simp)
  obtain ⟨iR, hiR⟩ := hfind_f pt.fR (by rw [pt.hfR_val]; simp)
  have hdir_iL : (y, D.boundary.owner pt.k0) ∈
      ({(y, (nbr iL).val), ((nbr iL).val, (nbr (finRotate kw iL)).val), ((nbr (finRotate kw iL)).val, y)} : Finset (Fin D.m × Fin D.m)) := by
    have h := pt.hfL_dir; rw [← hiL, hde_f iL] at h; simpa using h
  have hdir_iR : (D.boundary.owner (ownerStep D pt.hxLen pt.k0), y) ∈
      ({(y, (nbr iR).val), ((nbr iR).val, (nbr (finRotate kw iR)).val), ((nbr (finRotate kw iR)).val, y)} : Finset (Fin D.m × Fin D.m)) := by
    have h := pt.hfR_dir; rw [← hiR, hde_f iR] at h; simpa using h
  have hiL_nb : (nbr iL).val = D.boundary.owner pt.k0 ∧ (nbr (finRotate kw iL)).val = x := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir_iL
    rcases hdir_iL with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, h⟩
    · have hm : x ∈ (F iL).val.val := by rw [hiL, pt.hfL_val]; simp
      rw [hv_f iL, ← h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact (hxy.1 hm).elim
      · exact (hnotB_x (hm ▸ D.boundary.owner_boundary _)).elim
      · exact ⟨h.symm, hm.symm⟩
    · exact ((nbr iL).property.1 h1).elim
    · exact (hnotB_y (h.symm ▸ D.boundary.owner_boundary _)).elim
  have hiR_nb : (nbr iR).val = x ∧ (nbr (finRotate kw iR)).val = D.boundary.owner (ownerStep D pt.hxLen pt.k0) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir_iR
    rcases hdir_iR with ⟨h, _⟩ | ⟨_, h2⟩ | ⟨h, _⟩
    · exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
    · exact ((nbr (finRotate kw iR)).property.1 h2).elim
    · have hm : x ∈ (F iR).val.val := by rw [hiR, pt.hfR_val]; simp
      rw [hv_f iR, ← h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact (hxy.1 hm).elim
      · exact ⟨hm.symm, h.symm⟩
      · exact (hnotB_x (hm ▸ D.boundary.owner_boundary _)).elim
  have hiR_eq : iR = finRotate kw iL := hnbr_inj (Subtype.ext (hiR_nb.1.trans hiL_nb.2.symm))
  -- Root the cyclic star at `s0`:
  -- `m_deep = 1`: `nbr s0 = u`;
  -- `m_deep = 2`: `F s0 = CR.outerCoreFace j`, `nbr s0 = CR.core (finRotate j)`, `nbr (rotPow 1 s0) = CR.core j`.
  have hroot : ∃ (s0 : Fin kw) (m_deep : ℕ) (deepTail : List (Fin D.m)),
      (m_deep = 1 ∧ ∃ u ∈ deepShellSites D, deepTail = [u] ∧
        neighbors D.center y ∩ deepShellSites D = {u} ∧ (nbr s0).val = u) ∨
      (m_deep = 2 ∧ ∃ j : Fin CR.R,
        deepTail = [CR.core j, CR.core (finRotate CR.R j)] ∧
        neighbors D.center y ∩ deepShellSites D = {CR.core j, CR.core (finRotate CR.R j)} ∧
        (nbr s0).val = CR.core (finRotate CR.R j) ∧
        (nbr (rotPow kw 1 s0)).val = CR.core j) := by
    rcases hN_y_sub with ⟨u, huDS, h1⟩ | ⟨j, hjAp, h2⟩
    · have hu_adj : VoronoiAdjacent D.center y u :=
        mem_neighbors.mp (Finset.mem_inter.mp (by rw [h1]; simp : u ∈ neighbors D.center y ∩ deepShellSites D)).1
      obtain ⟨su, hsu⟩ := hnbr_surj ⟨u, hu_adj⟩
      exact ⟨su, 1, [u], Or.inl ⟨rfl, u, huDS, rfl, h1, congrArg Subtype.val hsu⟩⟩
    · have hF_mem : CR.outerCoreFace j ∈ Finset.univ.image (fun i : Fin kw => (F i).val) := by
        have hinc : CR.outerCoreFace j ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hjAp]; exact (CR.outerCoreApex_spec j).1⟩
        obtain ⟨s0, hs0⟩ := F.surjective ⟨CR.outerCoreFace j, by rw [← hjAp]; exact (CR.outerCoreApex_spec j).1⟩
        exact Finset.mem_image.mpr ⟨s0, Finset.mem_univ _, congrArg Subtype.val hs0⟩
      obtain ⟨s0, _, hs0_F⟩ := Finset.mem_image.mp hF_mem
      have hs0_yx : (nbr s0).val = CR.core (finRotate CR.R j) ∧ (nbr (finRotate kw s0)).val = CR.core j := by
        have hpd := (CR.outerCoreFace_spec j).2.2.2
        rw [← hs0_F, hde_f s0] at hpd
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpd
        have hap := CR.outerCoreApex_spec j
        rcases hpd with ⟨h1, _⟩ | ⟨h1, h2'⟩ | ⟨_, h2'⟩
        · exact (hap.2.2.1 (hjAp.symm ▸ h1.symm)).elim
        · exact ⟨h1.symm, h2'.symm⟩
        · exact (hap.2.1 (hjAp.symm ▸ h2'.symm)).elim
      exact ⟨s0, 2, [CR.core j, CR.core (finRotate CR.R j)], Or.inr ⟨rfl, j, rfl, h2, hs0_yx.1, hs0_yx.2⟩⟩
  obtain ⟨s0, m_deep, deepTail, hrt⟩ := hroot
  have hmd_cases : (m_deep = 1 ∧ deepTail.length = 1) ∨ (m_deep = 2 ∧ deepTail.length = 2) := by
    rcases hrt with ⟨hm1, _, _, _, _⟩ | ⟨hm2, _, hd, _, _, _⟩
    · left; refine ⟨hm1, ?_⟩; subst hm1; rename_i h; simp_all
    · right; exact ⟨hm2, by simp [hd]⟩
  have hmd_pos : 1 ≤ m_deep ∧ m_deep ≤ 2 := by rcases hmd_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hnb_not_D (idx : Fin kw) : (nbr idx).val ∉ DeepSites D :=
    fun hD => (Finset.mem_filter.mp hyP).2 _ hD (nbr idx).property
  have hnb_is_B_of_ge (r : ℕ) (hr_lo : m_deep ≤ r) (hr_hi : r < kw)
      (hne_x : (nbr (rotPow kw r s0)).val ≠ x) : (nbr (rotPow kw r s0)).val ∈ BoundarySites D := by
    let idx := rotPow kw r s0
    rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D (nbr idx).val with hB | hS | hD
    · exact hB
    · exfalso
      by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center (nbr idx).val z
      · have hm : (nbr idx).val ∈ neighbors D.center y ∩ deepShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr (nbr idx).property, Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
        rcases hrt with ⟨hm1, u, _, _, hEq1, hsu⟩ | ⟨hm2, j, _, hEq2, hsv, hsu⟩
        · rw [hEq1, Finset.mem_singleton] at hm
          have := rotPow_inj_lt (s := s0) (a := r) (b := 0) hr_hi (by omega)
            (hnbr_inj (Subtype.ext (hm.trans (by simpa [rotPow_zero] using hsu.symm)))); omega
        · rw [hEq2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with he | he
          · have := rotPow_inj_lt (s := s0) (a := r) (b := 1) hr_hi (by omega)
              (hnbr_inj (Subtype.ext (he.trans hsu.symm))); omega
          · have := rotPow_inj_lt (s := s0) (a := r) (b := 0) hr_hi (by omega)
              (hnbr_inj (Subtype.ext (he.trans (by simpa [rotPow_zero] using hsv.symm)))); omega
      · push Not at hDS
        have hm : (nbr idx).val ∈ neighbors D.center y ∩ pureShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr (nbr idx).property, Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
        rw [hIsoY, Finset.mem_singleton] at hm; exact hne_x hm
    · exact (hnb_not_D idx hD).elim
  -- Locate `m_x` (`rotPow kw m_x s0 = finRotate kw iL`, so `nbr m_x = x`, `nbr (m_x - 1) = O_k0`, `nbr (m_x + 1) = O_{k0+hxLen}`).
  have hex_rot (a b : Fin kw) : ∃ d : ℕ, d < kw ∧ rotPow kw d a = b := by
    let d := (b.val + kw - a.val) % kw
    refine ⟨d, Nat.mod_lt _ (by omega), Fin.ext ?_⟩
    have hval (m : ℕ) : (rotPow kw m a).val = (a.val + m) % kw := by
      induction m with
      | zero => simp [rotPow, Nat.mod_eq_of_lt a.isLt]
      | succ m ih => rw [rotPow_succ, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
                         ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + m + 1 = a.val + (m + 1) by omega]
    rw [hval]; dsimp only [d]
    by_cases hle : a.val ≤ b.val
    · rw [show b.val + kw - a.val = (b.val - a.val) + kw by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show b.val - a.val < kw by omega),
          show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
    · rw [Nat.mod_eq_of_lt (show b.val + kw - a.val < kw by omega),
          show a.val + (b.val + kw - a.val) = b.val + kw by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  obtain ⟨mL, hmL_lt, hmL_eq⟩ := hex_rot s0 iL
  have hx_at : (nbr (rotPow kw (mL + 1) s0)).val = x := by
    rw [rotPow_succ, hmL_eq]; exact hiL_nb.2
  have hmL_ge : m_deep ≤ mL := by
    by_contra hlt
    have hBad (w : Fin D.m) (hw : w ∈ deepShellSites D) (hweq : D.boundary.owner pt.k0 = w) : False :=
      (mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hw).1)
        (hweq ▸ D.boundary.owner_boundary pt.k0)
    have hO_at : (nbr (rotPow kw mL s0)).val = D.boundary.owner pt.k0 := by rw [hmL_eq]; exact hiL_nb.1
    rcases hrt with ⟨hm1, u, huDS, _, _, hsu⟩ | ⟨hm2, j, _, _, hsv, hsu⟩
    · have h0 : mL = 0 := by omega
      rw [h0, rotPow_zero, hsu] at hO_at; exact hBad u huDS hO_at.symm
    · rcases (show mL = 0 ∨ mL = 1 by omega) with h0 | h1
      · rw [h0, rotPow_zero, hsv] at hO_at; exact hBad _ (CR.core_mem_deepShell _) hO_at.symm
      · rw [h1, hsu] at hO_at; exact hBad _ (CR.core_mem_deepShell _) hO_at.symm
  have hmL_le : mL + 2 ≤ kw - 1 := by
    have hne_end (c : ℕ) (hc : c < m_deep) : mL + 2 ≠ kw + c := by
      intro heq
      have hwrap : rotPow kw (mL + 2) s0 = rotPow kw c s0 := by
        rw [heq, ← rotPow_mod' (by omega : 0 < kw), Nat.add_mod_left, rotPow_mod' (by omega : 0 < kw)]
      have hO_at : (nbr (rotPow kw (mL + 2) s0)).val = D.boundary.owner (ownerStep D pt.hxLen pt.k0) := by
        rw [show mL + 2 = (mL + 1) + 1 by omega, rotPow_succ, show rotPow kw (mL + 1) s0 = iR by rw [hiR_eq, ← hmL_eq, rotPow_succ]]
        exact hiR_nb.2
      rw [hwrap] at hO_at
      have hBad (w : Fin D.m) (hw : w ∈ deepShellSites D) (hweq : D.boundary.owner (ownerStep D pt.hxLen pt.k0) = w) : False :=
        (mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hw).1)
          (hweq ▸ D.boundary.owner_boundary _)
      rcases hrt with ⟨hm1, u, huDS, _, _, hsu⟩ | ⟨hm2, j, _, _, hsv, hsu⟩
      · have : c = 0 := by omega
        subst this; rw [rotPow_zero, hsu] at hO_at; exact hBad u huDS hO_at.symm
      · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [rotPow_zero, hsv] at hO_at; exact hBad _ (CR.core_mem_deepShell _) hO_at.symm
        · rw [hsu] at hO_at; exact hBad _ (CR.core_mem_deepShell _) hO_at.symm
    have hlt_kw : mL + 2 ≤ kw := by
      by_contra hgt
      have h1 : mL + 1 = kw := by omega
      have : rotPow kw (mL + 1) s0 = s0 := by rw [h1, rotPow_self]
      rw [this] at hx_at
      rcases hrt with ⟨_, u, huDS, _, _, hsu⟩ | ⟨_, j, _, _, hsv, _⟩
      · rw [hsu] at hx_at; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp huDS
        exact (Finset.mem_filter.mp hxP).2 z hz (hx_at ▸ hadj)
      · rw [hsv] at hx_at; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell _)
        exact (Finset.mem_filter.mp hxP).2 z hz (hx_at ▸ hadj)
    have hne0 := hne_end 0 (by omega)
    have hne1 : m_deep = 2 → mL + 2 ≠ kw + 1 := fun h => hne_end 1 (by omega)
    have hne_eq_kw : mL + 2 ≠ kw := by simpa using hne0
    omega
  -- Split `y`'s boundary arc into left (`tL = mL - m_deep` steps), leaf (`pt.hxLen` steps), and right (`tR = kw - 1 - (mL + 2)` steps).
  let tL := mL - m_deep
  let tR := kw - 1 - (mL + 2)
  have hnbL_B (r : ℕ) (hr : r ≤ tL) : (nbr (rotPow kw (m_deep + r) s0)).val ∈ BoundarySites D :=
    hnb_is_B_of_ge (m_deep + r) (by omega) (by omega) fun he => by
      have := rotPow_inj_lt (s := s0) (a := m_deep + r) (b := mL + 1) (by omega) (by omega)
        (hnbr_inj (Subtype.ext (he.trans hx_at.symm))); omega
  have hnbR_B (r : ℕ) (hr : r ≤ tR) : (nbr (rotPow kw (mL + 2 + r) s0)).val ∈ BoundarySites D :=
    hnb_is_B_of_ge (mL + 2 + r) (by omega) (by omega) fun he => by
      have := rotPow_inj_lt (s := s0) (a := mL + 2 + r) (b := mL + 1) (by omega) (by omega)
        (hnbr_inj (Subtype.ext (he.trans hx_at.symm))); omega
  let bsL : Fin (tL + 1) → Fin D.B := fun r =>
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hnbL_B r.val (by omega))).choose
  have hbsL_eq (r : Fin (tL + 1)) : D.boundary.owner (bsL r) = (nbr (rotPow kw (m_deep + r.val) s0)).val :=
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hnbL_B r.val (by omega))).choose_spec
  let bsR : Fin (tR + 1) → Fin D.B := fun r =>
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hnbR_B r.val (by omega))).choose
  have hbsR_eq (r : Fin (tR + 1)) : D.boundary.owner (bsR r) = (nbr (rotPow kw (mL + 2 + r.val) s0)).val :=
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hnbR_B r.val (by omega))).choose_spec
  have hbsL_inj : Function.Injective bsL := fun a b hab => by
    have h := congrArg D.boundary.owner hab; rw [hbsL_eq, hbsL_eq] at h
    have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr_inj (Subtype.ext h)); exact Fin.ext (by omega)
  have hbsR_inj : Function.Injective bsR := fun a b hab => by
    have h := congrArg D.boundary.owner hab; rw [hbsR_eq, hbsR_eq] at h
    have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr_inj (Subtype.ext h)); exact Fin.ext (by omega)
  have hbsL_end : bsL ⟨tL, by omega⟩ = pt.k0 := D.owner_injective <| by
    rw [hbsL_eq, show m_deep + tL = mL by omega, hmL_eq, hiL_nb.1]
  have hbsR_start : bsR ⟨0, by omega⟩ = ownerStep D pt.hxLen pt.k0 := D.owner_injective <| by
    rw [hbsR_eq, show mL + 2 + 0 = (mL + 1) + 1 by omega, rotPow_succ,
        show rotPow kw (mL + 1) s0 = iR by rw [hiR_eq, ← hmL_eq, rotPow_succ], hiR_nb.2]
  have hbs_LR_ne (a : Fin (tL + 1)) (b : Fin (tR + 1)) : bsL a ≠ bsR b := fun hab => by
    have h := congrArg D.boundary.owner hab; rw [hbsL_eq, hbsR_eq] at h
    have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr_inj (Subtype.ext h)); omega
  -- Helper: build optional `StarChordChain` for left side (`tL`) and right side (`tR`).
  have hmkSide (base t : ℕ) (hb_ge : m_deep ≤ base) (hb_end : base + t < kw)
      (bs : Fin (t + 1) → Fin D.B)
      (hbs_eq : ∀ r : Fin (t + 1), D.boundary.owner (bs r) = (nbr (rotPow kw (base + r.val) s0)).val)
      (hbs_inj : Function.Injective bs) :
      ∃ (hActS : ℕ) (arcS : Finset (Fin D.B)) (fanS excS : Finset D.Face) (absS : Finset (Fin nCut)),
        hActS ≥ t ∧ hActS ≤ D.B ∧
        arcS = (Finset.univ.image fun j : Fin hActS => ownerStep D j.val (bs ⟨0, by omega⟩)) ∧
        ownerStep D hActS (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ ∧
        fanS = (Finset.univ.image fun i : Fin t => (F (rotPow kw (base + i.val) s0)).val) ∧
        fanS.card = t ∧ excS.card = hActS - t ∧ Disjoint fanS excS ∧
        (∀ f ∈ excS, f.val ⊆ BoundarySites D) ∧
        (∀ c ∈ absS, dec.arcEdges c ⊆ arcS ∧ dec.excisedFaces c ⊆ excS ∧ dec.backFace c ∈ fanS) ∧
        (∀ f ∈ excS, ∃ c ∈ absS, f ∈ dec.excisedFaces c) ∧
        (∀ f ∈ fanS, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absS) ∧
        (∀ j ∈ arcS, (∀ c ∈ absS, j ∉ dec.arcEdges c) → boundaryEdgeApex D j = y) ∧
        (∀ f ∈ fanS, (∀ c ∈ absS, dec.backFace c ≠ f) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ arcS) ∧
        (∀ j ∈ arcS, (∀ c ∈ absS, j ∉ dec.arcEdges c) → boundaryEdgeFace D j ∈ fanS) ∧
        (∑ f ∈ fanS ∪ excS, scaledFaceArea D f) =
          (∑ j ∈ arcS, scaledSectorArea D j) +
          cross (scaledCenter D y) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
          cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2 ∧
        (t = 0 → hActS = 0 ∧ arcS = ∅ ∧ fanS = ∅ ∧ excS = ∅ ∧ absS = ∅) ∧
        (1 ≤ t → (absS.filter fun c => dec.capFaces c = 1).card = 0 → hActS = t) ∧
        (2 * (absS.filter fun c => dec.capFaces c = 1).card ≤ hActS) ∧
        (∀ i : Fin t, (absS.filter fun c => dec.capFaces c = 1).card = 0 →
          ownerStep D 1 (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩) := by
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨0, ∅, ∅, ∅, ∅, le_rfl, Nat.zero_le _, by simp, by simp [ownerStep], by simp,
        by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => by omega, by simp, fun i => Fin.elim0 i⟩
      have h0 : (⟨0, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := rfl
      simp [cross]; ring
    · have ht_pos : 1 ≤ t := by omega
      let fs : Fin t → D.Face := fun i => (F (rotPow kw (base + i.val) s0)).val
      have hfs_inj : Function.Injective fs := fun a b hab => by
        have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF_inj hab); exact Fin.ext (by omega)
      have hfs_val (i : Fin t) : (fs i).val = {y, D.boundary.owner (bs ⟨i.val, by omega⟩),
          D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} := by
        rw [hbs_eq, hbs_eq]; have h := hv_f (rotPow kw (base + i.val) s0)
        rw [← rotPow_succ, show base + i.val + 1 = base + (i.val + 1) by omega] at h; exact h
      have hfs_dir (i : Fin t) : (D.boundary.owner (bs ⟨i.val, by omega⟩),
          D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)) := by
        rw [hbs_eq, hbs_eq, show (fs i) = (F (rotPow kw (base + i.val) s0)).val from rfl, hde_f]
        rw [← rotPow_succ, show base + i.val + 1 = base + (i.val + 1) by omega]; simp
      have hbs_ne (i : Fin t) : bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hbs_inj h); dsimp only at this; omega
      obtain ⟨ch⟩ := build_star_chord_chain D hT hm30 hB17 dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
        t ht_pos bs fs (fun _ => y) (fun _ => hyInt) hbs_inj hbs_ne hfs_val hfs_dir hfs_inj
      let absS : Finset (Fin nCut) := Finset.univ.biUnion fun i : Fin t =>
        match ch.absOpt i with | none => ∅ | some c => {c}
      let fanS : Finset D.Face := Finset.univ.image fs
      have hdisj : Disjoint fanS ch.exc_all := Finset.disjoint_left.mpr fun f hf he => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        exact hnotB_y (ch.hExc_sub_B (fs i) he (by rw [hfs_val i]; simp))
      have hsum_fan : (∑ f ∈ fanS, scaledFaceArea D f) =
          cross (scaledCenter D y) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
          cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2 +
          ∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
            (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hfs_inj h)]
        have hsp := star_arc_area_sum D hy_nb nbr F hcyc hnbr_inj (by omega) (rotPow kw base s0) t
        have hs1 : (∑ i : Fin t, scaledFaceArea D (F (rotPow kw i.val (rotPow kw base s0))).val) =
            ∑ i : Fin t, scaledFaceArea D (fs i) :=
          Finset.sum_congr rfl fun i _ => by simp [fs, rotPow_add', show i.val + base = base + i.val by omega]
        have hc1 : (∑ i : Fin t, cross (scaledCenter D (nbr (rotPow kw i.val (rotPow kw base s0))).val)
              (scaledCenter D (nbr (rotPow kw (i.val + 1) (rotPow kw base s0))).val) / 2) =
            ∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
              (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
          Finset.sum_congr rfl fun i _ => by
            rw [hbs_eq, hbs_eq]; simp [rotPow_add', show i.val + base = base + i.val by omega, show i.val + 1 + base = base + (i.val + 1) by omega]
        rw [← hs1, hsp, hc1, hbs_eq, hbs_eq, rotPow_add', show base + 0 = base by omega, show t + base = base + t by omega]
      have hge_t : t ≤ ch.hAct := by
        rw [ch.hAct_eq]; calc t = ∑ _i : Fin t, 1 := by simp
          _ ≤ ∑ i : Fin t, ch.hStep i := Finset.sum_le_sum fun i _ => ch.hStep_pos i
      have hgb := starChordChain_gap_bounds D hU hcf_le2 ht_pos ch
      refine ⟨ch.hAct, ch.arc_all, fanS, ch.exc_all, absS, hge_t, ch.hAct_le_B, ch.arc_eq, ch.hEnd,
        rfl, by rw [Finset.card_image_of_injective _ hfs_inj, Finset.card_fin], ch.exc_card, hdisj,
        ch.hExc_sub_B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by omega, ?_, ?_, ?_⟩
      · intro c hcM; obtain ⟨i, _, hci⟩ := Finset.mem_biUnion.mp hcM
        cases hc' : ch.absOpt i with
        | none => rw [hc'] at hci; simp at hci
        | some c' =>
          rw [hc', Finset.mem_singleton] at hci; subst hci
          exact ⟨ch.hAbs_in_arc i c hc',
            fun g hg => by rw [ch.exc_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc', hg]⟩,
            by rw [(ch.hAbs_spec i c hc').2.2]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      · intro f hf; rw [ch.exc_eq] at hf; obtain ⟨i, _, hfi⟩ := Finset.mem_biUnion.mp hf
        cases hc' : ch.absOpt i with
        | none => rw [hc'] at hfi; simp at hfi
        | some c => rw [hc'] at hfi; exact ⟨c, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩, hfi⟩
      · intro f hf c hbc; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        cases hc' : ch.absOpt i with
        | some c' =>
          have hfe := (ch.hAbs_spec i c' hc').2.2
          have hc_eq : c' = c := dec.backFace_inj (hfe.trans hbc.symm); subst c'
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩
        | none =>
          exfalso
          have hso := hBackSOO c; rw [hbc, hfs_val i] at hso
          have h1 : D.boundary.owner (dec.startIdx c) ∈ ({y, D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} : Finset _) :=
            by rw [← hfs_val i, ← hbc]; exact dec.backFace_left c
          have h2 : D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) ∈ ({y, D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} : Finset _) :=
            by rw [← hfs_val i, ← hbc]; exact dec.backFace_right c
          have hstep1 : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
            have := ch.hStep_end i; rw [ch.hStep_eq i, hc'] at this; exact this
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have ha : dec.startIdx c = bs ⟨i.val, by omega⟩ ∨ dec.startIdx c = bs ⟨i.val + 1, by omega⟩ := by
            rcases h1 with h | h | h; exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
            exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
          have hb : ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = bs ⟨i.val, by omega⟩ ∨
              ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = bs ⟨i.val + 1, by omega⟩ := by
            rcases h2 with h | h | h; exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
            exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
          have hc1 := hall1 c
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [ha, hc1, ownerStep_eq_bs'] at hb
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 2) (s := 0) (by omega) (by omega)).mp
              (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using hb); omega
          · rw [ha, hc1, ← hstep1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] at hb
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 2) (s := 1) (by omega) (by omega)).mp hb; omega
          · rw [ha, hc1, ← hstep1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at hb
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 1 + 2) (s := 0) (by omega) (by omega)).mp
              (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using hb); omega
          · rw [ha, hc1, ownerStep_eq_bs'] at hb
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 2) (s := 0) (by omega) (by omega)).mp
              (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using hb); omega
      · intro j hj hno
        obtain ⟨i, hi_ord, rfl⟩ := ch.hNoExc_arc j hj (fun i c hc' hm =>
          hno c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩) hm)
        have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
          have := ch.hStep_end i; rw [ch.hStep_eq i, hi_ord] at this; exact this
        have hbf : fs i = boundaryEdgeFace D (bs ⟨i.val, by omega⟩) :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _ (by rw [hfs_val i]; simp) (by rw [hfs_val i, hn]; simp)
        have hsp := boundaryEdgeApex_spec D (bs ⟨i.val, by omega⟩)
        have hm := hsp.1; rw [← hbf, hfs_val i] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h
        · exact (hsp.2.1 h).elim
        · rw [hn] at hsp; exact (hsp.2.2 h).elim
      · intro f hf hno j hfj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        cases hc' : ch.absOpt i with
        | some c => exact (hno c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩) (ch.hAbs_spec i c hc').2.2).elim
        | none =>
          have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
            have := ch.hStep_end i; rw [ch.hStep_eq i, hc'] at this; exact this
          have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
          have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
          rw [← hfj, hfs_val i] at hL hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hL hR
          have h1 : j = bs ⟨i.val, by omega⟩ ∨ j = bs ⟨i.val + 1, by omega⟩ := by
            rcases hL with h | h | h; exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
            exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
          have h2 : D.boundary.next j = bs ⟨i.val, by omega⟩ ∨ D.boundary.next j = bs ⟨i.val + 1, by omega⟩ := by
            rcases hR with h | h | h; exact (hnotB_y (h ▸ D.boundary.owner_boundary _)).elim
            exact Or.inl (D.owner_injective h); exact Or.inr (D.owner_injective h)
          have hjeq : j = bs ⟨i.val, by omega⟩ := by
            rcases h1 with rfl | rfl
            · rfl
            · exfalso; rcases h2 with h | h
              · rw [← hn] at h
                have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 2) (s := 0) (by omega) (by omega)).mp
                  (by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                      simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h); omega
              · rw [← hn] at h
                have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 2) (s := 1) (by omega) (by omega)).mp
                  (by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                      simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h); omega
          rw [hjeq, ch.arc_eq]
          exact Finset.mem_image.mpr ⟨⟨(Finset.univ.filter fun k : Fin t => k.val < i.val).sum ch.hStep, by
            have := ch.hStep_pos i
            have hle : (Finset.univ.filter fun k : Fin t => k.val < i.val).sum ch.hStep + ch.hStep i ≤ ch.hAct := by
              rw [ch.hAct_eq]
              have hdisj_i : Disjoint (Finset.univ.filter fun k : Fin t => k.val < i.val) {i} :=
                Finset.disjoint_singleton_right.mpr (by simp)
              rw [← Finset.sum_singleton (f := ch.hStep) i, ← Finset.sum_union hdisj_i]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            omega⟩, Finset.mem_univ _, by
              have haux : ∀ m (hm : m ≤ t),
                  ownerStep D ((Finset.univ.filter fun k : Fin t => k.val < m).sum ch.hStep) (bs ⟨0, by omega⟩) =
                  bs ⟨m, by omega⟩ := by
                intro m; induction m with
                | zero => intro _; simp [ownerStep]
                | succ m ih =>
                  intro hm
                  have hf : (Finset.univ.filter fun k : Fin t => k.val < m + 1) =
                      insert ⟨m, by omega⟩ (Finset.univ.filter fun k : Fin t => k.val < m) := by
                    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
                  rw [hf, Finset.sum_insert (by simp), ownerStep, Function.iterate_add_apply]
                  show ownerStep D (ch.hStep ⟨m, by omega⟩)
                    (ownerStep D ((Finset.univ.filter fun k : Fin t => k.val < m).sum ch.hStep) (bs ⟨0, by omega⟩)) = _
                  rw [ih (by omega), ch.hStep_end ⟨m, by omega⟩]
              exact haux i.val (by omega)⟩
      · intro j hj hno
        obtain ⟨i, hi_ord, rfl⟩ := ch.hNoExc_arc j hj (fun i c hc' hm =>
          hno c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩) hm)
        have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
          have := ch.hStep_end i; rw [ch.hStep_eq i, hi_ord] at this; exact this
        have hbf : fs i = boundaryEdgeFace D (bs ⟨i.val, by omega⟩) :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _ (by rw [hfs_val i]; simp) (by rw [hfs_val i, hn]; simp)
        rw [← hbf]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · rw [Finset.sum_union hdisj, hsum_fan, ch.hsum_area]; ring
      · intro _ h0
        have he0 : ∀ i : Fin t, ch.absOpt i = none := fun i => by
          cases hc' : ch.absOpt i with
          | none => rfl
          | some c =>
            exfalso
            have hm : c ∈ absS.filter fun c => dec.capFaces c = 1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩, hall1 c⟩
            exact absurd (Finset.card_pos.mpr ⟨c, hm⟩) (by omega)
        rw [ch.hAct_eq]; simp [ch.hStep_eq, he0]
      · have hle_bi : (absS.filter fun c => dec.capFaces c = 1).card ≤
            ∑ i : Fin t, (match ch.absOpt i with | none => 0 | some _ => 1) := by
          have h1 : absS.filter (fun c => dec.capFaces c = 1) ⊆
              Finset.univ.biUnion fun i : Fin t => match ch.absOpt i with | none => ∅ | some c => {c} :=
            Finset.filter_subset _ _
          calc (absS.filter fun c => dec.capFaces c = 1).card
              ≤ _ := (Finset.card_le_card h1).trans Finset.card_biUnion_le
            _ = ∑ i : Fin t, (match ch.absOpt i with | none => 0 | some _ => 1) :=
                Finset.sum_congr rfl fun i _ => by cases ch.absOpt i <;> simp
        rw [ch.hAct_eq]
        calc 2 * (absS.filter fun c => dec.capFaces c = 1).card
            ≤ 2 * ∑ i : Fin t, (match ch.absOpt i with | none => 0 | some _ => 1) := Nat.mul_le_mul_left 2 hle_bi
          _ = ∑ i : Fin t, 2 * (match ch.absOpt i with | none => 0 | some _ => 1) := Finset.mul_sum ..
          _ ≤ ∑ i : Fin t, ch.hStep i := Finset.sum_le_sum fun i _ => by
              cases hc' : ch.absOpt i with
              | none => exact Nat.zero_le _
              | some c =>
                rw [ch.hStep_eq i, hc']; dsimp only; rw [hall1 c]
      · intro i h0
        have he0 : ch.absOpt i = none := by
          cases hc' : ch.absOpt i with
          | none => rfl
          | some c =>
            exfalso
            have hm : c ∈ absS.filter fun c => dec.capFaces c = 1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩, hall1 c⟩
            exact absurd (Finset.card_pos.mpr ⟨c, hm⟩) (by omega)
        have := ch.hStep_end i; rw [ch.hStep_eq i, he0] at this; exact this
  obtain ⟨hActL, arcL, fanL, excL, absL, hL_ge, hL_leB, harcL_eq, hL_end, hfanL_eq, hfanL_c, hexcL_c,
      hdisjL, hexcL_B, hL_abs, hL_exc_cov, hL_bk, hL_apex, hL_nt, hL_in_fan, hL_area, _, _, hL_2e, hL_step1⟩ :=
    hmkSide m_deep tL le_rfl (by omega) bsL hbsL_eq hbsL_inj
  obtain ⟨hActR, arcR, fanR, excR, absR, hR_ge, hR_leB, harcR_eq, hR_end, hfanR_eq, hfanR_c, hexcR_c,
      hdisjR, hexcR_B, hR_abs, hR_exc_cov, hR_bk, hR_apex, hR_nt, hR_in_fan, hR_area, _, _, hR_2e, hR_step1⟩ :=
    hmkSide (mL + 2) tR (by omega) (by omega) bsR hbsR_eq hbsR_inj
  let k0_arc : Fin D.B := bsL ⟨0, by omega⟩
  let hAct : ℕ := hActL + pt.hxLen + hActR
  let leafArc : Finset (Fin D.B) := Finset.univ.image fun r : Fin pt.hxLen => ownerStep D r.val pt.k0
  let arc : Finset (Fin D.B) := Finset.univ.image fun j : Fin hAct => ownerStep D j.val k0_arc
  have hleafArc_eq : leafArc = Finset.univ.image fun r : Fin pt.hxLen => ownerStep D (hActL + r.val) k0_arc := by
    ext q; simp only [leafArc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨r, rfl⟩ <;> refine ⟨r, ?_⟩
    · rw [← hbsL_end, ← hL_end, ownerStep, ownerStep, ownerStep, add_comm hActL r.val, Function.iterate_add_apply]
    · rw [← hbsL_end, ← hL_end, ownerStep, ownerStep, ownerStep, add_comm hActL r.val, Function.iterate_add_apply]
  have harcR_shift : arcR = Finset.univ.image fun r : Fin hActR => ownerStep D (hActL + pt.hxLen + r.val) k0_arc := by
    rw [harcR_eq, hbsR_start]
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨r, rfl⟩ <;> refine ⟨r, ?_⟩
    · rw [← hbsL_end, ← hL_end, ownerStep, ownerStep, ownerStep, ownerStep,
          show hActL + pt.hxLen + r.val = r.val + (pt.hxLen + hActL) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply]
    · rw [← hbsL_end, ← hL_end, ownerStep, ownerStep, ownerStep, ownerStep,
          show hActL + pt.hxLen + r.val = r.val + (pt.hxLen + hActL) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply]
  have harc_union : arc = arcL ∪ leafArc ∪ arcR := by
    ext q; simp only [arc, harcL_eq, hleafArc_eq, harcR_shift, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases h1 : j.val < hActL
      · exact Or.inl (Or.inl ⟨⟨j.val, h1⟩, rfl⟩)
      · by_cases h2 : j.val < hActL + pt.hxLen
        · exact Or.inl (Or.inr ⟨⟨j.val - hActL, by omega⟩, by dsimp only; congr 1; omega⟩)
        · exact Or.inr ⟨⟨j.val - (hActL + pt.hxLen), by omega⟩, by dsimp only; congr 1; omega⟩
    · rintro ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact ⟨⟨j.val, by omega⟩, rfl⟩
      · exact ⟨⟨hActL + j.val, by omega⟩, rfl⟩
      · exact ⟨⟨hActL + pt.hxLen + j.val, by omega⟩, rfl⟩
  have hAct_end : ownerStep D hAct k0_arc = bsR ⟨tR, by omega⟩ := by
    have : ownerStep D (hActL + pt.hxLen + hActR) k0_arc =
        ownerStep D hActR (ownerStep D pt.hxLen (ownerStep D hActL k0_arc)) := by
      rw [ownerStep, ownerStep, ownerStep, ownerStep,
          show hActL + pt.hxLen + hActR = hActR + (pt.hxLen + hActL) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply]
    rw [show hAct = hActL + pt.hxLen + hActR from rfl, this, hL_end, hbsL_end, ← hbsR_start, hR_end]
  -- `d_total < π` via `pair_bisector_dot_pos_of_adj D hU hxy` + `chainPolarSpan_lt_pi_of_halfplane`.
  have hxy_lo : (M0 - 2) * upperRadius < DiskCovering.Geometry.Basic.length (scaledCenter D x) ∧
      (M0 - 2) * upperRadius < DiskCovering.Geometry.Basic.length (scaledCenter D y) :=
    ⟨(interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center x (D.boundary.owner pt.k0) from
      DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fL (fun h => hnotB_x (h ▸ D.boundary.owner_boundary _))
        (by rw [pt.hfL_val]; simp) (by rw [pt.hfL_val]; simp))).1,
     (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center y (D.boundary.owner pt.k0) from
      DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fL (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _))
        (by rw [pt.hfL_val]; simp) (by rw [pt.hfL_val]; simp))).1⟩
  have hpb (k : Fin D.B)
      (hadj : VoronoiAdjacent D.center x (D.boundary.owner k) ∨ VoronoiAdjacent D.center y (D.boundary.owner k)) :=
    pair_bisector_dot_pos_of_adj D hU hxy hxy_lo.1 hxy_lo.2 hadj
  have hu_pos := (hpb pt.k0 (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fL
    (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _))
    (by rw [pt.hfL_val]; simp) (by rw [pt.hfL_val]; simp)))).1
  have hdot_mid_ear (k : Fin D.B) (hdp0 : 0 < DiskCovering.Geometry.Basic.dot
      (let e1 : Point :=
         ((scaledCenter D x).1 / DiskCovering.Geometry.Basic.length (scaledCenter D x),
          (scaledCenter D x).2 / DiskCovering.Geometry.Basic.length (scaledCenter D x))
       let e2 : Point :=
         ((scaledCenter D y).1 / DiskCovering.Geometry.Basic.length (scaledCenter D y),
          (scaledCenter D y).2 / DiskCovering.Geometry.Basic.length (scaledCenter D y))
       (e1.1 + e2.1, e1.2 + e2.2)) (scaledCenter D (D.boundary.owner k)))
      (hdp2 : 0 < DiskCovering.Geometry.Basic.dot
      (let e1 : Point :=
         ((scaledCenter D x).1 / DiskCovering.Geometry.Basic.length (scaledCenter D x),
          (scaledCenter D x).2 / DiskCovering.Geometry.Basic.length (scaledCenter D x))
       let e2 : Point :=
         ((scaledCenter D y).1 / DiskCovering.Geometry.Basic.length (scaledCenter D y),
          (scaledCenter D y).2 / DiskCovering.Geometry.Basic.length (scaledCenter D y))
       (e1.1 + e2.1, e1.2 + e2.2)) (scaledCenter D (D.boundary.owner (ownerStep D 2 k))))
      (hsp_lt : (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k)) < Real.pi) :
      0 < DiskCovering.Geometry.Basic.dot
        (let e1 : Point :=
           ((scaledCenter D x).1 / DiskCovering.Geometry.Basic.length (scaledCenter D x),
            (scaledCenter D x).2 / DiskCovering.Geometry.Basic.length (scaledCenter D x))
         let e2 : Point :=
           ((scaledCenter D y).1 / DiskCovering.Geometry.Basic.length (scaledCenter D y),
            (scaledCenter D y).2 / DiskCovering.Geometry.Basic.length (scaledCenter D y))
         (e1.1 + e2.1, e1.2 + e2.2)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
    have hcr1 := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hU).2.1 k
    have hcr2 := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hU).2.1 (D.boundary.next k)
    have hch := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_polar_cross_and_angle D hU k (h := 2) hsp_lt
    have hlen_o (j : Fin D.B) : 0 < DiskCovering.Geometry.Basic.length (scaledCenter D (D.boundary.owner j)) := by
      have hb := (lt_div_iff₀ upperRadius_pos).mp (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B1_radial_band D hU j).1
      have hM : 0 < M0 := by unfold M0; linarith only [DiskCovering.N30.Lower.Residual.Interface.Q0_gt_four]
      nlinarith only [hb, hM, upperRadius_pos]
    have hsin_pos : 0 < Real.sin (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k)) :=
      Real.sin_pos_of_pos_of_lt_pi (Finset.sum_pos (fun j _ => (lemma_B4_ccw_order D hU).2.2.1 _) (by simp)) hsp_lt
    have hcr3 : 0 < cross (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (ownerStep D 2 k))) := by
      have h1 := hch.2.1
      have hM : 0 < M0 := by unfold M0; linarith only [DiskCovering.N30.Lower.Residual.Interface.Q0_gt_four]
      have hpos_r : 0 < DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledNormRadius D (D.boundary.owner k) *
          DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledNormRadius D (D.boundary.owner (ownerStep D 2 k)) *
          Real.sin (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k)) / 2 :=
        div_pos (mul_pos (mul_pos (hM.trans (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B1_radial_band D hU k).1)
          (hM.trans (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B1_radial_band D hU _).1)) hsin_pos) (by norm_num)
      have hpos_d : 0 < cross (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (ownerStep D 2 k))) / 2 / upperRadius ^ 2 := by
        rw [h1]; exact hpos_r
      have := mul_pos hpos_d (sq_pos_of_pos upperRadius_pos)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos upperRadius_pos).ne'] at this; linarith only [this]
    exact DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.dot_pos_of_ccw_between hcr1 hcr2 hcr3 hdp0 hdp2
  have hdp_all : ∀ j : ℕ, j ≤ hAct →
      0 < DiskCovering.Geometry.Basic.dot
        (let e1 : Point :=
           ((scaledCenter D x).1 / DiskCovering.Geometry.Basic.length (scaledCenter D x),
            (scaledCenter D x).2 / DiskCovering.Geometry.Basic.length (scaledCenter D x))
         let e2 : Point :=
           ((scaledCenter D y).1 / DiskCovering.Geometry.Basic.length (scaledCenter D y),
            (scaledCenter D y).2 / DiskCovering.Geometry.Basic.length (scaledCenter D y))
         (e1.1 + e2.1, e1.2 + e2.2)) (scaledCenter D (D.boundary.owner (ownerStep D j k0_arc))) := by
    let e1 : Point :=
      ((scaledCenter D x).1 / DiskCovering.Geometry.Basic.length (scaledCenter D x),
       (scaledCenter D x).2 / DiskCovering.Geometry.Basic.length (scaledCenter D x))
    let e2 : Point :=
      ((scaledCenter D y).1 / DiskCovering.Geometry.Basic.length (scaledCenter D y),
       (scaledCenter D y).2 / DiskCovering.Geometry.Basic.length (scaledCenter D y))
    let uVec : Point := (e1.1 + e2.1, e1.2 + e2.2)
    have hβ_lt_pi : 2 * Real.arcsin (1 / M0) < Real.pi :=
      hc.2.2.2.2.2.2.2.2.2.1.trans_lt
        ((div_lt_div_of_pos_right (Int.cast_lt.mpr (by decide : ocBetaHiK < DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK)) (by norm_num [ocK] : (0 : ℝ) < ocK)).trans_le
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hside_dp' (hActS : ℕ) (kS : Fin D.B) (absS : Finset (Fin nCut))
        (hapex : ∀ q ∈ Finset.univ.image (fun r : Fin hActS => ownerStep D r.val kS),
          (∀ c ∈ absS, q ∉ dec.arcEdges c) → boundaryEdgeApex D q = y)
        (hend_y : VoronoiAdjacent D.center y (D.boundary.owner (ownerStep D hActS kS)))
        (hcov_j : ∀ j : ℕ, j < hActS →
          (∀ c ∈ absS, ownerStep D j kS ∉ dec.arcEdges c) ∨
          (∃ c ∈ absS, ownerStep D j kS = dec.startIdx c ∨ ownerStep D j kS = D.boundary.next (dec.startIdx c)))
        (hdp_abs_end : ∀ c ∈ absS,
          0 < DiskCovering.Geometry.Basic.dot uVec (scaledCenter D (D.boundary.owner (dec.startIdx c))) ∧
          0 < DiskCovering.Geometry.Basic.dot uVec (scaledCenter D (D.boundary.owner (ownerStep D 2 (dec.startIdx c))))) :
        ∀ j : ℕ, j ≤ hActS →
          0 < DiskCovering.Geometry.Basic.dot uVec (scaledCenter D (D.boundary.owner (ownerStep D j kS))) := by
      intro j hj
      by_cases hlast : j = hActS
      · subst hlast; exact (hpb _ (Or.inr hend_y)).2
      · rcases hcov_j j (by omega) with hno | ⟨c, hcM, h0 | h1⟩
        · have hap := hapex (ownerStep D j kS) (Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩) hno
          have hf := (boundaryEdgeApex_spec D (ownerStep D j kS)).1; rw [hap] at hf
          exact (hpb (ownerStep D j kS) (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D (ownerStep D j kS))
            (fun h => hnotB_y (h ▸ D.boundary.owner_boundary (ownerStep D j kS))) hf
            (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (ownerStep D j kS))))).2
        · rw [h0]; exact (hdp_abs_end c hcM).1
        · rw [h1]; exact hdot_mid_ear (dec.startIdx c) (hdp_abs_end c hcM).1 (hdp_abs_end c hcM).2
            (by have := dec.cut_short c; rw [hall1 c] at this; exact this.trans_lt hβ_lt_pi)
    have hdp_of_abs (absS : Finset (Fin nCut))
        (hbk_y : ∀ c ∈ absS, y ∈ (dec.backFace c).val) (c : Fin nCut) (hcM : c ∈ absS) :
        0 < DiskCovering.Geometry.Basic.dot uVec (scaledCenter D (D.boundary.owner (dec.startIdx c))) ∧
        0 < DiskCovering.Geometry.Basic.dot uVec (scaledCenter D (D.boundary.owner (ownerStep D 2 (dec.startIdx c)))) :=
      ⟨(hpb _ (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (dec.backFace c)
        (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (hbk_y c hcM) (dec.backFace_left c)))).2,
       (hpb _ (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (dec.backFace c)
        (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (hbk_y c hcM)
        (by rw [show (2 : ℕ) = dec.capFaces c + 1 by rw [hall1 c]]; exact dec.backFace_right c)))).2⟩
    have h2_edges (c : Fin nCut) (q : Fin D.B) (hq : q ∈ dec.arcEdges c) :
        q = dec.startIdx c ∨ q = D.boundary.next (dec.startIdx c) := by
      rw [dec.arcEdges_eq c, hall1 c] at hq
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨r, rfl⟩ := hq; fin_cases r
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hcov_side (hActS : ℕ) (kS : Fin D.B) (absS : Finset (Fin nCut)) :
        ∀ r : ℕ, r < hActS →
          (∀ c ∈ absS, ownerStep D r kS ∉ dec.arcEdges c) ∨
          (∃ c ∈ absS, ownerStep D r kS = dec.startIdx c ∨ ownerStep D r kS = D.boundary.next (dec.startIdx c)) := by
      intro r _
      by_cases hex : ∃ c ∈ absS, ownerStep D r kS ∈ dec.arcEdges c
      · obtain ⟨c, hcM, hmem⟩ := hex; exact Or.inr ⟨c, hcM, h2_edges c _ hmem⟩
      · push Not at hex; exact Or.inl hex
    intro j hj
    by_cases h1 : j ≤ hActL
    · exact hside_dp' hActL k0_arc absL
        (fun q hq => hL_apex q (harcL_eq.symm ▸ hq))
        (by rw [hL_end, hbsL_end]; exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fL
              (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (by rw [pt.hfL_val]; simp) (by rw [pt.hfL_val]; simp))
        (hcov_side hActL k0_arc absL)
        (hdp_of_abs absL fun c hc => by
          have hf := (hL_abs c hc).2.2; rw [hfanL_eq] at hf
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hf; rw [← hi, hv_f]; simp) j h1
    · by_cases h2 : j ≤ hActL + pt.hxLen
      · have hstep_eq : ownerStep D j k0_arc = ownerStep D (j - hActL) pt.k0 := by
          rw [← hbsL_end, ← hL_end]; dsimp only [ownerStep]
          rw [← Function.iterate_add_apply, show (j - hActL) + hActL = j by omega]
        rw [hstep_eq]
        by_cases h0 : j - hActL = 0
        · rw [h0]; exact (hpb pt.k0 (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fL
            (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (by rw [pt.hfL_val]; simp) (by rw [pt.hfL_val]; simp)))).2
        · by_cases hE : j - hActL = pt.hxLen
          · rw [hE]; exact (hpb _ (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fR
              (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (by rw [pt.hfR_val]; simp) (by rw [pt.hfR_val]; simp)))).2
          · have hhx := pt.hxLen_eq
            by_cases hl4 : pt.isLeaf4 = true
            · have h1' : j - hActL = 1 := by simp [hl4] at hhx; omega
              rw [h1']
              have hgap2 : (∑ r : Fin 2, scaledPolarGap D (ownerStep D r.val pt.k0)) < Real.pi := by
                have hb := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B3_scaled D hU
                have ha := fun k => (scaledFootprintHalfAngle_mem D hU k).2
                rw [Fin.sum_univ_two]
                have : (4 : ℝ) * ((ocAlphaHiK : ℝ) / ocK) < Real.pi := by
                  have hnum : (4 : ℝ) * ((ocAlphaHiK : ℝ) / ocK) < (DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK : ℝ) / ocK := by
                    norm_num [ocAlphaHiK, DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK, ocK]
                  linarith only [hnum, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                have ha' (k : Fin D.B) : scaledFootprintHalfAngle D (D.boundary.owner k) ≤ (ocAlphaHiK : ℝ) / ocK :=
                  (scaledFootprintHalfAngle_mem D hU k).2.trans (by rw [alphaMax_Q0_eq]; exact hc.2.2.2.2.2.2.2.2.1)
                simp only [Fin.val_zero, Fin.val_one, ownerStep,
                           Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
                linarith only [(hb pt.k0).2, (hb (D.boundary.next pt.k0)).2, ha' pt.k0,
                  ha' (D.boundary.next pt.k0), ha' (D.boundary.next (D.boundary.next pt.k0)), this]
              exact hdot_mid_ear pt.k0
                (hpb pt.k0 (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fL
                  (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (by rw [pt.hfL_val]; simp) (by rw [pt.hfL_val]; simp)))).2
                (by have hl2 : pt.hxLen = 2 := by simp [hl4] at hhx; exact hhx
                    exact (hpb (ownerStep D 2 pt.k0) (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fR
                      (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (by rw [pt.hfR_val, hl2]; simp) (by rw [pt.hfR_val, hl2]; simp)))).2)
                hgap2
            · have hl3 : pt.hxLen = 3 := by
                have hf : pt.isLeaf4 = false := Bool.eq_false_iff.mpr hl4
                simp [hf] at hhx; exact hhx
              have hgap3 : (∑ r : Fin 3, scaledPolarGap D (ownerStep D r.val pt.k0)) < Real.pi := by
                have hb := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B3_scaled D hU
                have ha := fun k => (scaledFootprintHalfAngle_mem D hU k).2
                rw [Fin.sum_univ_three]
                have : (6 : ℝ) * ((ocAlphaHiK : ℝ) / ocK) < Real.pi := by
                  have hnum : (6 : ℝ) * ((ocAlphaHiK : ℝ) / ocK) < (DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK : ℝ) / ocK := by
                    norm_num [ocAlphaHiK, DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK, ocK]
                  linarith only [hnum, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                have ha' (k : Fin D.B) : scaledFootprintHalfAngle D (D.boundary.owner k) ≤ (ocAlphaHiK : ℝ) / ocK :=
                  (scaledFootprintHalfAngle_mem D hU k).2.trans (by rw [alphaMax_Q0_eq]; exact hc.2.2.2.2.2.2.2.2.1)
                simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ownerStep,
                           Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
                linarith only [(hb pt.k0).2, (hb (D.boundary.next pt.k0)).2,
                  (hb (D.boundary.next (D.boundary.next pt.k0))).2,
                  ha' pt.k0, ha' (D.boundary.next pt.k0),
                  ha' (D.boundary.next (D.boundary.next pt.k0)),
                  ha' (D.boundary.next (D.boundary.next (D.boundary.next pt.k0))), this]
              have hcr (a b : ℕ) (ha : a < b) (hb : b ≤ 3) :
                  0 < cross (scaledCenter D (D.boundary.owner (ownerStep D a pt.k0)))
                            (scaledCenter D (D.boundary.owner (ownerStep D b pt.k0))) := by
                have hsub : (∑ r : Fin (b - a), scaledPolarGap D (ownerStep D r.val (ownerStep D a pt.k0))) ≤
                    ∑ r : Fin 3, scaledPolarGap D (ownerStep D r.val pt.k0) := by
                  have hpos := fun k => ((lemma_B4_ccw_order D hU).2.2.1 k).le
                  rw [Fin.sum_univ_three]
                  rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
                               (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) by omega) with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    simp only [Nat.reduceSub, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
                      Fin.val_zero, Fin.val_one, Fin.val_two, ownerStep,
                      Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq] <;>
                    linarith only [hpos pt.k0, hpos (D.boundary.next pt.k0), hpos (D.boundary.next (D.boundary.next pt.k0))]
                have hpos_s : 0 < ∑ r : Fin (b - a), scaledPolarGap D (ownerStep D r.val (ownerStep D a pt.k0)) :=
                  Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hU).2.2.1 _) (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
                have hlt_s := hsub.trans_lt hgap3
                have hch := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_polar_cross_and_angle D hU (ownerStep D a pt.k0) hlt_s
                have hstep_b : ownerStep D (b - a) (ownerStep D a pt.k0) = ownerStep D b pt.k0 := by
                  dsimp [ownerStep]; rw [← Function.iterate_add_apply, show b - a + a = b by omega]
                rw [hstep_b] at hch
                have hpos_d : 0 < cross (scaledCenter D (D.boundary.owner (ownerStep D a pt.k0)))
                    (scaledCenter D (D.boundary.owner (ownerStep D b pt.k0))) / 2 / upperRadius ^ 2 := by
                  rw [hch.2.1]
                  have hM : 0 < M0 := by unfold M0; linarith only [DiskCovering.N30.Lower.Residual.Interface.Q0_gt_four]
                  exact div_pos (mul_pos (mul_pos (hM.trans (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B1_radial_band D hU _).1)
                    (hM.trans (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B1_radial_band D hU _).1)) (Real.sin_pos_of_pos_of_lt_pi hpos_s hlt_s)) (by norm_num)
                have := mul_pos hpos_d (sq_pos_of_pos upperRadius_pos)
                rw [div_mul_cancel₀ _ (sq_pos_of_pos upperRadius_pos).ne'] at this; linarith only [this]
              have hdp0 := (hpb pt.k0 (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fL
                (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (by rw [pt.hfL_val]; simp) (by rw [pt.hfL_val]; simp)))).2
              have hdp3 := (hpb (ownerStep D 3 pt.k0) (Or.inr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D pt.fR
                (fun h => hnotB_y (h ▸ D.boundary.owner_boundary _)) (by rw [pt.hfR_val, hl3]; simp) (by rw [pt.hfR_val, hl3]; simp)))).2
              rcases (show j - hActL = 1 ∨ j - hActL = 2 by omega) with h1' | h2'
              · rw [h1']; exact DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.dot_pos_of_ccw_between (hcr 0 1 (by decide) (by decide))
                  (hcr 1 3 (by decide) (by decide)) (hcr 0 3 (by decide) (by decide)) hdp0 hdp3
              · rw [h2']; exact DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.dot_pos_of_ccw_between (hcr 0 2 (by decide) (by decide))
                  (hcr 2 3 (by decide) (by decide)) (hcr 0 3 (by decide) (by decide)) hdp0 hdp3
      · have hstep_eq : ownerStep D j k0_arc = ownerStep D (j - (hActL + pt.hxLen)) (bsR ⟨0, by omega⟩) := by
          rw [hbsR_start, ← hbsL_end, ← hL_end]; dsimp [ownerStep]
          simp only [← Function.iterate_add_apply]; congr 1; omega
        rw [hstep_eq]
        exact hside_dp' hActR (bsR ⟨0, by omega⟩) absR
          (fun q hq => hR_apex q (harcR_eq.symm ▸ hq))
          (by rw [hR_end, hbsR_eq]; exact (nbr _).property)
          (hcov_side hActR (bsR ⟨0, by omega⟩) absR)
          (hdp_of_abs absR fun c hc => by
            have hf := (hR_abs c hc).2.2; rw [hfanR_eq] at hf
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hf; rw [← hi, hv_f]; simp)
          (j - (hActL + pt.hxLen)) (by omega)
  have hd_lt_pi : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) < Real.pi :=
    DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chainPolarSpan_lt_pi_of_halfplane D hU hu_pos k0_arc hAct hdp_all
  have hAct_le_B : hAct ≤ D.B := by
    by_contra hgt; push Not at hgt
    have hsum_full : (∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val k0_arc)) = 2 * Real.pi := by
      have hbi : (∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val k0_arc)) =
          ∑ k : Fin D.B, scaledPolarGap D k :=
        Fintype.sum_bijective (fun j : Fin D.B => ownerStep D j.val k0_arc)
          (by refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => ?_, rfl⟩)
              have hb' := hab; simp only [ownerStep_eq_bs'] at hb'
              exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0_arc a.isLt b.isLt).mp hb'))
          _ _ (fun _ => rfl)
      rw [hbi]; exact (lemma_B4_ccw_order D hU).2.2.2
    have hle : ∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val k0_arc) ≤
        ∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc) := by
      let g : ℕ → ℝ := fun n => scaledPolarGap D (ownerStep D n k0_arc)
      have heq1 : (∑ j : Fin hAct, g j.val) = ∑ j : Fin (D.B + (hAct - D.B)), g j.val :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
      have hsplit : (∑ j : Fin (D.B + (hAct - D.B)), g j.val) =
          (∑ j : Fin D.B, g j.val) + (∑ j : Fin (hAct - D.B), g (D.B + j.val)) :=
        Fin.sum_univ_add (fun j : Fin (D.B + (hAct - D.B)) => g j.val)
      change ∑ j : Fin D.B, g j.val ≤ ∑ j : Fin hAct, g j.val
      rw [heq1, hsplit]
      have hnn : 0 ≤ ∑ j : Fin (hAct - D.B), g (D.B + j.val) :=
        Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hU).2.2.1 _).le
      linarith only [hnn]
    linarith only [hd_lt_pi, hsum_full, hle, Real.pi_pos]
  have hd_d2 : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) ≤ (ncD2HiK : ℝ) / ocK :=
    dcap_two_step' D hU hAct_end
      (by rw [show k0_arc = bsL ⟨0, by omega⟩ from rfl, hbsL_eq]; exact (nbr _).property.symm)
      (by rw [hbsR_eq]; exact (nbr _).property)
      hd_lt_pi
  -- Build `extras`, `F_all`, `absSet`, `ws`.
  let extras : Finset D.Face :=
    if m_deep = 1 then {(F s0).val, (F (rotPow kw (kw - 1) s0)).val}
    else {(F s0).val, (F (rotPow kw 1 s0)).val, (F (rotPow kw (kw - 1) s0)).val}
  have hf_ne_y (a b : ℕ) (ha : a < kw) (hb : b < kw) (hab : a ≠ b) :
      (F (rotPow kw a s0)).val ≠ (F (rotPow kw b s0)).val :=
    fun h => hab (rotPow_inj_lt ha hb (hF_inj h))
  have hex_card : extras.card = m_deep + 1 := by
    rcases hmd_cases with ⟨hm1, _⟩ | ⟨hm2, _⟩
    · simp only [extras, hm1, ↓reduceIte,
        show (F s0).val = (F (rotPow kw 0 s0)).val from rfl]
      rw [Finset.card_pair (hf_ne_y 0 (kw - 1) (by omega) (by omega) (by omega))]
    · simp only [extras, hm2, show ¬(2 = 1) by decide, ↓reduceIte,
        show (F s0).val = (F (rotPow kw 0 s0)).val from rfl]
      rw [Finset.card_insert_of_notMem (by simp [hf_ne_y 0 1 (by omega) (by omega) (by omega),
                                                hf_ne_y 0 (kw - 1) (by omega) (by omega) (by omega)]),
          Finset.card_pair (hf_ne_y 1 (kw - 1) (by omega) (by omega) (by omega))]
  have hex_in_F (f : D.Face) (hf : f ∈ extras) :
      ∃ a : ℕ, (a < m_deep ∨ a = kw - 1) ∧ f = (F (rotPow kw a s0)).val := by
    rcases hmd_cases with ⟨hm1, _⟩ | ⟨hm2, _⟩
    · simp only [extras, hm1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact ⟨0, Or.inl (by omega), rfl⟩
      · exact ⟨kw - 1, Or.inr rfl, rfl⟩
    · simp only [extras, hm2, show ¬(2 = 1) by decide, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨0, Or.inl (by omega), rfl⟩
      · exact ⟨1, Or.inl (by omega), rfl⟩
      · exact ⟨kw - 1, Or.inr rfl, rfl⟩
  have hex_has_deep (f : D.Face) (hf : f ∈ extras) : ∃ w ∈ deepShellSites D, w ∈ f.val := by
    obtain ⟨a, ha, rfl⟩ := hex_in_F f hf
    rcases hrt with ⟨hm1, u, huDS, _, _, hsu⟩ | ⟨hm2, j, _, _, hsv, hsu⟩
    · rcases ha with ha | ha
      · have : a = 0 := by omega
        subst this; exact ⟨u, huDS, by rw [hv_f, rotPow_zero, hsu]; simp⟩
      · subst ha; exact ⟨u, huDS, by rw [hv_f, ← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self, hsu]; simp⟩
    · rcases ha with ha | ha
      · by_cases ha0 : a = 0
        · rw [ha0, rotPow_zero]
          exact ⟨CR.core (finRotate CR.R j), CR.core_mem_deepShell _, by
            rw [hv_f, hsv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · rw [hm2] at ha
          have ha1 : a = 1 := Nat.le_antisymm (Nat.le_of_lt_succ ha) (Nat.pos_of_ne_zero ha0)
          rw [ha1]
          exact ⟨CR.core j, CR.core_mem_deepShell _, by
            rw [hv_f (rotPow kw 1 s0), hsu]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · have hrot : rotPow kw (kw - 1 + 1) s0 = s0 := by
          rw [Nat.sub_add_cancel (Nat.one_le_of_lt s0.isLt), rotPow_self]
        have hi := hv_f (rotPow kw (kw - 1) s0)
        rw [← rotPow_succ, hrot, hsv] at hi
        rw [ha]; exact ⟨CR.core (finRotate CR.R j), CR.core_mem_deepShell _, by
          rw [hi]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  let F_all : Finset D.Face := extras ∪ (fanL ∪ excL) ∪ pt.faces ∪ (fanR ∪ excR)
  let absSet : Finset (Fin nCut) := absL ∪ absR
  let ws : List (Fin D.m) := D.boundary.owner k0_arc :: (deepTail ++ [D.boundary.owner (bsR ⟨tR, by omega⟩)])
  -- Pairwise disjointness among `extras`, `fanL`, `excL`, `pt.faces`, `fanR`, `excR`.
  have hdisj_ex_fanL : Disjoint extras fanL := Finset.disjoint_left.mpr fun f hfe hff => by
    obtain ⟨a, ha, rfl⟩ := hex_in_F f hfe; rw [hfanL_eq] at hff
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hff
    have := rotPow_inj_lt (s := s0) (a := a) (b := m_deep + i.val) (by omega) (by omega) (hF_inj hi.symm)
    omega
  have hdisj_ex_fanR : Disjoint extras fanR := Finset.disjoint_left.mpr fun f hfe hff => by
    obtain ⟨a, ha, rfl⟩ := hex_in_F f hfe; rw [hfanR_eq] at hff
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hff
    have := rotPow_inj_lt (s := s0) (a := a) (b := mL + 2 + i.val) (by omega) (by omega) (hF_inj hi.symm)
    omega
  have hdisj_ex_exc (exc : Finset D.Face) (hexcB : ∀ g ∈ exc, g.val ⊆ BoundarySites D) :
      Disjoint extras exc := Finset.disjoint_left.mpr fun f hfe hfx => by
    obtain ⟨w, hwDS, hwf⟩ := hex_has_deep f hfe
    exact (mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hwDS).1) (hexcB f hfx hwf)
  have hdisj_ex_pt : Disjoint extras pt.faces := Finset.disjoint_left.mpr fun f hfe hfp => by
    obtain ⟨w, hwDS, hwf⟩ := hex_has_deep f hfe
    have hsub := pt.hSubVerts f hfp hwf
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hsub
    rcases hsub with (rfl | rfl) | ⟨_, heq⟩
    · obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hwDS; exact (Finset.mem_filter.mp hxP).2 z hz hadj
    · obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hwDS; exact (Finset.mem_filter.mp hyP).2 z hz hadj
    · exact (mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hwDS).1)
        (heq ▸ D.boundary.owner_boundary _)
  have hdisj_fanL_fanR : Disjoint fanL fanR := Finset.disjoint_left.mpr fun f h1 h2 => by
    rw [hfanL_eq] at h1; rw [hfanR_eq] at h2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF_inj (hi.trans hj.symm)); omega
  have hdisj_fanL_pt : Disjoint fanL pt.faces := Finset.disjoint_left.mpr fun f h1 h2 => by
    rw [hfanL_eq] at h1; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    have hy_in : (F (rotPow kw (m_deep + i.val) s0)).val ∈ pt.faces.filter (fun g => y ∈ g.val) :=
      Finset.mem_filter.mpr ⟨h2, by rw [hv_f]; simp⟩
    rw [pt.hIncY] at hy_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with he | he
    · have := rotPow_inj_lt (s := s0) (a := m_deep + i.val) (b := mL) (by omega) (by omega)
        (hF_inj (he.trans (hiL.symm.trans (congrArg (fun k => (F k).val) hmL_eq.symm)))); omega
    · have := rotPow_inj_lt (s := s0) (a := m_deep + i.val) (b := mL + 1) (by omega) (by omega)
        (hF_inj (he.trans (hiR.symm.trans (congrArg (fun k => (F k).val) (hiR_eq.trans (by rw [← hmL_eq, ← rotPow_succ])))))); omega
  have hdisj_fanR_pt : Disjoint fanR pt.faces := Finset.disjoint_left.mpr fun f h1 h2 => by
    rw [hfanR_eq] at h1; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    have hy_in : (F (rotPow kw (mL + 2 + i.val) s0)).val ∈ pt.faces.filter (fun g => y ∈ g.val) :=
      Finset.mem_filter.mpr ⟨h2, by rw [hv_f]; simp⟩
    rw [pt.hIncY] at hy_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with he | he
    · have := rotPow_inj_lt (s := s0) (a := mL + 2 + i.val) (b := mL) (by omega) (by omega)
        (hF_inj (he.trans (hiL.symm.trans (congrArg (fun k => (F k).val) hmL_eq.symm)))); omega
    · have := rotPow_inj_lt (s := s0) (a := mL + 2 + i.val) (b := mL + 1) (by omega) (by omega)
        (hF_inj (he.trans (hiR.symm.trans (congrArg (fun k => (F k).val) (hiR_eq.trans (by rw [← hmL_eq, ← rotPow_succ])))))); omega
  have harc_inj : Function.Injective (fun j : Fin hAct => ownerStep D j.val k0_arc) := fun a b hab => by
    dsimp only at hab; rw [ownerStep_eq_bs', ownerStep_eq_bs'] at hab
    exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0_arc (by omega) (by omega)).mp hab)
  have harc_disj_LR : Disjoint arcL arcR := Finset.disjoint_left.mpr fun q h1 h2 => by
    rw [harcL_eq] at h1; rw [harcR_shift] at h2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val (harc_inj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨hActL + pt.hxLen + b.val, by omega⟩) (ha.trans hb.symm))
    dsimp only at this; omega
  have harc_disj_LX : Disjoint arcL leafArc := Finset.disjoint_left.mpr fun q h1 h2 => by
    rw [harcL_eq] at h1; rw [hleafArc_eq] at h2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val (harc_inj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨hActL + b.val, by omega⟩) (ha.trans hb.symm))
    dsimp only at this; omega
  have harc_disj_XR : Disjoint leafArc arcR := Finset.disjoint_left.mpr fun q h1 h2 => by
    rw [hleafArc_eq] at h1; rw [harcR_shift] at h2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val (harc_inj (a₁ := ⟨hActL + a.val, by omega⟩) (a₂ := ⟨hActL + pt.hxLen + b.val, by omega⟩) (ha.trans hb.symm))
    dsimp only at this; omega
  have hdisj_exc_fan (exc : Finset D.Face) (hexcB : ∀ g ∈ exc, g.val ⊆ BoundarySites D) (fan : Finset D.Face)
      (hfanY : ∀ f ∈ fan, y ∈ f.val) : Disjoint exc fan :=
    Finset.disjoint_left.mpr fun f h1 h2 => hnotB_y (hexcB f h1 (hfanY f h2))
  have hdisj_excL_excR : Disjoint excL excR := Finset.disjoint_left.mpr fun f h1 h2 => by
    obtain ⟨c1, hc1, hf1⟩ := hL_exc_cov f h1
    obtain ⟨c2, hc2, hf2⟩ := hR_exc_cov f h2
    have heq : c1 = c2 := by
      by_contra hne; exact Finset.disjoint_left.mp (dec.excisedFaces_disj hne) hf1 hf2
    subst heq
    have hq_mem : dec.startIdx c1 ∈ dec.arcEdges c1 := by
      rw [dec.arcEdges_eq c1]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c1; omega⟩, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp harc_disj_LR ((hL_abs c1 hc1).1 hq_mem) ((hR_abs c1 hc2).1 hq_mem)
  have hdisj_abs_LR : Disjoint absL absR := Finset.disjoint_left.mpr fun c h1 h2 => by
    have hq_in_c : dec.startIdx c ∈ dec.arcEdges c := by
      rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp harc_disj_LR ((hL_abs c h1).1 hq_in_c) ((hR_abs c h2).1 hq_in_c)
  have hdisj_excL_pt : Disjoint excL pt.faces :=
    Finset.disjoint_left.mpr fun f hf hfp => by
      obtain ⟨c, hc, hfc⟩ := hL_exc_cov f hf
      by_cases hl4 : pt.isLeaf4 = true
      · exact pt.hNoPureB hl4 f hfp (hExcB c f hfc)
      · have hbf_mem : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c :=
          hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
        have hsing : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbf_mem)
            (by rw [dec.excisedFaces_card c, hall1 c, Finset.card_singleton])).symm
        have hq_in_leaf := pt.hNonArc f hfp (dec.startIdx c) (Finset.mem_singleton.mp (hsing ▸ hfc))
        have hq_in_c : dec.startIdx c ∈ dec.arcEdges c := by
          rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩
        exact Finset.disjoint_left.mp harc_disj_LX ((hL_abs c hc).1 hq_in_c) hq_in_leaf
  have hdisj_excR_pt : Disjoint excR pt.faces :=
    Finset.disjoint_left.mpr fun f hf hfp => by
      obtain ⟨c, hc, hfc⟩ := hR_exc_cov f hf
      by_cases hl4 : pt.isLeaf4 = true
      · exact pt.hNoPureB hl4 f hfp (hExcB c f hfc)
      · have hbf_mem : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c :=
          hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
        have hsing : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbf_mem)
            (by rw [dec.excisedFaces_card c, hall1 c, Finset.card_singleton])).symm
        have hq_in_leaf := pt.hNonArc f hfp (dec.startIdx c) (Finset.mem_singleton.mp (hsing ▸ hfc))
        have hq_in_c : dec.startIdx c ∈ dec.arcEdges c := by
          rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩
        exact Finset.disjoint_left.mp harc_disj_XR hq_in_leaf ((hR_abs c hc).1 hq_in_c)
  have hdisj_L_pt : Disjoint (extras ∪ (fanL ∪ excL)) pt.faces := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨hdisj_ex_pt, hdisj_fanL_pt, hdisj_excL_pt⟩
  have hdisj_R_all : Disjoint (extras ∪ (fanL ∪ excL) ∪ pt.faces) (fanR ∪ excR) := by
    refine Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨?_, hdisj_fanR_pt.symm⟩,
       Finset.disjoint_union_left.mpr ⟨?_, hdisj_excR_pt.symm⟩⟩
    · refine Finset.disjoint_union_left.mpr ⟨hdisj_ex_fanR, Finset.disjoint_union_left.mpr ⟨hdisj_fanL_fanR, ?_⟩⟩
      exact hdisj_exc_fan excL hexcL_B fanR fun f hf => by
        rw [hfanR_eq] at hf; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; rw [hv_f]; simp
    · refine Finset.disjoint_union_left.mpr ⟨hdisj_ex_exc excR hexcR_B, Finset.disjoint_union_left.mpr ⟨?_, hdisj_excL_excR⟩⟩
      exact (hdisj_exc_fan excR hexcR_B fanL fun f hf => by
        rw [hfanL_eq] at hf; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; rw [hv_f]; simp).symm
  have hF_card : F_all.card = hAct + (ws.length - 1) + 2 := by
    have hd_all : Disjoint extras (fanL ∪ excL) := Finset.disjoint_union_right.mpr ⟨hdisj_ex_fanL, hdisj_ex_exc excL hexcL_B⟩
    have h1 : (extras ∪ (fanL ∪ excL)).card = extras.card + fanL.card + excL.card := by
      rw [Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint hdisjL, add_assoc]
    have h2 : (fanR ∪ excR).card = fanR.card + excR.card := Finset.card_union_of_disjoint hdisjR
    change (extras ∪ (fanL ∪ excL) ∪ pt.faces ∪ (fanR ∪ excR)).card = _
    rw [Finset.card_union_of_disjoint hdisj_R_all, Finset.card_union_of_disjoint hdisj_L_pt, h1, h2, hex_card, hfanL_c, hexcL_c, hfanR_c, hexcR_c]
    have hptc := pt.hCard; have hpx := pt.hxLen_eq
    have hwl : ws.length - 1 = m_deep + 1 := by
      dsimp [ws]; rcases hmd_cases with ⟨hm1, hdl⟩ | ⟨hm2, hdl⟩
      · simp [hm1, hdl]
      · simp [hm2, hdl]
    rw [hwl]; cases h : pt.isLeaf4 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hptc hpx <;> omega
  -- Exact area telescoping on `F_all`.
  have hfa_y (i : Fin kw) : scaledFaceArea D (F i).val =
      cross (scaledCenter D y) (scaledCenter D (nbr i).val) / 2 +
      cross (scaledCenter D (nbr i).val) (scaledCenter D (nbr (finRotate kw i)).val) / 2 +
      cross (scaledCenter D (nbr (finRotate kw i)).val) (scaledCenter D y) / 2 := by
    have hp := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hy_nb (nbr i)).positive
    rw [(hcyc i).1] at hp
    exact DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.scaledFaceArea_of_pos_orient D (F i).val (nbr i).property.1 (hne_rot i) (nbr _).property.1.symm (hv_f i) hp
  have hex_area : (∑ f ∈ extras, scaledFaceArea D f) =
      cross (scaledCenter D (D.boundary.owner k0_arc)) (scaledCenter D y) / 2 +
      cross (scaledCenter D y) (scaledCenter D (D.boundary.owner (bsR ⟨tR, by omega⟩))) / 2 +
      (∑ i : Fin (ws.length - 1),
        cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) := by
    rcases hrt with ⟨hm1, u, _, hdt, _, hsu⟩ | ⟨hm2, j, hdt, _, hsv, hsu⟩
    · simp only [extras, hm1, ↓reduceIte]
      rw [Finset.sum_pair (by show (F (rotPow kw 0 s0)).val ≠ (F (rotPow kw (kw - 1) s0)).val
                              exact hf_ne_y 0 (kw - 1) (by omega) (by omega) (by omega))]
      have ha0 := hfa_y s0; have haL := hfa_y (rotPow kw (kw - 1) s0)
      rw [show finRotate kw s0 = rotPow kw (m_deep + 0) s0 by rw [hm1, add_zero]; rfl, hsu,
          show (nbr (rotPow kw (m_deep + 0) s0)).val = D.boundary.owner k0_arc from (hbsL_eq ⟨0, by omega⟩).symm] at ha0
      rw [show finRotate kw (rotPow kw (kw - 1) s0) = s0 by rw [← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self], hsu,
          show (nbr (rotPow kw (kw - 1) s0)).val = D.boundary.owner (bsR ⟨tR, by omega⟩) by
            rw [hbsR_eq]; exact congrArg (fun k => (nbr (rotPow kw k s0)).val) (by dsimp [tR]; omega)] at haL
      have hwl2 : ws.length - 1 = 2 := by simp [ws, hdt]
      have hsum2 : (∑ i : Fin (ws.length - 1), cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) =
          cross (scaledCenter D u) (scaledCenter D (D.boundary.owner k0_arc)) / 2 +
          cross (scaledCenter D (D.boundary.owner (bsR ⟨tR, by omega⟩))) (scaledCenter D u) / 2 := by
        have he := Fintype.sum_equiv (finCongr hwl2)
          (fun i : Fin (ws.length - 1) => cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2)
          (fun i : Fin 2 => cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2)
          (fun _ => rfl)
        rw [he, Fin.sum_univ_two]
        dsimp only [Fin.val_zero, Fin.val_one, ws]
        simp [hdt]
      rw [ha0, haL, hsum2]; dsimp [cross]; ring
    · simp only [extras, hm2, show ¬(2 = 1) by decide, ↓reduceIte]
      have hne01 : (F s0).val ≠ (F (rotPow kw 1 s0)).val := hf_ne_y 0 1 (by omega) (by omega) (by omega)
      have hne0L : (F s0).val ≠ (F (rotPow kw (kw - 1) s0)).val := hf_ne_y 0 (kw - 1) (by omega) (by omega) (by omega)
      have hne1L : (F (rotPow kw 1 s0)).val ≠ (F (rotPow kw (kw - 1) s0)).val := hf_ne_y 1 (kw - 1) (by omega) (by omega) (by omega)
      have hnin : (F s0).val ∉ ({(F (rotPow kw 1 s0)).val, (F (rotPow kw (kw - 1) s0)).val} : Finset D.Face) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne0L⟩
      rw [Finset.sum_insert hnin, Finset.sum_pair hne1L]
      have ha0 := hfa_y s0; have ha1 := hfa_y (rotPow kw 1 s0); have haL := hfa_y (rotPow kw (kw - 1) s0)
      rw [show finRotate kw s0 = rotPow kw 1 s0 from rfl, hsv, hsu] at ha0
      rw [show finRotate kw (rotPow kw 1 s0) = rotPow kw (m_deep + 0) s0 by rw [hm2, add_zero, ← rotPow_succ], hsu,
          show (nbr (rotPow kw (m_deep + 0) s0)).val = D.boundary.owner k0_arc from (hbsL_eq ⟨0, by omega⟩).symm] at ha1
      rw [show finRotate kw (rotPow kw (kw - 1) s0) = s0 by rw [← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self], hsv,
          show (nbr (rotPow kw (kw - 1) s0)).val = D.boundary.owner (bsR ⟨tR, by omega⟩) by
            rw [hbsR_eq]; exact congrArg (fun k => (nbr (rotPow kw k s0)).val) (by dsimp [tR]; omega)] at haL
      have hwl3 : ws.length - 1 = 3 := by simp [ws, hdt]
      have hsum3 : (∑ i : Fin (ws.length - 1), cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) =
          cross (scaledCenter D (CR.core j)) (scaledCenter D (D.boundary.owner k0_arc)) / 2 +
          cross (scaledCenter D (CR.core (finRotate CR.R j))) (scaledCenter D (CR.core j)) / 2 +
          cross (scaledCenter D (D.boundary.owner (bsR ⟨tR, by omega⟩))) (scaledCenter D (CR.core (finRotate CR.R j))) / 2 := by
        have he := Fintype.sum_equiv (finCongr hwl3)
          (fun i : Fin (ws.length - 1) => cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2)
          (fun i : Fin 3 => cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2)
          (fun _ => rfl)
        rw [he, Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ws, hdt,
          List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ha0, ha1, haL, hsum3]; dsimp [cross]; ring
  have hsum_all_area : (∑ f ∈ F_all, scaledFaceArea D f) =
      (∑ j ∈ arc, scaledSectorArea D j) +
      ∑ i : Fin (ws.length - 1),
        cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2 := by
    have hd_all : Disjoint extras (fanL ∪ excL) := Finset.disjoint_union_right.mpr ⟨hdisj_ex_fanL, hdisj_ex_exc excL hexcL_B⟩
    change (∑ f ∈ extras ∪ (fanL ∪ excL) ∪ pt.faces ∪ (fanR ∪ excR), scaledFaceArea D f) = _
    rw [Finset.sum_union hdisj_R_all, Finset.sum_union hdisj_L_pt, Finset.sum_union hd_all,
        hex_area, hL_area, pt.hArea, hR_area]
    have hsec_leaf : (∑ j ∈ leafArc, scaledSectorArea D j) =
        ∑ j : Fin pt.hxLen, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val pt.k0)))
          (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) pt.k0))) / 2 := by
      rw [Finset.sum_image (fun a _ b _ h => by
        rw [ownerStep_eq_bs', ownerStep_eq_bs'] at h
        exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D pt.k0 (by omega) (by omega)).mp h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstep : ownerStep D (j.val + 1) pt.k0 = D.boundary.next (ownerStep D j.val pt.k0) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep]; exact DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross D _
    have harc_sum : (∑ j ∈ arc, scaledSectorArea D j) =
        (∑ j ∈ arcL, scaledSectorArea D j) + (∑ j ∈ leafArc, scaledSectorArea D j) + (∑ j ∈ arcR, scaledSectorArea D j) := by
      rw [harc_union, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨harc_disj_LR, harc_disj_XR⟩),
          Finset.sum_union harc_disj_LX]
    rw [harc_sum, hsec_leaf, hbsL_end, hbsR_start, show bsL ⟨0, by omega⟩ = k0_arc from rfl]
    dsimp [cross]; ring
  have hnot_bk_of_b1 {f : D.Face} {w : Fin D.m} (hyf : y ∈ f.val) (hwf : w ∈ f.val)
      (hwy : w ≠ y) (hwB : w ∉ BoundarySites D) (c : Fin nCut) (hbc : dec.backFace c = f) : False := by
    have h1 := hcard_b1_of_2int D hyf hwf hwy.symm hnotB_y hwB
    have h2 := hBackCard c; rw [hbc] at h2; omega
  have hno_exc_edge (c : Fin nCut) (hc_sub : dec.arcEdges c ⊆ arc) (j : Fin D.B)
      (hfeq : boundaryEdgeFace D j ∈ dec.excisedFaces c) (hnot : j ∉ arc) : False := by
    have hbf_mem : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c :=
      hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
    have hsing : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbf_mem)
        (by rw [dec.excisedFaces_card c, hall1 c, Finset.card_singleton])).symm
    have heq := Finset.mem_singleton.mp (hsing ▸ hfeq)
    have hval0 : (boundaryEdgeFace D (dec.startIdx c)).val =
        {D.boundary.owner (dec.startIdx c), D.boundary.owner (D.boundary.next (dec.startIdx c)),
         D.boundary.owner (ownerStep D 2 (dec.startIdx c))} := by
      have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (dec.startIdx c)
      have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (dec.startIdx c)
      have hR2 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (D.boundary.next (dec.startIdx c))
      have heq12 : boundaryEdgeFace D (D.boundary.next (dec.startIdx c)) = boundaryEdgeFace D (dec.startIdx c) :=
        Finset.mem_singleton.mp (hsing ▸ hExcArc c ⟨1, by have := hall1 c; omega⟩)
      have hm2 : D.boundary.owner (ownerStep D 2 (dec.startIdx c)) ∈ (boundaryEdgeFace D (dec.startIdx c)).val := by
        rw [← heq12]; exact hR2
      have h3sub : ({D.boundary.owner (dec.startIdx c), D.boundary.owner (D.boundary.next (dec.startIdx c)),
                     D.boundary.owner (ownerStep D 2 (dec.startIdx c))} : Finset _) ⊆
          (boundaryEdgeFace D (dec.startIdx c)).val := fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le h3sub (by
        rw [(boundaryEdgeFace D _).card,
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _, fun h => ?_⟩
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega : 0 < D.B) (by omega : 2 < D.B)).mp
                (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, ownerStep_eq_bs'] using D.owner_injective h); omega),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_singleton]; intro h
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega : 1 < D.B) (by omega : 2 < D.B)).mp
                (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, ownerStep_eq_bs'] using D.owner_injective h); omega),
            Finset.card_singleton])).symm
    have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
    have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
    rw [heq, hval0] at hL hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL hR
    have hj_in : j = dec.startIdx c ∨ j = D.boundary.next (dec.startIdx c) ∨ j = ownerStep D 2 (dec.startIdx c) :=
      hL.elim (fun h => Or.inl (D.owner_injective h))
        (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
    have hnj_in : D.boundary.next j = dec.startIdx c ∨ D.boundary.next j = D.boundary.next (dec.startIdx c) ∨ D.boundary.next j = ownerStep D 2 (dec.startIdx c) :=
      hR.elim (fun h => Or.inl (D.owner_injective h))
        (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
    rcases hj_in with rfl | rfl | rfl
    · exact hnot (hc_sub (by rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩))
    · exact hnot (hc_sub (by rw [dec.arcEdges_eq c, hall1 c]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩))
    · rcases hnj_in with h | h | h
      · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (r := 3) (s := 0) (by omega) (by omega)).mp
          (by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
              simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h); omega
      · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (r := 3) (s := 1) (by omega) (by omega)).mp
          (by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
              rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _] at h; exact h); omega
      · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (r := 3) (s := 2) (by omega) (by omega)).mp
          (by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h; exact h); omega
  have hno_bk_edge (c : Fin nCut) (j : Fin D.B) (hce : dec.backFace c = boundaryEdgeFace D j) : False := by
    have hcard := hBackCard c; rw [hce] at hcard
    have hsubB : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) =
        (boundaryEdgeFace D j).val ∩ BoundarySites D :=
      Finset.eq_of_subset_of_card_le (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩)
        (by rw [hcard, Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)])
    have hso := hBackSOO c; rw [hce, ← hsubB] at hso
    have h1' : dec.startIdx c = j ∨ dec.startIdx c = D.boundary.next j := by
      have hm : D.boundary.owner (dec.startIdx c) ∈ ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) := by rw [hso]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
    have h2' : ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = j ∨
        ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = D.boundary.next j := by
      have hm : D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) ∈ ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) := by rw [hso]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
    have hc1 := hall1 c
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j (r := 2) (s := 0) (by omega) (by omega)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
    · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j (r := 2) (s := 1) (by omega) (by omega)).mp (by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D j] at h2'; exact h2'); omega
    · rw [h1', hc1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D j, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j (r := 3) (s := 0) (by omega) (by omega)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
    · rw [h1', hc1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D j, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j (r := 3) (s := 1) (by omega) (by omega)).mp h2'; omega
  refine ⟨arc, F_all, absSet, k0_arc, hAct, ws, rfl, hF_card, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hAct_le_B, by omega, hsum_all_area, hd_lt_pi, hd_d2, ?_, ?_⟩
  · intro f hf z hz hzin
    rcases Finset.mem_union.mp hf with h1 | hR
    · rcases Finset.mem_union.mp h1 with h2 | hpt
      · rcases Finset.mem_union.mp h2 with hex | hL
        · obtain ⟨_, _, rfl⟩ := hex_in_F f hex
          rw [hv_f] at hzin; simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
          rcases hzin with h | h | h
          · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hyP).1 (h ▸ hz)
          · exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ (nbr _).property)
          · exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ (nbr _).property)
        · rcases Finset.mem_union.mp hL with hfL | heL
          · rw [hfanL_eq] at hfL; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hfL
            rw [hv_f] at hzin; simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
            rcases hzin with h | h | h
            · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hyP).1 (h ▸ hz)
            · exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ (nbr _).property)
            · exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ (nbr _).property)
          · exact (mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (hexcL_B f heL hzin)
      · exact pt.hNoDeep f hpt z hz hzin
    · rcases Finset.mem_union.mp hR with hfR | heR
      · rw [hfanR_eq] at hfR; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hfR
        rw [hv_f] at hzin; simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
        rcases hzin with h | h | h
        · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hyP).1 (h ▸ hz)
        · exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ (nbr _).property)
        · exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ (nbr _).property)
      · exact (mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (hexcR_B f heR hzin)
  · intro f hf
    rcases Finset.mem_union.mp hf with h1 | hR
    · rcases Finset.mem_union.mp h1 with h2 | hpt
      · rcases Finset.mem_union.mp h2 with hex | hL
        · obtain ⟨_, _, rfl⟩ := hex_in_F f hex; exact Or.inr (Or.inl (by rw [hv_f]; simp))
        · rcases Finset.mem_union.mp hL with hfL | heL
          · rw [hfanL_eq] at hfL; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hfL; exact Or.inr (Or.inl (by rw [hv_f]; simp))
          · obtain ⟨c, hc, hfc⟩ := hL_exc_cov f heL; exact Or.inr (Or.inr (Or.inl ⟨c, Finset.mem_union_left _ hc, hfc⟩))
      · exact Or.inr (Or.inr (Or.inr hpt))
    · rcases Finset.mem_union.mp hR with hfR | heR
      · rw [hfanR_eq] at hfR; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hfR; exact Or.inr (Or.inl (by rw [hv_f]; simp))
      · obtain ⟨c, hc, hfc⟩ := hR_exc_cov f heR; exact Or.inr (Or.inr (Or.inl ⟨c, Finset.mem_union_right _ hc, hfc⟩))
  · intro c hc; rcases Finset.mem_union.mp hc with hL | hR
    · obtain ⟨ha, he, hb⟩ := hL_abs c hL
      exact ⟨by rw [harc_union]; exact ha.trans (Finset.subset_union_left.trans Finset.subset_union_left),
        fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (he hg)))),
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hb)))⟩
    · obtain ⟨ha, he, hb⟩ := hR_abs c hR
      exact ⟨by rw [harc_union]; exact ha.trans Finset.subset_union_right,
        fun g hg => Finset.mem_union_right _ (Finset.mem_union_right _ (he hg)),
        Finset.mem_union_right _ (Finset.mem_union_left _ hb)⟩
  · intro f hf c hbc
    rcases Finset.mem_union.mp hf with h1 | hR
    · rcases Finset.mem_union.mp h1 with h2 | hpt
      · rcases Finset.mem_union.mp h2 with hex | hL
        · obtain ⟨w, hwDS, hwf⟩ := hex_has_deep f hex
          exact (hnot_bk_of_b1 (by obtain ⟨_, _, rfl⟩ := hex_in_F f hex; rw [hv_f]; simp) hwf
            (fun h => by obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hwDS; exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ hadj))
            ((mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hwDS).1)) c hbc).elim
        · rcases Finset.mem_union.mp hL with hfL | heL
          · exact Or.inl (Finset.mem_union_left _ (hL_bk f hfL c hbc))
          · obtain ⟨c', _, hfc'⟩ := hL_exc_cov f heL; exact (dec.backFace_not_excised c c' (hbc ▸ hfc')).elim
      · exact Or.inr (pt.hBackDisj dec hExcArc hExcB hBackCard hall1 c (hbc ▸ hpt)).1
    · rcases Finset.mem_union.mp hR with hfR | heR
      · exact Or.inl (Finset.mem_union_right _ (hR_bk f hfR c hbc))
      · obtain ⟨c', _, hfc'⟩ := hR_exc_cov f heR; exact (dec.backFace_not_excised c c' (hbc ▸ hfc')).elim
  · intro c hc; rcases Finset.mem_union.mp hc with hL | hR
    · have hf := (hL_abs c hL).2.2; rw [hfanL_eq] at hf
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hf; rw [← hi, hv_f]; simp
    · have hf := (hR_abs c hR).2.2; rw [hfanR_eq] at hf
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hf; rw [← hi, hv_f]; simp
  · intro j hj; rw [harc_union] at hj
    rcases Finset.mem_union.mp hj with hLX | hR
    · rcases Finset.mem_union.mp hLX with hL | hX
      · by_cases hex : ∃ c ∈ absL, j ∈ dec.arcEdges c
        · obtain ⟨c, hc, hjm⟩ := hex; exact Or.inl ⟨c, Finset.mem_union_left _ hc, hjm⟩
        · push Not at hex; exact Or.inr (Or.inr (hL_apex j hL hex))
      · exact Or.inr (Or.inl hX)
    · by_cases hex : ∃ c ∈ absR, j ∈ dec.arcEdges c
      · obtain ⟨c, hc, hjm⟩ := hex; exact Or.inl ⟨c, Finset.mem_union_right _ hc, hjm⟩
      · push Not at hex; exact Or.inr (Or.inr (hR_apex j hR hex))
  · have hf_disj : (absL ∪ absR).filter (fun c => dec.capFaces c = 1) =
        absL.filter (fun c => dec.capFaces c = 1) ∪ absR.filter (fun c => dec.capFaces c = 1) :=
      Finset.filter_union ..
    have hcd : (absSet.filter fun c => dec.capFaces c = 1).card =
        (absL.filter fun c => dec.capFaces c = 1).card + (absR.filter fun c => dec.capFaces c = 1).card := by
      change ((absL ∪ absR).filter _).card = _; rw [hf_disj]
      exact Finset.card_union_of_disjoint (hdisj_abs_LR.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    dsimp [hAct]; omega
  · rw [harc_union]; exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact ⟨by rw [show k0_arc = bsL ⟨0, by omega⟩ from rfl, hbsL_eq]; exact (nbr _).property.symm,
           by rw [hAct_end, hbsR_eq]; exact (nbr _).property⟩
  · intro j hj hbf
    have hnot_sub : j ∉ arcL ∧ j ∉ leafArc ∧ j ∉ arcR := by
      rw [harc_union] at hj; simp only [Finset.mem_union, not_or] at hj; exact ⟨hj.1.1, hj.1.2, hj.2⟩
    rcases Finset.mem_union.mp hbf with h1 | hR
    · rcases Finset.mem_union.mp h1 with h2 | hpt
      · rcases Finset.mem_union.mp h2 with hex | hL
        · obtain ⟨w, hwDS, hwf⟩ := hex_has_deep _ hex
          have h1' := hcard_b1_of_2int D (f := boundaryEdgeFace D j) (a := y) (b := w)
            (by obtain ⟨_, _, hfeq⟩ := hex_in_F _ hex; rw [hfeq, hv_f]; simp) hwf
            (fun h => by obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hwDS; exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ hadj))
            hnotB_y
            ((mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hwDS).1))
          have h2' : 2 ≤ ((boundaryEdgeFace D j).val ∩ BoundarySites D).card := by
            have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆
                (boundaryEdgeFace D j).val ∩ BoundarySites D := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
            have := Finset.card_le_card hs
            rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
          omega
        · rcases Finset.mem_union.mp hL with hfL | heL
          · by_cases hbk : ∃ c ∈ absL, dec.backFace c = boundaryEdgeFace D j
            · obtain ⟨c, _, hce⟩ := hbk; exact hno_bk_edge c j hce
            · push Not at hbk; exact hnot_sub.1 (hL_nt _ hfL hbk j rfl)
          · obtain ⟨c, hc, hfc⟩ := hL_exc_cov _ heL
            exact hno_exc_edge c (by rw [harc_union]; exact (hL_abs c hc).1.trans (Finset.subset_union_left.trans Finset.subset_union_left)) j hfc hj
      · exact hnot_sub.2.1 (pt.hNonArc _ hpt j rfl)
    · rcases Finset.mem_union.mp hR with hfR | heR
      · by_cases hbk : ∃ c ∈ absR, dec.backFace c = boundaryEdgeFace D j
        · obtain ⟨c, _, hce⟩ := hbk; exact hno_bk_edge c j hce
        · push Not at hbk; exact hnot_sub.2.2 (hR_nt _ hfR hbk j rfl)
      · obtain ⟨c, hc, hfc⟩ := hR_exc_cov _ heR
        exact hno_exc_edge c (by rw [harc_union]; exact (hR_abs c hc).1.trans Finset.subset_union_right) j hfc hj
  · intro j hj; rw [harc_union]
    rcases hj with hxA | hyA
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (pt.hApexAll j hxA))
    · have hf := (boundaryEdgeApex_spec D j).1; rw [hyA] at hf
      obtain ⟨i, hi⟩ := hfind_f (boundaryEdgeFace D j) hf
      obtain ⟨r, hr_lt, rfl⟩ := hex_rot s0 i
      have hne_end : r ≠ kw - 1 := fun h => by
        subst h
        have hbad (w : Fin D.m) (hw : w ∈ deepShellSites D) (hwe : (nbr (rotPow kw (kw - 1 + 1) s0)).val = w) : False := by
          rw [show kw - 1 + 1 = kw by omega, rotPow_self] at hwe
          have hm : w ∈ (boundaryEdgeFace D j).val := by rw [← hi, hv_f, ← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self, hwe]; simp
          have h1' := hcard_b1_of_2int D (a := y) (b := w) hf hm
            (fun h => by obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hw; exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ hadj))
            hnotB_y ((mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hw).1))
          have h2' : 2 ≤ ((boundaryEdgeFace D j).val ∩ BoundarySites D).card := by
            have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆
                (boundaryEdgeFace D j).val ∩ BoundarySites D := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
            have := Finset.card_le_card hs
            rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
          omega
        rcases hrt with ⟨_, u, huDS, _, _, hsu⟩ | ⟨_, _, _, _, hsv, _⟩
        · exact hbad u huDS (by rw [show kw - 1 + 1 = kw by omega, rotPow_self, hsu])
        · exact hbad _ (CR.core_mem_deepShell _) (by rw [show kw - 1 + 1 = kw by omega, rotPow_self, hsv])
      have hge_md : m_deep ≤ r := by
        by_contra hlt
        have hbad (w : Fin D.m) (hw : w ∈ deepShellSites D) (hwe : (nbr (rotPow kw r s0)).val = w) : False := by
          have hm : w ∈ (boundaryEdgeFace D j).val := by rw [← hi, hv_f, hwe]; simp
          have h1' := hcard_b1_of_2int D (a := y) (b := w) hf hm
            (fun h => by obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hw; exact (Finset.mem_filter.mp hyP).2 z hz (h ▸ hadj))
            hnotB_y ((mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hw).1))
          have h2' : 2 ≤ ((boundaryEdgeFace D j).val ∩ BoundarySites D).card := by
            have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆
                (boundaryEdgeFace D j).val ∩ BoundarySites D := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
            have := Finset.card_le_card hs
            rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
          omega
        rcases hrt with ⟨hm1, u, huDS, _, _, hsu⟩ | ⟨hm2, _, _, _, hsv, hsu⟩
        · have : r = 0 := by omega
          subst this; exact hbad u huDS (by simpa [rotPow_zero] using hsu)
        · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
          · exact hbad _ (CR.core_mem_deepShell _) (by simpa [rotPow_zero] using hsv)
          · exact hbad _ (CR.core_mem_deepShell _) hsu
      have hne_pt : r ≠ mL ∧ r ≠ mL + 1 := by
        constructor <;> intro h <;> subst h
        · have heqL : boundaryEdgeFace D j = pt.fL := hi.symm.trans (by rw [hmL_eq, hiL])
          have h1' := hcard_b1_of_2int D (f := boundaryEdgeFace D j) (a := y) (b := x) (by rw [heqL, pt.hfL_val]; simp) (by rw [heqL, pt.hfL_val]; simp) hxy.1.symm hnotB_y hnotB_x
          have h2' : 2 ≤ ((boundaryEdgeFace D j).val ∩ BoundarySites D).card := by
            have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆
                (boundaryEdgeFace D j).val ∩ BoundarySites D := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
            have := Finset.card_le_card hs
            rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
          omega
        · have heqR : boundaryEdgeFace D j = pt.fR := hi.symm.trans (by rw [rotPow_succ, hmL_eq, ← hiR_eq, hiR])
          have h1' := hcard_b1_of_2int D (f := boundaryEdgeFace D j) (a := y) (b := x) (by rw [heqR, pt.hfR_val]; simp) (by rw [heqR, pt.hfR_val]; simp) hxy.1.symm hnotB_y hnotB_x
          have h2' : 2 ≤ ((boundaryEdgeFace D j).val ∩ BoundarySites D).card := by
            have hs : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆
                (boundaryEdgeFace D j).val ∩ BoundarySites D := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
            have := Finset.card_le_card hs
            rwa [Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at this
          omega
      have hcases : (m_deep ≤ r ∧ r < mL) ∨ (mL + 2 ≤ r ∧ r < kw - 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hfm : boundaryEdgeFace D j ∈ fanL := by
          rw [hfanL_eq]; exact Finset.mem_image.mpr ⟨⟨r - m_deep, by omega⟩, Finset.mem_univ _, by rw [← hi, show m_deep + (r - m_deep) = r by omega]⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hL_nt _ hfm (fun c _ hce => hno_bk_edge c j hce) j rfl))
      · have hfm : boundaryEdgeFace D j ∈ fanR := by
          rw [hfanR_eq]; exact Finset.mem_image.mpr ⟨⟨r - (mL + 2), by omega⟩, Finset.mem_univ _, by rw [← hi, show mL + 2 + (r - (mL + 2)) = r by omega]⟩
        exact Finset.mem_union_right _ (hR_nt _ hfm (fun c _ hce => hno_bk_edge c j hce) j rfl)
  · rfl
  · dsimp [ws]; rcases hrt with ⟨_, u, _, hdt, _⟩ | ⟨_, _, hdt, _, _⟩ <;> simp [hdt, hAct_end]
  · intro i hi; dsimp [ws] at hi ⊢
    rcases hrt with ⟨hm1, u, huDS, hdt, _, hsu⟩ | ⟨hm2, j, hdt, _, hsv, hsu⟩
    · simp only [hdt, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp only [hdt, List.cons_append, List.nil_append, List.getElem_cons_zero]
        exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (F s0).val (fun h =>
          (mem_interiorSites_iff D u).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1) (h.symm ▸ D.boundary.owner_boundary _))
          (by rw [hv_f, show finRotate kw s0 = rotPow kw (m_deep + 0) s0 by rw [hm1, add_zero]; rfl,
                  show (nbr (rotPow kw (m_deep + 0) s0)).val = D.boundary.owner k0_arc from (hbsL_eq ⟨0, by omega⟩).symm]; simp)
          (by rw [hv_f, hsu]; simp)
      · simp only [hdt, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
        exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (F (rotPow kw (kw - 1) s0)).val (fun h =>
          (mem_interiorSites_iff D u).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1) (h ▸ D.boundary.owner_boundary _))
          (by rw [hv_f, ← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self, hsu]; simp)
          (by rw [hv_f, show (nbr (rotPow kw (kw - 1) s0)).val = D.boundary.owner (bsR ⟨tR, by omega⟩) by
                rw [hbsR_eq]; exact congrArg (fun k => (nbr (rotPow kw k s0)).val) (by dsimp [tR]; omega)]; simp)
    · simp only [hdt, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simp only [hdt, List.cons_append, List.nil_append, List.getElem_cons_zero]
        exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (F (rotPow kw 1 s0)).val (fun h =>
          (mem_interiorSites_iff D (CR.core j)).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell j)) (h.symm ▸ D.boundary.owner_boundary _))
          (by rw [hv_f, ← rotPow_succ, show 1 + 1 = m_deep + 0 by omega,
                  show (nbr (rotPow kw (m_deep + 0) s0)).val = D.boundary.owner k0_arc from (hbsL_eq ⟨0, by omega⟩).symm]; simp)
          (by rw [hv_f, hsu]; simp)
      · simp only [hdt, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]; exact CR.core_adj_next j
      · simp only [hdt, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
        have hrot : rotPow kw (kw - 1 + 1) s0 = s0 := by
          rw [Nat.sub_add_cancel (Nat.one_le_of_lt s0.isLt), rotPow_self]
        have hvL := hv_f (rotPow kw (kw - 1) s0)
        rw [← rotPow_succ, hrot, hsv] at hvL
        have hbsR_last : D.boundary.owner (bsR ⟨tR, by omega⟩) = (nbr (rotPow kw (kw - 1) s0)).val := by
          have := hbsR_eq ⟨tR, by omega⟩
          dsimp only at this
          rw [show mL + 2 + tR = kw - 1 by omega] at this
          exact this
        exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (F (rotPow kw (kw - 1) s0)).val (fun h =>
          (mem_interiorSites_iff D (CR.core (finRotate CR.R j))).mp
            (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell (finRotate CR.R j)))
            (h ▸ D.boundary.owner_boundary (bsR ⟨tR, by omega⟩)))
          (by rw [hvL]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (by rw [hvL, ← hbsR_last]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · rcases hrt with ⟨hm1, u, _, hdt, h1, _⟩ | ⟨hm2, j, hdt, h2, _, _⟩
    · exact Or.inl ⟨⟨u, h1⟩, by simp [ws, hdt]⟩
    · exact Or.inr ⟨⟨j, h2⟩, by simp [ws, hdt]⟩
  · intro hh2 hl4
    have hg := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_gap_le_ordinary D hU k0_arc (h := 2) (by decide)
    rw [show hAct = 2 from hh2] at *
    simpa [ncB2, ocAlphaHiK] using hg
  · intro hh3 hl4 _
    have hg := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_gap_le_ordinary D hU k0_arc (h := 3) (by decide)
    rw [show hAct = 3 from hh3] at *
    have hmul : ((3 - 1 : ℕ) : ℝ) * (ncB2 : ℝ) = ((2 * ncB2 : Int) : ℝ) := by push_cast; ring
    rw [hmul] at hg; exact hg

/-! ## Section 3B: Pure-`OCCap` Closures for `N_y.card = 1`, `(17, 2)`, and `(17, 1)` -/

/-- For any `c` with `dec.capFaces c = 1`, if `dec.excisedFaces c` meets `pt.faces`,
then `dec.arcEdges c ⊆ leafArc` (impossible for `leaf4`, and constrained by `pt.hSubVerts` for `leaf3`). -/
private lemma embLeaf_cut_excised_in_leafArc (D : RadialStrictVoronoiCover 30 radius)
    (hB17 : 17 ≤ D.B) {x y : Fin D.m} (hnotB_x : x ∉ BoundarySites D) (hnotB_y : y ∉ BoundarySites D)
    (pt : EmbLeafPatch D x y)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hExcArc : ∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1)
    {c : Fin nCut} {f : D.Face} (hfp : f ∈ pt.faces) (hfc : f ∈ dec.excisedFaces c) :
    dec.arcEdges c ⊆ Finset.univ.image (fun r : Fin pt.hxLen => ownerStep D r.val pt.k0) := by
  by_cases hl4 : pt.isLeaf4 = true
  · exact (pt.hNoPureB hl4 f hfp (hExcB c f hfc)).elim
  · have hl3 : pt.hxLen = 3 := by
      have hf := Bool.eq_false_iff.mpr hl4; have := pt.hxLen_eq; simp [hf] at this; exact this
    have hbf0 : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c :=
      hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
    have hbf1 : boundaryEdgeFace D (D.boundary.next (dec.startIdx c)) ∈ dec.excisedFaces c :=
      hExcArc c ⟨1, by rw [hall1 c]; decide⟩
    have hsing : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbf0)
        (by rw [dec.excisedFaces_card c, hall1 c, Finset.card_singleton])).symm
    have hfe0 : f = boundaryEdgeFace D (dec.startIdx c) := Finset.mem_singleton.mp (hsing ▸ hfc)
    have hfe1 : f = boundaryEdgeFace D (D.boundary.next (dec.startIdx c)) :=
      hfe0.trans (Finset.mem_singleton.mp (hsing ▸ hbf1)).symm
    have hq_in (k : Fin D.B) (hk : D.boundary.owner k ∈ f.val) :
        ∃ a : Fin 4, k = ownerStep D a.val pt.k0 := by
      have hs := pt.hSubVerts f hfp hk
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hs
      rcases hs with (h | h) | ⟨a, ha⟩
      · exact (hnotB_x (h ▸ D.boundary.owner_boundary k)).elim
      · exact (hnotB_y (h ▸ D.boundary.owner_boundary k)).elim
      · exact ⟨⟨a.val, by omega⟩, D.owner_injective ha.symm⟩
    have hO0 : D.boundary.owner (dec.startIdx c) ∈ f.val := by
      rw [hfe0]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
    have hO2 : D.boundary.owner (ownerStep D 2 (dec.startIdx c)) ∈ f.val := by
      rw [hfe1]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
    obtain ⟨a0, ha0⟩ := hq_in _ hO0
    obtain ⟨a2, ha2⟩ := hq_in _ hO2
    have hadd : ownerStep D (a0.val + 2) pt.k0 = ownerStep D a2.val pt.k0 := by
      rw [show ownerStep D (a0.val + 2) pt.k0 = ownerStep D 2 (ownerStep D a0.val pt.k0) by
            rw [ownerStep, ownerStep, ownerStep, add_comm, Function.iterate_add_apply], ← ha0, ha2]
    rw [ownerStep_eq_bs', ownerStep_eq_bs'] at hadd
    have hlt := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D pt.k0 (by omega) (by omega)).mp hadd
    intro q hq
    rw [dec.arcEdges_eq c, hall1 c] at hq
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨t, rfl⟩ := hq
    rw [ha0]
    exact Finset.mem_image.mpr ⟨⟨a0.val + t.val, by have := t.isLt; omega⟩, Finset.mem_univ _, by
      dsimp [ownerStep]; rw [add_comm, Function.iterate_add_apply]⟩

/-- Helper: `rho(α_a)² + rho(α_b)² - 2 rho(α_a) rho(α_b) cos(d) ≤ 4` for two boundary owners
connected by a single Voronoi edge with polar angle `d = ∑_{j < h} δ_{a+j} < π`. -/
private lemma one_step_chord_le_four (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (k0 : Fin D.B) {hAct : ℕ}
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k0) (D.boundary.owner (ownerStep D hAct k0)))
    (hd_lt_pi : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi) :
    let d := ∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)
    radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) ^ 2 +
      radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) ^ 2 -
      2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) *
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) *
        Real.cos d ≤ 4 := by
  intro d
  have hch := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_polar_cross_and_angle D hU k0 hd_lt_pi
  have hsd := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaled_voronoiAdjacent_sqDist_lt D hU hadj
  have hsq : DiskCovering.Geometry.Radial.RadialCapCore.sqDist
      (scaledCenter D (D.boundary.owner k0))
      (scaledCenter D (D.boundary.owner (ownerStep D hAct k0))) / upperRadius ^ 2 =
      DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.chordSq
        (radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)))
        (radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))))
        (DiskCovering.Geometry.Basic.VectorAngle.angle
          (scaledCenter D (D.boundary.owner k0))
          (scaledCenter D (D.boundary.owner (ownerStep D hAct k0)))) := by
    have h := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.sqDist_div_U_sq_eq_chordSq
      (scaledCenter D (D.boundary.owner k0))
      (scaledCenter D (D.boundary.owner (ownerStep D hAct k0)))
    change _ = DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.chordSq
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledNormRadius D (D.boundary.owner k0))
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledNormRadius D (D.boundary.owner (ownerStep D hAct k0))) _ at h
    rwa [DiskCovering.N30.Lower.Residual.Frontend.Realization.scaledNormRadius_eq_radialRho D hU k0,
      DiskCovering.N30.Lower.Residual.Frontend.Realization.scaledNormRadius_eq_radialRho D hU (ownerStep D hAct k0)] at h
  rw [hch.1, DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.chordSq_eq_cos] at hsq
  have hlt4 : DiskCovering.Geometry.Radial.RadialCapCore.sqDist
      (scaledCenter D (D.boundary.owner k0))
      (scaledCenter D (D.boundary.owner (ownerStep D hAct k0))) / upperRadius ^ 2 < 4 :=
    (div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)).mpr hsd
  rw [hsq] at hlt4
  exact hlt4.le

private lemma mem_foldr_arc_union' {D : RadialStrictVoronoiCover 30 radius} {ln ld bh : Int}
    (L : List (OCCap D ln ld bh)) {q : Fin D.B} {C : OCCap D ln ld bh}
    (hC : C ∈ L) (hq : q ∈ C.arc) : q ∈ L.foldr (fun c s => c.arc ∪ s) ∅ := by
  induction L with
  | nil => cases hC
  | cons d ds ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hC with rfl | hds
    · exact Or.inl hq
    · exact Or.inr (ih hds)

private lemma mem_foldr_faces_union' {D : RadialStrictVoronoiCover 30 radius} {ln ld bh : Int}
    (L : List (OCCap D ln ld bh)) {f : D.Face}
    (hf : f ∈ L.foldr (fun c s => c.faces ∪ s) ∅) : ∃ C ∈ L, f ∈ C.faces := by
  induction L with
  | nil => simp at hf
  | cons d ds ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hf
    rcases hf with h | h
    · exact ⟨d, List.mem_cons_self, h⟩
    · obtain ⟨C, hC, hfC⟩ := ih h; exact ⟨C, List.mem_cons_of_mem _ hC, hfC⟩

/-- **Helper: `embLeaf` with `N_y.card = 1` is CLOSED OUTRIGHT in regime `m1`**
for ALL `B ∈ {17, 18}`, `e1 ∈ {0, 1, 2}`, `k* ≥ 5` (margin `> +455,000`). -/
private theorem embLeaf_cut1_closed_m1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB1718 : D.B = 17 ∨ D.B = 18)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D)
    {v₀ x y : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hk5 : 5 ≤ siteDegree D v₀)
    (hx : x ∈ attachedLeafSites D) (hyP : y ∈ pureShellSites D)
    (hxy : VoronoiAdjacent D.center x y)
    (hIsoY : neighbors D.center y ∩ pureShellSites D = {x})
    (pt : EmbLeafPatch D x y)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1)
    (hN1 : ∃ u ∈ deepShellSites D, neighbors D.center y ∩ deepShellSites D = {u}) :
    False := by
  have hU := hT.1; have hB17 : 17 ≤ D.B := by rcases hB1718 with h | h <;> omega
  have hnotB_x : x ∉ BoundarySites D := (mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1)
  have hnotB_y : y ∉ BoundarySites D := (mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1)
  obtain ⟨arc, F_all, absSet, k0_arc, hAct, ws, harc_eq, hF_card, hNoDeep, hCovF, hAbsIn, hBack,
      _hBackY, hArcCov, _hEwB, hLeafArcSub, hEndAdj, hNT, hApex, hWh, hWl, hWa, hWs, hActB, hPx, hArea, hd_lt, hd_d2, hh2_b, _hh3_b⟩ :=
    embLeaf_build_y_cap_data D hT hm30 hB17 CR hx hyP hxy hIsoY pt dec hAllOOO hExcArc hExcB
      hBackCard hBackSOO hcf_le2 hall1 (Or.inl hN1)
  have hws3 : ws.length = 3 := by
    rcases hWs with ⟨_, h3⟩ | ⟨⟨j, hjEq⟩, _⟩
    · exact h3
    · exfalso; obtain ⟨_, _, h1⟩ := hN1; rw [h1] at hjEq
      have hne : CR.core j ≠ CR.core (finRotate CR.R j) := fun h => by
        have hR4 : 4 ≤ CR.R := by have := CR.hR4; omega
        have he := congrArg Fin.val (CR.core_inj h)
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at he
        have := j.isLt; by_cases hlt : j.val + 1 < CR.R
        · rw [Nat.mod_eq_of_lt hlt] at he; omega
        · rw [show j.val + 1 = CR.R by omega, Nat.mod_self] at he; omega
      have h2 := congrArg Finset.card hjEq; rw [Finset.card_singleton, Finset.card_pair hne] at h2; omega
  have h2_le_hAct : 2 ≤ hAct := by
    have := pt.hxLen_eq; cases h : pt.isLeaf4 <;> simp [h] at this <;> omega
  let leafArc : Finset (Fin D.B) := Finset.univ.image fun r : Fin pt.hxLen => ownerStep D r.val pt.k0
  have hCy : ∃ C : OCCap D (-1) 1 1370000, C.arc = arc ∧ C.faces = F_all ∧
      min 4503264 (capCostOf ocCapCerts_m1 "c2cut_2") ≤ C.costK := by
    by_cases hh2 : hAct = 2
    · have hl4 : pt.isLeaf4 = true := by
        have hx1 := pt.hxLen_eq; have hx2 := hPx
        cases hl : pt.isLeaf4
        · simp [hl] at hx1; omega
        · rfl
      have hrC : ocCapCerts_m1.find? (fun r => r.1 == "c2cut_2") =
          some ("c2cut_2", 2, 2, 2, 439612, 1183162, 0, false, 1, [1000000, 1000000], 0, 2000002, 3766475, 4767751) := by
        simp [ocCapCerts_m1]
      obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup checkCapCerts_m1_ok checkCapRowsMeta_parts.2.1 hrC
      have hArea2 : (∑ f ∈ F_all, scaledFaceArea D f) =
          (∑ j ∈ (Finset.univ.image fun t : Fin hAct => ownerStep D t.val k0_arc), scaledSectorArea D j) +
          ∑ i : Fin 2, cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2 := by
        rw [← harc_eq]
        exact hArea.trans (congrArg _ (sum_fin_ws_eq (by rw [hws3]) ws (fun a b => cross (scaledCenter D a) (scaledCenter D b) / 2) (by intro i hi; omega)))
      obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU (by decide) hAbh_nn_m1 hrow hmeta k0_arc hAct
        (by omega) hActB F_all (by rw [hF_card, hws3]; dsimp only; omega) hNoDeep ws (by rw [hws3])
        hWh hWl hWa rfl hArea2 hd_lt
        (by have := hd_d2; rwa [show (ncD2HiK : Int) = 1183162 from rfl] at this)
        ⟨fun _ => by have := hh2_b hh2 hl4; rwa [show (ncB2 : Int) = 439612 from rfl] at this, fun h => by cases h⟩
      exact ⟨C, hCa.trans harc_eq.symm, hCf, (min_le_right _ _).trans (by rw [hCk, hcost])⟩
    · have h3 : 3 ≤ hAct := by omega
      have hArea3 : (∑ f ∈ F_all, scaledFaceArea D f) =
          (∑ j ∈ (Finset.univ.image fun t : Fin hAct => ownerStep D t.val k0_arc), scaledSectorArea D j) +
          ∑ i : Fin rowC2Cut3D2M1.2.2.1, cross (scaledCenter D (ws[i.val + 1]'(by dsimp [rowC2Cut3D2M1] at *; omega))) (scaledCenter D (ws[i.val]'(by dsimp [rowC2Cut3D2M1] at *; omega))) / 2 := by
        rw [← harc_eq]
        exact hArea.trans (congrArg _ (sum_fin_ws_eq (m := rowC2Cut3D2M1.2.2.1) (by rw [hws3]; rfl) ws (fun a b => cross (scaledCenter D a) (scaledCenter D b) / 2) (by intro i hi; omega)))
      obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU (by decide) hAbh_nn_m1
        rowC2Cut3D2M1_ok.1 rowC2Cut3D2M1_ok.2 k0_arc hAct h3 hActB F_all
        (by rw [hF_card, hws3]; simp [rowC2Cut3D2M1]) hNoDeep ws (by rw [hws3]; rfl)
        hWh hWl hWa rfl hArea3 hd_lt hd_d2
        ⟨fun _ => by
          have h0 := (scaledFootprintHalfAngle_mem D hU k0_arc).1
          have hh := (scaledFootprintHalfAngle_mem D hU (ownerStep D hAct k0_arc)).1
          dsimp only [rowC2Cut3D2M1]
          linarith only [hd_d2, h0, hh],
         fun h => by cases h⟩
      exact ⟨C, hCa.trans harc_eq.symm, hCf, (min_le_left _ _).trans (by rw [hCk]; rfl)⟩
  obtain ⟨Cy, hCya, hCyf, hCyCost⟩ := hCy
  have hE1_find : ∃ rE1, ocCapCerts_m1.find? (fun r => r.1 == "e1") = some rE1 ∧
      rE1.2.1 = 2 ∧ rE1.2.2.1 = 1 ∧ rE1.2.2.2.1 = 0 ∧ rE1.2.2.2.2.1 = ncB2 ∧
      rE1.2.2.2.2.2.1 = ocBetaHiK ∧ rE1.2.2.2.2.2.2.1 = 1 ∧
      rE1.2.2.2.2.2.2.2.1 = false ∧ rE1.2.2.2.2.2.2.2.2.2.1 = [500000] := by
    refine ⟨("e1", 2, 1, 0, 439612, 565166, 1, false, 1, [500000], 500000, 447601, 2513043, 1078394),
      by simp [ocCapCerts_m1], by unfold ncB2 ocBetaHiK; decide⟩
  obtain ⟨rE1, hfE1, hspE1⟩ := hE1_find
  let unabs : Finset (Fin nCut) := Finset.univ.filter fun c : Fin nCut =>
    ¬ (c ∈ absSet ∨ dec.arcEdges c ⊆ leafArc)
  obtain ⟨decCaps, _hdLen, hdMem, hdRev, hdPwA, hdPwF⟩ :=
    build_dec_e1_caps D hT (by decide) hAbh_nn_m1 checkCapCerts_m1_ok checkCapRowsMeta_parts.2.1
      hfE1 hspE1 dec hExcB hBackSOO hall1 unabs
  have hdisj_arc (C : OCCap D (-1) 1 1370000) (hC : C ∈ decCaps) : Disjoint Cy.arc C.arc := by
    obtain ⟨c, hcU, hCa, _, _⟩ := hdMem C hC
    have hnot : ¬ (c ∈ absSet ∨ dec.arcEdges c ⊆ leafArc) := (Finset.mem_filter.mp hcU).2
    rw [hCya, hCa, Finset.disjoint_left]; intro j hjY hjC
    have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hjC⟩
    rcases hArcCov j hjY with ⟨c', hc', hjc'⟩ | hjL | hAp
    · have hEq : c = c' := by
        by_contra hne; exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hjC hjc'
      exact hnot (Or.inl (hEq ▸ hc'))
    · by_cases hl4 : pt.isLeaf4 = true
      · have h2 : j = dec.startIdx c ∨ j = D.boundary.next (dec.startIdx c) := by
          rw [dec.arcEdges_eq c, hall1 c] at hjC
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hjC
          obtain ⟨r, rfl⟩ := hjC; fin_cases r; exact Or.inl rfl; exact Or.inr rfl
        have hraw : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D (D.boundary.next (dec.startIdx c)) := by
          have h0 := hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
          have h1 := hExcArc c ⟨1, by rw [hall1 c]; decide⟩
          have h0' : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c := by
            simpa [ownerStep] using h0
          have hs : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0')
              (by rw [dec.excisedFaces_card c, hall1 c, Finset.card_singleton])).symm
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars
          have hpr : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (D.boundary.next (dec.startIdx c)) = dec.startIdx c := by
            rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev]; exact DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext D _
          rw [hpr]; exact (Finset.mem_singleton.mp (hs ▸ h1)).symm
        have hdis := pt.hEarDisj _ hraw hl4
        rcases h2 with rfl | rfl
        · exact hdis.2 (by rwa [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext])
        · exact hdis.1 hjL
      · have hfp : boundaryEdgeFace D j ∈ pt.faces := pt.hArcApex j hjL
        have hfc : boundaryEdgeFace D j ∈ dec.excisedFaces c := by
          rw [dec.arcEdges_eq c, hall1 c] at hjC
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hjC
          obtain ⟨r, rfl⟩ := hjC; exact hExcArc c ⟨r.val, by rw [hall1 c]; exact r.isLt⟩
        exact hnot (Or.inr (embLeaf_cut_excised_in_leafArc D hB17 hnotB_x hnotB_y pt dec hExcArc hExcB hall1 hfp hfc))
    · have hB := boundaryEdgeFace_subset_B' D hj_ooo
      exact hnotB_y (hB (hAp ▸ (boundaryEdgeApex_spec D j).1))
  have hdisj_fac (C : OCCap D (-1) 1 1370000) (hC : C ∈ decCaps) : Disjoint Cy.faces C.faces := by
    obtain ⟨c, hcU, _, hCf, _⟩ := hdMem C hC
    have hnot : ¬ (c ∈ absSet ∨ dec.arcEdges c ⊆ leafArc) := (Finset.mem_filter.mp hcU).2
    rw [hCyf, hCf, Finset.disjoint_left]; intro f hfY hfC
    simp only [Finset.mem_insert] at hfC
    rcases hfC with rfl | hfe
    · exact hnot (hBack _ hfY c rfl)
    · have hfB := hExcB c f hfe
      rcases hCovF f hfY with hxF | hyF | ⟨c', hc', hfc'⟩ | hfp
      · exact hnotB_x (hfB hxF)
      · exact hnotB_y (hfB hyF)
      · have hEq : c = c' := by
          by_contra hne; exact Finset.disjoint_left.mp (dec.excisedFaces_disj hne) hfe hfc'
        exact hnot (Or.inl (hEq ▸ hc'))
      · exact hnot (Or.inr (embLeaf_cut_excised_in_leafArc D hB17 hnotB_x hnotB_y pt dec hExcArc hExcB hall1 hfp hfe))
  have hMarg := embLeaf_numeric_margins_ok
  have he1_nn : 0 ≤ capCostOf ocCapCerts_m1 "e1" := hMarg.2.2.2.2.1
  have hdec_nn : 0 ≤ (decCaps.map OCCap.costK).sum := by
    refine List.sum_nonneg fun z hz => ?_
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hz
    obtain ⟨_, _, _, _, hCk⟩ := hdMem C hC; rwa [hCk]
  have hsd_lo : -1000 ≤ starDeficitK (siteDegree D v₀) := by
    have h29 := siteDegree_le_29 D hm30 v₀
    have hmem : siteDegree D v₀ - 5 ∈ List.range 25 := List.mem_range.mpr (by omega)
    have hh := List.all_eq_true.mp hMarg.2.2.2.2.2.2.2.2.2.2 _ hmem
    simpa [show siteDegree D v₀ - 5 + 5 = siteDegree D v₀ by omega] using of_decide_eq_true hh
  have hclear : bgK D.B (-1) 1 1370000 < ((Cy :: decCaps).map OCCap.costK).sum + starDeficitK (siteDegree D v₀) := by
    simp only [List.map_cons, List.sum_cons]
    rcases hB1718 with h17 | h18
    · rw [h17]; have := hMarg.1; have := hMarg.2.2.1; omega
    · rw [h18]; have := hMarg.2.1; have := hMarg.2.2.2.1; omega
  refine dp_contradiction_of_caps D hT hm30 (by decide) checkBTree_m1_ok btreeSplitsLePi_m1
    hv₀ hk5 (Cy :: decCaps)
    (List.pairwise_cons.mpr ⟨hdisj_arc, hdPwA⟩)
    (List.pairwise_cons.mpr ⟨hdisj_fac, hdPwF⟩) ?_ ?_ hclear
  · intro k hkRaw
    have hcov_pair (q : Fin D.B) (hq : q ∈ oooBoundaryEdges D) :
        q ∈ (Cy :: decCaps).foldr (fun c s => c.arc ∪ s) ∅ := by
      have hbi : q ∈ Finset.univ.biUnion dec.arcEdges := hAllOOO.symm ▸ hq
      obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hbi
      by_cases hu : c ∈ unabs
      · obtain ⟨C, hCM, hCa, _⟩ := hdRev c hu
        exact Finset.mem_union_right _ (mem_foldr_arc_union' decCaps hCM (hCa ▸ hqc))
      · have hor : c ∈ absSet ∨ dec.arcEdges c ⊆ leafArc := by
          by_contra h; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.mem_union_left _ (by
          rw [hCya]; rcases hor with hcA | hcL
          · exact (hAbsIn c hcA).1 hqc
          · exact hLeafArcSub (hcL hqc))
    have hraw_mem := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hkRaw)
    have h1 : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hsp := boundaryEdgeApex_spec D k
      have hm := hsp.1; rw [hraw_mem] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩
    have h2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hsp := boundaryEdgeApex_spec D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)
      have hm := hsp.1; rw [show boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = boundaryEdgeFace D k from hkRaw, hraw_mem] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩
    exact ⟨hcov_pair k h1, hcov_pair _ h2⟩
  · intro k hkNot hfIn
    simp only [List.foldr_cons, Finset.mem_union, not_or] at hkNot
    simp only [List.foldr_cons, Finset.mem_union] at hfIn
    rcases hfIn with hfY | hfD
    · exact hNT k (hCya ▸ hkNot.1) (hCyf ▸ hfY)
    · have hex : ∃ C ∈ decCaps, boundaryEdgeFace D k ∈ C.faces :=
        mem_foldr_faces_union' decCaps hfD
      obtain ⟨C, hCM, hfC⟩ := hex
      obtain ⟨c, _, hCa, hCf, _⟩ := hdMem C hCM
      rw [hCf, Finset.mem_insert] at hfC
      rcases hfC with hbk | hexc
      · have hcard := hBackCard c; rw [← hbk] at hcard
        have hsub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
            (boundaryEdgeFace D k).val ∩ BoundarySites D :=
          Finset.eq_of_subset_of_card_le (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩)
            (by rw [hcard, Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) k)])
        have hso := hBackSOO c; rw [← hbk, ← hsub] at hso
        have h1' : dec.startIdx c = k ∨ dec.startIdx c = D.boundary.next k := by
          have hm : D.boundary.owner (dec.startIdx c) ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [hso]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
        have h2' : ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = k ∨
            ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = D.boundary.next k := by
          have hm : D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [hso]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
        have hc1 := hall1 c
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
        · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (r := 2) (s := 0) (by omega) (by omega)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
        · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (r := 2) (s := 1) (by omega) (by omega)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2'); omega
        · rw [h1', hc1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D k, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (r := 1 + 2) (s := 0) (by omega) (by omega)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
        · rw [h1', hc1, ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D k, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (r := 1 + 2) (s := 1) (by omega) (by omega)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2'); omega
      · have h0 := hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
        have h0' : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c := by simpa [ownerStep] using h0
        have hs : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0')
            (by rw [dec.excisedFaces_card c, hall1 c, Finset.card_singleton])).symm
        have heq := Finset.mem_singleton.mp (hs ▸ hexc)
        have h1 := hExcArc c ⟨1, by rw [hall1 c]; decide⟩
        have heq12 := Finset.mem_singleton.mp (hs ▸ h1)
        have h3sub : ({D.boundary.owner (dec.startIdx c), D.boundary.owner (D.boundary.next (dec.startIdx c)),
                       D.boundary.owner (ownerStep D 2 (dec.startIdx c))} : Finset _) =
            (boundaryEdgeFace D (dec.startIdx c)).val :=
          Finset.eq_of_subset_of_card_le (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
            · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
            · rw [← heq12]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _)
            (by rw [(boundaryEdgeFace D _).card,
                    Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _, fun h => by
                        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 0) (s := 2) (by omega) (by omega)).mp
                          (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, ownerStep_eq_bs'] using D.owner_injective h); omega⟩),
                    Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_singleton]; intro h
                      have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (r := 1) (s := 2) (by omega) (by omega)).mp
                        (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, ownerStep_eq_bs'] using D.owner_injective h); omega),
                    Finset.card_singleton])
        have hLk := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k
        have hRk := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k
        rw [heq, ← h3sub] at hLk hRk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hLk hRk
        have hk_in : k = dec.startIdx c ∨ k = D.boundary.next (dec.startIdx c) ∨ k = ownerStep D 2 (dec.startIdx c) :=
          hLk.elim (fun h => Or.inl (D.owner_injective h))
            (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h)))
              (fun h => Or.inr (Or.inr (D.owner_injective h))))
        have hkn_in : D.boundary.next k = dec.startIdx c ∨ D.boundary.next k = D.boundary.next (dec.startIdx c) ∨ D.boundary.next k = ownerStep D 2 (dec.startIdx c) :=
          hRk.elim (fun h => Or.inl (D.owner_injective h))
            (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h)))
              (fun h => Or.inr (Or.inr (D.owner_injective h))))
        have hmem_k (hq : k ∈ dec.arcEdges c) : False :=
          hkNot.2 (mem_foldr_arc_union' decCaps hCM (by rw [hCa]; exact hq))
        rcases hk_in with rfl | rfl | rfl
        · exact hmem_k (by rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩)
        · exact hmem_k (by rw [dec.arcEdges_eq c, hall1 c]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, by simp [ownerStep]⟩)
        · rcases hkn_in with h | h | h
          · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (r := 3) (s := 0) (by omega) (by omega)).mp
              (by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                  simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h); omega
          · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (r := 3) (s := 1) (by omega) (by omega)).mp
              (by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                  simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h); omega
          · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (r := 3) (s := 2) (by omega) (by omega)).mp
              (by rw [ownerStep_eq_bs' D 2 _, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one D _, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add] at h
                  exact h); omega

/-- Helper: exact `m4` `"a3"` `OCCap` builder for a `cm4Deg5` `PhysicalLeaf3Step D`
(`C.costK = capCostOf ocCapCerts_m4 "a3" = 3,078,725`, `C.arc = {k0, k0+1, k0+2}`, `C.faces = lf.faces`). -/
private lemma make_leaf3_a3_cap (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {x y : Fin D.m} (lf : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PhysicalLeaf3Step D) (hlfx : lf.x = x)
    (hx : x ∈ attachedLeafSites D) (hyP : y ∈ pureShellSites D) (hxy : VoronoiAdjacent D.center x y)
    (hAllX : ∀ f ∈ lf.faces, x ∈ f.val) :
    ∃ C : OCCap D (-4) 1 2560000,
      C.arc = (Finset.univ.image fun r : Fin 3 => ownerStep D r.val lf.k0) ∧
      C.faces = lf.faces ∧
      C.costK = capCostOf ocCapCerts_m4 "a3" := by
  have hU := hT.1; have hc := ncConsts_sound
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hsd := lf.sites_distinct
  have hrA3 : ocCapCerts_m4.find? (fun r => r.1 == "a3") =
      some ("a3", 3, 2, 1, 879224, 1183162, 0, false, 1, [2500000, 2500000], 1050000, 5000002, 6096463, 3078725) := by
    simp [ocCapCerts_m4]
  obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup checkCapCerts_m4_ok checkCapRowsMeta_parts.1 hrA3
  let ws : List (Fin D.m) := [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 3 lf.k0)]
  have h1 : VoronoiAdjacent D.center (D.boundary.owner lf.k0) lf.p :=
    DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (by rw [← h]; exact D.boundary.owner_boundary _))
      (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
  have h2 : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 3 lf.k0)) :=
    DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4 (fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (by rw [h]; exact D.boundary.owner_boundary _))
      (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
  have hd_lt : (∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0)) < Real.pi := by
    have hg := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_gap_le_ordinary D hU lf.k0 (h := 3) (by decide)
    have h2n : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2n] at hg
    have ha (k : Fin D.B) : scaledFootprintHalfAngle D (D.boundary.owner k) ≤ (ocAlphaHiK : ℝ) / ocK :=
      (scaledFootprintHalfAngle_mem D hU k).2.trans (by rw [alphaMax_Q0_eq]; exact hc.2.2.2.2.2.2.2.2.1)
    have hnum : (3 : ℝ) * ((ncB2 : ℝ) / ocK) < (DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK : ℝ) / ocK := by
      norm_num [ncB2, ocAlphaHiK, DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK, ocK]
    have hB2_eq : (ncB2 : ℝ) / ocK = 2 * ((ocAlphaHiK : ℝ) / ocK) := by norm_num [ncB2, ocAlphaHiK, ocK]
    have hmul2 : (2 : ℝ) * (ncB2 : ℝ) / ocK = 2 * ((ncB2 : ℝ) / ocK) := by ring
    linarith only [hg, hmul2, ha lf.k0, ha (ownerStep D 3 lf.k0), hnum, hB2_eq, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hd_d2 : (∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0)) ≤ (ncD2HiK : ℝ) / ocK :=
    dcap_two_step' D hU rfl h1 h2 hd_lt
  have harea : (∑ f ∈ lf.faces, scaledFaceArea D f) =
      (∑ j ∈ Finset.univ.image (fun t : Fin 3 => ownerStep D t.val lf.k0), scaledSectorArea D j) +
      ∑ i : Fin 2, cross (scaledCenter D (ws[i.val + 1]'(by simp [ws]; omega))) (scaledCenter D (ws[i.val]'(by simp [ws]; omega))) / 2 := by
    have hcs : (∑ f ∈ lf.faces, scaledFaceArea D f) =
        (∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 :=
      faces_scaled_area_eq_dir' D lf.faces
    have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k :=
      fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
    rw [hcs, lf.hDir]
    have h01 := hsd.2.2.2.2.2.2.2.2.1; have h02 := hsd.2.2.2.2.2.2.2.2.2.1; have h03 := hsd.2.2.2.2.2.2.2.2.2.2.1
    have h12 := hsd.2.2.2.2.2.2.2.2.2.2.2.1; have h13 := hsd.2.2.2.2.2.2.2.2.2.2.2.2.1; have h23 := hsd.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h01 h.1, fun h => h02 h.1, fun h => h03 h.1, fun h => hnb _ h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h12 h.1, fun h => h13 h.1, fun h => hnb _ h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h23 h.1, fun h => hnb _ h.1.symm⟩),
        Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; exact fun h => hnb _ h.2),
        Finset.sum_singleton,
        Finset.sum_image (fun a _ b _ h => by
          rw [ownerStep_eq_bs', ownerStep_eq_bs'] at h
          exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h)),
        Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [ws, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one, Fin.val_two,
               ownerStep, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
               DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross]; ring
  have hp_eq_y : lf.p = y := by
    have hyI : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
    have hp_m : lf.p ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hlfx ▸ lf.p_ne_x.symm)
        (by rw [lf.hf1_val, hlfx]; simp) (by rw [lf.hf1_val]; simp)), lf.p_int⟩
    have hy_m : y ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxy, hyI⟩
    by_contra hne
    have hs : ({lf.p, y} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hs; rw [Finset.card_pair hne] at hc
    have := (Finset.mem_filter.mp hx).2.1; omega
  have hnoD : ∀ f ∈ lf.faces, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hz hzin => by
    have hzI := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz
    have hsub := lf.hSub f hf hzin
    simp only [Finset.mem_insert, Finset.mem_singleton, hlfx, hp_eq_y] at hsub
    rcases hsub with rfl | rfl | h | h | h | h
    · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hyP).1 hz
    · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hx).1 hz
    · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
  obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU (by decide) hAbh_nn_m4 hrow hmeta lf.k0 3
    (by decide) (by omega) lf.faces (by rw [lf.hCard]; decide) hnoD ws
    (by simp [ws]) rfl rfl (fun i hi => by
      simp only [ws, List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h1
      · exact h2)
    rfl harea hd_lt (by simpa [ncD2HiK] using hd_d2)
    ⟨fun _ => by
        have hg := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_gap_le_ordinary D hU lf.k0 (h := 3) (by decide)
        have h2b : ((3 - 1 : ℕ) : ℝ) * (ncB2 : ℝ) = (879224 : ℝ) := by
          unfold ncB2 ocAlphaHiK; norm_num
        rw [h2b] at hg; exact hg,
     fun h => by cases h⟩
  exact ⟨C, hCa, hCf, hCk.trans hcost.symm⟩

/-- Helper: `B = 17, e1 = 2, k* ∈ {6, 7}, N_y.card = 2` is CLOSED at regime `m4`
(margin `> +843,000`, using `make_double_pocket_cap` + `make_single_pocket_cap`). -/
private theorem embLeaf_b17_e1_2_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (_hd1 : deepCount D = 1) (_he1 : singleEarCount D = 2)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (hConn : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepGraphConnected D)
    {v₀ x y : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hk67 : siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7)
    (hx : x ∈ attachedLeafSites D) (hxP : x ∈ pureShellSites D) (hyP : y ∈ pureShellSites D)
    (hxy : VoronoiAdjacent D.center x y)
    (hIso1 : neighbors D.center x ∩ pureShellSites D = {y})
    (hIso2 : neighbors D.center y ∩ pureShellSites D = {x})
    (hge2 : 2 ≤ ((neighbors D.center x ∪ neighbors D.center y) ∩ deepShellSites D).card)
    (hSngEq : singlePocketCount D = 10 - siteDegree D v₀)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1)
    (hnCut : nCut = 2)
    (hNoL : ∀ w ∈ singlePocketSites D, w ∉ attachedLeafSites D)
    (hSngGe2 : ∀ w ∈ singlePocketSites D, 2 ≤ (neighbors D.center w ∩ deepShellSites D).card) :
    False := by
  have hB17le : 17 ≤ D.B := by omega
  have he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3 := by
    calc _ ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_filter_le _ _
      _ = nCut := Finset.card_fin _
      _ ≤ 3 := by omega
  obtain ⟨Cdp, ewDp, qwDp, absDp, hDpF, hDpAbs, hDpAp, hDpApAll, hDpNT, hDpBk, hewDp, hqwDp, hDpCost⟩ :=
    make_double_pocket_cap D hT hm30 hB17le CR hConn dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
      (Or.inl hall1) he1_le3 (by unfold DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.IsD1Regime; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (Or.inl hall1) (Or.inr rfl) hxP hyP hxy hIso1 hIso2 hge2
  have hmkW (w : Fin D.m) (hw : w ∈ singlePocketSites D) :=
    make_single_pocket_cap D hT hm30 hB17le CR hConn dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
      (Or.inl hall1) he1_le3 (by decide) hAbh_nn_m4 checkCapCerts_m4_ok checkCapRowsMeta_parts.1
      (Or.inl rfl) (Or.inl hall1) (fun _ => ⟨rfl, rfl, rfl⟩) hw (hNoL w hw) (hSngGe2 w hw)
  have hne_w (w : Fin D.m) (hw : w ∈ singlePocketSites D) : w ≠ x ∧ w ≠ y := by
    have h1 := (Finset.mem_filter.mp hw).2
    constructor
    · intro hEq; subst hEq; exact h1 y hyP hxy
    · intro hEq; subst hEq; exact h1 x hxP hxy.symm
  have hno_adj_w (w : Fin D.m) (hw : w ∈ singlePocketSites D) :
      ¬ VoronoiAdjacent D.center w x ∧ ¬ VoronoiAdjacent D.center w y :=
    ⟨(Finset.mem_filter.mp hw).2 x hxP, (Finset.mem_filter.mp hw).2 y hyP⟩
  have hqw0_dp : qwDp = 0 := by
    rw [hqwDp, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc; have h2 := (Finset.mem_filter.mp hc).2; rw [hall1 c] at h2; omega
  let cW (w : Fin D.m) : OCCap D (-4) 1 2560000 :=
    if hw : w ∈ singlePocketSites D then (hmkW w hw).choose else Cdp
  let absW (w : Fin D.m) : Finset (Fin nCut) :=
    if hw : w ∈ singlePocketSites D then (hmkW w hw).choose_spec.choose_spec.choose_spec.choose else ∅
  have hspecW (w : Fin D.m) (hw : w ∈ singlePocketSites D) :
      (∀ f ∈ (cW w).faces, w ∈ f.val ∨ ∃ c ∈ absW w, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absW w, dec.arcEdges c ⊆ (cW w).arc ∧ dec.excisedFaces c ⊆ (cW w).faces ∧ dec.backFace c ∈ (cW w).faces) ∧
      (∀ j ∈ (cW w).arc, (∀ c ∈ absW w, j ∉ dec.arcEdges c) → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w) ∧
      (∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w → j ∈ (cW w).arc) ∧
      (∀ f ∈ (cW w).faces, (∀ c ∈ absW w, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ (cW w).arc) ∧
      (∀ f ∈ (cW w).faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absW w) ∧
      (hmkW w hw).choose_spec.choose = ((absW w).filter fun c => dec.capFaces c = 1).card ∧
      (hmkW w hw).choose_spec.choose_spec.choose = ((absW w).filter fun c => dec.capFaces c = 2).card ∧
      (((hmkW w hw).choose_spec.choose = 0 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
          min (min (capCostOf ocCapCerts_m4 "c1_1") (capCostOf ocCapCerts_m4 "c1_2"))
              (min (capCostOf ocCapCerts_m4 "c1_3") (capCostOf ocCapCerts_m4 "c1_4")) ≤ (cW w).costK) ∨
       ((hmkW w hw).choose_spec.choose = 1 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
          min (capCostOf ocCapCerts_m4 "c1_e1_2") (min (capCostOf ocCapCerts_m4 "c1_e1_3") (capCostOf ocCapCerts_m4 "c1_4")) ≤ (cW w).costK) ∨
       ((hmkW w hw).choose_spec.choose = 2 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
          min (capCostOf ocCapCerts_m4 "c1_2e1_4") (capCostOf ocCapCerts_m4 "c1_2e1_5") ≤ (cW w).costK) ∨
       ((hmkW w hw).choose_spec.choose = 3 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
          capCostOf ocCapCerts_m4 "c1_3e1_6" ≤ (cW w).costK) ∨
       ((hmkW w hw).choose_spec.choose = 0 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 1 ∧
          (min (capCostOf ocCapCerts_m4 "c1_e2_3") (min (capCostOf ocCapCerts_m4 "c1_e2_4") (capCostOf ocCapCerts_m4 "c1_e2_5")) ≤ (cW w).costK ∨
           (ocCapCerts_m4 = ocCapCerts_m4 ∧ 1000 + bgK 18 (-4) 1 2560000 < (cW w).costK)))) := by
    simpa only [cW, absW, hw, ↓reduceDIte] using (hmkW w hw).choose_spec.choose_spec.choose_spec.choose_spec
  let sList := (singlePocketSites D).toList
  have hndS : sList.Nodup := (singlePocketSites D).nodup_toList
  let sCaps := sList.map cW
  let allAbs : Finset (Fin nCut) := absDp ∪ sList.foldr (fun w acc => absW w ∪ acc) ∅
  let unabs : Finset (Fin nCut) := Finset.univ \ allAbs
  have hE1_find : ∃ rE1, ocCapCerts_m4.find? (fun r => r.1 == "e1") = some rE1 ∧
      rE1.2.1 = 2 ∧ rE1.2.2.1 = 1 ∧ rE1.2.2.2.1 = 0 ∧ rE1.2.2.2.2.1 = ncB2 ∧
      rE1.2.2.2.2.2.1 = ocBetaHiK ∧ rE1.2.2.2.2.2.2.1 = 1 ∧
      rE1.2.2.2.2.2.2.2.1 = false ∧ rE1.2.2.2.2.2.2.2.2.2.1 = [500000] :=
    ⟨("e1", 2, 1, 0, 439612, 565166, 1, false, 1, [500000], 500000, 447601, 4208541, 1762896),
      by simp [ocCapCerts_m4], by unfold ncB2 ocBetaHiK; decide⟩
  obtain ⟨rE1, hfE1, hspE1⟩ := hE1_find
  obtain ⟨decCaps, hdLen, hdMem, hdRev, hdPwA, hdPwF⟩ :=
    build_dec_e1_caps D hT (by decide) hAbh_nn_m4 checkCapCerts_m4_ok checkCapRowsMeta_parts.1
      hfE1 hspE1 dec hExcB hBackSOO hall1 unabs
  have hnotB_w (w : Fin D.m) (hw : w ∈ singlePocketSites D) : w ∉ BoundarySites D :=
    (mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1)
  have hnotB_x : x ∉ BoundarySites D := (mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hxP).1)
  have hnotB_y : y ∉ BoundarySites D := (mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1)
  -- Disjointness among `Cdp`, `sCaps`, `decCaps`:
  have hdisj_dp_wF (w : Fin D.m) (hw : w ∈ singlePocketSites D) : Disjoint Cdp.faces (cW w).faces := by
    have hs := hspecW w hw; refine Finset.disjoint_left.mpr fun f h1 h2 => ?_
    rcases hDpF f h1 with hxf | hyf | ⟨c1, hc1, hf1⟩
    · rcases hs.1 f h2 with hwf | ⟨c2, _, hf2⟩
      · exact (hno_adj_w w hw).1 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f (hne_w w hw).1 hwf hxf)
      · exact hnotB_x (hExcB c2 f hf2 hxf)
    · rcases hs.1 f h2 with hwf | ⟨c2, _, hf2⟩
      · exact (hno_adj_w w hw).2 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f (hne_w w hw).2 hwf hyf)
      · exact hnotB_y (hExcB c2 f hf2 hyf)
    · rcases hs.1 f h2 with hwf | ⟨c2, hc2, hf2⟩
      · exact hnotB_w w hw (hExcB c1 f hf1 hwf)
      · have hEq : c1 = c2 := by by_contra hne; exact Finset.disjoint_left.mp (dec.excisedFaces_disj hne) hf1 hf2
        subst hEq; have hb1 := (hDpAbs c1 hc1).2.2; have hb2 := (hs.2.1 c1 hc2).2.2
        rcases hDpF _ hb1 with hxB | hyB | ⟨c3, _, hf3⟩
        · rcases hs.1 _ hb2 with hwB | ⟨c4, _, hf4⟩
          · exact (hno_adj_w w hw).1 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ (hne_w w hw).1 hwB hxB)
          · exact dec.backFace_not_excised c1 c4 hf4
        · rcases hs.1 _ hb2 with hwB | ⟨c4, _, hf4⟩
          · exact (hno_adj_w w hw).2 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ (hne_w w hw).2 hwB hyB)
          · exact dec.backFace_not_excised c1 c4 hf4
        · exact dec.backFace_not_excised c1 c3 hf3
  have hdisj_dp_wA (w : Fin D.m) (hw : w ∈ singlePocketSites D) : Disjoint Cdp.arc (cW w).arc := by
    have hs := hspecW w hw; refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
    by_cases h1c : ∃ c1 ∈ absDp, j ∈ dec.arcEdges c1
    · obtain ⟨c1, hc1, hjm⟩ := h1c
      have hbf : boundaryEdgeFace D j ∈ Cdp.faces := by
        rw [dec.arcEdges_eq c1, hall1 c1] at hjm; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hjm
        obtain ⟨r, rfl⟩ := hjm; exact (hDpAbs c1 hc1).2.1 (hExcArc c1 ⟨r.val, by rw [hall1 c1]; exact r.isLt⟩)
      by_cases h2c : ∃ c2 ∈ absW w, j ∈ dec.arcEdges c2
      · obtain ⟨c2, hc2, hj2⟩ := h2c
        have hEq : c1 = c2 := by by_contra hne; exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hjm hj2
        subst hEq; exact Finset.disjoint_left.mp (hdisj_dp_wF w hw) hbf ((hs.2.1 c1 hc2).2.1 (by
          rw [dec.arcEdges_eq c1, hall1 c1] at hj2; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj2
          obtain ⟨r, rfl⟩ := hj2; exact hExcArc c1 ⟨r.val, by rw [hall1 c1]; exact r.isLt⟩))
      · push Not at h2c
        have hAp := hs.2.2.1 j h2 h2c
        have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, hjm⟩
        exact hnotB_w w hw (boundaryEdgeFace_subset_B' D hj_ooo (hAp ▸ (boundaryEdgeApex_spec D j).1))
    · push Not at h1c
      have hAp1 := hDpAp j h1 h1c
      by_cases h2c : ∃ c2 ∈ absW w, j ∈ dec.arcEdges c2
      · obtain ⟨c2, _, hj2⟩ := h2c
        have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, hj2⟩
        rcases hAp1 with h | h
        · exact hnotB_x (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
        · exact hnotB_y (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
      · push Not at h2c
        have hAp2 := hs.2.2.1 j h2 h2c
        rcases hAp1 with h | h
        · exact (hne_w w hw).1 (hAp2.symm.trans h)
        · exact (hne_w w hw).2 (hAp2.symm.trans h)
  have hdisj_wwF {w1 w2 : Fin D.m} (h1 : w1 ∈ singlePocketSites D) (h2 : w2 ∈ singlePocketSites D) (hne : w1 ≠ w2) :
      Disjoint (cW w1).faces (cW w2).faces := by
    have hs1 := hspecW w1 h1; have hs2 := hspecW w2 h2
    have hna : ¬ VoronoiAdjacent D.center w1 w2 :=
      (Finset.mem_filter.mp h1).2 w2 (Finset.mem_filter.mp h2).1
    refine Finset.disjoint_left.mpr fun f hf1 hf2 => ?_
    rcases hs1.1 f hf1 with hw1 | ⟨c1, hc1, hc1f⟩
    · rcases hs2.1 f hf2 with hw2 | ⟨c2, _, hc2f⟩
      · exact hna (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hw1 hw2)
      · exact hnotB_w w1 h1 (hExcB c2 f hc2f hw1)
    · rcases hs2.1 f hf2 with hw2 | ⟨c2, hc2, hc2f⟩
      · exact hnotB_w w2 h2 (hExcB c1 f hc1f hw2)
      · have hEq : c1 = c2 := by by_contra h; exact Finset.disjoint_left.mp (dec.excisedFaces_disj h) hc1f hc2f
        subst hEq; have hb1 := (hs1.2.1 c1 hc1).2.2; have hb2 := (hs2.2.1 c1 hc2).2.2
        rcases hs1.1 _ hb1 with hw1b | ⟨c3, _, hf3⟩
        · rcases hs2.1 _ hb2 with hw2b | ⟨c4, _, hf4⟩
          · exact hna (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ hne hw1b hw2b)
          · exact dec.backFace_not_excised c1 c4 hf4
        · exact dec.backFace_not_excised c1 c3 hf3
  have hdisj_wwA {w1 w2 : Fin D.m} (h1 : w1 ∈ singlePocketSites D) (h2 : w2 ∈ singlePocketSites D) (hne : w1 ≠ w2) :
      Disjoint (cW w1).arc (cW w2).arc := by
    have hs1 := hspecW w1 h1; have hs2 := hspecW w2 h2
    refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
    by_cases h1c : ∃ c1 ∈ absW w1, j ∈ dec.arcEdges c1
    · obtain ⟨c1, hc1, hjm⟩ := h1c
      have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, hjm⟩
      by_cases h2c : ∃ c2 ∈ absW w2, j ∈ dec.arcEdges c2
      · obtain ⟨c2, hc2, hj2m⟩ := h2c
        have hEq : c1 = c2 := by by_contra h; exact Finset.disjoint_left.mp (dec.arcEdges_disj h) hjm hj2m
        subst hEq
        have hbf : boundaryEdgeFace D j ∈ (cW w1).faces ∩ (cW w2).faces := Finset.mem_inter.mpr <| by
          rw [dec.arcEdges_eq c1, hall1 c1] at hjm; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hjm
          obtain ⟨r, rfl⟩ := hjm
          exact ⟨(hs1.2.1 c1 hc1).2.1 (hExcArc c1 ⟨r.val, by rw [hall1 c1]; exact r.isLt⟩),
                 (hs2.2.1 c1 hc2).2.1 (hExcArc c1 ⟨r.val, by rw [hall1 c1]; exact r.isLt⟩)⟩
        exact Finset.disjoint_left.mp (hdisj_wwF h1 h2 hne) (Finset.mem_inter.mp hbf).1 (Finset.mem_inter.mp hbf).2
      · push Not at h2c; exact hnotB_w w2 h2 (boundaryEdgeFace_subset_B' D hj_ooo ((hs2.2.2.1 j hj2 h2c) ▸ (boundaryEdgeApex_spec D j).1))
    · push Not at h1c; have hAp1 := hs1.2.2.1 j hj1 h1c
      by_cases h2c : ∃ c2 ∈ absW w2, j ∈ dec.arcEdges c2
      · obtain ⟨c2, _, hj2m⟩ := h2c
        have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, hj2m⟩
        exact hnotB_w w1 h1 (boundaryEdgeFace_subset_B' D hj_ooo (hAp1 ▸ (boundaryEdgeApex_spec D j).1))
      · push Not at h2c; exact hne (hAp1.symm.trans (hs2.2.2.1 j hj2 h2c))
  have hdisj_abs_dp_w (w : Fin D.m) (hw : w ∈ singlePocketSites D) : Disjoint absDp (absW w) := by
    refine Finset.disjoint_left.mpr fun c hc1 hc2 => ?_
    exact Finset.disjoint_left.mp (hdisj_dp_wF w hw) (hDpAbs c hc1).2.2 ((hspecW w hw).2.1 c hc2).2.2
  have hdisj_abs_ww {w1 w2 : Fin D.m} (h1 : w1 ∈ singlePocketSites D) (h2 : w2 ∈ singlePocketSites D) (hne : w1 ≠ w2) :
      Disjoint (absW w1) (absW w2) := by
    refine Finset.disjoint_left.mpr fun c hc1 hc2 => ?_
    exact Finset.disjoint_left.mp (hdisj_wwF h1 h2 hne) ((hspecW w1 h1).2.1 c hc1).2.2 ((hspecW w2 h2).2.1 c hc2).2.2
  have hdisj_dec_F (C : OCCap D (-4) 1 2560000) (hC : C ∈ decCaps) :
      Disjoint Cdp.faces C.faces ∧ ∀ w ∈ singlePocketSites D, Disjoint (cW w).faces C.faces := by
    obtain ⟨c, hcU, _, hCf, _⟩ := hdMem C hC
    have hnot : c ∉ allAbs := (Finset.mem_sdiff.mp hcU).2
    have hmem_fold (w : Fin D.m) (hw : w ∈ singlePocketSites D) (h : c ∈ absW w) : c ∈ allAbs :=
      Finset.mem_union_right _ (by
        have haux : ∀ ts : List (Fin D.m), w ∈ ts → c ∈ ts.foldr (fun w acc => absW w ∪ acc) ∅ := fun ts => by
          induction ts with
          | nil => intro hwl; cases hwl
          | cons u us ih =>
            intro hwl; simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hwl with rfl | hus
            · exact Or.inl h
            · exact Or.inr (ih hus)
        exact haux sList (Finset.mem_toList.mpr hw))
    refine ⟨Finset.disjoint_left.mpr fun f hf1 hf2 => ?_, fun w hw => Finset.disjoint_left.mpr fun f hf1 hf2 => ?_⟩
    · rw [hCf, Finset.mem_insert] at hf2
      rcases hf2 with rfl | hfe
      · exact hnot (Finset.mem_union_left _ (hDpBk _ hf1 c rfl))
      · rcases hDpF f hf1 with hxF | hyF | ⟨c', hc', hfc'⟩
        · exact hnotB_x (hExcB c f hfe hxF)
        · exact hnotB_y (hExcB c f hfe hyF)
        · have hEq : c = c' := by by_contra h; exact Finset.disjoint_left.mp (dec.excisedFaces_disj h) hfe hfc'
          exact hnot (Finset.mem_union_left _ (hEq ▸ hc'))
    · rw [hCf, Finset.mem_insert] at hf2
      rcases hf2 with rfl | hfe
      · exact hnot (hmem_fold w hw ((hspecW w hw).2.2.2.2.2.1 _ hf1 c rfl))
      · rcases (hspecW w hw).1 f hf1 with hwF | ⟨c', hc', hfc'⟩
        · exact hnotB_w w hw (hExcB c f hfe hwF)
        · have hEq : c = c' := by by_contra h; exact Finset.disjoint_left.mp (dec.excisedFaces_disj h) hfe hfc'
          exact hnot (hmem_fold w hw (hEq ▸ hc'))
  have hdisj_dec_A (C : OCCap D (-4) 1 2560000) (hC : C ∈ decCaps) :
      Disjoint Cdp.arc C.arc ∧ ∀ w ∈ singlePocketSites D, Disjoint (cW w).arc C.arc := by
    obtain ⟨c, hcU, hCa, hCf, _⟩ := hdMem C hC
    have hnot : c ∉ allAbs := (Finset.mem_sdiff.mp hcU).2
    have hF := hdisj_dec_F C hC
    refine ⟨Finset.disjoint_left.mpr fun j hj1 hj2 => ?_, fun w hw => Finset.disjoint_left.mpr fun j hj1 hj2 => ?_⟩
    · rw [hCa] at hj2
      have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hj2⟩
      by_cases h1c : ∃ c1 ∈ absDp, j ∈ dec.arcEdges c1
      · obtain ⟨c1, hc1, hjm⟩ := h1c
        have hEq : c = c1 := by by_contra h; exact Finset.disjoint_left.mp (dec.arcEdges_disj h) hj2 hjm
        exact hnot (Finset.mem_union_left _ (hEq ▸ hc1))
      · push Not at h1c
        rcases hDpAp j hj1 h1c with h | h
        · exact hnotB_x (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
        · exact hnotB_y (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
    · rw [hCa] at hj2
      have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hj2⟩
      by_cases h1c : ∃ c1 ∈ absW w, j ∈ dec.arcEdges c1
      · obtain ⟨c1, hc1, hjm⟩ := h1c
        have hEq : c = c1 := by by_contra h; exact Finset.disjoint_left.mp (dec.arcEdges_disj h) hj2 hjm
        subst hEq; exact Finset.disjoint_left.mp (hF.2 w hw) ((hspecW w hw).2.1 c hc1).2.2 (hCf ▸ Finset.mem_insert_self _ _)
      · push Not at h1c
        exact hnotB_w w hw (boundaryEdgeFace_subset_B' D hj_ooo (((hspecW w hw).2.2.1 j hj1 h1c) ▸ (boundaryEdgeApex_spec D j).1))
  let allCaps : List (OCCap D (-4) 1 2560000) := Cdp :: (sCaps ++ decCaps)
  have hpwA : allCaps.Pairwise fun a b => Disjoint a.arc b.arc := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, hdPwA, ?_⟩⟩
    · intro C hC; rcases List.mem_append.mp hC with hS | hD
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS; exact hdisj_dp_wA w (Finset.mem_toList.mp hw)
      · exact (hdisj_dec_A C hD).1
    · rw [List.pairwise_map]; exact hndS.imp_of_mem fun {a b} ha hb hne =>
        hdisj_wwA (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne
    · intro C1 h1 C2 h2; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1
      exact (hdisj_dec_A C2 h2).2 w (Finset.mem_toList.mp hw)
  have hpwF : allCaps.Pairwise fun a b => Disjoint a.faces b.faces := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, hdPwF, ?_⟩⟩
    · intro C hC; rcases List.mem_append.mp hC with hS | hD
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS; exact hdisj_dp_wF w (Finset.mem_toList.mp hw)
      · exact (hdisj_dec_F C hD).1
    · rw [List.pairwise_map]; exact hndS.imp_of_mem fun {a b} ha hb hne =>
        hdisj_wwF (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne
    · intro C1 h1 C2 h2; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1
      exact (hdisj_dec_F C2 h2).2 w (Finset.mem_toList.mp hw)
  -- Sum lower bound from `embLeaf_numeric_margins_ok`.
  let c1m := min (min (capCostOf ocCapCerts_m4 "c1_1") (capCostOf ocCapCerts_m4 "c1_2"))
                 (min (capCostOf ocCapCerts_m4 "c1_3") (capCostOf ocCapCerts_m4 "c1_4"))
  let c1e1 := min (capCostOf ocCapCerts_m4 "c1_e1_2") (min (capCostOf ocCapCerts_m4 "c1_e1_3") (capCostOf ocCapCerts_m4 "c1_4"))
  let e1c := capCostOf ocCapCerts_m4 "e1"
  let c1 := 10 - siteDegree D v₀
  have hCardS : sList.length = c1 := by rw [Finset.length_toList]; exact hSngEq
  have hMarg := embLeaf_numeric_margins_ok
  have hex_fold_w {c : Fin nCut} (ts : List (Fin D.m))
      (h : c ∈ ts.foldr (fun w acc => absW w ∪ acc) ∅) : ∃ v ∈ ts, c ∈ absW v := by
    induction ts with
    | nil => simp at h
    | cons a as ih =>
      simp only [List.foldr_cons, Finset.mem_union] at h
      rcases h with ha | has
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨v, hv, hc⟩ := ih has; exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩
  have hSumW_abs : (sList.map (fun w => (absW w).card)).sum + absDp.card + unabs.card = 2 := by
    have hall_le_aux (ts : List (Fin D.m)) (hpw : ts.Pairwise (fun a b => Disjoint (absW a) (absW b))) :
        (ts.foldr (fun w acc => absW w ∪ acc) ∅).card = (ts.map (fun w => (absW w).card)).sum := by
      induction ts with
      | nil => simp
      | cons u us ih =>
        obtain ⟨hd, ht⟩ := List.pairwise_cons.mp hpw
        have hdu : Disjoint (absW u) (us.foldr (fun w acc => absW w ∪ acc) ∅) :=
          Finset.disjoint_left.mpr fun c hcu hcus => by
            obtain ⟨v, hv, hcv⟩ := hex_fold_w us hcus
            exact Finset.disjoint_left.mp (hd v hv) hcu hcv
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hdu, ih ht]
    have hall_le := hall_le_aux sList (hndS.imp_of_mem fun {a b} ha hb hne =>
      hdisj_abs_ww (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne)
    have hdisj_dw : Disjoint absDp (sList.foldr (fun w acc => absW w ∪ acc) ∅) :=
      Finset.disjoint_left.mpr fun c hcd hcw => by
        obtain ⟨v, hv, hcv⟩ := hex_fold_w sList hcw
        exact Finset.disjoint_left.mp (hdisj_abs_dp_w v (Finset.mem_toList.mp hv)) hcd hcv
    have htot : unabs.card + allAbs.card = 2 := by
      have h0 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ allAbs)
      rw [Finset.card_fin] at h0
      exact h0.trans hnCut
    change unabs.card + (absDp ∪ sList.foldr (fun w acc => absW w ∪ acc) ∅).card = 2 at htot
    rw [Finset.card_union_of_disjoint hdisj_dw, hall_le] at htot; omega
  have hCostW (w : Fin D.m) (hw : w ∈ singlePocketSites D) :
      ((absW w).card = 0 ∧ c1m ≤ (cW w).costK) ∨
      ((absW w).card = 1 ∧ c1e1 ≤ (cW w).costK) ∨
      ((absW w).card = 2 ∧ min (capCostOf ocCapCerts_m4 "c1_2e1_4") (capCostOf ocCapCerts_m4 "c1_2e1_5") ≤ (cW w).costK) := by
    have hs := hspecW w hw
    have hfc : (absW w).filter (fun c => dec.capFaces c = 1) = absW w := Finset.filter_true_of_mem fun c _ => hall1 c
    have hqf : (absW w).filter (fun c => dec.capFaces c = 2) = ∅ := Finset.filter_false_of_mem fun c _ => by rw [hall1 c]; decide
    have hqw : (absW w).card ≤ 2 := by
      calc (absW w).card ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_le_univ _
        _ = nCut := Finset.card_fin _
        _ = 2 := hnCut
    rcases hs.2.2.2.2.2.2.2.2 with ⟨he, _, h⟩ | ⟨he, _, h⟩ | ⟨he, _, h⟩ | ⟨he, _, _⟩ | ⟨_, hq, _⟩
    · rw [hs.2.2.2.2.2.2.1, hfc] at he; exact Or.inl ⟨he, h⟩
    · rw [hs.2.2.2.2.2.2.1, hfc] at he; exact Or.inr (Or.inl ⟨he, h⟩)
    · rw [hs.2.2.2.2.2.2.1, hfc] at he; exact Or.inr (Or.inr ⟨he, h⟩)
    · rw [hs.2.2.2.2.2.2.1, hfc] at he; omega
    · rw [hs.2.2.2.2.2.2.2.1, hqf, Finset.card_empty] at hq; omega
  have hSumW_bound (k : ℕ) (hsumk : (sList.map (fun w => (absW w).card)).sum + unabs.card = k) (hk2 : k ≤ 2) :
      (if k = 0 then (c1 : Int) * c1m
       else if k = 1 then min (e1c + (c1 : Int) * c1m) (c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
       else min (2 * e1c + (c1 : Int) * c1m)
              (min (e1c + c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
                (min (2 * c1e1 + ((c1 - 2 : Nat) : Int) * c1m)
                  (min (capCostOf ocCapCerts_m4 "c1_2e1_4" + ((c1 - 1 : Nat) : Int) * c1m)
                    (capCostOf ocCapCerts_m4 "c1_2e1_5" + ((c1 - 1 : Nat) : Int) * c1m))))) ≤
      (sCaps.map OCCap.costK).sum + (decCaps.map OCCap.costK).sum := by
    have hdec_eq : (decCaps.map OCCap.costK).sum = (unabs.card : Int) * e1c := by
      have h1 : ∀ l : List (OCCap D (-4) 1 2560000), (∀ C ∈ l, C.costK = e1c) → (l.map OCCap.costK).sum = (l.length : Int) * e1c := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih => intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, h a List.mem_cons_self, ih (fun C hC => h C (List.mem_cons_of_mem _ hC))]; push_cast; ring
      rw [h1 decCaps (fun C hC => by obtain ⟨_, _, _, _, hCk⟩ := hdMem C hC; exact hCk), hdLen]
    have hW_lb (l : List (Fin D.m)) (hl : ∀ w ∈ l, w ∈ singlePocketSites D) :
        ∀ m : ℕ, (l.map (fun w => (absW w).card)).sum = m → m ≤ 2 →
          (if m = 0 then (l.length : Int) * c1m
           else if m = 1 then c1e1 + ((l.length - 1 : Nat) : Int) * c1m
           else min (2 * c1e1 + ((l.length - 2 : Nat) : Int) * c1m)
                    (min (capCostOf ocCapCerts_m4 "c1_2e1_4" + ((l.length - 1 : Nat) : Int) * c1m)
                         (capCostOf ocCapCerts_m4 "c1_2e1_5" + ((l.length - 1 : Nat) : Int) * c1m))) ≤
          ((l.map cW).map OCCap.costK).sum := by
      have h0_lb (ls : List (Fin D.m)) (hls : ∀ w ∈ ls, w ∈ singlePocketSites D)
          (hs0 : (ls.map (fun w => (absW w).card)).sum = 0) :
          (ls.length : Int) * c1m ≤ ((ls.map cW).map OCCap.costK).sum := by
        induction ls with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hs0 ⊢
          have ha := hCostW a (hls a List.mem_cons_self)
          have hca : c1m ≤ (cW a).costK := by rcases ha with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; omega; omega
          have hsub := ih (fun w hw => hls w (List.mem_cons_of_mem _ hw)) (by omega)
          push_cast; linarith only [hca, hsub]
      have h1_lb (ls : List (Fin D.m)) (hls : ∀ w ∈ ls, w ∈ singlePocketSites D)
          (hs1 : (ls.map (fun w => (absW w).card)).sum = 1) :
          c1e1 + ((ls.length - 1 : Nat) : Int) * c1m ≤ ((ls.map cW).map OCCap.costK).sum := by
        induction ls with
        | nil => simp at hs1
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at hs1 ⊢
          have ha := hCostW a (hls a List.mem_cons_self)
          have htl := fun w hw => hls w (List.mem_cons_of_mem _ hw)
          rcases ha with ⟨ha0, hca0⟩ | ⟨ha1, hca1⟩ | ⟨ha2, _⟩
          · have hsub := ih htl (by omega)
            cases as with
            | nil => simp at hs1; omega
            | cons b bs => simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢; push_cast; linarith only [hca0, hsub]
          · have hsub := h0_lb as htl (by omega); linarith only [hca1, hsub]
          · omega
      have h2_has2 (ls : List (Fin D.m)) (hls : ∀ w ∈ ls, w ∈ singlePocketSites D)
          (hs2 : (ls.map (fun w => (absW w).card)).sum = 2)
          (hex : ∃ w ∈ ls, (absW w).card = 2) :
          min (capCostOf ocCapCerts_m4 "c1_2e1_4" + ((ls.length - 1 : Nat) : Int) * c1m)
              (capCostOf ocCapCerts_m4 "c1_2e1_5" + ((ls.length - 1 : Nat) : Int) * c1m) ≤
          ((ls.map cW).map OCCap.costK).sum := by
        induction ls with
        | nil => obtain ⟨_, h, _⟩ := hex; cases h
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at hs2 ⊢
          have ha := hCostW a (hls a List.mem_cons_self)
          have htl := fun w hw => hls w (List.mem_cons_of_mem _ hw)
          rcases ha with ⟨ha0, hca0⟩ | ⟨ha1, _⟩ | ⟨ha2, hca2⟩
          · obtain ⟨w, hw, hw2⟩ := hex
            have hwas : w ∈ as := (List.mem_cons.mp hw).resolve_left (by intro h; rw [h] at hw2; omega)
            have hsub := ih htl (by omega) ⟨w, hwas, hw2⟩
            cases as with
            | nil => cases hwas
            | cons b bs =>
              simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢
              rcases le_total (capCostOf ocCapCerts_m4 "c1_2e1_4") (capCostOf ocCapCerts_m4 "c1_2e1_5") with h | h
              · rw [min_eq_left (by linarith only [h])] at hsub ⊢; push_cast; linarith only [hca0, hsub]
              · rw [min_eq_right (by linarith only [h])] at hsub ⊢; push_cast; linarith only [hca0, hsub]
          · obtain ⟨w, hw, hw2⟩ := hex
            have hwas : w ∈ as := (List.mem_cons.mp hw).resolve_left (by intro h; rw [h] at hw2; omega)
            have hge : 2 ≤ (as.map (fun u => (absW u).card)).sum := by
              have haux : ∀ ts : List (Fin D.m), w ∈ ts → 2 ≤ (ts.map (fun u => (absW u).card)).sum := fun ts => by
                induction ts with
                | nil => intro hm; cases hm
                | cons b bs ih' =>
                  intro hm; simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp hm with rfl | hb
                  · omega
                  · have := ih' hb; omega
              exact haux as hwas
            omega
          · have hsub := h0_lb as htl (by omega)
            rcases le_total (capCostOf ocCapCerts_m4 "c1_2e1_4") (capCostOf ocCapCerts_m4 "c1_2e1_5") with h | h
            · exact (min_le_left _ _).trans (by rw [min_eq_left h] at hca2; linarith only [hca2, hsub])
            · exact (min_le_right _ _).trans (by rw [min_eq_right h] at hca2; linarith only [hca2, hsub])
      have h2_no2 (ls : List (Fin D.m)) (hls : ∀ w ∈ ls, w ∈ singlePocketSites D)
          (hs2 : (ls.map (fun w => (absW w).card)).sum = 2)
          (hno : ∀ w ∈ ls, (absW w).card ≤ 1) :
          2 * c1e1 + ((ls.length - 2 : Nat) : Int) * c1m ≤ ((ls.map cW).map OCCap.costK).sum := by
        induction ls with
        | nil => simp at hs2
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hs2 ⊢
          have ha := hCostW a (hls a List.mem_cons_self)
          have htl := fun w hw => hls w (List.mem_cons_of_mem _ hw)
          have hno' := fun w hw => hno w (List.mem_cons_of_mem _ hw)
          have hlen_ge : 2 ≤ (a :: as).length := by
            have hle_l : ∀ ts : List (Fin D.m), (∀ w ∈ ts, (absW w).card ≤ 1) →
                (ts.map (fun w => (absW w).card)).sum ≤ ts.length := fun ts => by
              induction ts with
              | nil => intro _; simp
              | cons u us ih' => intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]; have h1 := h u List.mem_cons_self; have h2 := ih' (fun w hw => h w (List.mem_cons_of_mem _ hw)); omega
            have hle := hle_l (a :: as) hno; simp only [List.map_cons, List.sum_cons, List.length_cons] at hle
            rw [hs2] at hle; exact hle
          rcases ha with ⟨ha0, hca0⟩ | ⟨ha1, hca1⟩ | ⟨ha2, _⟩
          · have hsub := ih htl (by omega) hno'
            have hlen_as : 2 ≤ as.length := by
              have hle_l : ∀ ts : List (Fin D.m), (∀ w ∈ ts, (absW w).card ≤ 1) →
                  (ts.map (fun w => (absW w).card)).sum ≤ ts.length := fun ts => by
                induction ts with
                | nil => intro _; simp
                | cons u us ih' => intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]; have h1 := h u List.mem_cons_self; have h2 := ih' (fun w hw => h w (List.mem_cons_of_mem _ hw)); omega
              have hle := hle_l as hno'; omega
            have hsubN : ((as.length + 1 - 2 : Nat) : Int) = ((as.length - 2 : Nat) : Int) + 1 := by omega
            rw [hsubN]; linarith only [hca0, hsub]
          · have hsub := h1_lb as htl (by omega)
            have hsubN : as.length + 1 - 2 = as.length - 1 := by omega
            rw [hsubN]; linarith only [hca1, hsub]
          · have := hno a List.mem_cons_self; omega
      intro m hm hle
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
      · simpa using h0_lb l hl hm
      · simpa using h1_lb l hl hm
      · simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte]
        by_cases hex : ∃ w ∈ l, (absW w).card = 2
        · exact (min_le_right _ _).trans (h2_has2 l hl hm hex)
        · push Not at hex
          have hno : ∀ w ∈ l, (absW w).card ≤ 1 := fun w hw => by
            have h2 := hCostW w (hl w hw); have hne := hex w hw
            rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          exact (min_le_left _ _).trans (h2_no2 l hl hm hno)
    rw [hdec_eq]
    have hsw := hW_lb sList (fun w hw => Finset.mem_toList.mp hw) (sList.map (fun w => (absW w).card)).sum rfl (by omega)
    rw [hCardS] at hsw
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have h0 : unabs.card = 0 := by omega
      have h0s : (sList.map (fun w => (absW w).card)).sum = 0 := by omega
      simp only [h0, h0s, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero] at hsw ⊢; exact hsw
    · rcases (show unabs.card = 0 ∨ unabs.card = 1 by omega) with h0 | h1
      · have h1s : (sList.map (fun w => (absW w).card)).sum = 1 := by omega
        simp only [h0, h1s, show ¬(1 = 0) by decide, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero] at hsw ⊢
        exact (min_le_right _ _).trans hsw
      · have h0s : (sList.map (fun w => (absW w).card)).sum = 0 := by omega
        simp only [h1, h0s, ↓reduceIte, show ¬(1 = 0) by decide, Nat.cast_one, one_mul] at hsw ⊢
        exact (min_le_left _ _).trans (by linarith only [hsw])
    · rcases (show unabs.card = 0 ∨ unabs.card = 1 ∨ unabs.card = 2 by omega) with h0 | h1 | h2
      · have h2s : (sList.map (fun w => (absW w).card)).sum = 2 := by omega
        simp only [h0, h2s, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero] at hsw ⊢
        exact (min_le_right _ _).trans ((min_le_right _ _).trans hsw)
      · have h1s : (sList.map (fun w => (absW w).card)).sum = 1 := by omega
        simp only [h1, h1s, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, show ¬(1 = 0) by decide, ↓reduceIte, Nat.cast_one, one_mul] at hsw ⊢
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [hsw]))
      · have h0s : (sList.map (fun w => (absW w).card)).sum = 0 := by omega
        simp only [h2, h0s, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte, Nat.cast_ofNat] at hsw ⊢
        exact (min_le_left _ _).trans (by linarith only [hsw])
  have hClear : bgK D.B (-4) 1 2560000 < (allCaps.map OCCap.costK).sum + starDeficitK (siteDegree D v₀) := by
    have hkMem : siteDegree D v₀ ∈ ([6, 7] : List Nat) := by simp; exact hk67
    have hm67 := hMarg.2.2.2.2.2.2.2.1 (siteDegree D v₀) hkMem
    have hdp_fc : (absDp.filter fun c => dec.capFaces c = 1) = absDp := Finset.filter_true_of_mem fun c _ => hall1 c
    have hdp_qf : (absDp.filter fun c => dec.capFaces c = 2) = ∅ := Finset.filter_false_of_mem fun c _ => by rw [hall1 c]; decide
    have hdp_le2 : absDp.card ≤ 2 := by
      calc absDp.card ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_le_univ _
        _ = nCut := Finset.card_fin _
        _ = 2 := hnCut
    simp only [allCaps, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hB17]
    rcases hDpCost with ⟨he0, _, hc0⟩ | ⟨he1, _, hc1⟩ | ⟨he2, _, hc2⟩ | ⟨_, hq1, _⟩ | ⟨he3, _, _⟩
    · rw [hewDp, hdp_fc] at he0
      have hb := hSumW_bound 2 (by omega) le_rfl
      simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hb
      have := hm67.1; linarith only [this, hc0, hb]
    · rw [hewDp, hdp_fc] at he1
      have hb := hSumW_bound 1 (by omega) (by decide)
      simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hb
      have := hm67.2.1; linarith only [this, hc1, hb]
    · rw [hewDp, hdp_fc] at he2
      have hb := hSumW_bound 0 (by omega) (by decide)
      simp only [↓reduceIte] at hb
      have := hm67.2.2; linarith only [this, hc2, hb]
    · rw [hqwDp, hdp_qf, Finset.card_empty] at hq1; omega
    · rw [hewDp, hdp_fc] at he3; omega
  have hmem_fold_list (cs : List (OCCap D (-4) 1 2560000)) {q : Fin D.B} {C : OCCap D (-4) 1 2560000}
      (hC : C ∈ cs) (hq : q ∈ C.arc) : q ∈ cs.foldr (fun c s => c.arc ∪ s) ∅ := by
    induction cs with
    | nil => cases hC
    | cons a as ih =>
      simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hC with rfl | has
      · exact Or.inl hq
      · exact Or.inr (ih has)
  refine dp_contradiction_of_caps D hT hm30 (by decide) checkBTree_m4_ok btreeSplitsLePi_m4
    hv₀ (by omega) allCaps hpwA hpwF ?_ ?_ hClear
  · intro k hkRaw
    have hcov (q : Fin D.B) (hq : q ∈ oooBoundaryEdges D) :
        q ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅ := by
      obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp (hAllOOO.symm ▸ hq)
      by_cases h1 : c ∈ absDp
      · exact hmem_fold_list allCaps List.mem_cons_self ((hDpAbs c h1).1 hqc)
      · by_cases h2 : ∃ w ∈ sList, c ∈ absW w
        · obtain ⟨w, hw, hcw⟩ := h2
          exact hmem_fold_list allCaps (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hw)))
            (((hspecW w (Finset.mem_toList.mp hw)).2.1 c hcw).1 hqc)
        · have hu : c ∈ unabs := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [allAbs, Finset.mem_union, not_or]; refine ⟨h1, fun hf => h2 (hex_fold_w sList hf)⟩⟩
          obtain ⟨C, hCM, hCa, _⟩ := hdRev c hu
          exact hmem_fold_list allCaps (List.mem_cons_of_mem _ (List.mem_append_right _ hCM)) (hCa ▸ hqc)
    have hraw_mem := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hkRaw
    have h1 : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hm := (boundaryEdgeApex_spec D k).1; rw [hraw_mem] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩
    have h2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hm := (boundaryEdgeApex_spec D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)).1
      rw [show boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = boundaryEdgeFace D k from hkRaw, hraw_mem] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩
    exact ⟨hcov k h1, hcov _ h2⟩
  · intro k hkNot hfIn
    have hexF_aux : ∀ cs : List (OCCap D (-4) 1 2560000),
        boundaryEdgeFace D k ∈ cs.foldr (fun c s => c.faces ∪ s) ∅ → ∃ C ∈ cs, boundaryEdgeFace D k ∈ C.faces := fun cs => by
      induction cs with
      | nil => intro h; simp at h
      | cons a as ih =>
        intro h; simp only [List.foldr_cons, Finset.mem_union] at h
        rcases h with h1 | h2
        · exact ⟨a, List.mem_cons_self, h1⟩
        · obtain ⟨C, hC, hf⟩ := ih h2; exact ⟨C, List.mem_cons_of_mem _ hC, hf⟩
    obtain ⟨C, hCM, hfC⟩ := hexF_aux allCaps hfIn
    have hno_c_exc (c : Fin nCut) (hexc : boundaryEdgeFace D k ∈ dec.excisedFaces c)
        (hSubA : dec.arcEdges c ⊆ C.arc) : False := by
      have h0 := hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
      have h1 := hExcArc c ⟨1, by rw [hall1 c]; decide⟩
      have hcard : (dec.excisedFaces c).card = 1 := (dec.excisedFaces_card c).trans (hall1 c)
      have hs : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0)
          (by rw [hcard, Finset.card_singleton])).symm
      have heq := Finset.mem_singleton.mp (hs ▸ hexc)
      have heq12 := Finset.mem_singleton.mp (hs ▸ h1)
      have h3sub : ({D.boundary.owner (dec.startIdx c), D.boundary.owner (D.boundary.next (dec.startIdx c)),
                     D.boundary.owner (ownerStep D 2 (dec.startIdx c))} : Finset _) =
          (boundaryEdgeFace D (dec.startIdx c)).val :=
        Finset.eq_of_subset_of_card_le (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
          · rw [← heq12]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _)
          (by rw [(boundaryEdgeFace D _).card,
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _, fun h => by have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega : 0 < D.B) (by omega : 2 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, ownerStep_eq_bs'] using D.owner_injective h); omega⟩),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; intro h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega : 1 < D.B) (by omega : 2 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, ownerStep_eq_bs'] using D.owner_injective h); omega),
                  Finset.card_singleton])
      have hLk := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k; have hRk := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k
      rw [heq, ← h3sub] at hLk hRk; simp only [Finset.mem_insert, Finset.mem_singleton] at hLk hRk
      have hk_in : k = dec.startIdx c ∨ k = D.boundary.next (dec.startIdx c) ∨ k = ownerStep D 2 (dec.startIdx c) :=
        hLk.elim (fun h => Or.inl (D.owner_injective h))
          (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
      have hkn_in : D.boundary.next k = dec.startIdx c ∨ D.boundary.next k = D.boundary.next (dec.startIdx c) ∨ D.boundary.next k = ownerStep D 2 (dec.startIdx c) :=
        hRk.elim (fun h => Or.inl (D.owner_injective h))
          (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
      rcases hk_in with rfl | rfl | rfl
      · exact hkNot (hmem_fold_list allCaps hCM (hSubA (by rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩)))
      · exact hkNot (hmem_fold_list allCaps hCM (hSubA (by rw [dec.arcEdges_eq c, hall1 c]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩)))
      · have h3eq : D.boundary.next (ownerStep D 2 (dec.startIdx c)) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D (dec.startIdx c) 3 := by
          rw [show D.boundary.next (ownerStep D 2 (dec.startIdx c)) = ownerStep D 3 (dec.startIdx c) from rfl, ownerStep_eq_bs']
        rcases hkn_in with h | h | h
        · rw [h3eq] at h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (by omega : 3 < D.B) (by omega : 0 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h); omega
        · rw [h3eq] at h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (by omega : 3 < D.B) (by omega : 1 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h); omega
        · rw [h3eq, ownerStep_eq_bs'] at h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (by omega : 3 < D.B) (by omega : 2 < D.B)).mp h; omega
    have hno_c_bk (c : Fin nCut) (hbk : dec.backFace c = boundaryEdgeFace D k) : False := by
      have hcard := hBackCard c; rw [hbk] at hcard
      have hsub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = (boundaryEdgeFace D k).val ∩ BoundarySites D :=
        Finset.eq_of_subset_of_card_le (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩)
          (by rw [hcard, Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) k)])
      have hso := hBackSOO c; rw [hbk, ← hsub] at hso
      have h1' : dec.startIdx c = k ∨ dec.startIdx c = D.boundary.next k := by
        have hm : D.boundary.owner (dec.startIdx c) ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [hso]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
      have h2' : ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = k ∨ ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = D.boundary.next k := by
        have hm : D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [hso]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
      have hc1 := hall1 c
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
      · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 2 < D.B) (by omega : 0 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
      · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 2 < D.B) (by omega : 1 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2'); omega
      · rw [h1', hc1, show ownerStep D 2 (D.boundary.next k) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k 3 from by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 3 < D.B) (by omega : 0 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
      · rw [h1', hc1, show ownerStep D 2 (D.boundary.next k) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k 3 from by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 3 < D.B) (by omega : 1 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2'); omega
    rcases List.mem_cons.mp hCM with rfl | hrest
    · by_cases he : ∃ c ∈ absDp, boundaryEdgeFace D k ∈ dec.excisedFaces c
      · obtain ⟨c, hc, hf⟩ := he; exact hno_c_exc c hf (hDpAbs c hc).1
      · push Not at he; exact hkNot (hmem_fold_list allCaps hCM (hDpNT _ hfC he k rfl))
    · rcases List.mem_append.mp hrest with hS | hD
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS
        have hs := hspecW w (Finset.mem_toList.mp hw)
        by_cases he : ∃ c ∈ absW w, boundaryEdgeFace D k ∈ dec.excisedFaces c
        · obtain ⟨c, hc, hf⟩ := he; exact hno_c_exc c hf (hs.2.1 c hc).1
        · push Not at he; exact hkNot (hmem_fold_list allCaps hCM (hs.2.2.2.2.1 _ hfC he k rfl))
      · obtain ⟨c, _, hCa, hCf, _⟩ := hdMem C hD
        rw [hCf, Finset.mem_insert] at hfC
        rcases hfC with hbk | hfe
        · exact hno_c_bk c hbk.symm
        · exact hno_c_exc c hfe (by rw [hCa])

set_option maxHeartbeats 800000 in
/-- Helper: `B = 17, e1 = 1, k* ∈ {6, 7, 8}, N_y.card = 2` is CLOSED for:
- `cm4Deg5` (`a3`, `m4`, `> +707k`),
- `cm4LeftEar` / `cm4RightEar` (`a_e1_3`, `m4`, `> +667k`),
- `leaf4` with `k* ∈ {6, 8}` (`c2_2` / `c2_3` / `c2_4_d2`). -/
private theorem embLeaf_b17_e1_1_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (_he1 : singleEarCount D = 1)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (hConn : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepGraphConnected D)
    {v₀ x y : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hk68 : siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8)
    (hx : x ∈ attachedLeafSites D) (hxP : x ∈ pureShellSites D) (hyP : y ∈ pureShellSites D)
    (hxy : VoronoiAdjacent D.center x y)
    (hIsoY : neighbors D.center y ∩ pureShellSites D = {x})
    (hSngEq : singlePocketCount D = 10 - siteDegree D v₀)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1)
    (hnCut : nCut = 1)
    (hNoL : ∀ w ∈ singlePocketSites D, w ∉ attachedLeafSites D)
    (hSngGe2 : ∀ w ∈ singlePocketSites D, 2 ≤ (neighbors D.center w ∩ deepShellSites D).card)
    (hN2 : ∃ j : Fin CR.R, CR.outerCoreApex j = y ∧
      neighbors D.center y ∩ deepShellSites D = {CR.core j, CR.core (finRotate CR.R j)})
    (hLeafCase : fanDegree D x ≠ 2 ∨ (fanDegree D x = 2 ∧ (siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 8))) :
    False := by
  have hU := hT.1; have hB17le : 17 ≤ D.B := by omega
  have he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3 := by
    calc _ ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_filter_le _ _
      _ = nCut := Finset.card_fin _
      _ ≤ 3 := by omega
  have hnotB_x : x ∉ BoundarySites D := (mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hxP).1)
  have hnotB_y : y ∉ BoundarySites D := (mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1)
  have hnotB_w (w : Fin D.m) (hw : w ∈ singlePocketSites D) : w ∉ BoundarySites D :=
    (mem_interiorSites_iff D w).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1)
  have hne_w (w : Fin D.m) (hw : w ∈ singlePocketSites D) : w ≠ x ∧ w ≠ y := by
    have h1 := (Finset.mem_filter.mp hw).2
    constructor
    · intro hEq; subst hEq; exact h1 y hyP hxy
    · intro hEq; subst hEq; exact h1 x hxP hxy.symm
  have hno_adj_w (w : Fin D.m) (hw : w ∈ singlePocketSites D) :
      ¬ VoronoiAdjacent D.center w x ∧ ¬ VoronoiAdjacent D.center w y :=
    ⟨(Finset.mem_filter.mp hw).2 x hxP, (Finset.mem_filter.mp hw).2 y hyP⟩
  -- Common `m4`/`m1` DP assembly given ANY single head cap `Ch` covering `x` (or `y`) + optional `absH`.
  have hrun_dp (ln ld bh : Int) (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
      (T : DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.BTree) (hBT : DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.checkBTree ln ld bh 0 ocAlphaHiK 0 ocAlphaHiK 0 ncB2 T = true)
      (hspT : DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.btreeSplitsLePi T = true)
      (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
      (hallR : rows.all (checkCapCertRow ln ld bh) = true) (hmetaR : rows.all checkCapRowMeta = true)
      (hrows_c1 : rows = ocCapCerts_m4 ∨ rows = ocCapCerts_m1)
      (hm4_spec : rows = ocCapCerts_m4 → ln = -4 ∧ ld = 1 ∧ bh = 2560000)
      (rE1 : _) (hfE1 : rows.find? (fun r => r.1 == "e1") = some rE1)
      (hspE1 : rE1.2.1 = 2 ∧ rE1.2.2.1 = 1 ∧ rE1.2.2.2.1 = 0 ∧ rE1.2.2.2.2.1 = ncB2 ∧
        rE1.2.2.2.2.2.1 = ocBetaHiK ∧ rE1.2.2.2.2.2.2.1 = 1 ∧
        rE1.2.2.2.2.2.2.2.1 = false ∧ rE1.2.2.2.2.2.2.2.2.2.1 = [500000])
      (Ch : OCCap D ln ld bh) (absH : Finset (Fin nCut))
      (hChF : ∀ f ∈ Ch.faces, x ∈ f.val ∨ y ∈ f.val ∨ ∃ c ∈ absH, f ∈ dec.excisedFaces c)
      (hChAbs : ∀ c ∈ absH, dec.arcEdges c ⊆ Ch.arc ∧ dec.excisedFaces c ⊆ Ch.faces ∧ dec.backFace c ∈ Ch.faces)
      (hChAp : ∀ j ∈ Ch.arc, (∀ c ∈ absH, j ∉ dec.arcEdges c) →
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x ∨ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = y)
      (hChNT : ∀ f ∈ Ch.faces, (∀ c ∈ absH, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ Ch.arc)
      (hChBk : ∀ f ∈ Ch.faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absH)
      (hClearF : ∀ (c1m c1e1 e1c : Int),
        c1m = min (min (capCostOf rows "c1_1") (capCostOf rows "c1_2"))
                  (min (capCostOf rows "c1_3") (capCostOf rows "c1_4")) →
        c1e1 = min (capCostOf rows "c1_e1_2") (min (capCostOf rows "c1_e1_3") (capCostOf rows "c1_4")) →
        e1c = capCostOf rows "e1" →
        let c1 := 10 - siteDegree D v₀
        bgK 17 ln ld bh < Ch.costK +
          (if absH.card = 0 then min (e1c + (c1 : Int) * c1m) (c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
           else (c1 : Int) * c1m) + starDeficitK (siteDegree D v₀)) : False := by
    have hmkW (w : Fin D.m) (hw : w ∈ singlePocketSites D) :=
      make_single_pocket_cap D hT hm30 hB17le CR hConn dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
        (Or.inl hall1) he1_le3 hld hAbh_nn hallR hmetaR
        (hrows_c1.imp id (fun h => Or.inl h)) (Or.inl hall1) hm4_spec hw (hNoL w hw) (hSngGe2 w hw)
    let cW (w : Fin D.m) : OCCap D ln ld bh := if hw : w ∈ singlePocketSites D then (hmkW w hw).choose else Ch
    let absW (w : Fin D.m) : Finset (Fin nCut) := if hw : w ∈ singlePocketSites D then (hmkW w hw).choose_spec.choose_spec.choose_spec.choose else ∅
    have hspecW (w : Fin D.m) (hw : w ∈ singlePocketSites D) :
        (∀ f ∈ (cW w).faces, w ∈ f.val ∨ ∃ c ∈ absW w, f ∈ dec.excisedFaces c) ∧
        (∀ c ∈ absW w, dec.arcEdges c ⊆ (cW w).arc ∧ dec.excisedFaces c ⊆ (cW w).faces ∧ dec.backFace c ∈ (cW w).faces) ∧
        (∀ j ∈ (cW w).arc, (∀ c ∈ absW w, j ∉ dec.arcEdges c) → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w) ∧
        (∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w → j ∈ (cW w).arc) ∧
        (∀ f ∈ (cW w).faces, (∀ c ∈ absW w, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ (cW w).arc) ∧
        (∀ f ∈ (cW w).faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absW w) ∧
        (hmkW w hw).choose_spec.choose = ((absW w).filter fun c => dec.capFaces c = 1).card ∧
        (hmkW w hw).choose_spec.choose_spec.choose = ((absW w).filter fun c => dec.capFaces c = 2).card ∧
        (((hmkW w hw).choose_spec.choose = 0 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
            min (min (capCostOf rows "c1_1") (capCostOf rows "c1_2"))
                (min (capCostOf rows "c1_3") (capCostOf rows "c1_4")) ≤ (cW w).costK) ∨
         ((hmkW w hw).choose_spec.choose = 1 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
            min (capCostOf rows "c1_e1_2") (min (capCostOf rows "c1_e1_3") (capCostOf rows "c1_4")) ≤ (cW w).costK) ∨
         ((hmkW w hw).choose_spec.choose = 2 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
            min (capCostOf rows "c1_2e1_4") (capCostOf rows "c1_2e1_5") ≤ (cW w).costK) ∨
         ((hmkW w hw).choose_spec.choose = 3 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 0 ∧
            capCostOf rows "c1_3e1_6" ≤ (cW w).costK) ∨
         ((hmkW w hw).choose_spec.choose = 0 ∧ (hmkW w hw).choose_spec.choose_spec.choose = 1 ∧
            (min (capCostOf rows "c1_e2_3") (min (capCostOf rows "c1_e2_4") (capCostOf rows "c1_e2_5")) ≤ (cW w).costK ∨
             (rows = ocCapCerts_m4 ∧ 1000 + bgK 18 (-4) 1 2560000 < (cW w).costK)))) := by
      simpa only [cW, absW, hw, ↓reduceDIte] using (hmkW w hw).choose_spec.choose_spec.choose_spec.choose_spec
    let sList := (singlePocketSites D).toList
    have hndS : sList.Nodup := (singlePocketSites D).nodup_toList
    let sCaps := sList.map cW
    let allAbs : Finset (Fin nCut) := absH ∪ sList.foldr (fun w acc => absW w ∪ acc) ∅
    let unabs : Finset (Fin nCut) := Finset.univ \ allAbs
    obtain ⟨decCaps, hdLen, hdMem, hdRev, hdPwA, hdPwF⟩ :=
      build_dec_e1_caps D hT hld hAbh_nn hallR hmetaR hfE1 hspE1 dec hExcB hBackSOO hall1 unabs
    have hdisj_h_wF (w : Fin D.m) (hw : w ∈ singlePocketSites D) : Disjoint Ch.faces (cW w).faces := by
      have hs := hspecW w hw; refine Finset.disjoint_left.mpr fun f h1 h2 => ?_
      rcases hChF f h1 with hxf | hyf | ⟨c1, hc1, hf1⟩
      · rcases hs.1 f h2 with hwf | ⟨c2, _, hf2⟩
        · exact (hno_adj_w w hw).1 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f (hne_w w hw).1 hwf hxf)
        · exact hnotB_x (hExcB c2 f hf2 hxf)
      · rcases hs.1 f h2 with hwf | ⟨c2, _, hf2⟩
        · exact (hno_adj_w w hw).2 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f (hne_w w hw).2 hwf hyf)
        · exact hnotB_y (hExcB c2 f hf2 hyf)
      · rcases hs.1 f h2 with hwf | ⟨c2, hc2, hf2⟩
        · exact hnotB_w w hw (hExcB c1 f hf1 hwf)
        · have hEq : c1 = c2 := by by_contra h; exact Finset.disjoint_left.mp (dec.excisedFaces_disj h) hf1 hf2
          subst hEq; have hb1 := (hChAbs c1 hc1).2.2; have hb2 := (hs.2.1 c1 hc2).2.2
          rcases hChF _ hb1 with hxB | hyB | ⟨c3, _, hf3⟩
          · rcases hs.1 _ hb2 with hwB | ⟨c4, _, hf4⟩
            · exact (hno_adj_w w hw).1 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ (hne_w w hw).1 hwB hxB)
            · exact dec.backFace_not_excised c1 c4 hf4
          · rcases hs.1 _ hb2 with hwB | ⟨c4, _, hf4⟩
            · exact (hno_adj_w w hw).2 (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ (hne_w w hw).2 hwB hyB)
            · exact dec.backFace_not_excised c1 c4 hf4
          · exact dec.backFace_not_excised c1 c3 hf3
    have hdisj_h_wA (w : Fin D.m) (hw : w ∈ singlePocketSites D) : Disjoint Ch.arc (cW w).arc := by
      have hs := hspecW w hw; refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
      by_cases h1c : ∃ c1 ∈ absH, j ∈ dec.arcEdges c1
      · obtain ⟨c1, hc1, hjm⟩ := h1c
        have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, hjm⟩
        by_cases h2c : ∃ c2 ∈ absW w, j ∈ dec.arcEdges c2
        · obtain ⟨c2, hc2, hj2⟩ := h2c
          have hEq : c1 = c2 := by by_contra h; exact Finset.disjoint_left.mp (dec.arcEdges_disj h) hjm hj2
          subst hEq; exact Finset.disjoint_left.mp (hdisj_h_wF w hw) (hChAbs c1 hc1).2.2 ((hs.2.1 c1 hc2).2.2)
        · push Not at h2c; exact hnotB_w w hw (boundaryEdgeFace_subset_B' D hj_ooo ((hs.2.2.1 j h2 h2c) ▸ (boundaryEdgeApex_spec D j).1))
      · push Not at h1c; have hAp1 := hChAp j h1 h1c
        by_cases h2c : ∃ c2 ∈ absW w, j ∈ dec.arcEdges c2
        · obtain ⟨c2, _, hj2⟩ := h2c
          have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, hj2⟩
          rcases hAp1 with h | h
          · exact hnotB_x (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
          · exact hnotB_y (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
        · push Not at h2c; rcases hAp1 with h | h
          · exact (hne_w w hw).1 ((hs.2.2.1 j h2 h2c).symm.trans h)
          · exact (hne_w w hw).2 ((hs.2.2.1 j h2 h2c).symm.trans h)
    have hdisj_wwF {w1 w2 : Fin D.m} (h1 : w1 ∈ singlePocketSites D) (h2 : w2 ∈ singlePocketSites D) (hne : w1 ≠ w2) :
        Disjoint (cW w1).faces (cW w2).faces := by
      have hs1 := hspecW w1 h1; have hs2 := hspecW w2 h2
      have hna : ¬ VoronoiAdjacent D.center w1 w2 :=
        (Finset.mem_filter.mp h1).2 w2 (Finset.mem_filter.mp h2).1
      refine Finset.disjoint_left.mpr fun f hf1 hf2 => ?_
      rcases hs1.1 f hf1 with hw1 | ⟨c1, hc1, hc1f⟩
      · rcases hs2.1 f hf2 with hw2 | ⟨c2, _, hc2f⟩
        · exact hna (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hw1 hw2)
        · exact hnotB_w w1 h1 (hExcB c2 f hc2f hw1)
      · rcases hs2.1 f hf2 with hw2 | ⟨c2, hc2, hc2f⟩
        · exact hnotB_w w2 h2 (hExcB c1 f hc1f hw2)
        · have hEq : c1 = c2 := by by_contra h; exact Finset.disjoint_left.mp (dec.excisedFaces_disj h) hc1f hc2f
          subst hEq; rcases hs1.1 _ (hs1.2.1 c1 hc1).2.2 with hw1b | ⟨c3, _, hf3⟩
          · rcases hs2.1 _ (hs2.2.1 c1 hc2).2.2 with hw2b | ⟨c4, _, hf4⟩
            · exact hna (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ hne hw1b hw2b)
            · exact dec.backFace_not_excised c1 c4 hf4
          · exact dec.backFace_not_excised c1 c3 hf3
    have hdisj_wwA {w1 w2 : Fin D.m} (h1 : w1 ∈ singlePocketSites D) (h2 : w2 ∈ singlePocketSites D) (hne : w1 ≠ w2) :
        Disjoint (cW w1).arc (cW w2).arc := by
      have hs1 := hspecW w1 h1; have hs2 := hspecW w2 h2
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      by_cases h1c : ∃ c1 ∈ absW w1, j ∈ dec.arcEdges c1
      · obtain ⟨c1, hc1, hjm⟩ := h1c
        have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, hjm⟩
        by_cases h2c : ∃ c2 ∈ absW w2, j ∈ dec.arcEdges c2
        · obtain ⟨c2, hc2, hj2m⟩ := h2c
          have hEq : c1 = c2 := by by_contra h; exact Finset.disjoint_left.mp (dec.arcEdges_disj h) hjm hj2m
          subst hEq; exact Finset.disjoint_left.mp (hdisj_wwF h1 h2 hne) (hs1.2.1 c1 hc1).2.2 (hs2.2.1 c1 hc2).2.2
        · push Not at h2c; exact hnotB_w w2 h2 (boundaryEdgeFace_subset_B' D hj_ooo ((hs2.2.2.1 j hj2 h2c) ▸ (boundaryEdgeApex_spec D j).1))
      · push Not at h1c; have hAp1 := hs1.2.2.1 j hj1 h1c
        by_cases h2c : ∃ c2 ∈ absW w2, j ∈ dec.arcEdges c2
        · obtain ⟨c2, _, hj2m⟩ := h2c
          have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, hj2m⟩
          exact hnotB_w w1 h1 (boundaryEdgeFace_subset_B' D hj_ooo (hAp1 ▸ (boundaryEdgeApex_spec D j).1))
        · push Not at h2c; exact hne (hAp1.symm.trans (hs2.2.2.1 j hj2 h2c))
    have hdisj_dec_F (C : OCCap D ln ld bh) (hC : C ∈ decCaps) :
        Disjoint Ch.faces C.faces ∧ ∀ w ∈ singlePocketSites D, Disjoint (cW w).faces C.faces := by
      obtain ⟨c, hcU, _, hCf, _⟩ := hdMem C hC
      have hnot : c ∉ allAbs := (Finset.mem_sdiff.mp hcU).2
      have hmf (w : Fin D.m) (hw : w ∈ singlePocketSites D) (h : c ∈ absW w) : c ∈ allAbs :=
        Finset.mem_union_right _ (by
          have haux : ∀ ts : List (Fin D.m), w ∈ ts → c ∈ ts.foldr (fun w acc => absW w ∪ acc) ∅ := fun ts => by
            induction ts with
            | nil => intro hwl; cases hwl
            | cons u us ih =>
              intro hwl; simp only [List.foldr_cons, Finset.mem_union]
              rcases List.mem_cons.mp hwl with rfl | hus; exact Or.inl h; exact Or.inr (ih hus)
          exact haux sList (Finset.mem_toList.mpr hw))
      refine ⟨Finset.disjoint_left.mpr fun f hf1 hf2 => ?_, fun w hw => Finset.disjoint_left.mpr fun f hf1 hf2 => ?_⟩
      · rw [hCf, Finset.mem_insert] at hf2
        rcases hf2 with rfl | hfe
        · exact hnot (Finset.mem_union_left _ (hChBk _ hf1 c rfl))
        · rcases hChF f hf1 with hxF | hyF | ⟨c', hc', hfc'⟩
          · exact hnotB_x (hExcB c f hfe hxF)
          · exact hnotB_y (hExcB c f hfe hyF)
          · have hEq : c = c' := by by_contra h; exact Finset.disjoint_left.mp (dec.excisedFaces_disj h) hfe hfc'
            exact hnot (Finset.mem_union_left _ (hEq ▸ hc'))
      · rw [hCf, Finset.mem_insert] at hf2
        rcases hf2 with rfl | hfe
        · exact hnot (hmf w hw ((hspecW w hw).2.2.2.2.2.1 _ hf1 c rfl))
        · rcases (hspecW w hw).1 f hf1 with hwF | ⟨c', hc', hfc'⟩
          · exact hnotB_w w hw (hExcB c f hfe hwF)
          · have hEq : c = c' := by by_contra h; exact Finset.disjoint_left.mp (dec.excisedFaces_disj h) hfe hfc'
            exact hnot (hmf w hw (hEq ▸ hc'))
    have hdisj_dec_A (C : OCCap D ln ld bh) (hC : C ∈ decCaps) :
        Disjoint Ch.arc C.arc ∧ ∀ w ∈ singlePocketSites D, Disjoint (cW w).arc C.arc := by
      obtain ⟨c, hcU, hCa, hCf, _⟩ := hdMem C hC
      have hnot : c ∉ allAbs := (Finset.mem_sdiff.mp hcU).2
      have hF := hdisj_dec_F C hC
      refine ⟨Finset.disjoint_left.mpr fun j hj1 hj2 => ?_, fun w hw => Finset.disjoint_left.mpr fun j hj1 hj2 => ?_⟩
      · rw [hCa] at hj2; have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hj2⟩
        by_cases h1c : ∃ c1 ∈ absH, j ∈ dec.arcEdges c1
        · obtain ⟨c1, hc1, hjm⟩ := h1c
          have hEq : c = c1 := by by_contra h; exact Finset.disjoint_left.mp (dec.arcEdges_disj h) hj2 hjm
          exact hnot (Finset.mem_union_left _ (hEq ▸ hc1))
        · push Not at h1c; rcases hChAp j hj1 h1c with h | h
          · exact hnotB_x (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
          · exact hnotB_y (boundaryEdgeFace_subset_B' D hj_ooo (h ▸ (boundaryEdgeApex_spec D j).1))
      · rw [hCa] at hj2; have hj_ooo : j ∈ oooBoundaryEdges D := hAllOOO ▸ Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hj2⟩
        by_cases h1c : ∃ c1 ∈ absW w, j ∈ dec.arcEdges c1
        · obtain ⟨c1, hc1, hjm⟩ := h1c
          have hEq : c = c1 := by by_contra h; exact Finset.disjoint_left.mp (dec.arcEdges_disj h) hj2 hjm
          subst hEq; exact Finset.disjoint_left.mp (hF.2 w hw) ((hspecW w hw).2.1 c hc1).2.2 (hCf ▸ Finset.mem_insert_self _ _)
        · push Not at h1c; exact hnotB_w w hw (boundaryEdgeFace_subset_B' D hj_ooo (((hspecW w hw).2.2.1 j hj1 h1c) ▸ (boundaryEdgeApex_spec D j).1))
    let allCaps : List (OCCap D ln ld bh) := Ch :: (sCaps ++ decCaps)
    have hpwA : allCaps.Pairwise fun a b => Disjoint a.arc b.arc :=
      List.pairwise_cons.mpr ⟨fun C hC => by
          rcases List.mem_append.mp hC with hS | hD
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS; exact hdisj_h_wA w (Finset.mem_toList.mp hw)
          · exact (hdisj_dec_A C hD).1,
        List.pairwise_append.mpr ⟨by rw [List.pairwise_map]; exact hndS.imp_of_mem fun {a b} ha hb hne => hdisj_wwA (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne,
          hdPwA, fun C1 h1 C2 h2 => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1; exact (hdisj_dec_A C2 h2).2 w (Finset.mem_toList.mp hw)⟩⟩
    have hpwF : allCaps.Pairwise fun a b => Disjoint a.faces b.faces :=
      List.pairwise_cons.mpr ⟨fun C hC => by
          rcases List.mem_append.mp hC with hS | hD
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS; exact hdisj_h_wF w (Finset.mem_toList.mp hw)
          · exact (hdisj_dec_F C hD).1,
        List.pairwise_append.mpr ⟨by rw [List.pairwise_map]; exact hndS.imp_of_mem fun {a b} ha hb hne => hdisj_wwF (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne,
          hdPwF, fun C1 h1 C2 h2 => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1; exact (hdisj_dec_F C2 h2).2 w (Finset.mem_toList.mp hw)⟩⟩
    let c1m := min (min (capCostOf rows "c1_1") (capCostOf rows "c1_2")) (min (capCostOf rows "c1_3") (capCostOf rows "c1_4"))
    let c1e1 := min (capCostOf rows "c1_e1_2") (min (capCostOf rows "c1_e1_3") (capCostOf rows "c1_4"))
    let e1c := capCostOf rows "e1"
    let c1 := 10 - siteDegree D v₀
    have hCardS : sList.length = c1 := by rw [Finset.length_toList]; exact hSngEq
    have hW_lb (l : List (Fin D.m)) (hl : ∀ w ∈ l, w ∈ singlePocketSites D) :
        ∀ m : ℕ, (l.map (fun w => (absW w).card)).sum = m → m ≤ 1 →
          (if m = 0 then (l.length : Int) * c1m else c1e1 + ((l.length - 1 : Nat) : Int) * c1m) ≤
          ((l.map cW).map OCCap.costK).sum := by
      induction l with
      | nil => intro m hm _; simp at hm; subst hm; simp
      | cons a as ih =>
        intro m hm hle
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hm ⊢
        have hs := hspecW a (hl a List.mem_cons_self)
        have hfc : (absW a).filter (fun c => dec.capFaces c = 1) = absW a := Finset.filter_true_of_mem fun _ _ => hall1 _
        have hqf : (absW a).filter (fun c => dec.capFaces c = 2) = ∅ := Finset.filter_false_of_mem fun _ _ => by rw [hall1 _]; decide
        have htl := fun w hw => hl w (List.mem_cons_of_mem _ hw)
        rcases hs.2.2.2.2.2.2.2.2 with ⟨he, _, hcost⟩ | ⟨he, _, hcost⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hq, _⟩
        · rw [hs.2.2.2.2.2.2.1, hfc] at he
          have hsub := ih htl m (by omega) hle
          rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
          · simp only [↓reduceIte] at hsub ⊢; push_cast; linarith only [hcost, hsub]
          · simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hsub ⊢
            cases as with
            | nil => simp at hm; omega
            | cons b bs => simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢; push_cast; linarith only [hcost, hsub]
        · rw [hs.2.2.2.2.2.2.1, hfc] at he
          have hm1 : m = 1 := by omega
          have hsub := ih htl 0 (by omega) (by decide)
          simp only [↓reduceIte] at hsub
          rw [hm1]; simp only [show ¬(1 = 0) by decide, ↓reduceIte, Nat.add_sub_cancel]
          linarith only [hcost, hsub]
        · rw [hs.2.2.2.2.2.2.1, hfc] at he; omega
        · rw [hs.2.2.2.2.2.2.1, hfc] at he; omega
        · rw [hs.2.2.2.2.2.2.2.1, hqf, Finset.card_empty] at hq; omega
    have hex_fold_w {c : Fin nCut} (ts : List (Fin D.m))
        (h : c ∈ ts.foldr (fun w acc => absW w ∪ acc) ∅) : ∃ v ∈ ts, c ∈ absW v := by
      induction ts with
      | nil => simp at h
      | cons a as ih =>
        simp only [List.foldr_cons, Finset.mem_union] at h
        rcases h with ha | has
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨v, hv, hc⟩ := ih has; exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩
    have hall_le_aux (ts : List (Fin D.m)) (hpw : ts.Pairwise (fun a b => Disjoint (absW a) (absW b))) :
        (ts.foldr (fun w acc => absW w ∪ acc) ∅).card = (ts.map (fun w => (absW w).card)).sum := by
      induction ts with
      | nil => simp
      | cons u us ih =>
        obtain ⟨hd, ht⟩ := List.pairwise_cons.mp hpw
        have hdu : Disjoint (absW u) (us.foldr (fun w acc => absW w ∪ acc) ∅) :=
          Finset.disjoint_left.mpr fun c hcu hcus => by
            obtain ⟨v, hv, hcv⟩ := hex_fold_w us hcus
            exact Finset.disjoint_left.mp (hd v hv) hcu hcv
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hdu, ih ht]
    have hall_le := hall_le_aux sList (hndS.imp_of_mem fun {a b} ha hb hne =>
      Finset.disjoint_left.mpr fun c hc1 hc2 =>
        Finset.disjoint_left.mp (hdisj_wwF (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne)
          ((hspecW a (Finset.mem_toList.mp ha)).2.1 c hc1).2.2 ((hspecW b (Finset.mem_toList.mp hb)).2.1 c hc2).2.2)
    have hdisj_hw : Disjoint absH (sList.foldr (fun w acc => absW w ∪ acc) ∅) :=
      Finset.disjoint_left.mpr fun c hcd hcw => by
        obtain ⟨v, hv, hcv⟩ := hex_fold_w sList hcw
        exact Finset.disjoint_left.mp (hdisj_h_wF v (Finset.mem_toList.mp hv)) (hChAbs c hcd).2.2 ((hspecW v (Finset.mem_toList.mp hv)).2.1 c hcv).2.2
    have htot : unabs.card + allAbs.card = 1 := by
      have h0 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ allAbs)
      rw [Finset.card_fin] at h0
      exact h0.trans hnCut
    change unabs.card + (absH ∪ sList.foldr (fun w acc => absW w ∪ acc) ∅).card = 1 at htot
    rw [Finset.card_union_of_disjoint hdisj_hw, hall_le] at htot
    have hdec_eq : (decCaps.map OCCap.costK).sum = (unabs.card : Int) * e1c := by
      have h1 : ∀ l : List (OCCap D ln ld bh), (∀ C ∈ l, C.costK = e1c) → (l.map OCCap.costK).sum = (l.length : Int) * e1c := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih => intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, h a List.mem_cons_self, ih (fun C hC => h C (List.mem_cons_of_mem _ hC))]; push_cast; ring
      rw [h1 decCaps (fun C hC => by obtain ⟨_, _, _, _, hCk⟩ := hdMem C hC; exact hCk), hdLen]
    have hTail_lb :
        (if absH.card = 0 then min (e1c + (c1 : Int) * c1m) (c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
         else (c1 : Int) * c1m) ≤ (sCaps.map OCCap.costK).sum + (decCaps.map OCCap.costK).sum := by
      rw [hdec_eq]
      have hsw := hW_lb sList (fun w hw => Finset.mem_toList.mp hw) (sList.map (fun w => (absW w).card)).sum rfl (by omega)
      rw [hCardS] at hsw
      rcases (show absH.card = 0 ∨ absH.card = 1 by omega) with ha0 | ha1
      · simp only [ha0, ↓reduceIte]
        rcases (show unabs.card = 0 ∨ unabs.card = 1 by omega) with hu0 | hu1
        · have hs1 : (sList.map (fun w => (absW w).card)).sum = 1 := by omega
          simp only [hu0, hs1, show ¬(1 = 0) by decide, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero] at hsw ⊢
          exact (min_le_right _ _).trans hsw
        · have hs0 : (sList.map (fun w => (absW w).card)).sum = 0 := by omega
          simp only [hu1, hs0, ↓reduceIte, Nat.cast_one, one_mul] at hsw ⊢
          exact (min_le_left _ _).trans (by linarith only [hsw])
      · have hu0 : unabs.card = 0 := by omega
        have hs0 : (sList.map (fun w => (absW w).card)).sum = 0 := by omega
        simp only [ha1, hu0, hs0, show ¬(1 = 0) by decide, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero] at hsw ⊢; exact hsw
    have hClear : bgK D.B ln ld bh < (allCaps.map OCCap.costK).sum + starDeficitK (siteDegree D v₀) := by
      simp only [allCaps, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hB17]
      linarith only [hClearF c1m c1e1 e1c rfl rfl rfl, hTail_lb]
    have hmem_fold_list (cs : List (OCCap D ln ld bh)) {q : Fin D.B} {C : OCCap D ln ld bh}
        (hC : C ∈ cs) (hq : q ∈ C.arc) : q ∈ cs.foldr (fun c s => c.arc ∪ s) ∅ := by
      induction cs with
      | nil => cases hC
      | cons a as ih => simp only [List.foldr_cons, Finset.mem_union]; rcases List.mem_cons.mp hC with rfl | has; exact Or.inl hq; exact Or.inr (ih has)
    refine dp_contradiction_of_caps D hT hm30 hld hBT hspT hv₀ (by omega) allCaps hpwA hpwF ?_ ?_ hClear
    · intro k hkRaw
      have hcov (q : Fin D.B) (hq : q ∈ oooBoundaryEdges D) : q ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅ := by
        obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp (hAllOOO.symm ▸ hq)
        by_cases h1 : c ∈ absH
        · exact hmem_fold_list allCaps List.mem_cons_self ((hChAbs c h1).1 hqc)
        · by_cases h2 : ∃ w ∈ sList, c ∈ absW w
          · obtain ⟨w, hw, hcw⟩ := h2
            exact hmem_fold_list allCaps (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hw)))
              (((hspecW w (Finset.mem_toList.mp hw)).2.1 c hcw).1 hqc)
          · have hu : c ∈ unabs := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp only [allAbs, Finset.mem_union, not_or]; refine ⟨h1, fun hf => h2 (hex_fold_w sList hf)⟩⟩
            obtain ⟨C, hCM, hCa, _⟩ := hdRev c hu
            exact hmem_fold_list allCaps (List.mem_cons_of_mem _ (List.mem_append_right _ hCM)) (hCa ▸ hqc)
      have hraw_mem := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hkRaw
      exact ⟨hcov k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; have hm := (boundaryEdgeApex_spec D k).1; rw [hraw_mem] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩),
             hcov _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; have hm := (boundaryEdgeApex_spec D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)).1; rw [show boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = boundaryEdgeFace D k from hkRaw, hraw_mem] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩)⟩
    · intro k hkNot hfIn
      have hexF_aux : ∀ cs : List (OCCap D ln ld bh),
          boundaryEdgeFace D k ∈ cs.foldr (fun c s => c.faces ∪ s) ∅ → ∃ C ∈ cs, boundaryEdgeFace D k ∈ C.faces := fun cs => by
        induction cs with
        | nil => intro h; simp at h
        | cons a as ih => intro h; simp only [List.foldr_cons, Finset.mem_union] at h; rcases h with h1 | h2; exact ⟨a, List.mem_cons_self, h1⟩; obtain ⟨C, hC, hf⟩ := ih h2; exact ⟨C, List.mem_cons_of_mem _ hC, hf⟩
      obtain ⟨C, hCM, hfC⟩ := hexF_aux allCaps hfIn
      have hno_c_exc (c : Fin nCut) (hexc : boundaryEdgeFace D k ∈ dec.excisedFaces c) (hSubA : dec.arcEdges c ⊆ C.arc) : False := by
        have h0 := hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩; have h1 := hExcArc c ⟨1, by rw [hall1 c]; decide⟩
        have hcard : (dec.excisedFaces c).card = 1 := (dec.excisedFaces_card c).trans (hall1 c)
        have hs : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0) (by rw [hcard, Finset.card_singleton])).symm
        have heq := Finset.mem_singleton.mp (hs ▸ hexc); have heq12 := Finset.mem_singleton.mp (hs ▸ h1)
        have h3sub : ({D.boundary.owner (dec.startIdx c), D.boundary.owner (D.boundary.next (dec.startIdx c)), D.boundary.owner (ownerStep D 2 (dec.startIdx c))} : Finset _) = (boundaryEdgeFace D (dec.startIdx c)).val :=
          Finset.eq_of_subset_of_card_le (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _; rw [← heq12]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _)
            (by rw [(boundaryEdgeFace D _).card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _, fun h => by have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega : 0 < D.B) (by omega : 2 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, ownerStep_eq_bs'] using D.owner_injective h); omega⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; intro h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega : 1 < D.B) (by omega : 2 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, ownerStep_eq_bs'] using D.owner_injective h); omega), Finset.card_singleton])
        have hLk := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k; have hRk := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k
        rw [heq, ← h3sub] at hLk hRk; simp only [Finset.mem_insert, Finset.mem_singleton] at hLk hRk
        have hk_in : k = dec.startIdx c ∨ k = D.boundary.next (dec.startIdx c) ∨ k = ownerStep D 2 (dec.startIdx c) :=
          hLk.elim (fun h => Or.inl (D.owner_injective h)) (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
        have hkn_in : D.boundary.next k = dec.startIdx c ∨ D.boundary.next k = D.boundary.next (dec.startIdx c) ∨ D.boundary.next k = ownerStep D 2 (dec.startIdx c) :=
          hRk.elim (fun h => Or.inl (D.owner_injective h)) (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
        rcases hk_in with rfl | rfl | rfl
        · exact hkNot (hmem_fold_list allCaps hCM (hSubA (by rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩)))
        · exact hkNot (hmem_fold_list allCaps hCM (hSubA (by rw [dec.arcEdges_eq c, hall1 c]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩)))
        · have h3eq : D.boundary.next (ownerStep D 2 (dec.startIdx c)) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D (dec.startIdx c) 3 := by
            rw [show D.boundary.next (ownerStep D 2 (dec.startIdx c)) = ownerStep D 3 (dec.startIdx c) from rfl, ownerStep_eq_bs']
          rcases hkn_in with h | h | h
          · rw [h3eq] at h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (by omega : 3 < D.B) (by omega : 0 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h); omega
          · rw [h3eq] at h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (by omega : 3 < D.B) (by omega : 1 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h); omega
          · rw [h3eq, ownerStep_eq_bs'] at h; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (by omega : 3 < D.B) (by omega : 2 < D.B)).mp h; omega
      have hno_c_bk (c : Fin nCut) (hbk : dec.backFace c = boundaryEdgeFace D k) : False := by
        have hcard := hBackCard c; rw [hbk] at hcard
        have hsub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = (boundaryEdgeFace D k).val ∩ BoundarySites D :=
          Finset.eq_of_subset_of_card_le (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k | exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩)
            (by rw [hcard, Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) k)])
        have hso := hBackSOO c; rw [hbk, ← hsub] at hso
        have h1' : dec.startIdx c = k ∨ dec.startIdx c = D.boundary.next k := by
          have hm : D.boundary.owner (dec.startIdx c) ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [hso]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
        have h2' : ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = k ∨ ownerStep D (dec.capFaces c + 1) (dec.startIdx c) = D.boundary.next k := by
          have hm : D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [hso]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
        have hc1 := hall1 c
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
        · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 2 < D.B) (by omega : 0 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
        · rw [h1', hc1, ownerStep_eq_bs'] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 2 < D.B) (by omega : 1 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2'); omega
        · rw [h1', hc1, show ownerStep D 2 (D.boundary.next k) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k 3 from by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 3 < D.B) (by omega : 0 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h2'); omega
        · rw [h1', hc1, show ownerStep D 2 (D.boundary.next k) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k 3 from by rw [ownerStep_eq_bs', ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]] at h2'; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega : 3 < D.B) (by omega : 1 < D.B)).mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using h2'); omega
      rcases List.mem_cons.mp hCM with rfl | hrest
      · by_cases he : ∃ c ∈ absH, boundaryEdgeFace D k ∈ dec.excisedFaces c
        · obtain ⟨c, hc, hf⟩ := he; exact hno_c_exc c hf (hChAbs c hc).1
        · push Not at he; exact hkNot (hmem_fold_list allCaps hCM (hChNT _ hfC he k rfl))
      · rcases List.mem_append.mp hrest with hS | hD
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS
          have hs := hspecW w (Finset.mem_toList.mp hw)
          by_cases he : ∃ c ∈ absW w, boundaryEdgeFace D k ∈ dec.excisedFaces c
          · obtain ⟨c, hc, hf⟩ := he; exact hno_c_exc c hf (hs.2.1 c hc).1
          · push Not at he; exact hkNot (hmem_fold_list allCaps hCM (hs.2.2.2.2.1 _ hfC he k rfl))
        · obtain ⟨c, _, hCa, hCf, _⟩ := hdMem C hD; rw [hCf, Finset.mem_insert] at hfC
          rcases hfC with hbk | hfe; exact hno_c_bk c hbk.symm; exact hno_c_exc c hfe (by rw [hCa])
  have hE1_m4 : ∃ rE1, ocCapCerts_m4.find? (fun r => r.1 == "e1") = some rE1 ∧
      rE1.2.1 = 2 ∧ rE1.2.2.1 = 1 ∧ rE1.2.2.2.1 = 0 ∧ rE1.2.2.2.2.1 = ncB2 ∧
      rE1.2.2.2.2.2.1 = ocBetaHiK ∧ rE1.2.2.2.2.2.2.1 = 1 ∧
      rE1.2.2.2.2.2.2.2.1 = false ∧ rE1.2.2.2.2.2.2.2.2.2.1 = [500000] :=
    ⟨("e1", 2, 1, 0, 439612, 565166, 1, false, 1, [500000], 500000, 447601, 4208541, 1762896),
      by simp [ocCapCerts_m4], by unfold ncB2 ocBetaHiK; decide⟩
  have hE1_m1 : ∃ rE1, ocCapCerts_m1.find? (fun r => r.1 == "e1") = some rE1 ∧
      rE1.2.1 = 2 ∧ rE1.2.2.1 = 1 ∧ rE1.2.2.2.1 = 0 ∧ rE1.2.2.2.2.1 = ncB2 ∧
      rE1.2.2.2.2.2.1 = ocBetaHiK ∧ rE1.2.2.2.2.2.2.1 = 1 ∧
      rE1.2.2.2.2.2.2.2.1 = false ∧ rE1.2.2.2.2.2.2.2.2.2.1 = [500000] :=
    ⟨("e1", 2, 1, 0, 439612, 565166, 1, false, 1, [500000], 500000, 447601, 2513043, 1078394),
      by simp [ocCapCerts_m1], by unfold ncB2 ocBetaHiK; decide⟩
  have hMarg := embLeaf_numeric_margins_ok
  have hkMem678 : siteDegree D v₀ ∈ ([6, 7, 8] : List Nat) := by simp; exact hk68
  cases hcls : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
  | cm4Deg5 lf hlfx _ hAllX =>
    obtain ⟨Cx, hCxa, hCxf, hCxCost⟩ := make_leaf3_a3_cap D hT lf hlfx hx hyP hxy hAllX
    obtain ⟨rE1, hfE1, hspE1⟩ := hE1_m4
    refine hrun_dp (-4) 1 2560000 (by decide) hAbh_nn_m4 ocBTree_m4 checkBTree_m4_ok btreeSplitsLePi_m4
      ocCapCerts_m4 checkCapCerts_m4_ok checkCapRowsMeta_parts.1 (Or.inl rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
      rE1 hfE1 hspE1 Cx ∅
      (fun f hf => Or.inl (hAllX f (hCxf ▸ hf))) (by simp)
      (fun j hj _ => Or.inl <| by
        rw [hCxa] at hj; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨r, rfl⟩ := hj
        have hdirM : (D.boundary.owner (ownerStep D r.val lf.k0), D.boundary.owner (D.boundary.next (ownerStep D r.val lf.k0))) ∈
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by rw [lf.hDir]; fin_cases r <;> simp [ownerStep]
        obtain ⟨f', hf', hfe'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hdirM).1
        have heq : f' = boundaryEdgeFace D (ownerStep D r.val lf.k0) :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _
            (directed_edge_mem_face' D f' hfe').1
            (directed_edge_mem_face' D f' hfe').2
        have hxF : x ∈ (boundaryEdgeFace D (ownerStep D r.val lf.k0)).val := heq ▸ hAllX f' hf'
        have hsub3 : ({D.boundary.owner (ownerStep D r.val lf.k0),
                       D.boundary.owner (D.boundary.next (ownerStep D r.val lf.k0)), x} : Finset _) =
            (boundaryEdgeFace D (ownerStep D r.val lf.k0)).val :=
          Finset.eq_of_subset_of_card_le (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
            · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
            · exact hxF)
            (by rw [(boundaryEdgeFace D _).card,
                    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _, fun h => hnotB_x (h ▸ D.boundary.owner_boundary _)⟩),
                    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact fun h => hnotB_x (h ▸ D.boundary.owner_boundary _)),
                    Finset.card_singleton])
        have hsp := boundaryEdgeApex_spec D (ownerStep D r.val lf.k0)
        have hm := hsp.1; rw [← hsub3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hsp.2.1 h).elim
        · exact (hsp.2.2 h).elim
        · exact h)
      (fun f hf _ j hfj => by
        rw [hCxf] at hf; rw [hCxa]
        have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j; have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
        rw [← hfj] at hL hR; have hsL := lf.hSub f hf hL; have hsR := lf.hSub f hf hR
        simp only [Finset.mem_insert, Finset.mem_singleton, hlfx] at hsL hsR
        have hnb (q : Fin D.m) (hq : q = lf.p ∨ q = x) (k : Fin D.B) : q ≠ D.boundary.owner k := by
          rcases hq with rfl | rfl
          · exact fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
          · exact fun h => hnotB_x (h ▸ D.boundary.owner_boundary k)
        have ha_ex : ∃ a : Fin 4, j = ownerStep D a.val lf.k0 := by
          rcases hsL with h | h | h | h | h | h
          · exact (hnb _ (Or.inl rfl) j h.symm).elim
          · exact (hnb _ (Or.inr rfl) j h.symm).elim
          · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
        have hb_ex : ∃ b : Fin 4, D.boundary.next j = ownerStep D b.val lf.k0 := by
          rcases hsR with h | h | h | h | h | h
          · exact (hnb _ (Or.inl rfl) _ h.symm).elim
          · exact (hnb _ (Or.inr rfl) _ h.symm).elim
          · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
        obtain ⟨a, ha⟩ := ha_ex; obtain ⟨b, hb⟩ := hb_ex
        have hadd : ownerStep D (a.val + 1) lf.k0 = ownerStep D b.val lf.k0 := by
          rw [show ownerStep D (a.val + 1) lf.k0 = D.boundary.next (ownerStep D a.val lf.k0) from Function.iterate_succ_apply' _ _ _, ← ha, hb]
        rw [ownerStep_eq_bs', ownerStep_eq_bs'] at hadd
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp hadd
        exact Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ha.symm⟩)
      (fun f hf c hbc => by
        exfalso; rw [hCxf] at hf
        have hsL := lf.hSub f hf (hbc ▸ dec.backFace_left c)
        have hsR := lf.hSub f hf (by rw [← hbc]; have hr := dec.backFace_right c; rwa [hall1 c] at hr)
        simp only [Finset.mem_insert, Finset.mem_singleton, hlfx] at hsL hsR
        have hnb (q : Fin D.m) (hq : q = lf.p ∨ q = x) (k : Fin D.B) : q ≠ D.boundary.owner k := by
          rcases hq with rfl | rfl
          · exact fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
          · exact fun h => hnotB_x (h ▸ D.boundary.owner_boundary k)
        have ha_ex : ∃ a : Fin 4, dec.startIdx c = ownerStep D a.val lf.k0 := by
          rcases hsL with h | h | h | h | h | h
          · exact (hnb _ (Or.inl rfl) _ h.symm).elim
          · exact (hnb _ (Or.inr rfl) _ h.symm).elim
          · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
        have hb_ex : ∃ b : Fin 4, ownerStep D 2 (dec.startIdx c) = ownerStep D b.val lf.k0 := by
          rcases hsR with h | h | h | h | h | h
          · exact (hnb _ (Or.inl rfl) _ h.symm).elim
          · exact (hnb _ (Or.inr rfl) _ h.symm).elim
          · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
        obtain ⟨a, ha⟩ := ha_ex; obtain ⟨b, hb⟩ := hb_ex
        have hadd : ownerStep D (a.val + 2) lf.k0 = ownerStep D 2 (ownerStep D a.val lf.k0) := by
          unfold ownerStep; rw [show a.val + 2 = 2 + a.val by omega, Function.iterate_add_apply]
        rw [← ha, hb] at hadd
        rw [ownerStep_eq_bs', ownerStep_eq_bs'] at hadd
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp hadd
        have hbf_mem : boundaryEdgeFace D (dec.startIdx c) ∈ dec.excisedFaces c :=
          hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
        have hbf_in : boundaryEdgeFace D (dec.startIdx c) ∈ lf.faces := by
          rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha0 | ha1'
          · exact lf.hIncB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [ha, ha0]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _⟩)
          · exact lf.hIncC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [ha, ha1']; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _⟩)
        exact hnotB_x (hExcB c _ hbf_mem (hAllX _ hbf_in)))
      (fun c1m c1e1 e1c h1 h2 h3 => by
        simp only [Finset.card_empty, ↓reduceIte, hCxCost, h1, h2, h3]
        exact (hMarg.2.2.2.2.2.2.2.2.1 (siteDegree D v₀) hkMem678).1)
  | cm4LeftEar lf hlfx hEar _ hfEar hOther | cm4RightEar lf hlfx hEar _ hfEar hOther =>
    obtain ⟨kL, Cx, hEarL, hfEarL, hkL_or, hOther, hCxa, hCxf, hCostE⟩ :
        ∃ (kL : Fin D.B) (C : OCCap D (-4) 1 2560000),
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D kL ∧
          boundaryEdgeFace D kL ∈ lf.faces ∧
          (kL = ownerStep D 1 lf.k0 ∨ kL = ownerStep D 2 lf.k0) ∧
          (∀ f ∈ lf.faces, f ≠ boundaryEdgeFace D kL → x ∈ f.val) ∧
          C.arc = (Finset.univ.image fun r : Fin 3 => ownerStep D r.val lf.k0) ∧
          C.faces = lf.faces ∧
          C.costK = capCostOf ocCapCerts_m4 "a_e1_3" := by
      have hsd := lf.sites_distinct
      have hrAE1 : ocCapCerts_m4.find? (fun r => r.1 == "a_e1_3") =
          some ("a_e1_3", 3, 2, 1, 0, 1183162, 0, true, 1, [1500000, 1500000], 416666, 3000002, 6472919, 4702269) := by
        simp [ocCapCerts_m4]
      obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup checkCapCerts_m4_ok checkCapRowsMeta_parts.1 hrAE1
      let ws : List (Fin D.m) := [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 3 lf.k0)]
      have h1a : VoronoiAdjacent D.center (D.boundary.owner lf.k0) lf.p :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (by rw [← h]; exact D.boundary.owner_boundary _))
          (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
      have h2a : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 3 lf.k0)) :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4 (fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (by rw [h]; exact D.boundary.owner_boundary _))
          (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
      have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
      have hd_lt : (∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0)) < Real.pi := by
        have hg := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_gap_le_ordinary D hU lf.k0 (h := 3) (by decide)
        have h2n : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2n] at hg
        have ha (k : Fin D.B) : scaledFootprintHalfAngle D (D.boundary.owner k) ≤ (ocAlphaHiK : ℝ) / ocK :=
          (scaledFootprintHalfAngle_mem D hU k).2.trans (by rw [alphaMax_Q0_eq]; exact ncConsts_sound.2.2.2.2.2.2.2.2.1)
        have hnum : (3 : ℝ) * ((ncB2 : ℝ) / ocK) < (DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK : ℝ) / ocK := by
          norm_num [ncB2, ocAlphaHiK, DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.ncPiLoK, ocK]
        have hB2_eq : (ncB2 : ℝ) / ocK = 2 * ((ocAlphaHiK : ℝ) / ocK) := by norm_num [ncB2, ocAlphaHiK, ocK]
        have hmul2 : (2 : ℝ) * (ncB2 : ℝ) / ocK = 2 * ((ncB2 : ℝ) / ocK) := by ring
        linarith only [hg, hmul2, ha lf.k0, ha (ownerStep D 3 lf.k0), hnum, hB2_eq, ncConsts_sound.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hd_d2 := dcap_two_step' D hU rfl h1a h2a hd_lt
      have hp_eq_y : lf.p = y := by
        have hyI : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
        have hp_m : lf.p ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr
          ⟨mem_neighbors.mpr (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hlfx ▸ lf.p_ne_x.symm)
            (by rw [lf.hf1_val, hlfx]; simp) (by rw [lf.hf1_val]; simp)), lf.p_int⟩
        have hy_m : y ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxy, hyI⟩
        by_contra hne
        have hs : ({lf.p, y} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hs; rw [Finset.card_pair hne] at hc; have := (Finset.mem_filter.mp hx).2.1; omega
      have hnoD : ∀ f ∈ lf.faces, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hz hzin => by
        have hzI := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz
        have hsub := lf.hSub f hf hzin
        simp only [Finset.mem_insert, Finset.mem_singleton, hlfx, hp_eq_y] at hsub
        rcases hsub with rfl | rfl | h | h | h | h
        · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hyP).1 hz
        · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hx).1 hz
        · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D z).mp hzI (h ▸ D.boundary.owner_boundary _)
      have harea : (∑ f ∈ lf.faces, scaledFaceArea D f) =
          (∑ j ∈ Finset.univ.image (fun t : Fin 3 => ownerStep D t.val lf.k0), scaledSectorArea D j) +
          ∑ i : Fin 2, cross (scaledCenter D (ws[i.val + 1]'(by simp [ws]; omega))) (scaledCenter D (ws[i.val]'(by simp [ws]; omega))) / 2 := by
        have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k :=
          fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
        have hcs : (∑ f ∈ lf.faces, scaledFaceArea D f) =
            (∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 :=
          faces_scaled_area_eq_dir' D lf.faces
        rw [hcs, lf.hDir]
        have h01 := hsd.2.2.2.2.2.2.2.2.1; have h02 := hsd.2.2.2.2.2.2.2.2.2.1; have h03 := hsd.2.2.2.2.2.2.2.2.2.2.1
        have h12 := hsd.2.2.2.2.2.2.2.2.2.2.2.1; have h13 := hsd.2.2.2.2.2.2.2.2.2.2.2.2.1; have h23 := hsd.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h01 h.1, fun h => h02 h.1, fun h => h03 h.1, fun h => hnb _ h.1.symm⟩),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h12 h.1, fun h => h13 h.1, fun h => hnb _ h.1.symm⟩),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => h23 h.1, fun h => hnb _ h.1.symm⟩),
            Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; exact fun h => hnb _ h.2),
            Finset.sum_singleton,
            Finset.sum_image (fun a _ b _ h => by rw [ownerStep_eq_bs', ownerStep_eq_bs'] at h; exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h)),
            Fin.sum_univ_three, Fin.sum_univ_two]
        simp only [ws, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one, Fin.val_two,
               ownerStep, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
               DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross]; ring
      have hpos_g (j : Fin D.B) := ((lemma_B4_ccw_order D hU).2.2.1 j).le
      have hval_e := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1
      have hmkC (hcond :
          (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
            radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner lf.k0)) ^ 2 +
              radialRho upperRadius t2 ^ 2 -
              2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner lf.k0)) *
                radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
            (∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0)) ≤
              d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 3 lf.k0)) +
                2 * (((1 : Nat) : ℝ) - 1) * Real.arcsin upperRadius) ∨
          (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
            radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 3 lf.k0))) ^ 2 +
              radialRho upperRadius t2 ^ 2 -
              2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 3 lf.k0))) *
                radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
            (∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0)) ≤
              d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner lf.k0) +
                2 * (((1 : Nat) : ℝ) - 1) * Real.arcsin upperRadius)) :=
        occap_of_star_sum D hU (by decide) hAbh_nn_m4 hrow hmeta lf.k0 3
          (by decide) (by omega) lf.faces (by rw [lf.hCard]; decide) hnoD ws
          (by simp [ws]) rfl rfl (fun i hi => by
            simp only [ws, List.length_cons, List.length_nil] at hi
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl; exact h1a; exact h2a)
          rfl harea hd_lt (by simpa [ncD2HiK] using hd_d2)
          ⟨(fun h => by cases h), fun _ => hcond⟩
      first
      | exact let ⟨C, hCa, hCf, hCk⟩ := hmkC (Or.inl (by
            have hpr1 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ownerStep D 1 lf.k0) = lf.k0 := by
              rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev]; exact DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext D lf.k0
            have hnx1 : D.boundary.next (ownerStep D 1 lf.k0) = ownerStep D 2 lf.k0 := rfl
            have hadj02 : VoronoiAdjacent D.center (D.boundary.owner lf.k0) (D.boundary.owner (ownerStep D 2 lf.k0)) :=
              DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D (ownerStep D 1 lf.k0))
                (fun h => by
                  have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 0) (s := 2) (by omega) (by omega)).mp
                    (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, ownerStep_eq_bs'] using D.owner_injective h); omega)
                (by rw [hval_e, hpr1]; simp) (by rw [hval_e, hnx1]; simp)
            have hg2 : (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val lf.k0)) < Real.pi := by
              have hle : (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val lf.k0)) ≤
                  ∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0) := by
                rw [Fin.sum_univ_two, Fin.sum_univ_three]
                have hnn := hpos_g (ownerStep D 2 lf.k0)
                change scaledPolarGap D (ownerStep D 0 lf.k0) + scaledPolarGap D (ownerStep D 1 lf.k0) ≤
                  scaledPolarGap D (ownerStep D 0 lf.k0) + scaledPolarGap D (ownerStep D 1 lf.k0) + scaledPolarGap D (ownerStep D 2 lf.k0)
                linarith only [hnn]
              exact hle.trans_lt hd_lt
            refine ⟨scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 lf.k0)),
              ∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val lf.k0),
              (scaledFootprintHalfAngle_mem D hU _).1,
              (scaledFootprintHalfAngle_mem D hU _).2.trans (by rw [alphaMax_Q0_eq]),
              Finset.sum_nonneg fun _ _ => hpos_g _, hg2.le,
              one_step_chord_le_four D hU lf.k0 hadj02 hg2,
              by have h2 := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B3_scaled D hU (ownerStep D 2 lf.k0)).2
                 have h3 := (scaledFootprintHalfAngle_mem D hU (ownerStep D 3 lf.k0)).1
                 have heq : D.boundary.next (ownerStep D 2 lf.k0) = ownerStep D 3 lf.k0 := rfl
                 rw [heq] at h2; rw [Fin.sum_univ_three, Fin.sum_univ_two]
                 simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; linarith only [h2, h3]⟩))
          ⟨ownerStep D 1 lf.k0, C, hEar, hfEar, Or.inl rfl, hOther, hCa, hCf, hCk.trans hcost.symm⟩
      | exact let ⟨C, hCa, hCf, hCk⟩ := hmkC (Or.inr (by
            have hpr2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ownerStep D 2 lf.k0) = ownerStep D 1 lf.k0 := by
              rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev]; exact DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext D (ownerStep D 1 lf.k0)
            have hnx2 : D.boundary.next (ownerStep D 2 lf.k0) = ownerStep D 3 lf.k0 := rfl
            have hadj31 : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D 1 lf.k0))
                (D.boundary.owner (ownerStep D 2 (ownerStep D 1 lf.k0))) :=
              (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D (ownerStep D 2 lf.k0))
                (fun h => by
                  have h1 := D.owner_injective h
                  rw [show ownerStep D 2 (ownerStep D 1 lf.k0) = ownerStep D 3 lf.k0 from rfl, ownerStep_eq_bs', ownerStep_eq_bs'] at h1
                  have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (r := 3) (s := 1) (by omega) (by omega)).mp h1
                  omega)
                (by rw [hval_e, hnx2, show ownerStep D 2 (ownerStep D 1 lf.k0) = ownerStep D 3 lf.k0 from rfl]; simp)
                (by rw [hval_e, hpr2]; simp)).symm
            have hg2 : (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val (ownerStep D 1 lf.k0))) < Real.pi := by
              have hle : (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val (ownerStep D 1 lf.k0))) ≤
                  ∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0) := by
                rw [Fin.sum_univ_two, Fin.sum_univ_three]
                simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
                have hnn := hpos_g (ownerStep D 0 lf.k0)
                change scaledPolarGap D (ownerStep D 1 lf.k0) + scaledPolarGap D (ownerStep D 2 lf.k0) ≤
                  scaledPolarGap D (ownerStep D 0 lf.k0) + scaledPolarGap D (ownerStep D 1 lf.k0) + scaledPolarGap D (ownerStep D 2 lf.k0)
                linarith only [hnn]
              exact hle.trans_lt hd_lt
            have hch := one_step_chord_le_four D hU (ownerStep D 1 lf.k0) hadj31 hg2
            refine ⟨scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 1 lf.k0)),
              ∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val (ownerStep D 1 lf.k0)),
              (scaledFootprintHalfAngle_mem D hU _).1,
              (scaledFootprintHalfAngle_mem D hU _).2.trans (by rw [alphaMax_Q0_eq]),
              Finset.sum_nonneg fun _ _ => hpos_g _, hg2.le,
              by rw [show ownerStep D 2 (ownerStep D 1 lf.k0) = ownerStep D 3 lf.k0 from rfl] at hch; linarith only [hch],
              by have h0 := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B3_scaled D hU lf.k0).2
                 have h1 := (scaledFootprintHalfAngle_mem D hU lf.k0).1
                 have heq : D.boundary.next lf.k0 = ownerStep D 1 lf.k0 := rfl
                 rw [heq] at h0; rw [Fin.sum_univ_three, Fin.sum_univ_two]
                 simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
                 have he0 : ownerStep D 0 (ownerStep D 1 lf.k0) = ownerStep D 1 lf.k0 := rfl
                 have he1 : ownerStep D 1 (ownerStep D 1 lf.k0) = ownerStep D 2 lf.k0 := rfl
                 have he0' : ownerStep D 0 lf.k0 = lf.k0 := rfl
                 rw [he0, he1, he0']; norm_num; linarith only [h0, h1]⟩))
          ⟨ownerStep D 2 lf.k0, C, hEar, hfEar, Or.inr rfl, hOther, hCa, hCf, hCk.trans hcost.symm⟩
    let c0 : Fin nCut := ⟨0, by omega⟩
    have hc0_eq : ∀ c : Fin nCut, c = c0 := fun c => Fin.ext (by have := c.isLt; have := c0.isLt; omega)
    have hprev_kL : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL ∈ Finset.univ.image (fun r : Fin 3 => ownerStep D r.val lf.k0) ∧
        kL ∈ Finset.univ.image (fun r : Fin 3 => ownerStep D r.val lf.k0) := by
      rcases hkL_or with rfl | rfl
      · exact ⟨Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, by
            rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev]; exact (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext D lf.k0).symm⟩,
          Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩⟩
      · exact ⟨Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, by
            rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev]; exact (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext D (ownerStep D 1 lf.k0)).symm⟩,
          Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩⟩
    have hkL_ooo : kL ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hm := (boundaryEdgeApex_spec D kL).1; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩
    have hc0_arc : dec.arcEdges c0 = {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL, kL} := by
      obtain ⟨c, _, hkc⟩ := Finset.mem_biUnion.mp (hAllOOO.symm ▸ hkL_ooo)
      have hc := hc0_eq c; subst hc
      have h0 := hExcArc c0 ⟨0, by have := dec.capFaces_pos c0; omega⟩
      have h1e := hExcArc c0 ⟨1, by rw [hall1 c0]; decide⟩
      have hcard0 : (dec.excisedFaces c0).card = 1 := (dec.excisedFaces_card c0).trans (hall1 c0)
      have hs : dec.excisedFaces c0 = {boundaryEdgeFace D (dec.startIdx c0)} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0) (by rw [hcard0, Finset.card_singleton])).symm
      have hstart_eq : dec.startIdx c0 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL := by
        rw [dec.arcEdges_eq c0, hall1 c0] at hkc; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hkc
        obtain ⟨r, hr⟩ := hkc
        have hbf_eq : boundaryEdgeFace D kL = boundaryEdgeFace D (dec.startIdx c0) := by
          rw [← hr]; exact Finset.mem_singleton.mp (hs ▸ hExcArc c0 ⟨r.val, by rw [hall1 c0]; exact r.isLt⟩)
        have hraw_eq : boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) = boundaryEdgeFace D kL := hEarL.1
        have hpr_s : boundaryEdgeFace D (D.boundary.next (dec.startIdx c0)) = boundaryEdgeFace D (dec.startIdx c0) :=
          Finset.mem_singleton.mp (hs ▸ h1e)
        have hL_s := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (dec.startIdx c0)
        have hR_s := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (dec.startIdx c0)
        have hR2_s := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (D.boundary.next (dec.startIdx c0))
        rw [← hbf_eq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1] at hL_s hR_s
        rw [hpr_s, ← hbf_eq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1] at hR2_s
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL_s hR_s hR2_s
        have hne_prev : D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) = kL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kL
        have ha : dec.startIdx c0 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL ∨ dec.startIdx c0 = kL ∨ dec.startIdx c0 = D.boundary.next kL :=
          hL_s.elim (fun h => Or.inl (D.owner_injective h)) (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
        have hb : ownerStep D 2 (dec.startIdx c0) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL ∨ ownerStep D 2 (dec.startIdx c0) = kL ∨ ownerStep D 2 (dec.startIdx c0) = D.boundary.next kL :=
          hR2_s.elim (fun h => Or.inl (D.owner_injective h)) (fun h => h.elim (fun h => Or.inr (Or.inl (D.owner_injective h))) (fun h => Or.inr (Or.inr (D.owner_injective h))))
        rcases ha with ha | ha | ha
        · exact ha
        · exfalso
          let kP := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL
          have h1_eq : kL = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 1 := by
            rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one]; exact hne_prev.symm
          have h2_eq : D.boundary.next kL = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 2 := by
            rw [← ownerStep_eq_bs']; dsimp [ownerStep]; rw [hne_prev]
          have h3eq : ownerStep D 2 kL = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 3 := by
            rw [h1_eq, ownerStep_eq_bs', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]
          rcases hb with h | h | h
          · rw [ha, h3eq] at h
            have h' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 3 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 0 :=
              h.trans (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero D kP).symm
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 3 < D.B) (by omega : 0 < D.B)).mp h'; omega
          · rw [ha, h3eq] at h
            have h' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 3 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 1 :=
              h.trans h1_eq
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 3 < D.B) (by omega : 1 < D.B)).mp h'; omega
          · rw [ha, h3eq] at h
            have h' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 3 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 2 :=
              h.trans h2_eq
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 3 < D.B) (by omega : 2 < D.B)).mp h'; omega
        · exfalso
          let kP := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL
          have h1_eq : kL = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 1 := by
            rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one]; exact hne_prev.symm
          have h2_eq : D.boundary.next kL = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 2 := by
            rw [← ownerStep_eq_bs']; dsimp [ownerStep]; rw [hne_prev]
          have h4eq : ownerStep D 2 (D.boundary.next kL) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 4 := by
            rw [h2_eq, ownerStep_eq_bs', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]
          rcases hb with h | h | h
          · rw [ha, h4eq] at h
            have h' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 4 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 0 :=
              h.trans (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero D kP).symm
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 4 < D.B) (by omega : 0 < D.B)).mp h'; omega
          · rw [ha, h4eq] at h
            have h' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 4 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 1 :=
              h.trans h1_eq
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 4 < D.B) (by omega : 1 < D.B)).mp h'; omega
          · rw [ha, h4eq] at h
            have h' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 4 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 2 :=
              h.trans h2_eq
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 4 < D.B) (by omega : 2 < D.B)).mp h'; omega
      rw [dec.arcEdges_eq c0, hall1 c0, hstart_eq]; ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨r, rfl⟩; fin_cases r; exact Or.inl rfl; exact Or.inr (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kL)
      · rintro (hq | hq)
        · exact ⟨⟨0, by decide⟩, hq.symm⟩
        · exact ⟨⟨1, by decide⟩, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kL).trans hq.symm⟩
    have hc0_exc : dec.excisedFaces c0 = {boundaryEdgeFace D kL} := by
      have h0 := hExcArc c0 ⟨0, by have := dec.capFaces_pos c0; omega⟩
      have h1e := hExcArc c0 ⟨1, by rw [hall1 c0]; decide⟩
      have hcard0 : (dec.excisedFaces c0).card = 1 := (dec.excisedFaces_card c0).trans (hall1 c0)
      have hs : dec.excisedFaces c0 = {boundaryEdgeFace D (dec.startIdx c0)} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0) (by rw [hcard0, Finset.card_singleton])).symm
      have hkL_in : kL ∈ dec.arcEdges c0 := by rw [hc0_arc]; simp
      rw [dec.arcEdges_eq c0, hall1 c0] at hkL_in; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hkL_in
      obtain ⟨r, hr⟩ := hkL_in
      have hfeq : boundaryEdgeFace D kL = boundaryEdgeFace D (dec.startIdx c0) := by
        rw [← hr]; exact Finset.mem_singleton.mp (hs ▸ hExcArc c0 ⟨r.val, by rw [hall1 c0]; exact r.isLt⟩)
      rw [hs, hfeq]
    have hbf_c0_in : dec.backFace c0 ∈ lf.faces := by
      have hst_eq : dec.startIdx c0 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL := by
        have hm0 : dec.startIdx c0 ∈ dec.arcEdges c0 := by
          rw [dec.arcEdges_eq c0]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c0; omega⟩, Finset.mem_univ _, rfl⟩
        rw [hc0_arc] at hm0; simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
        rcases hm0 with h | h
        · exact h
        · exfalso
          have hpr := hExcArc c0 ⟨1, by rw [hall1 c0]; decide⟩
          have heq0 : boundaryEdgeFace D (dec.startIdx c0) = boundaryEdgeFace D kL :=
            Finset.mem_singleton.mp (by rw [← hc0_exc]; exact hExcArc c0 ⟨0, by have := dec.capFaces_pos c0; omega⟩)
          have heq : boundaryEdgeFace D (D.boundary.next kL) = boundaryEdgeFace D kL := by
            have hpr' : boundaryEdgeFace D (D.boundary.next (dec.startIdx c0)) = boundaryEdgeFace D kL :=
              Finset.mem_singleton.mp (by rw [← hc0_exc]; exact hpr)
            rwa [h] at hpr'
          have hsub : (boundaryEdgeFace D kL).val =
              {D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL), D.boundary.owner kL,
               D.boundary.owner (D.boundary.next kL)} := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1
          have hR2 : D.boundary.owner (D.boundary.next (D.boundary.next kL)) ∈ (boundaryEdgeFace D kL).val := by
            rw [← heq]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
          rw [hsub] at hR2; simp only [Finset.mem_insert, Finset.mem_singleton] at hR2
          have hnp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kL
          rcases hR2 with hh | hh | hh
          · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) (by omega : 3 < D.B) (by omega : 0 < D.B)).mp (by rw [← ownerStep_eq_bs', ← ownerStep_eq_bs', show ownerStep D 3 _ = D.boundary.next (D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL))) from rfl, hnp]; exact D.owner_injective hh); omega
          · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) (by omega : 3 < D.B) (by omega : 1 < D.B)).mp (by rw [← ownerStep_eq_bs', ← ownerStep_eq_bs', show ownerStep D 3 _ = D.boundary.next (D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL))) from rfl, hnp, show ownerStep D 1 _ = kL from hnp]; exact D.owner_injective hh); omega
          · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) (by omega : 3 < D.B) (by omega : 2 < D.B)).mp (by rw [← ownerStep_eq_bs', ← ownerStep_eq_bs', show ownerStep D 3 _ = D.boundary.next (D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL))) from rfl, hnp, show ownerStep D 2 _ = D.boundary.next kL by dsimp [ownerStep]; rw [hnp]]; exact D.owner_injective hh); omega
      let pA := D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL)
      let pB := D.boundary.owner (D.boundary.next kL)
      have hne_AB : pA ≠ pB := fun h => by
        have h1 := D.owner_injective h
        have h2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) 0 =
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) 2 := by
          rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, ← ownerStep_eq_bs']
          have hs2 : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) = D.boundary.next kL := by
            dsimp [ownerStep]; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
          exact h1.trans hs2.symm
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) (by omega : 0 < D.B) (by omega : 2 < D.B)).mp h2; omega
      have hdir_ear : (pB, pA) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D kL)) := by
        have hAp_eq : boundaryEdgeApex D kL = pA := by
          have hsp := boundaryEdgeApex_spec D kL
          have hm := hsp.1; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact h
          · exact (hsp.2.1 h).elim
          · exact (hsp.2.2 h).elim
        rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D kL, hAp_eq]; simp [pB]
      have hnot_bd : (pB, pA) ∉ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by
        rw [lf.hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k :=
          fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
        rcases hkL_or with rfl | rfl
        · have hpA_eq : pA = D.boundary.owner lf.k0 := by
            dsimp [pA]; rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, show ownerStep D 1 lf.k0 = D.boundary.next lf.k0 from rfl, DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext]
          have hpB_eq : pB = D.boundary.owner (ownerStep D 2 lf.k0) := rfl
          rw [hpA_eq, hpB_eq]
          have h03 := lf.sites_distinct.2.2.2.2.2.2.2.2.2.2.1
          have h02 := lf.sites_distinct.2.2.2.2.2.2.2.2.2.1
          have h12 := lf.sites_distinct.2.2.2.2.2.2.2.2.2.2.2.1
          exact ⟨fun h => h02 h.1.symm, fun h => h12 h.1.symm, fun h => h03 h.2, fun h => hnb _ h.2.symm, fun h => hnb _ h.1.symm⟩
        · have hpA_eq : pA = D.boundary.owner (ownerStep D 1 lf.k0) := by
            dsimp [pA]; rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, show ownerStep D 2 lf.k0 = D.boundary.next (ownerStep D 1 lf.k0) from rfl, DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext]
          have hpB_eq : pB = D.boundary.owner (ownerStep D 3 lf.k0) := rfl
          rw [hpA_eq, hpB_eq]
          have h03 := lf.sites_distinct.2.2.2.2.2.2.2.2.2.2.1
          have h13 := lf.sites_distinct.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h23 := lf.sites_distinct.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact ⟨fun h => h03 h.1.symm, fun h => h13 h.1.symm, fun h => h23 h.1.symm, fun h => hnb _ h.2.symm, fun h => hnb _ h.1.symm⟩
      have hbi : (pB, pA) ∈ lf.faces.biUnion (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) :=
        Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D kL, hfEarL, hdir_ear⟩
      have hrev_bi : (pA, pB) ∈ lf.faces.biUnion (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) := by
        by_contra hnr
        exact hnot_bd (Finset.mem_filter.mpr ⟨hbi, hnr⟩)
      obtain ⟨f', hf'M, hf'E⟩ := Finset.mem_biUnion.mp hrev_bi
      have hA_in : pA ∈ f'.val := (directed_edge_mem_face' D f' hf'E).1
      have hB_in : pB ∈ f'.val := (directed_edge_mem_face' D f' hf'E).2
      have hA_b : pA ∈ (dec.backFace c0).val := by dsimp only [pA]; rw [← hst_eq]; exact dec.backFace_left c0
      have hB_b : pB ∈ (dec.backFace c0).val := by
        have h := dec.backFace_right c0; rw [hall1 c0, hst_eq] at h
        have hs2 : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) = D.boundary.next kL := by
          dsimp [ownerStep]; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        rwa [hs2] at h
      have hne_f' : f' ≠ boundaryEdgeFace D kL := fun h => by
        rw [h] at hf'E
        have hAp_eq : boundaryEdgeApex D kL = pA := by
          have hsp := boundaryEdgeApex_spec D kL
          have hm := hsp.1; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim id (fun h' => h'.elim (fun h1 => (hsp.2.1 h1).elim) (fun h2 => (hsp.2.2 h2).elim))
        rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D kL, hAp_eq] at hf'E
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf'E
        have hne_KA : D.boundary.owner kL ≠ pA := fun h1 => by
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL) (by omega : 1 < D.B) (by omega : 0 < D.B)).mp
            (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] using D.owner_injective h1); omega
        have hne_KB : D.boundary.owner kL ≠ pB := D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) kL
        rcases hf'E with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne_KA h1.symm
        · exact hne_AB h1
        · exact hne_KB h2.symm
      have hne_b : dec.backFace c0 ≠ boundaryEdgeFace D kL := fun h =>
        dec.backFace_not_excised c0 c0 (by rw [h, hc0_exc]; simp)
      have hadjAB : VoronoiAdjacent D.center pA pB :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D kL) hne_AB
          (by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1]; simp [pA])
          (by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1]; simp [pB])
      let eAB := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadjAB
      have h2f := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two D.normalizedCover eAB
      have hfeq : dec.backFace c0 = f' := by
        by_contra hne_bf
        have hsub : ({boundaryEdgeFace D kL, dec.backFace c0, f'} : Finset D.Face) ⊆
            Finset.univ.filter (fun g : D.Face => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch g eAB) := fun g hg => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch, eAB,
            DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,
            Finset.insert_subset_iff, Finset.singleton_subset_iff]
          rcases hg with rfl | rfl | rfl
          · exact ⟨by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1]; simp [pA],
                   by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1]; simp [pB]⟩
          · exact ⟨hA_b, hB_b⟩
          · exact ⟨hA_in, hB_in⟩
        have hc := (Finset.card_le_card hsub).trans h2f
        rw [Finset.card_insert_of_notMem (by simp [hne_b.symm, hne_f'.symm]),
            Finset.card_pair hne_bf] at hc; omega
      rwa [hfeq]
    obtain ⟨rE1, hfE1, hspE1⟩ := hE1_m4
    refine hrun_dp (-4) 1 2560000 (by decide) hAbh_nn_m4 ocBTree_m4 checkBTree_m4_ok btreeSplitsLePi_m4
      ocCapCerts_m4 checkCapCerts_m4_ok checkCapRowsMeta_parts.1 (Or.inl rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
      rE1 hfE1 hspE1 Cx {c0}
      (fun f hf => by
        rw [hCxf] at hf
        by_cases hfe : f = boundaryEdgeFace D kL
        · exact Or.inr (Or.inr ⟨c0, Finset.mem_singleton_self _, by rw [hc0_exc, hfe]; simp⟩)
        · exact Or.inl (hOther f hf hfe))
      (fun c hc => by
        rw [Finset.mem_singleton.mp hc, hCxa, hCxf, hc0_arc, hc0_exc]
        exact ⟨fun q hq => by
                 simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                 rcases hq with hq | hq
                 · exact hq ▸ hprev_kL.1
                 · exact hq ▸ hprev_kL.2,
               Finset.singleton_subset_iff.mpr hfEarL, hbf_c0_in⟩)
      (fun j hj hno => Or.inl (by
        rw [hCxa] at hj; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨r, rfl⟩ := hj
        have hnot_c0 : ownerStep D r.val lf.k0 ≠ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL ∧ ownerStep D r.val lf.k0 ≠ kL := by
          have := hno c0 (Finset.mem_singleton_self _); rw [hc0_arc] at this; simpa [not_or] using this
        have hdirM : (D.boundary.owner (ownerStep D r.val lf.k0), D.boundary.owner (D.boundary.next (ownerStep D r.val lf.k0))) ∈
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by rw [lf.hDir]; fin_cases r <;> simp [ownerStep]
        obtain ⟨f', hf', hfe'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hdirM).1
        have heq : f' = boundaryEdgeFace D (ownerStep D r.val lf.k0) :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _
            (directed_edge_mem_face' D f' hfe').1
            (directed_edge_mem_face' D f' hfe').2
        have hne_ear : f' ≠ boundaryEdgeFace D kL := fun h => by
          have heq' := h.symm.trans heq
          have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (ownerStep D r.val lf.k0)
          rw [← heq', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1] at hL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with hl | hl | hl
          · exact hnot_c0.1 (D.owner_injective hl)
          · exact hnot_c0.2 (D.owner_injective hl)
          · have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (ownerStep D r.val lf.k0)
            rw [← heq', DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEarL.1] at hR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hR
            have hj1 := D.owner_injective hl
            let kP := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D kL
            have h1_eq : kL = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 1 := by
              rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one]; exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kL).symm
            have h2_eq : D.boundary.next kL = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 2 := by
              rw [← ownerStep_eq_bs']; dsimp [ownerStep]; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
            have h3_eq : D.boundary.next (ownerStep D r.val lf.k0) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 3 := by
              rw [hj1, h2_eq, show D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 2) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D kP 3 by rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]]
            rcases hR with hr | hr | hr
            · have hr' := D.owner_injective hr
              rw [h3_eq] at hr'
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 3 < D.B) (by omega : 0 < D.B)).mp (hr'.trans (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero D kP).symm); omega
            · have hr' := D.owner_injective hr
              rw [h3_eq] at hr'
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 3 < D.B) (by omega : 1 < D.B)).mp (hr'.trans h1_eq); omega
            · have hr' := D.owner_injective hr
              rw [h3_eq] at hr'
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kP (by omega : 3 < D.B) (by omega : 2 < D.B)).mp (hr'.trans h2_eq); omega
        have hxF : x ∈ (boundaryEdgeFace D (ownerStep D r.val lf.k0)).val := heq ▸ hOther f' hf' hne_ear
        have hsub3 : ({D.boundary.owner (ownerStep D r.val lf.k0), D.boundary.owner (D.boundary.next (ownerStep D r.val lf.k0)), x} : Finset _) =
            (boundaryEdgeFace D (ownerStep D r.val lf.k0)).val :=
          Finset.eq_of_subset_of_card_le (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _; exact hxF)
            (by rw [(boundaryEdgeFace D _).card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _, fun h => hnotB_x (h ▸ D.boundary.owner_boundary _)⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact fun h => hnotB_x (h ▸ D.boundary.owner_boundary _)), Finset.card_singleton])
        have hsp := boundaryEdgeApex_spec D (ownerStep D r.val lf.k0); have hm := hsp.1; rw [← hsub3] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact (hsp.2.1 h).elim; exact (hsp.2.2 h).elim; exact h))
      (fun f hf hno j hfj => by
        rw [hCxf] at hf; rw [hCxa]
        have hne_ear : f ≠ boundaryEdgeFace D kL := fun h => hno c0 (Finset.mem_singleton_self _) (by rw [hc0_exc, h]; simp)
        have hL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j; have hR := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
        rw [← hfj] at hL hR; have hsL := lf.hSub f hf hL; have hsR := lf.hSub f hf hR
        simp only [Finset.mem_insert, Finset.mem_singleton, hlfx] at hsL hsR
        have hnb (q : Fin D.m) (hq : q = lf.p ∨ q = x) (k : Fin D.B) : q ≠ D.boundary.owner k := by
          rcases hq with rfl | rfl; exact fun h => (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k); exact fun h => hnotB_x (h ▸ D.boundary.owner_boundary k)
        have ha_ex : ∃ a : Fin 4, j = ownerStep D a.val lf.k0 := by
          rcases hsL with h | h | h | h | h | h
          · exact (hnb _ (Or.inl rfl) j h.symm).elim
          · exact (hnb _ (Or.inr rfl) j h.symm).elim
          · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
        have hb_ex : ∃ b : Fin 4, D.boundary.next j = ownerStep D b.val lf.k0 := by
          rcases hsR with h | h | h | h | h | h
          · exact (hnb _ (Or.inl rfl) _ h.symm).elim
          · exact (hnb _ (Or.inr rfl) _ h.symm).elim
          · exact ⟨⟨0, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨1, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨2, by decide⟩, D.owner_injective h⟩
          · exact ⟨⟨3, by decide⟩, D.owner_injective h⟩
        obtain ⟨a, ha⟩ := ha_ex; obtain ⟨b, hb⟩ := hb_ex
        have hadd : ownerStep D (a.val + 1) lf.k0 = ownerStep D b.val lf.k0 := by
          rw [show ownerStep D (a.val + 1) lf.k0 = D.boundary.next (ownerStep D a.val lf.k0) from Function.iterate_succ_apply' _ _ _, ← ha, hb]
        rw [ownerStep_eq_bs', ownerStep_eq_bs'] at hadd
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp hadd
        exact Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ha.symm⟩)
      (fun _ _ c _ => Finset.mem_singleton.mpr (hc0_eq c))
      (fun c1m c1e1 e1c h1 h2 h3 => by
        simp only [Finset.card_singleton, show ¬(1 = 0) by decide, ↓reduceIte, hCostE, h1]
        exact (hMarg.2.2.2.2.2.2.2.2.1 (siteDegree D v₀) hkMem678).2)
  | leaf4 lf hlfx h2 =>
    have hk68' : siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 8 := by
      rcases hLeafCase with hne | ⟨_, h68⟩
      · exact (hne h2).elim
      · exact h68
    obtain ⟨pt, hl4_pt⟩ := embLeaf_patch_of_leaf4 D hT hx hxy hyP lf hlfx
    obtain ⟨arc, F_all, absSet, k0_arc, hAct, ws, harc_eq, hF_card, hNoDeep, hCovF, hAbsIn, hBack,
        _hBackY, hArcCov, hEwB, _hLeafArcSub, hEndAdj, hNT, hApex, hWh, hWl, hWa, hWs, hActB, hPx, hArea, hd_lt, hd_d2, hh2_b, hh3_b⟩ :=
      embLeaf_build_y_cap_data D hT hm30 hB17le CR hx hyP hxy hIsoY pt dec hAllOOO hExcArc hExcB
        hBackCard hBackSOO hcf_le2 hall1 (Or.inr hN2)
    have hws4 : ws.length = 4 := by
      rcases hWs with ⟨⟨u, h1⟩, _⟩ | ⟨_, h4⟩
      · exfalso; obtain ⟨j, _, h2j⟩ := hN2; rw [h1] at h2j
        have hne : CR.core j ≠ CR.core (finRotate CR.R j) := fun h => by
          have hR4 : 4 ≤ CR.R := by have := CR.hR4; omega
          have he := congrArg Fin.val (CR.core_inj h); rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at he
          have := j.isLt; by_cases hlt : j.val + 1 < CR.R
          · rw [Nat.mod_eq_of_lt hlt] at he; omega
          · rw [show j.val + 1 = CR.R by omega, Nat.mod_self] at he; omega
        have := congrArg Finset.card h2j; rw [Finset.card_singleton, Finset.card_pair hne] at this; omega
      · exact h4
    have hBack' : ∀ f ∈ F_all, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absSet := fun f hf c hbc =>
      (hBack f hf c hbc).resolve_right fun hsub => by
        have h0 : dec.startIdx c ∈ Finset.univ.image (fun r : Fin pt.hxLen => ownerStep D r.val pt.k0) :=
          hsub (by rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩)
        have hraw : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D (D.boundary.next (dec.startIdx c)) := by
          have he0 := hExcArc c ⟨0, by have := dec.capFaces_pos c; omega⟩
          have he1 := hExcArc c ⟨1, by rw [hall1 c]; decide⟩
          have hcardc : (dec.excisedFaces c).card = 1 := (dec.excisedFaces_card c).trans (hall1 c)
          have hs : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he0) (by rw [hcardc, Finset.card_singleton])).symm
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars
          rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext]
          exact (Finset.mem_singleton.mp (hs ▸ he1)).symm
        exact (pt.hEarDisj _ hraw hl4_pt).2 (by rwa [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerPrev_ownerNext])
    have hmk_common (ln ld bh : Int) (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
        (T : DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.BTree) (hBT : DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.checkBTree ln ld bh 0 ocAlphaHiK 0 ocAlphaHiK 0 ncB2 T = true)
        (hspT : DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.btreeSplitsLePi T = true)
        (rows : List _) (hallR : rows.all (checkCapCertRow ln ld bh) = true) (hmetaR : rows.all checkCapRowMeta = true)
        (hrows_c1 : rows = ocCapCerts_m4 ∨ rows = ocCapCerts_m1) (hm4_spec : rows = ocCapCerts_m4 → ln = -4 ∧ ld = 1 ∧ bh = 2560000)
        (rE1 : _) (hfE1 : rows.find? (fun r => r.1 == "e1") = some rE1) (hspE1 : _)
        (Cy : OCCap D ln ld bh) (hCya : Cy.arc = arc) (hCyf : Cy.faces = F_all)
        (hClear : ∀ c1m c1e1 e1c : Int,
          c1m = min (min (capCostOf rows "c1_1") (capCostOf rows "c1_2")) (min (capCostOf rows "c1_3") (capCostOf rows "c1_4")) →
          c1e1 = min (capCostOf rows "c1_e1_2") (min (capCostOf rows "c1_e1_3") (capCostOf rows "c1_4")) →
          e1c = capCostOf rows "e1" →
          let c1 := 10 - siteDegree D v₀
          bgK 17 ln ld bh < Cy.costK +
            (if absSet.card = 0 then min (e1c + (c1 : Int) * c1m) (c1e1 + ((c1 - 1 : Nat) : Int) * c1m)
             else (c1 : Int) * c1m) + starDeficitK (siteDegree D v₀)) : False :=
      hrun_dp ln ld bh hld hAbh_nn T hBT hspT rows hallR hmetaR hrows_c1 hm4_spec rE1 hfE1 hspE1 Cy absSet
        (fun f hf => by
          rcases hCovF f (hCyf ▸ hf) with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
          · exact Or.inl (pt.hLeaf4X hl4_pt f h4))
        (fun c hc => by rw [hCya, hCyf]; exact hAbsIn c hc)
        (fun j hj hno => by
          rcases hArcCov j (hCya ▸ hj) with ⟨c, hc, hjm⟩ | hjL | hap
          · exact (hno c hc hjm).elim
          · exact Or.inl (pt.hLeaf4Apex hl4_pt j hjL)
          · exact Or.inr hap)
        (fun f hf _ j hfj => by
          by_contra hnot; exact hNT j (hCya ▸ hnot) (hCyf ▸ hfj ▸ hf))
        (fun f hf c hbc => hBack' f (hCyf ▸ hf) c hbc)
        hClear
    have h2le : 2 ≤ hAct := by have := pt.hxLen_eq; rw [hl4_pt] at this; simp at this; omega
    have hsum_ws3 : (∑ i : Fin (ws.length - 1),
          cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) =
        ∑ i : Fin 3, cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2 := by
      have hlen : ws.length - 1 = 3 := by rw [hws4]
      rw [show (∑ i : Fin (ws.length - 1),
            cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) =
          ∑ i : Fin 3, cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2 from
        Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)]
    have hM68 := hMarg.2.2.2.2.2.2.2.2.2.1 (siteDegree D v₀) (by simp; exact hk68')
    by_cases hh2 : hAct = 2
    · have hrC : ocCapCerts_m4.find? (fun r => r.1 == "c2_2") =
          some ("c2_2", 2, 3, 2, 439612, 879224, 0, false, 1, [1500000, 1500000, 1500000], -195653, 4500003, 6673885, 3039378) := by
        simp [ocCapCerts_m4]
      obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup checkCapCerts_m4_ok checkCapRowsMeta_parts.1 hrC
      have hd_2 : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) ≤ (879224 : ℝ) / ocK := by
        have hg := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_gap_le_ordinary D hU k0_arc (h := 2) (by decide)
        have h1n : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [h1n, one_mul] at hg
        have ha (k : Fin D.B) : scaledFootprintHalfAngle D (D.boundary.owner k) ≤ (ocAlphaHiK : ℝ) / ocK :=
          (scaledFootprintHalfAngle_mem D hU k).2.trans (by rw [alphaMax_Q0_eq]; exact ncConsts_sound.2.2.2.2.2.2.2.2.1)
        have hdiv : (ncB2 : ℝ) / ocK + (ocAlphaHiK : ℝ) / ocK + (ocAlphaHiK : ℝ) / ocK = (879224 : ℝ) / ocK := by
          norm_num [ncB2, ocAlphaHiK, ocK]
        have ha0 := ha k0_arc; have ha2 := ha (ownerStep D 2 k0_arc)
        have hg' : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) =
            ∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k0_arc) :=
          Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        linarith only [hg, hg', ha0, ha2, hdiv]
      obtain ⟨Cy, hCya, hCyf, hCyC⟩ := occap_of_star_sum D hU (by decide) hAbh_nn_m4 hrow hmeta k0_arc hAct
        (by omega) hActB F_all (by rw [hF_card, hws4, hh2]; decide) hNoDeep ws (by rw [hws4]) hWh hWl hWa rfl
        (by have hA' := hArea; rw [hsum_ws3] at hA'; rw [← harc_eq]; exact hA') hd_lt hd_2
        ⟨fun _ => by
          have hg := hh2_b hh2 hl4_pt
          have hb : (ncB2 : ℝ) = (439612 : ℝ) := by unfold ncB2 ocAlphaHiK; norm_num
          rw [hb] at hg; exact hg,
         fun h => by cases h⟩
      obtain ⟨rE1, hfE1, hspE1⟩ := hE1_m4
      refine hmk_common (-4) 1 2560000 (by decide) hAbh_nn_m4 ocBTree_m4 checkBTree_m4_ok btreeSplitsLePi_m4
        ocCapCerts_m4 checkCapCerts_m4_ok checkCapRowsMeta_parts.1 (Or.inl rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
        rE1 hfE1 hspE1 Cy (hCya.trans harc_eq.symm) hCyf (fun _ _ _ h1 h2 h3 => by
          have ha0 : absSet.card = 0 := by
            have hfc : (absSet.filter fun c => dec.capFaces c = 1) = absSet := Finset.filter_true_of_mem fun _ _ => hall1 _
            rw [hfc, hh2] at hEwB; have := pt.hxLen_eq; rw [hl4_pt] at this; simp at this; omega
          simp only [ha0, ↓reduceIte, hCyC, h1, h2, h3]; exact hM68.1)
    · by_cases hh3 : hAct = 3
      · have hew0 : (absSet.filter fun c => dec.capFaces c = 1).card = 0 := by
          rw [hh3] at hEwB; have := pt.hxLen_eq; rw [hl4_pt] at this; simp at this; omega
        have ha0 : absSet.card = 0 := by rwa [Finset.filter_true_of_mem (fun _ _ => hall1 _)] at hew0
        have hd_3 : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) ≤ (1318836 : ℝ) / ocK := by
          have hg := DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.chain_gap_le_ordinary D hU k0_arc (h := 3) (by decide)
          have h2n : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
          rw [h2n] at hg
          have ha (k : Fin D.B) : scaledFootprintHalfAngle D (D.boundary.owner k) ≤ (ocAlphaHiK : ℝ) / ocK :=
            (scaledFootprintHalfAngle_mem D hU k).2.trans (by rw [alphaMax_Q0_eq]; exact ncConsts_sound.2.2.2.2.2.2.2.2.1)
          have hdiv : (2 : ℝ) * (ncB2 : ℝ) / ocK + (ocAlphaHiK : ℝ) / ocK + (ocAlphaHiK : ℝ) / ocK = (1318836 : ℝ) / ocK := by
            norm_num [ncB2, ocAlphaHiK, ocK]
          have ha0' := ha k0_arc; have ha3 := ha (ownerStep D 3 k0_arc)
          have hg' : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0_arc)) =
              ∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val k0_arc) :=
            Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          linarith only [hg, hg', ha0', ha3, hdiv]
        rcases hk68' with h6 | h8
        · have hrC : ocCapCerts_m4.find? (fun r => r.1 == "c2_3") =
              some ("c2_3", 3, 3, 2, 879224, 1318836, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 9869455, 2202846) := by
            simp [ocCapCerts_m4]
          obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup checkCapCerts_m4_ok checkCapRowsMeta_parts.1 hrC
          obtain ⟨Cy, hCya, hCyf, hCyC⟩ := occap_of_star_sum D hU (by decide) hAbh_nn_m4 hrow hmeta k0_arc hAct
            (by rw [hh3]) hActB F_all (by rw [hF_card, hws4, hh3]; decide) hNoDeep ws (by rw [hws4]) hWh hWl hWa rfl
            (by have hA' := hArea; rw [hsum_ws3] at hA'; rw [← harc_eq]; exact hA') hd_lt hd_3
            ⟨fun _ => by
              have hg := hh3_b hh3 hl4_pt hew0
              have hb : ((2 * ncB2 : Int) : ℝ) = (879224 : ℝ) := by unfold ncB2 ocAlphaHiK; norm_num
              rw [hb] at hg; exact hg,
             fun h => by cases h⟩
          obtain ⟨rE1, hfE1, hspE1⟩ := hE1_m4
          refine hmk_common (-4) 1 2560000 (by decide) hAbh_nn_m4 ocBTree_m4 checkBTree_m4_ok btreeSplitsLePi_m4
            ocCapCerts_m4 checkCapCerts_m4_ok checkCapRowsMeta_parts.1 (Or.inl rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
            rE1 hfE1 hspE1 Cy (hCya.trans harc_eq.symm) hCyf (fun _ _ _ h1 h2 h3 => by
              simp only [ha0, ↓reduceIte, hCyC, h1, h2, h3]; exact hM68.2.2.1 h6)
        · have hrC : ocCapCerts_m1.find? (fun r => r.1 == "c2_3") =
              some ("c2_3", 3, 3, 2, 879224, 1318836, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 6208966, 2293335) := by
            simp [ocCapCerts_m1]
          obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup checkCapCerts_m1_ok checkCapRowsMeta_parts.2.1 hrC
          obtain ⟨Cy, hCya, hCyf, hCyC⟩ := occap_of_star_sum D hU (by decide) hAbh_nn_m1 hrow hmeta k0_arc hAct
            (by rw [hh3]) hActB F_all (by rw [hF_card, hws4, hh3]; decide) hNoDeep ws (by rw [hws4]) hWh hWl hWa rfl
            (by have hA' := hArea; rw [hsum_ws3] at hA'; rw [← harc_eq]; exact hA') hd_lt hd_3
            ⟨fun _ => by
              have hg := hh3_b hh3 hl4_pt hew0
              have hb : ((2 * ncB2 : Int) : ℝ) = (879224 : ℝ) := by unfold ncB2 ocAlphaHiK; norm_num
              rw [hb] at hg; exact hg,
             fun h => by cases h⟩
          obtain ⟨rE1, hfE1, hspE1⟩ := hE1_m1
          refine hmk_common (-1) 1 1370000 (by decide) hAbh_nn_m1 ocBTree_m1 checkBTree_m1_ok btreeSplitsLePi_m1
            ocCapCerts_m1 checkCapCerts_m1_ok checkCapRowsMeta_parts.2.1 (Or.inr rfl) (fun h => by cases h)
            rE1 hfE1 hspE1 Cy (hCya.trans harc_eq.symm) hCyf (fun _ _ _ h1 h2 h3 => by
              simp only [ha0, ↓reduceIte, hCyC, h1, h2, h3]; exact hM68.2.2.2 h8)
      · have h4 : 4 ≤ hAct := by omega
        obtain ⟨Cy, hCya, hCyf, hCyC⟩ := occap_of_star_sum D hU (by decide) hAbh_nn_m4
          rowC24D2M4_ok.1 rowC24D2M4_ok.2 k0_arc hAct h4 hActB F_all
          (by rw [hF_card, hws4]; simp [rowC24D2M4]) hNoDeep ws (by rw [hws4]; rfl) hWh hWl hWa rfl
          (by have hA' := hArea; rw [hsum_ws3] at hA'; rw [← harc_eq]; exact hA')
          hd_lt hd_d2
          ⟨fun _ => by
            have h0 := (scaledFootprintHalfAngle_mem D hU k0_arc).1
            have hh := (scaledFootprintHalfAngle_mem D hU (ownerStep D hAct k0_arc)).1
            change _ ≤ (ncD2HiK : ℝ) / ocK + _ + _
            linarith only [hd_d2, h0, hh],
           fun h => by cases h⟩
        obtain ⟨rE1, hfE1, hspE1⟩ := hE1_m4
        refine hmk_common (-4) 1 2560000 (by decide) hAbh_nn_m4 ocBTree_m4 checkBTree_m4_ok btreeSplitsLePi_m4
          ocCapCerts_m4 checkCapCerts_m4_ok checkCapRowsMeta_parts.1 (Or.inl rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
          rE1 hfE1 hspE1 Cy (hCya.trans harc_eq.symm) hCyf (fun c1m c1e1 e1c h1 h2 h3 => by
            have hbase := hM68.2.1
            have hcm_eq : c1m = 441302 := by rw [h1]; simp [capCostOf, ocCapCerts_m4]
            have hc1e_eq : c1e1 = 2104193 := by rw [h2]; simp [capCostOf, ocCapCerts_m4]
            have he1_eq : e1c = 1762896 := by rw [h3]; simp [capCostOf, ocCapCerts_m4]
            rw [hCyC, show rowC24D2M4.2.2.2.2.2.2.2.2.2.2.2.2.2 = 5286150 from rfl]
            dsimp only
            split_ifs
            · rw [← h1] at hbase
              have hle : ((10 - siteDegree D v₀ : Nat) : Int) * c1m ≤
                  min (e1c + ((10 - siteDegree D v₀ : Nat) : Int) * c1m)
                    (c1e1 + ((10 - siteDegree D v₀ - 1 : Nat) : Int) * c1m) := by
                rw [hcm_eq, hc1e_eq, he1_eq]
                rcases hk68' with h | h <;> (rw [h]; decide)
              linarith only [hbase, hle]
            · rw [h1]; exact hbase)

/-! ## Section 4: `d = 1` Excised-Cover K4 Closure (`a1D1SlotList`) -/

private theorem initSliceEnv_mTau_d1e {cache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.mTau = decide (sl.mTauMode > 0) := by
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
            split at hpr; · cases hpr
            · split at hpr; · cases hpr
              · cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => simp [hk] at hpr
                | some _ =>
                  cases hds : bun.donors[sl.pid]? with
                  | none => simp [hk, hds] at hpr
                  | some ds =>
                    cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                    | none => simp [hk, hds, hdm] at hpr
                    | some dm =>
                      simp only [hk, hds, hdm] at hpr
                      generalize hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards _ || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget _) = b1 at hpr
                      cases b1
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                        generalize hg2 : (pot.nPB != _ || pot.nQ != _ || pot.nT != _) = b2 at hpr
                        cases b2
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                          cases hpr; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx]
                        · simp only [↓reduceIte] at hpr; cases hpr
                      · simp only [↓reduceIte] at hpr; cases hpr
      · simp only [↓reduceIte] at hinit; cases hinit

private theorem decodeFdBundlePair_unpack_d1e {fd : Nat}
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
    rcases loc with ⟨pi', bi'⟩; rw [hL] at h; dsimp only at h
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

private theorem a1D1SlotList_extra_ok :
    a1D1SlotList.all (fun (fd, si, knd, B, K, d, e1, dMin) =>
      match decodeFdBundlePair fd with
      | none => false
      | some (_, _, _, _, bn, _) =>
        let sl := bn.slices.getD si default
        decide (si < bn.slices.size) && (bn.kind == knd) && (bn.nTarget == 30) &&
        (sl.B == B) && (sl.K == K) && (sl.d == d) && (sl.e1 == e1) &&
        (sl.e2 == 0) && (sl.a == 1) && (sl.maxC2 == 0) && (sl.sMin == 0) &&
        (sl.exactS == 0) && (sl.allowS1 == 1) && (sl.fLo == 0) && (sl.fHi == 0) &&
        (sl.useIc == 0) && (sl.gThrPrice == 0) && (sl.no00 == 0) && (sl.mTauMode == 0) &&
        (sl.ooCutSep == 0) && (sl.reg == 1) &&
        (sl.gMax == 4) && (sl.s1gMax == 4) && (sl.gLpMax == (if knd = 101 then 4 else 0)) &&
        (sl.degDMin == dMin) && decide (4 ≤ sl.degCap) && decide (0 < dMin) &&
        decide (if knd = 101 then sl.degDMax = dMin
                else sl.degDMax = (if fd = 196 ∨ fd = 199 then 8 else 9))) = true := by
  native_decide

private theorem canonStep_singlePocket_mem_d1e
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D) (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) (ha1 : cert.a = 1) :
    let CD := (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr
      D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val
    ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip _ _ _ _ _ _ _ => tip ∈ survivingSinglePocketSites D E
      | _ => True := by
  intro CD j
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
  let st := extractExcisedCoreStep D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
    hWF.leaf_per_site_le_one hNoP3 (fun i p hp => hWF.a_pos_no_double_leaf (by omega) i p hp) P CR
  change match DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step with
    | .singlePocket tip _ _ _ _ _ _ _ => tip ∈ survivingSinglePocketSites D E
    | _ => True
  by_cases hBnd : CR.outerCoreApex j ∈ BoundarySites D
  · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO D hT hConn E
        hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P CR j hBnd).step := by
      simp [st, extractExcisedCoreStep, hBnd]
    rw [hst]; trivial
  · by_cases hSingle : CR.outerCoreApex j ∈ survivingSinglePocketSites D E
    · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket D hT hConn E
          hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one P CR j hSingle).step := by
        simp [st, extractExcisedCoreStep, hBnd, hSingle]
      rw [hst]; dsimp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket, DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonStepOf]; exact hSingle
    · have hNotS1 : (st j).step.isSinglePocket = false := Bool.eq_false_iff.mpr fun h => hSingle ((st j).isSingle_iff.mp h)
      cases hst : (st j).step with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hNotS1; cases hNotS1
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- Closes ANY `d = 1` slot in `a1D1SlotList` on an `EmbeddedLeafInDoublePocketCase D` cover
(reusing `FlowDuality.OneCapEdgeBounds.a1_canon_fan_g3_bounds`, `a1_d1_pruneD1_tauAll`, and `FlowDuality.WitnessConstruction`). -/
private theorem d1_embLeaf_slot_closed
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB1718 : D.B = 17 ∨ D.B = 18) (hd1 : deepCount D = 1) (he20 : quadCapCount D = 0)
    (hEmb : DiskCovering.N30.Lower.Residual.Frontend.Dispatch.EmbeddedLeafInDoublePocketCase D)
    {x y : Fin D.m} (hx : x ∈ attachedLeafSites D) (hyP : y ∈ pureShellSites D) (hxy : VoronoiAdjacent D.center x y)
    (E : K4ExcisedComplex D (attachedLeafActiveB0 D x))
    (hPure : survivingPureShell D E = excisedPureShell D x)
    (hDp : survivingDoublePocketCount D E = 0)
    {fd si knd Bsl Ksl esl dMin : Nat}
    (hMemSlot : (fd, si, knd, Bsl, Ksl, 1, esl, dMin) ∈ a1D1SlotList)
    (hBsl : if knd = 103 then Bsl + 1 = D.B else Bsl = D.B)
    (hKsl : Ksl + 1 = shellCount D)
    (hEsl : if knd = 103 then esl ≤ singleEarCount D ∧ singleEarCount D ≤ esl + 1 else singleEarCount D = esl)
    (he1_le : if D.B = 17 then singleEarCount D ≤ 2 else singleEarCount D = 0)
    (hDegKind : ∀ z ∈ attachedLeafSites D,
      (knd = 101 → fanDegree D z = 2) ∧
      (knd = 103 → fanDegree D z ≠ 2 ∧
        (fanDegree D z = 3 → singleEarCount D = esl) ∧
        (fanDegree D z = 1 → singleEarCount D = esl + 1)))
    (hDegD1 : ∀ v ∈ DeepSites D,
      dMin ≤ siteDegree D v ∧
      (knd = 101 → siteDegree D v = dMin) ∧
      (knd = 103 → siteDegree D v ≤ (if fd = 196 ∨ fd = 199 then 8 else 9))) :
    False := by
  have hEx := List.all_eq_true.mp a1D1SlotList_extra_ok _ hMemSlot
  dsimp only at hEx
  cases hDec : decodeFdBundlePair fd with
  | none => rw [hDec] at hEx; cases hEx
  | some v =>
    rcases v with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    rw [hDec] at hEx
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hEx
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hKnd⟩, hNt⟩, hB_eq⟩, hK_eq⟩, hd_eq⟩, he1_eq⟩, he2_eq⟩, ha_eq⟩,
      hmc2_eq⟩, hsMin_eq⟩, hexactS_eq⟩, hallowS1_eq⟩, hfLo_eq⟩, hfHi_eq⟩, huseIc_eq⟩, hgThr_eq⟩,
      hno00_eq⟩, hmTau_eq⟩, hooSep_eq⟩, hreg_eq⟩, hgMax_eq⟩, hs1gMax_eq⟩, hgLpMax_eq⟩,
      hdegMin_eq⟩, hcap4⟩, hdMinPos⟩, hmaxOk⟩ := hEx
    obtain ⟨hbi, hpi, _, hdB, hdP, hB, hP⟩ := decodeFdBundlePair_unpack_d1e hDec
    have hShOk := k4ShardOnlineOk_of_parity hParity pi
    obtain ⟨_, cache, hcache, hBunOk⟩ :=
      checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) hShOk
    have hGuard := checkK4BundlePayloadAllGuards_of_shard
      (by unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4ShardPayloadsAllGuards
          simp only [Bool.and_eq_true]
          exact ⟨⟨actualK4AllShardGuards.witnessGuards pi, actualK4AllShardGuards.fanSpanGuard pi⟩,
            actualK4AllShardGuards.no00Guard pi⟩) hbi
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4BundlePayloadAllGuards at hGuard
    simp only [Bool.and_eq_true] at hGuard
    obtain ⟨_, hCm4, hNd⟩ := checkRawSliceWitnessGuards_of_bundlePayload hGuard.1.1 hdB hB hsi
    have hok := hBunOk bi hbi hpi
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundlePayload at hok
    rw [hdB, hdP] at hok; dsimp only at hok; rw [hB, hP] at hok; dsimp only at hok
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hSlOk := (allIdx_iff _ _).mp hok.2 si hsi
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool at hSlOk
    cases hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none with
    | none => rw [hinit] at hSlOk; cases hSlOk
    | some env =>
      rw [hinit] at hSlOk
      have hwfAll := initSliceEnv_wf hcache hinit
      have ⟨hwf, hKndN, _, _, hpEq, _, hBEqEnv, hKEqEnv, hdEq, he1Eq, haEq, he2Eq, hfLoEq, hfHiEq,
        hsMinEq, hExactSEq, hAllowS1Eq, hMaxC2Eq, hGThrEq, hNtEq⟩ := hwfAll
      obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ := checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
      let cert := materializeK4SliceCert env pi1 entries
      have hOnline := checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
      have hG := checkK4Slice_full_guards hchk
      have hk13 : knd = 101 ∨ knd = 103 := by
        have hp := (a1FullProfile_common_pub ha_eq (a1FullProfile_of_loc hbi hdB hB hsi)).2.1
        rwa [hKnd] at hp
      have ha1C : cert.a = 1 := haEq.trans ha_eq
      have hd1C : cert.d = 1 := hdEq.trans hd_eq
      have he2C0 : cert.e2 = 0 := he2Eq.trans he2_eq
      have hMaxC2 : cert.maxC2 = false := by change env.c.maxC2 = false; rw [hMaxC2Eq, hmc2_eq]; rfl
      have hExactS : cert.exactS = false := by change env.c.exactS = false; rw [hExactSEq, hexactS_eq]; rfl
      have hAllowS1 : env.c.allowS1 = true := by rw [hAllowS1Eq, hallowS1_eq]; rfl
      have hNo00F : cert.no00 = false := by change env.c.no00 = false; rw [initSliceEnv_no00_eq hinit, hno00_eq]; rfl
      have hOOSep0 : env.p.ooCutSep = 0 := by rw [hpEq]; exact hooSep_eq
      have hMTauF : cert.mTau = false := by change env.c.mTau = false; rw [initSliceEnv_mTau_d1e hinit, hmTau_eq]; decide
      have hRegNe0 : env.p.reg ≠ 0 := by rw [hpEq]; change (bun.slices.getD si default).reg ≠ 0; omega
      have hGThr0 : env.c.gThr = 0 := by rw [hGThrEq, hgThr_eq]
      have hUseIcF : cert.useIntCore = false := by
        change env.c.useIc = false
        have hh := hwf.hdr_ok
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hh
        exact Bool.eq_false_iff.mpr fun h => by
          have hd' : env.c.d = 1 := hd1C
          simp [hd', h] at hh
      have hB_D : D.B = cert.B + (if cert.kind = .v4fCm4 then 1 else 0) := by
        rcases hk13 with rfl | rfl
        · have hK : cert.kind = .v4f := by
            have h := hwf.kind_eq; rw [hKndN, hKnd] at h; change env.knd = .v4f
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          simp only [show ¬(101 = 103) by decide, ↓reduceIte] at hBsl
          rw [hK]; simp only [show ¬(DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind.v4f = .v4fCm4) by decide, ↓reduceIte, add_zero]
          change D.B = env.c.B; rw [hBEqEnv, hB_eq, hBsl]
        · have hK : cert.kind = .v4fCm4 := by
            have h := hwf.kind_eq; rw [hKndN, hKnd] at h; change env.knd = .v4fCm4
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          simp only [↓reduceIte] at hBsl
          rw [hK]; simp only [↓reduceIte]; change D.B = env.c.B + 1; rw [hBEqEnv, hB_eq, hBsl]
      have hBFull_eq : D.B = cert.BFull := by
        by_cases hcm : cert.kind = .v4fCm4
        · have hbf := (hG.kind_leafCut hcm).2.2.2.2.1; simp only [hcm, ↓reduceIte] at hB_D; exact hB_D.trans hbf
        · have hkv : cert.kind = .v4f := by
            rcases hk13 with rfl | rfl
            · have h := hwf.kind_eq; rw [hKndN, hKnd] at h; change env.knd = .v4f
              simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
            · exfalso; apply hcm; have h := hwf.kind_eq; rw [hKndN, hKnd] at h
              change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
          have hbf := (hG.kind_standard hkv).2; simp only [hcm, ↓reduceIte, add_zero] at hB_D; exact hB_D.trans hbf
      let hMatch : MatchesK4Family D cert := {
        m_eq := hm30.trans (by change 30 = env.c.nTarget; rw [hNtEq, hNt])
        BFull_eq := hBFull_eq
        B_eq := by
          by_cases hcm : cert.kind = .v4fCm4
          · simp only [hcm, ↓reduceIte] at hB_D ⊢; omega
          · simp only [hcm, ↓reduceIte, add_zero] at hB_D ⊢; exact hB_D.symm
        d_eq := hd1.trans hd1C.symm
        e1_eq := by
          by_cases hcm : cert.kind = .v4fCm4
          · have hk103 : knd = 103 := by
              rcases hk13 with rfl | rfl
              · exfalso; have h := hwf.kind_eq; rw [hKndN, hKnd] at h; change env.knd = .v4fCm4 at hcm
                simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; rw [← h] at hcm; cases hcm
              · rfl
            simp only [hcm, ↓reduceIte]
            have hE' : esl ≤ singleEarCount D ∧ singleEarCount D ≤ esl + 1 := by simpa [hk103] using hEsl
            have he1C : cert.e1 = esl := he1Eq.trans he1_eq
            rw [he1C]
            rcases (show singleEarCount D = esl ∨ singleEarCount D = esl + 1 by omega) with h | h
            · exact Or.inl h
            · exact Or.inr h
          · have hk101 : knd = 101 := by
              rcases hk13 with rfl | rfl; rfl
              exfalso; apply hcm; have h := hwf.kind_eq; rw [hKndN, hKnd] at h
              change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
            simp only [hcm, ↓reduceIte]
            have hE' : singleEarCount D = esl := by simpa [hk101] using hEsl
            exact hE'.trans (he1Eq.trans he1_eq).symm
        e2_eq := he20.trans he2C0.symm
        a_eq := hEmb.2.2.1.trans ha1C.symm
        K_eq := hKsl.symm.trans (by
          rw [show cert.K = env.c.K from rfl, show cert.a = env.c.a from rfl, hKEqEnv, haEq, hK_eq, ha_eq])
        f_ge := by
          have : env.c.fLo = 0 := hfLoEq.trans hfLo_eq
          change env.c.fLo ≤ _; rw [this]; exact Nat.zero_le _
        f_le := by
          have : env.c.fHi = 0 := hfHiEq.trans hfHi_eq
          change (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ env.c.fHi; rw [this]
          rw [DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry.dddFaces_empty_of_deepCount_le_two D (by omega)]; simp
        c2_zero := fun _ ha0 => by omega
        c2_le_one := fun hmc => by rw [hMaxC2] at hmc; cases hmc
      }
      have lk : K4LeafKindMatchesCert D cert :=
        k4LeafKindMatchesCert_of_a1_classify D hT hMatch ha1C fun z hz => by
          rcases hk13 with rfl | rfl
          · have hNE : cert.kind ≠ .v4fCm4 := by
              have h := hwf.kind_eq; rw [hKndN, hKnd] at h; change env.knd ≠ .v4fCm4
              simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; rw [← h]; decide
            exact ⟨fun _ => (hDegKind z hz).1 rfl, fun h => absurd h hNE⟩
          · have hEQ : cert.kind = .v4fCm4 := by
              have h := hwf.kind_eq; rw [hKndN, hKnd] at h; change env.knd = .v4fCm4
              simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm
            exact ⟨fun h => absurd hEQ h, fun _ => by
              have h := (hDegKind z hz).2 rfl
              have he1C : cert.e1 = esl := he1Eq.trans he1_eq
              rwa [he1C]⟩
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
      have hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      obtain ⟨x1, _, hx1Eq, _, _, _, _, _, _, _⟩ := hEmb.2.2.2.2
      have hxEq1 : x = x1 := Finset.mem_singleton.mp (hx1Eq ▸ hx)
      have hEcPure : survivingPureShell D ec.E = excisedPureShell D x := by
        ext w; simp only [survivingPureShell, K4ExcisedComplex.survivingShell, excisedPureShell,
          Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, ec.leafEq, hx1Eq, hxEq1]
        exact ⟨fun ⟨hp, _, hne⟩ => ⟨hp, hne⟩, fun ⟨hp, hne⟩ => ⟨hp, (Finset.mem_filter.mp hp).1, hne⟩⟩
      have hEcDp0 : survivingDoublePocketCount D ec.E = 0 := by
        have hEq : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges D ec.E =
            DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges D E := by
          ext ed; simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges, Finset.mem_filter, hEcPure, hPure]
        unfold survivingDoublePocketCount; rw [hEq]; exact hDp
      have hStab : K4LeafExcisionStable D cert ec.E := {
        no_double := fun _ _ p _ hpMem => by
          have hemp : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingDoublePocketEdges D ec.E = ∅ := Finset.card_eq_zero.mp hEcDp0
          unfold survivingDoublePocketSites at hpMem; rw [hemp] at hpMem; simp at hpMem
        gThr_surv := fun _ hge2 => by exfalso; change 2 ≤ env.c.gThr at hge2; omega
      }
      have hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT) hStab).2
      have hNoP3 := noP3_a1_of_m30 D hT hm30 ec.E
      have hNo00 := no00_a1_of_false D hNo00F
      have hConn := deepGraphConnected_of_m30 D hT hm30
      have hGThrFn : 0 < cert.gThrPrice →
          (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
          (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
            (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s) :=
        fun h => by exfalso; change 0 < env.c.gThr at h; omega
      let CDsub := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
        hGThrFn hConn hCoreE hWF hNoP3 hNo00
      have hFaceLens := CDsub.property.1
      have hNoLeafInNonLp := CDsub.property.2.2.1
      have hSigInv := CDsub.property.2.2.2
      obtain ⟨hGeom, hSigLp⟩ := canonicalizeCorridorDecomp_sameCert_geomDataA1_gThr D hT hchk hMatch ec.E
        hGThrFn hConn hCoreE hWF hNoP3 hNo00 hm30 ha1C hEcDp0
      have hSubCounts := canonicalizeCorridorDecomp_sameCert_counts_gThr D hT hchk hMatch ec.E
        hGThrFn hConn hCoreE hWF hNoP3 hNo00
      have hSngPos : 1 ≤ survivingSinglePocketCount D ec.E := by
        change 1 ≤ (survivingSinglePocketSites D ec.E).card
        have hyIn : y ∈ survivingSinglePocketSites D ec.E := by
          obtain ⟨x1, y1, hx1Eq', hed1Eq', _, hIsoX1, hIsoY1, _, _⟩ := hEmb.2.2.2.2
          have hxEq1' : x = x1 := Finset.mem_singleton.mp (hx1Eq' ▸ hx)
          have hyEq1 : y = y1 := by
            have hyI : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
            have hm : y ∈ neighbors D.center x1 ∩ D.interiorSites :=
              Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hxEq1' ▸ hxy), hyI⟩
            rwa [hIsoX1, Finset.mem_singleton] at hm
          refine Finset.mem_filter.mpr ⟨by rw [hEcPure]; exact Finset.mem_sdiff.mpr ⟨hyP, by simp [hxy.1.symm]⟩, ?_⟩
          intro w hw hadj
          rw [hEcPure] at hw; obtain ⟨hwP, hwNe⟩ := Finset.mem_sdiff.mp hw
          have hmem : w ∈ neighbors D.center y1 ∩ pureShellSites D :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hyEq1 ▸ hadj), hwP⟩
          rw [hIsoY1, Finset.mem_singleton] at hmem
          exact hwNe (by simp [hmem, ← hxEq1'])
        exact Finset.card_pos.mpr ⟨y, hyIn⟩
      have hGuardsAt : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedPocketGuards D ec.E cert := {
        sMin_le := by change env.c.sMin ≤ _; rw [hsMinEq, hsMin_eq]; exact Nat.zero_le _
        exactS_eq := fun h => by rw [hExactS] at h; cases h
        allowS1_false := fun h => by change env.c.allowS1 = false at h; rw [hAllowS1] at h; cases h
        c2_zero := fun _ => hEcDp0
        c2_le_one := fun h => by rw [hMaxC2] at h; cases h
        gThr_witness := hGThrFn
        c2_price_guard := fun h _ => by rw [hMaxC2] at h; cases h
      }
      have hGuardsCast := hGuardsAt.castCounts hSubCounts.1 hSubCounts.2
      have hC2Zero : CDsub.val.c2Count = 0 := hGuardsCast.c2_zero hMaxC2
      have hB0Ge13 : 13 ≤ cert.B0 := by
        unfold DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0
        change 13 ≤ env.c.B - env.c.a - env.c.e1 - 2 * env.c.e2
        rw [hBEqEnv, haEq, he1Eq, he2Eq, hB_eq, ha_eq, he1_eq, he2_eq]
        rcases hB1718 with h17 | h18 <;> rcases hk13 with rfl | rfl <;>
          simp only [show ¬(101 = 103) by decide, ↓reduceIte] at hBsl hEsl he1_le ⊢ <;>
          try simp only [h17, ↓reduceIte] at he1_le
        all_goals try simp only [h18, show ¬(18 = 17) by decide, ↓reduceIte] at he1_le
        all_goals omega
      have hGMaxEq : env.p.gMax = 4 := by rw [hpEq]; exact hgMax_eq
      have hS1gEq : env.p.s1gMax = 4 := by rw [hpEq]; exact hs1gMax_eq
      have hGLpEq : env.p.gLpMax = (if knd = 101 then 4 else 0) := by rw [hpEq]; exact hgLpMax_eq
      have hGLpSpan : env.p.gLpMax + 2 ≤ cert.B0 := by rw [hGLpEq]; split_ifs <;> omega
      have hg4 := unconditional_maxFanDegree_le_gReqByB D hT hm30
      have hgReq4 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.gReqByB D.B ≤ 4 := by rcases hB1718 with h | h <;> simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.gReqByB, h]
      have hG3_0 := a1_canon_fan_g3_bounds D hT hm30 hB1718 ec lk hchk hMatch hGThrFn hConn hCoreE hWF
        hNoP3 hNo00 ha1C he2C0 (gMax := env.p.gMax) (s1gMax := env.p.s1gMax) (gLpMax := env.p.gLpMax)
        (by omega) (by omega)
        (fun hne => by
          rcases hk13 with rfl | rfl
          · rw [hGLpEq]; decide
          · exfalso; apply hne; have h := hwf.kind_eq; rw [hKndN, hKnd] at h
            change env.knd = .v4fCm4; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at h; exact h.symm)
        (fun s hs => by
          rw [hS1gEq]
          exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hs).1).1).1).trans
            (hg4.1.trans hgReq4))
        hSigLp
      have hTipMemS1 := canonStep_singlePocket_mem_d1e D hT hchk hMatch ec.E hGThrFn hConn hCoreE hWF hNoP3 hNo00 ha1C
      have hG3_s1 : ∀ j : Fin CDsub.val.R, match CDsub.val.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ =>
              (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
              (tipSig.isLp = true → tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
                (cert.e1 = 0 → cert.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
          | _ => True := fun j => by
        have hj := hG3_0.2.2 j; have hM := hTipMemS1 j
        cases hst : CDsub.val.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
          rw [hst] at hj hM
          refine ⟨hj.1, fun hLp => ⟨hj.2 hLp, fun he1z he2z => ?_⟩⟩
          have hSigLe := a1_e0_sig_le_fanDegree_auto CDsub.val (hWF.leaf_count.trans ha1C)
            hGeom hFaceLens
            ⟨hNoLeafInNonLp.1, fun k => by have h := hNoLeafInNonLp.2 k; cases hst' : CDsub.val.step k <;> rw [hst'] at h <;> exact h⟩
            hSigLp he1z he2z
          have hS := hSigLe.2 j; rw [hst] at hS
          have htipLe : fanDegree D tip ≤ 4 :=
            (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D
              (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hM).1).1).1).trans
              (hg4.1.trans hgReq4)
          have := (hS.2 hLp).trans htipLe; omega
      have hPB : K4SliceParamBoundsA1 D cert ec.E env entries CDsub.val := {
        gLp_span := hGLpSpan
        core_g_le := hG3_0.1
        core_gLp_le := hG3_0.2.1
        reg_ok := fun hr => (hRegNe0 hr).elim
        singlePocket_bounds := fun j => by have hj := hG3_s1 j; revert hj; cases CDsub.val.step j <;> exact id
        deep_deg_bounds := fun v hv => by
          have hdV := hDegD1 v hv
          have hMinEq : env.p.degDMin = dMin := by rw [hpEq]; exact hdegMin_eq
          have hMaxEq : env.p.degDMax = (bun.slices.getD si default).degDMax := congrArg (·.degDMax) hpEq
          have hCapEq : env.p.degCap = (bun.slices.getD si default).degCap := congrArg (·.degCap) hpEq
          have hMinOk : env.p.degDMin ≤ siteDegree D v := by rw [hMinEq]; exact hdV.1
          have hMaxOk : siteDegree D v ≤ (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap) := by
            rcases hk13 with rfl | rfl
            · simp only [↓reduceIte] at hmaxOk
              have heqD := hdV.2.1 rfl
              rw [hMaxEq, hmaxOk, heqD]
              have hpos : 0 < dMin := hdMinPos
              rw [ite_eq_left hpos]
            · simp only [show ¬(103 = 101) by decide, ↓reduceIte] at hmaxOk
              rw [hMaxEq, hmaxOk]
              have hpos : 0 < (if fd = 196 ∨ fd = 199 then 8 else 9) := by split_ifs <;> decide
              rw [ite_eq_left hpos]; exact hdV.2.2 rfl
          refine ⟨hMinOk, by rw [hCapEq]; exact hcap4, fun h2 => by omega, ?_, fun _ => hMaxOk,
            fun h1 _ => DiskCovering.N30.Lower.Residual.FlowDuality.OneCapExcision.a1_d1_pruneD1_tauAll hcache hinit hSlOk D hv h1 hMinOk hMaxOk,
            fun h2 => by omega⟩
          intro hpos; exact (Nat.min_le_left _ _).trans (by simpa [hpos] using hMaxOk)
        intCore_domain := fun hIc => by rw [hUseIcF] at hIc; cases hIc
      }
      have hLeafCard : ec.E.excisedLeafSites.card = cert.a := by rw [ec.leafEq]; exact hMatch.a_eq
      have hAutoDom := k4AutoParamsDomain_a1 hcache hinit D ec.E CDsub.val hMatch ha1C hC2Zero hGeom.hR4
        hGeom.ddsVerts_nodup (leaf4Cm4WellFormed_of_excisedClosureData ec) hLeafCard
        ⟨fun j => ⟨fun h => hSigInv.1 j h, fun hLp =>
           let h := hSigLp.1 j hLp; ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩⟩,
         fun j => by
           have h1 := hSigInv.2 j; have h2 := hSigLp.2 j
           cases hst : CDsub.val.step j with
           | directSSO _ => trivial
           | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
           | singlePocket _ _ _ _ _ _ _ _ =>
             rw [hst] at h1 h2
             exact ⟨h1.1, h1.2, fun hLp =>
               let hh := h2 hLp; ⟨hh.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩⟩⟩⟩ hPB
      have hFanLt : ∀ j : Fin CDsub.val.R,
          (CDsub.val.core_sig j).fanBlocks < cert.B0 ∧ (CDsub.val.step j).fanBnds.length < cert.B0 := fun j => by
        refine ⟨?_, ?_⟩
        · unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
          cases hLp : (CDsub.val.core_sig j).isLp
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.lt_of_le_of_lt (hG3_0.1 j hLp) (by rw [hGMaxEq]; omega)
          · simp only [↓reduceIte]
            have h1 : (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ env.p.gLpMax := hG3_0.2.1 j hLp
            rw [hGLpEq] at h1
            have hle4 : (CDsub.val.core_sig j).gL + (CDsub.val.core_sig j).gR ≤ 4 := by
              split_ifs at h1 <;> omega
            omega
        · have hSL := CDsub.val.step_len_ok j; have hS1 := hG3_s1 j
          cases hst : CDsub.val.step j with
          | directSSO _ => dsimp only [K4CorridorStep.fanBnds, List.length_nil]; omega
          | singlePocket _ tipSig _ _ _ _ fanB _ =>
            rw [hst] at hSL hS1; dsimp only [K4CorridorStep.fanBnds]; rw [hSL.1]
            unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks
            cases hLp : tipSig.isLp
            · simp only [Bool.false_eq_true, ↓reduceIte]; have := hS1.1 hLp; omega
            · simp only [↓reduceIte]; have := (hS1.2 hLp).1; omega
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            exfalso
            have hc0 : ((List.finRange CDsub.val.R).filter fun k => (CDsub.val.step k).isDoublePocket).length = 0 :=
              CDsub.val.doublePocket_count_eq.trans hC2Zero
            have hmem : j ∈ (List.finRange CDsub.val.R).filter fun k => (CDsub.val.step k).isDoublePocket :=
              List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩
            have := List.length_pos_of_mem hmem; omega
      let L := k4OnlineKeyLabeling_a1 hcache hinit hSlOk hNd hpi1 D ec.E CDsub.val hMatch
        hGuardsCast hFaceLens
        ⟨hNoLeafInNonLp.1, fun j => by have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
        hAutoDom hGeom ha1C hAllowS1 hMaxC2 hOOSep0 hFanLt
        (fun hIc => by rw [hUseIcF] at hIc; cases hIc)
        (a1_ddZero_of_fHi_pos hcache hbi hdB hB hsi hinit ha1C)
      obtain ⟨hBal, hPShell, ⟨hCompat⟩, hDom⟩ :=
        k4Witness_balance_and_compat_of_keyLabelingDM hcache hinit hSlOk hCm4 hpi1 hentSpec
          D ec.E CDsub.val hMatch ec.cm4Kind
          ⟨hNoLeafInNonLp.1, fun j => by have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
          hAutoDom hNd hGuardsCast hFaceLens L
          (fun pp P hPad => excisedComplexWithPad_zeroFootprintBalance_of_cm4 ec pp P hPad)
      exact k4Online_slice_excluded_of_excised D hT hchk hMatch
        (excisedComplexWithPad ec.E (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
        (onlineWitnessDualPriceData D hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm)
        hBal (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceCertifiedK2Oracle hwf) (onlineAutomatonSchema env entries) env entries
        hOnline (corridorDecompWithPad CDsub.val (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
        hGuardsCast hPShell hCompat hDom

/-! ## Section 5: Deliverable 2 — `d1Nonclean_embeddedLeaf_excluded` -/

/-- Closes the sole remaining `EmbeddedLeafInDoublePocketCase D` corner of
`OneDeep.NoncleanExclusion.d1NoncleanInAll54_excised_closed`. -/
theorem d1Nonclean_embeddedLeaf_excluded
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true)
    (hParityB16Cm4 :
      FlowShardVerified B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        B16Cm4.bundlePayloads B16Cm4.potPayloads B16Cm4.k2_hints_b16cm4 = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hCell : CellApplies D (.summary .d1NoncleanB1719All54))
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 1)
    (hEmb : DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion.EmbeddedLeafInDoublePocketCase D) :
    False := by
  let _ := hParityB16Cm4
  have hm30 : D.m = 30 := hCell.1.1
  have hd1 : deepCount D = 1 := hCell.1.2.1
  have hB1719 := hCell.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hB1719
  have hB1718 : D.B = 17 ∨ D.B = 18 := by
    rcases hB1719 with h17 | h18 | h19
    · exact Or.inl h17
    · exact Or.inr h18
    · have := b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19; omega
  have he20 : quadCapCount D = 0 := by
    rcases hB1718 with h17 | h18
    · rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, _⟩ | ⟨h18', _⟩
      · exact hq
      · omega
    · by_contra hne
      obtain ⟨_, _, _, _, _, _, _, _, _, hdich⟩ := canonical_ooo_classified D hT hm30 (by omega)
      have hq1 : quadCapCount D = 1 := by rcases hdich with ⟨_, _, hq, _, _⟩ | ⟨_, _, _, _, hq⟩ <;> omega
      exact hCell.2.2 ⟨h18, hq1, ha1⟩
  have hE1_bounds : (D.B = 17 → singleEarCount D ≤ 2) ∧ (D.B = 18 → singleEarCount D = 0) :=
    ⟨fun h17 => by
      rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, _, hBs⟩ | ⟨h18', _⟩
      · rcases hBs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · omega,
     fun h18 => by
      by_contra hne
      have := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 (by omega); omega⟩
  obtain ⟨xE, hxE, eE, heE, hxInE⟩ := hEmb
  have hEmbAll : ∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e := by
    intro x' hx' e' he'
    have hxEq : x' = xE := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (attachedLeafSites D).card = 1 from ha1)
      have h1 := Finset.mem_singleton.mp (hw ▸ hx'); have h2 := Finset.mem_singleton.mp (hw ▸ hxE); exact h1.trans h2.symm
    have heEq : e' = eE := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (doublePocketEdges D).card = 1 from hc2)
      have h1 := Finset.mem_singleton.mp (hw ▸ he'); have h2 := Finset.mem_singleton.mp (hw ▸ heE); exact h1.trans h2.symm
    rw [hxEq, heEq]; exact hxInE
  have hEmbF : DiskCovering.N30.Lower.Residual.Frontend.Dispatch.EmbeddedLeafInDoublePocketCase D :=
    DiskCovering.N30.Lower.Residual.Frontend.Dispatch.attachedLeaf_in_doublePocket_characterization D hT hm30
      (by omega) (by omega) hEmbAll
  obtain ⟨x, y, hxEq, hedEq, hxy_ne, hIsoX, hIsoY, _, _, _⟩ := hEmbF.2.2.2.2
  have hx : x ∈ attachedLeafSites D := by rw [hxEq]; simp
  have hxP : x ∈ pureShellSites D := by
    have hedM : ({x, y} : Finset _) ∈ doublePocketEdges D := by rw [hedEq]; simp
    obtain ⟨_, u, v, huP, hvP, _, hpeq, _, _⟩ := Finset.mem_filter.mp hedM
    have hm : x ∈ ({u, v} : Finset _) := by rw [← hpeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
  have hyP : y ∈ pureShellSites D := by
    have hedM : ({x, y} : Finset _) ∈ doublePocketEdges D := by rw [hedEq]; simp
    obtain ⟨_, u, v, huP, hvP, _, hpeq, _, _⟩ := Finset.mem_filter.mp hedM
    have hm : y ∈ ({u, v} : Finset _) := by rw [← hpeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
  have hxy : VoronoiAdjacent D.center x y :=
    (mem_neighbors.mp (Finset.mem_inter.mp (by rw [hIsoY]; simp : x ∈ neighbors D.center y ∩ pureShellSites D)).1).symm
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  have hvUniq : ∀ v ∈ DeepSites D, v = v₀ := fun v hv => by
    rw [d1_unique_deep D hd1 hv₀, Finset.mem_singleton] at hv; exact hv
  have hk5 : 5 ≤ siteDegree D v₀ := one_deep_site_degree_ge_five D hT hd1 hv₀
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hCRR : CR.R = siteDegree D v₀ := deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  obtain ⟨nCut, kSum, dec, hAllOOO, hExcArc, hExcB, hBackCard, hBackSOO, hcf_le2, hdich⟩ :=
    canonical_ooo_classified D hT hm30 (by omega)
  have hall1_nCut : (∀ c : Fin nCut, dec.capFaces c = 1) ∧ nCut = singleEarCount D := by
    rcases hdich with ⟨h1, h2, _, _, _⟩ | ⟨_, _, _, _, hq1⟩
    · exact ⟨h1, h2⟩
    · omega
  obtain ⟨hall1, hnCut⟩ := hall1_nCut
  -- Split on `N_y:= neighbors D.center y ∩ deepShellSites D`.
  let N_y := neighbors D.center y ∩ deepShellSites D
  have hNy_pos : 1 ≤ N_y.card := by
    by_contra h0; push Not at h0
    have hNy_emp : N_y = ∅ := Finset.card_eq_zero.mp (by omega)
    have hxy_no_d : ∀ z : Fin D.m, VoronoiAdjacent D.center x z → z ∈ D.interiorSites → z = y := fun z hadj hzI => by
      have hm : z ∈ neighbors D.center x ∩ D.interiorSites := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzI⟩
      rwa [hIsoX, Finset.mem_singleton] at hm
    have hy_only_x : ∀ z : Fin D.m, VoronoiAdjacent D.center y z → z ∈ D.interiorSites → z = x := fun z hadj hzI => by
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D z with hB | hS | hD
      · exact ((mem_interiorSites_iff D z).mp hzI hB).elim
      · by_cases hDS : ∃ w ∈ DeepSites D, VoronoiAdjacent D.center z w
        · exfalso; have hm : z ∈ N_y := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
          rw [hNy_emp] at hm; exact Finset.notMem_empty _ hm
        · push Not at hDS
          have hm : z ∈ neighbors D.center y ∩ pureShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
          rwa [hIsoY, Finset.mem_singleton] at hm
      · exact ((Finset.mem_filter.mp hyP).2 z hD hadj).elim
    have hyI : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hyP).1
    have hvI : v₀ ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀
    have hrt := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.interior_graph_connected D hT
      ⟨y, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D) ▸ hyI⟩ ⟨v₀, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D) ▸ hvI⟩
    have hlast_in : v₀ = x ∨ v₀ = y := by
      have haux : ∀ w, Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj D.center)
          ⟨y, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D) ▸ hyI⟩ w → w.val = x ∨ w.val = y := by
        intro w hw; induction hw with
        | refl => exact Or.inr rfl
        | @tail b c _ hstep ih =>
          have hcI : c.val ∈ D.interiorSites := (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ c.property
          have hadj : VoronoiAdjacent D.center b.val c.val := hstep
          rcases ih with hb | hb
          · exact Or.inr (hxy_no_d c.val (hb ▸ hadj) hcI)
          · exact Or.inl (hy_only_x c.val (hb ▸ hadj) hcI)
      exact haux ⟨v₀, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D) ▸ hvI⟩ hrt
    rcases hlast_in with h | h
    · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hxP).1 (h ▸ hv₀)
    · exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hyP).1 (h ▸ hv₀)
  by_cases hNy1 : N_y.card = 1
  · obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hNy1
    have huDS : u ∈ deepShellSites D := (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).2
    obtain ⟨pt⟩ := embLeaf_patch_of_classify D hT hx hxy hyP
    exact embLeaf_cut1_closed_m1 D hT hm30 hB1718 CR hv₀ hk5 hx hyP hxy hIsoY pt dec
      hAllOOO hExcArc hExcB hBackCard hBackSOO hcf_le2 hall1 ⟨u, huDS, huEq⟩
  · have hNy2 : 2 ≤ N_y.card := by omega
    have hpair_of_pure (w : Fin D.m) (hwP : w ∈ pureShellSites D)
        (hge : 2 ≤ (neighbors D.center w ∩ deepShellSites D).card) :
        ∃ j : Fin CR.R, neighbors D.center w ∩ deepShellSites D = {CR.core j, CR.core (finRotate CR.R j)} ∧
          CR.outerCoreApex j = w := by
      let T := neighbors D.center w ∩ deepShellSites D
      have hCl : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.CoreConsecutive CR a b := fun a ha b hb hab =>
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [a, w, b] (by simp)
          (by simp [hab, (mem_neighbors.mp (Finset.mem_inter.mp ha).1).1.symm, (mem_neighbors.mp (Finset.mem_inter.mp hb).1).1])
          (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2
          (fun i hi h0 hl => by
            simp only [List.length_cons, List.length_nil] at hl
            have h1 : i = 1 := by omega
            subst h1; exact hwP)
          (fun i hi => by
            simp only [List.length_cons, List.length_nil] at hi
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
            · exact (mem_neighbors.mp (Finset.mem_inter.mp ha).1).symm
            · exact mem_neighbors.mp (Finset.mem_inter.mp hb).1)
      have hle2 : T.card ≤ 2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.core_consecutive_clique_card_le_two CR Finset.inter_subset_right hCl
      have hgeT : 2 ≤ T.card := hge
      obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
      obtain ⟨j, hj⟩ := hCl a (by rw [hTab]; simp) b (by rw [hTab]; simp) hab
      have hEq : T = {CR.core j, CR.core (finRotate CR.R j)} := hTab.trans hj
      have ha : CR.core j ∈ T := by rw [hEq]; simp
      have hb : CR.core (finRotate CR.R j) ∈ T := by rw [hEq]; simp
      have hne_c : CR.core j ≠ CR.core (finRotate CR.R j) := fun hc => by
        have h1 := congrArg Fin.val (CR.core_inj hc)
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at h1
        have h4 := CR.hR4; have := j.isLt
        by_cases hlt : j.val + 1 < CR.R
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · rw [show j.val + 1 = CR.R by omega, Nat.mod_self] at h1; omega
      have hpa := (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j
        [CR.core j, w, CR.core (finRotate CR.R j)] (by simp)
        (by
          have haw : CR.core j ≠ w := (mem_neighbors.mp (Finset.mem_inter.mp ha).1).1.symm
          have hwb : w ≠ CR.core (finRotate CR.R j) := (mem_neighbors.mp (Finset.mem_inter.mp hb).1).1
          exact List.nodup_cons.mpr ⟨fun h => by
              rcases List.mem_cons.mp h with h | h
              · exact haw h
              · exact hne_c (List.mem_singleton.mp h),
            List.nodup_cons.mpr ⟨fun h => hwb (List.mem_singleton.mp h), List.nodup_singleton _⟩⟩)
        (by simp)
        (fun i hi h0 hl => by
          simp only [List.length_cons, List.length_nil] at hl
          have h1 : i = 1 := by omega
          subst h1; exact hwP)
        (fun i hi => by
          simp only [List.length_cons, List.length_nil] at hi
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact (mem_neighbors.mp (Finset.mem_inter.mp ha).1).symm
          · exact mem_neighbors.mp (Finset.mem_inter.mp hb).1)).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
      rcases hpa with h | h | h
      · exact ((CR.outerCoreApex_spec j).2.1 h).elim
      · exact ⟨j, hEq, h⟩
      · exact ((CR.outerCoreApex_spec j).2.2.1 h).elim
    obtain ⟨j_y, hNy_pair, hAp_y⟩ := hpair_of_pure y hyP hNy2
    have hNoL : ∀ w ∈ singlePocketSites D, w ∉ attachedLeafSites D := fun w hw hwx => by
      have hwe : w = x := by rw [hxEq] at hwx; exact Finset.mem_singleton.mp hwx
      have h1 := (Finset.mem_filter.mp hw).2
      rw [hwe] at h1
      exact h1 y hyP hxy
    have hSngGe2 : ∀ w ∈ singlePocketSites D, 2 ≤ (neighbors D.center w ∩ deepShellSites D).card := fun w hw => by
      by_contra hlt; push Not at hlt
      exact no_singlePocket_deepShell_le_one_of_d1 D hT hm30 ⟨by omega, by omega⟩ hd1 hw (hNoL w hw) (by omega)
    have hSng_apex (w : Fin D.m) (hw : w ∈ singlePocketSites D) : ∃ j : Fin CR.R, CR.outerCoreApex j = w :=
      let ⟨j, _, h⟩ := hpair_of_pure w (Finset.mem_filter.mp hw).1 (hSngGe2 w hw); ⟨j, h⟩
    have hsum_cons := (residual_graph_conservation D hT).1
    have hcons := pureShell_pocket_conservation_of_cover D hT hm30
    have hpure_eq : (pureShellSites D).card = shellCount D - siteDegree D v₀ := by
      have hds_eq : deepShellSites D = neighbors D.center v₀ := by
        ext s; simp only [deepShellSites, Finset.mem_filter, mem_neighbors]
        constructor
        · rintro ⟨_, z, hz, hadj⟩; rw [hvUniq z hz] at hadj; exact hadj.symm
        · intro hadj
          have hsI := deep_neighbor_mem_interior D hv₀ hadj
          rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D s with hB | hS | hD
          · exact ((mem_interiorSites_iff D s).mp hsI hB).elim
          · exact ⟨hS, v₀, hv₀, hadj.symm⟩
          · exact (hadj.1 (hvUniq s hD).symm).elim
      have hu : deepShellSites D ∪ pureShellSites D = ShellSites D := by
        ext s; simp only [Finset.mem_union, deepShellSites, pureShellSites, Finset.mem_filter]
        constructor
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
        · intro hS
          by_cases h : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center s z
          · exact Or.inl ⟨hS, h⟩
          · push Not at h; exact Or.inr ⟨hS, h⟩
      have hd : Disjoint (deepShellSites D) (pureShellSites D) := Finset.disjoint_left.mpr fun s h1 h2 => by
        obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp h1; exact (Finset.mem_filter.mp h2).2 z hz ha
      have hcard := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, hds_eq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card] at hcard
      change siteDegree D v₀ + (pureShellSites D).card = shellCount D at hcard; omega
    have hB17_k6 : D.B = 17 → 6 ≤ siteDegree D v₀ := fun h17 => by
      have hsub : insert y (singlePocketSites D) ⊆ Finset.univ.image CR.outerCoreApex := fun w hw => by
        simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hwS
        · exact Finset.mem_image.mpr ⟨j_y, Finset.mem_univ _, hAp_y⟩
        · obtain ⟨j, hj⟩ := hSng_apex w hwS; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      have hyn : y ∉ singlePocketSites D := fun hyS =>
        (Finset.mem_filter.mp hyS).2 x hxP hxy.symm
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_insert_of_notMem hyn, Finset.card_fin, hCRR] at hcard
      change singlePocketCount D + 1 ≤ siteDegree D v₀ at hcard; omega
    have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
    -- Obtain exact excised complex `E` for Step B (`d = 1` K4 closure).
    obtain ⟨xE', yE', hxE'_mem, E, hxE'_eq, _, _, _, hPureE, _, _, hDpE, _⟩ :=
      embeddedLeaf_k4ExcisedComplex_exact D hT hm30 hEmbF zeroPadParams
    have hx_eq' : xE' = x := by rw [hxEq] at hxE'_eq; exact Finset.mem_singleton.mp (hxE'_eq ▸ Finset.mem_singleton_self xE')
    subst xE'
    have hSng_c1 : D.B = 17 → singlePocketCount D = 10 - siteDegree D v₀ := fun h17 => by
      have hB' := hsum_cons; rw [h17, hm30, hd1] at hB'
      have hK12 : shellCount D = 12 := by omega
      have hpc := hcons; rw [hc2, hpure_eq, hK12] at hpc
      omega
    have hge2_xy : 2 ≤ ((neighbors D.center x ∪ neighbors D.center y) ∩ deepShellSites D).card :=
      hNy2.trans (Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩)
    have hIsoX_p : neighbors D.center x ∩ pureShellSites D = {y} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzN, hzP⟩
        have hzI := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hzP).1
        exact Finset.mem_singleton.mp (hIsoX ▸ Finset.mem_inter.mpr ⟨hzN, hzI⟩)
      · rintro rfl; exact ⟨mem_neighbors.mpr hxy, hyP⟩
    have hK_eq : shellCount D = 29 - D.B := by omega
    have hGoSlot (fd si knd Bsl Ksl esl dMin : Nat)
        (hmS : (fd, si, knd, Bsl, Ksl, 1, esl, dMin) ∈ a1D1SlotList)
        (hBsl : if knd = 103 then Bsl + 1 = D.B else Bsl = D.B)
        (hKsl : Ksl + 1 = shellCount D)
        (hEsl : if knd = 103 then esl ≤ singleEarCount D ∧ singleEarCount D ≤ esl + 1 else singleEarCount D = esl)
        (hDK : ∀ z ∈ attachedLeafSites D,
          (knd = 101 → fanDegree D z = 2) ∧
          (knd = 103 → fanDegree D z ≠ 2 ∧
            (fanDegree D z = 3 → singleEarCount D = esl) ∧
            (fanDegree D z = 1 → singleEarCount D = esl + 1)))
        (hD1 : ∀ v ∈ DeepSites D, dMin ≤ siteDegree D v ∧
          (knd = 101 → siteDegree D v = dMin) ∧
          (knd = 103 → siteDegree D v ≤ (if fd = 196 ∨ fd = 199 then 8 else 9))) : False :=
      d1_embLeaf_slot_closed hParity D hT hm30 hB1718 hd1 he20 hEmbF hx hyP hxy E hPureE hDpE
        hmS hBsl hKsl hEsl
        (by rcases hB1718 with h17 | h18
            · simp [h17]; exact hE1_bounds.1 h17
            · simp [h18]; exact hE1_bounds.2 h18)
        hDK hD1
    have hUniqX : ∀ z ∈ attachedLeafSites D, z = x := fun z hz => by rw [hxEq] at hz; exact Finset.mem_singleton.mp hz
    rcases hB1718 with h17 | h18
    · have hk6 := hB17_k6 h17
      have hE1 := hE1_bounds.1 h17
      rcases (show singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1 | he1
      · have hk9 : siteDegree D v₀ ≤ 9 := hcap.2.2.2.1 h17 he1 v₀ hv₀
        cases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
        | leaf4 _ _ h2 =>
          rcases (show siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 ∨ siteDegree D v₀ = 9 by omega) with hk | hk | hk | hk
          · exact hGoSlot 148 5 101 17 11 0 6 (by simp [a1D1SlotList]) (by simp [h17]) (by omega) (by simp [he1])
              (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
              (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
          · exact hGoSlot 148 1 101 17 11 0 7 (by simp [a1D1SlotList]) (by simp [h17]) (by omega) (by simp [he1])
              (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
              (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
          · exact hGoSlot 148 2 101 17 11 0 8 (by simp [a1D1SlotList]) (by simp [h17]) (by omega) (by simp [he1])
              (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
              (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
          · exact hGoSlot 148 3 101 17 11 0 9 (by simp [a1D1SlotList]) (by simp [h17]) (by omega) (by simp [he1])
              (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
              (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
        | cm4Deg5 _ _ h3 _ =>
          exact hGoSlot 197 3 103 16 11 0 6 (by simp [a1D1SlotList]) (by simp [h17]) (by omega) (by simp [he1])
            (fun z hz => ⟨(fun h => by cases h), (fun _ => ⟨by rw [hUniqX z hz, h3]; decide, fun _ => he1, fun h => by rw [hUniqX z hz, h3] at h; cases h⟩)⟩)
            (fun v hv => ⟨by rw [hvUniq v hv]; exact hk6, (fun h => by cases h), (fun _ => by rw [hvUniq v hv]; exact hk9)⟩)
        | cm4LeftEar _ _ _ h1 _ _ | cm4RightEar _ _ _ h1 _ _ =>
          have := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter.attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx h1; omega
      · have hk8 : siteDegree D v₀ ≤ 8 := hcap.2.2.2.2.1 h17 he1 v₀ hv₀
        cases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
        | leaf4 _ _ h2 =>
          rcases (show siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 by omega) with hk | hk | hk
          · exact embLeaf_b17_e1_1_closed D hT hm30 h17 he1 CR hConn hv₀ (Or.inl hk) hx hxP hyP hxy hIsoY
              (hSng_c1 h17) dec hAllOOO hExcArc hExcB hBackCard hBackSOO hcf_le2 hall1 (hnCut.trans he1) hNoL hSngGe2
              ⟨j_y, hAp_y, hNy_pair⟩ (Or.inr ⟨h2, Or.inl hk⟩)
          · exact hGoSlot 148 11 101 17 11 1 7 (by simp [a1D1SlotList]) (by simp [h17]) (by omega) (by simp [he1])
              (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
              (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
          · exact embLeaf_b17_e1_1_closed D hT hm30 h17 he1 CR hConn hv₀ (Or.inr (Or.inr hk)) hx hxP hyP hxy hIsoY
              (hSng_c1 h17) dec hAllOOO hExcArc hExcB hBackCard hBackSOO hcf_le2 hall1 (hnCut.trans he1) hNoL hSngGe2
              ⟨j_y, hAp_y, hNy_pair⟩ (Or.inr ⟨h2, Or.inr hk⟩)
        | cm4Deg5 _ _ h3 _ =>
          exact embLeaf_b17_e1_1_closed D hT hm30 h17 he1 CR hConn hv₀ (by omega) hx hxP hyP hxy hIsoY
            (hSng_c1 h17) dec hAllOOO hExcArc hExcB hBackCard hBackSOO hcf_le2 hall1 (hnCut.trans he1) hNoL hSngGe2
            ⟨j_y, hAp_y, hNy_pair⟩ (Or.inl (by rw [h3]; decide))
        | cm4LeftEar _ _ _ h1 _ _ | cm4RightEar _ _ _ h1 _ _ =>
          exact embLeaf_b17_e1_1_closed D hT hm30 h17 he1 CR hConn hv₀ (by omega) hx hxP hyP hxy hIsoY
            (hSng_c1 h17) dec hAllOOO hExcArc hExcB hBackCard hBackSOO hcf_le2 hall1 (hnCut.trans he1) hNoL hSngGe2
            ⟨j_y, hAp_y, hNy_pair⟩ (Or.inl (by rw [h1]; decide))
      · have hk7 : siteDegree D v₀ ≤ 7 := hcap.2.2.2.2.2.1 h17 he1 v₀ hv₀
        exact embLeaf_b17_e1_2_closed D hT hm30 h17 hd1 he1 CR hConn hv₀ (by omega) hx hxP hyP hxy hIsoX_p hIsoY
          hge2_xy (hSng_c1 h17) dec hAllOOO hExcArc hExcB hBackCard hBackSOO hcf_le2 hall1 (hnCut.trans he1) hNoL hSngGe2
    · have he1 := hE1_bounds.2 h18
      have hb := a1_d1_kind103_fd196_5_deg_bounds D hT hm30 h18 hd1 he20 (by omega) v₀ hv₀
      cases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
      | leaf4 _ _ h2 =>
        rcases (show siteDegree D v₀ = 5 ∨ siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 by omega) with hk | hk | hk | hk
        · exact hGoSlot 148 14 101 18 10 0 5 (by simp [a1D1SlotList]) (by simp [h18]) (by omega) (by simp [he1])
            (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
            (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
        · exact hGoSlot 148 15 101 18 10 0 6 (by simp [a1D1SlotList]) (by simp [h18]) (by omega) (by simp [he1])
            (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
            (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
        · exact hGoSlot 148 16 101 18 10 0 7 (by simp [a1D1SlotList]) (by simp [h18]) (by omega) (by simp [he1])
            (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
            (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
        · exact hGoSlot 148 17 101 18 10 0 8 (by simp [a1D1SlotList]) (by simp [h18]) (by omega) (by simp [he1])
            (fun z hz => ⟨fun _ => by rw [hUniqX z hz, h2], fun h => by cases h⟩)
            (fun v hv => ⟨by rw [hvUniq v hv, hk], fun _ => by rw [hvUniq v hv, hk], fun h => by cases h⟩)
      | cm4Deg5 _ _ h3 _ =>
        exact hGoSlot 196 5 103 17 10 0 5 (by simp [a1D1SlotList]) (by simp [h18]) (by omega) (by simp [he1])
          (fun z hz => ⟨(fun h => by cases h), (fun _ => ⟨by rw [hUniqX z hz, h3]; decide, fun _ => he1, fun h => by rw [hUniqX z hz, h3] at h; cases h⟩)⟩)
          (fun v hv => ⟨by rw [hvUniq v hv]; exact hb.1, (fun h => by cases h), (fun _ => by rw [hvUniq v hv]; exact hb.2)⟩)
      | cm4LeftEar _ _ _ h1 _ _ | cm4RightEar _ _ _ h1 _ _ =>
        have := DiskCovering.N30.Lower.Residual.FlowDuality.OneCapAdapter.attachedLeaf_fanDeg_one_implies_singleEar_pos D hT hx h1; omega

end DiskCovering.N30.Lower.Residual.OneDeep.EmbeddedLeaf
